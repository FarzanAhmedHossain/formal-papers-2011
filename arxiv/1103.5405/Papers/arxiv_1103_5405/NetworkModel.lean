module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phoebus Chen, Chithrupa Ramesh, Karl H.
   Johansson, "Network Estimation and Packet Delivery Prediction for Control over Wireless Mesh
   Networks", arXiv:1103.5405 (v1), https://arxiv.org/abs/1103.5405v1. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality

import Mathlib.Data.Fintype.Powerset

/-!
# TDMA Wireless Mesh Network Model and Hop-by-Hop Packet Routing

Formalization of the TDMA wireless mesh network model, topology realizations, scheduled and
realized link-transition matrices, hop-by-hop packet routing, and packet delivery consistency
indicators from Section 2.1 of
Phoebus Chen, Chithrupa Ramesh, and Karl H. Johansson, *Network Estimation and Packet Delivery
Prediction for Control over Wireless Mesh Networks* (`arXiv:1103.5405v1`).

## Main declarations

- `Papers.arxiv_1103_5405.MeshNetwork`: TDMA wireless mesh network with acyclic routing topology
  `Digraph V`, source `a`, sink `b` (`IsSink b`), and periodic unicast schedule.
- `Papers.arxiv_1103_5405.Realization`: spanning subdigraph realization $H \le G$ representing
  the subset of links that are up, with cardinality $2^E$ (`card_realization_eq_two_pow`).
- `Papers.arxiv_1103_5405.schedMatrix`, `Papers.arxiv_1103_5405.realizedSlotMatrix`:
  scheduled and realized single-slot hop-by-hop routing matrices $\tilde{F}^{(t;\tilde{G})}$
  (`\eqref{eq:net_realize_matrix}`).
- `Papers.arxiv_1103_5405.realizedWindowMatrix`, `Papers.arxiv_1103_5405.routeSteps`:
  multi-slot transition product $\tilde{F}^{(t,t';\tilde{G})}$ and deterministic hop-by-hop
  packet position (`realizedStepsMatrix_eq_ite_routeSteps`, `routeSteps_sink`).
- `Papers.arxiv_1103_5405.pktDeliveryMatch`: packet delivery consistency indicator
  $\delta_\kappa(\tilde{\nu};\tilde{G})$ (`\eqref{eq:indicate_pkt_dlvry_match}`).

## Source correspondence

- `sections/problem_formulation.tex` (`\label{sec:sys_net_model}`, lines 82–232):
  - Routing topology $G = (\mathcal{V}, \mathcal{E})$, source $a$, sink $b$, and periodic unicast
    TDMA schedule $\mathbf{F}^{(T)}$: `MeshNetwork`, `schedMatrix`.
  - Topology realizations $\tilde{G} = (\mathcal{V}, \tilde{\mathcal{E}})$ ($2^E$ realizations):
    `Realization`, `realizationEquivArcFun`, `card_realization_eq_two_pow`.
  - Realized transition matrix $\tilde{F}^{(t;\tilde{G})}$ (`\eqref{eq:net_realize_matrix}`):
    `realizedSlotMatrix`, `isStochasticMatrix_realizedSlotMatrix`.
  - Multi-slot transition product $\tilde{F}^{(t,t';\tilde{G})}$ and hop-by-hop delivery
    criterion $\tilde{F}^{(t_\kappa, t_\kappa';\tilde{G})}_{ab} = 1$:
    `realizedWindowMatrix`, `routeSteps`, `realizedStepsMatrix_eq_ite_routeSteps`.
  - Packet delivery consistency indicator $\delta_\kappa(\tilde{\nu};\tilde{G})$
    (`\eqref{eq:indicate_pkt_dlvry_match}`): `pktDeliveryMatch`, `pktDeliveryMatch_nonneg`,
    `pktDeliveryMatch_le_one`, `pktDeliveryMatch_sum_bool`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_1103_5405

/-! ### TDMA Wireless Mesh Network and Topology Realizations -/

section NetworkStructure

/-- A **TDMA wireless mesh network** on a finite vertex set `V`:
- `graph` is a connected directed acyclic routing topology $G = (\mathcal{V}, \mathcal{E})$,
- `source` ($a$) and `sink` ($b$) are the packet origin and destination, with `sink` being the
  unique vertex without outgoing edges,
- `period` ($T > 0$) is the TDMA schedule period, and
- `schedEdges s ≤ graph` is the unicast set of links $\mathcal{F}^{(s)} \subseteq \mathcal{E}$
  scheduled in slot $s \in \mathrm{Fin}\, T$. -/
@[ext]
structure MeshNetwork (V : Type*) [Fintype V] where
  /-- The underlying directed acyclic routing topology $G = (\mathcal{V}, \mathcal{E})$. -/
  graph : Digraph V
  /-- The routing topology is directed acyclic. -/
  acyclic : graph.IsAcyclic
  /-- The underlying undirected topology is connected. -/
  connected : graph.toSimpleGraphInclusive.Connected
  /-- The source (sensor/controller) node $a \in \mathcal{V}$. -/
  source : V
  /-- The destination (actuator) node $b \in \mathcal{V}$. -/
  sink : V
  /-- The destination node $b$ has no outgoing edges. -/
  sink_isSink : graph.IsSink sink
  /-- Only the destination node has no outgoing edges. -/
  eq_sink_of_isSink : ∀ v : V, graph.IsSink v → v = sink
  /-- Period $T$ of the repeating TDMA transmission schedule. -/
  period : ℕ
  /-- The schedule period $T$ is strictly positive. -/
  period_pos : 0 < period
  /-- Links scheduled for transmission in each slot $s \in \mathrm{Fin}\, T$. -/
  schedEdges : Fin period → Digraph V
  /-- Every scheduled link belongs to the routing topology $G$. -/
  schedEdges_le : ∀ s : Fin period, schedEdges s ≤ graph
  /-- Unicast constraint: each node transmits to at most one neighbor per time slot. -/
  unicast : ∀ (s : Fin period) (i j v : V),
    (schedEdges s).Adj i j → (schedEdges s).Adj i v → j = v

instance {V : Type*} [Fintype V] (net : MeshNetwork V) : NeZero net.period :=
  ⟨Nat.ne_of_gt net.period_pos⟩

/-- A **topology realization** $\tilde{G} = (\mathcal{V}, \tilde{\mathcal{E}})$ of a mesh
network, represented as a spanning subdigraph $H \le G$ whose arcs are the links currently up. -/
abbrev Realization {V : Type*} [Fintype V] (net : MeshNetwork V) : Type _ :=
  {H : Digraph V // H ≤ net.graph}

/-- Equivalence between topology realizations $H \le G$ and Boolean up/down indicators on the
arc set $\mathcal{E} = G.\mathrm{arcSet}$. -/
noncomputable def realizationEquivArcFun {V : Type*} [Fintype V] (net : MeshNetwork V) :
    Realization net ≃ (net.graph.arcSet → Bool) := by
  classical
  exact
    { toFun := fun H e ↦ decide (H.1.Adj e.1.1 e.1.2)
      invFun := fun f ↦
        ⟨⟨fun u v ↦ ∃ h : net.graph.Adj u v, f ⟨(u, v), h⟩ = true⟩,
          fun _ _ ⟨h, _⟩ ↦ h⟩
      left_inv := fun H ↦ by
        ext u v
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨H.2 h, h⟩⟩
      right_inv := fun f ↦ by
        ext ⟨⟨u, v⟩, h⟩
        cases hval : f ⟨(u, v), h⟩
        · simp [hval]
        · simp only [decide_eq_true_eq, hval]
          exact ⟨h, trivial⟩ }

/-- Evaluation of `realizationEquivArcFun` on an arc of $G$. -/
@[simp]
lemma realizationEquivArcFun_apply {V : Type*} [Fintype V] (net : MeshNetwork V)
    (H : Realization net) (e : net.graph.arcSet) [Decidable (H.1.Adj e.1.1 e.1.2)] :
    realizationEquivArcFun net H e = decide (H.1.Adj e.1.1 e.1.2) := by
  classical
  simp only [realizationEquivArcFun, Equiv.coe_fn_mk]
  congr

/-- There are exactly $2^E$ topology realizations $H \le G$, where $E = G.\mathrm{arcCount}$
is the number of directed edges in $G$. -/
theorem card_realization_eq_two_pow {V : Type*} [Fintype V] (net : MeshNetwork V)
    [Fintype (Realization net)] :
    Fintype.card (Realization net) = 2 ^ net.graph.arcCount := by
  classical
  have hcard : Fintype.card (Realization net) = Fintype.card (net.graph.arcSet → Bool) :=
    Fintype.card_congr (realizationEquivArcFun net)
  rw [hcard, Fintype.card_fun, Fintype.card_bool, net.graph.arcCount_eq_ncard,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The periodic $0$-based slot index $(t - 1) \bmod T \in \mathrm{Fin}\, T$ corresponding to time
slot $t$ in the 1-based schedule $\mathbf{F}^{(T)} = (F^{(1)}, \dots, F^{(T)})$, encoded via
`(t + net.period - 1) % net.period` to avoid `ℕ` underflow at `t = 0` while agreeing with
`(t - 1) % net.period` for every $t \ge 1$. -/
def slotIndex {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ) : Fin net.period :=
  ⟨(t + net.period - 1) % net.period, Nat.mod_lt _ net.period_pos⟩

/-- Definitional formula for `slotIndex`. -/
lemma slotIndex_def {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ) :
    slotIndex net t = ⟨(t + net.period - 1) % net.period, Nat.mod_lt _ net.period_pos⟩ := rfl

/-- For every positive time slot $t \ge 1$, `(slotIndex net t).1` equals $(t - 1) \bmod T$. -/
lemma slotIndex_of_pos {V : Type*} [Fintype V] (net : MeshNetwork V) {t : ℕ} (ht : 0 < t) :
    (slotIndex net t).1 = (t - 1) % net.period := by
  have h : t + net.period - 1 = (t - 1) + net.period := by omega
  simp [slotIndex_def, h, Nat.add_mod_right]

/-- The active (scheduled and up) links $\mathcal{F}^{(t)} \cap \tilde{\mathcal{E}}$ at time slot
$t$ under topology realization $H$. -/
def activeLinks {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ) (H : Realization net) :
    Digraph V :=
  net.schedEdges (slotIndex net t) ⊓ H.1

/-- Definitional formula for `activeLinks`. -/
lemma activeLinks_def {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ) (H : Realization net) :
    activeLinks net t H = net.schedEdges (slotIndex net t) ⊓ H.1 := rfl

/-- Adjacency characterization for `activeLinks`. -/
@[simp, grind =]
lemma activeLinks_adj {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ) (H : Realization net)
    (i j : V) :
    (activeLinks net t H).Adj i j ↔
      (net.schedEdges (slotIndex net t)).Adj i j ∧ H.1.Adj i j :=
  Iff.rfl

/-- Active links inherit the unicast property from `net.schedEdges`. -/
theorem activeLinks_unicast {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (i j v : V)
    (hij : (activeLinks net t H).Adj i j) (hiv : (activeLinks net t H).Adj i v) : j = v :=
  net.unicast (slotIndex net t) i j v hij.1 hiv.1

/-- The sink node $b$ has no outgoing active links in any time slot or realization. -/
theorem activeLinks_sink_not_adj {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (v : V) :
    ¬ (activeLinks net t H).Adj net.sink v := by
  intro hadj
  exact net.sink_isSink.not_adj v (net.schedEdges_le (slotIndex net t) hadj.1)

/-- Deterministic single-slot hop target `nextHop net t H i`: the unique node $j$ to which a
packet at node $i$ transitions in slot $t$ under realization $H$ (holding at $i$ if its
scheduled link is down or no outgoing link is scheduled). -/
noncomputable def nextHop {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (i : V) : V := by
  classical
  exact if h : ∃ j : V, (activeLinks net t H).Adj i j then Classical.choose h else i

/-- Definitional formula for `nextHop`. -/
lemma nextHop_def {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (i : V) :
    nextHop net t H i =
      by classical
         exact if h : ∃ j : V, (activeLinks net t H).Adj i j then Classical.choose h else i := rfl

/-- Characterization of `nextHop net t H i = j`. -/
theorem nextHop_eq_iff {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (i j : V) :
    nextHop net t H i = j ↔
      (activeLinks net t H).Adj i j ∨ (i = j ∧ ∀ v : V, ¬ (activeLinks net t H).Adj i v) := by
  classical
  simp only [nextHop_def]
  split_ifs with h
  · obtain ⟨w, hw⟩ := h
    have hch : (activeLinks net t H).Adj i (Classical.choose ⟨w, hw⟩) :=
      Classical.choose_spec ⟨w, hw⟩
    constructor
    · intro heq; subst heq; exact Or.inl hch
    · rintro (hadj | ⟨_, hnone⟩)
      · exact activeLinks_unicast net t H i _ j hch hadj
      · exact False.elim (hnone _ hch)
  · push Not at h
    constructor
    · intro heq; exact Or.inr ⟨heq, h⟩
    · rintro (hadj | ⟨heq, _⟩)
      · exact False.elim (h j hadj)
      · exact heq

/-- The sink node $b$ is absorbing under `nextHop` in every time slot. -/
@[simp]
theorem nextHop_sink {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) :
    nextHop net t H net.sink = net.sink :=
  (nextHop_eq_iff net t H net.sink net.sink).mpr
    (Or.inr ⟨rfl, activeLinks_sink_not_adj net t H⟩)

/-- Deterministic hop-by-hop packet position starting at node $i$ at time slot $t$ after $d$
consecutive slots $t, t+1, \dots, t+d-1$. -/
noncomputable def routeSteps {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) : ℕ → V → V
  | 0, i => i
  | d + 1, i => routeSteps net (t + 1) H d (nextHop net t H i)

/-- At $0$ steps, `routeSteps` leaves the packet at its starting node. -/
@[simp]
lemma routeSteps_zero {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (i : V) :
    routeSteps net t H 0 i = i := rfl

/-- One-step recursion for `routeSteps`. -/
@[simp]
lemma routeSteps_succ {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (d : ℕ) (i : V) :
    routeSteps net t H (d + 1) i = routeSteps net (t + 1) H d (nextHop net t H i) := rfl

/-- Once a packet reaches the sink node $b$, it remains at $b$ for all subsequent slots. -/
@[simp]
theorem routeSteps_sink {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (d : ℕ) :
    routeSteps net t H d net.sink = net.sink := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih => simp [ih]

/-- Composition of deterministic hop-by-hop routing over $a + b$ consecutive time slots. -/
theorem routeSteps_add {V : Type*} [Fintype V] (net : MeshNetwork V) (t : ℕ)
    (H : Realization net) (a b : ℕ) (i : V) :
    routeSteps net t H (a + b) i = routeSteps net (t + a) H b (routeSteps net t H a i) := by
  induction a generalizing t i with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, routeSteps_succ, routeSteps_succ, ih]
    congr 1
    omega

end NetworkStructure

/-! ### Scheduled and Realized Hop-by-Hop Routing Matrices -/

section RoutingMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Scheduled single-slot transition matrix $F^{(s)} \in \{0,1\}^{V \times V}$ for slot
$s \in \mathrm{Fin}\, T$: entry $(i, j)$ is $1$ if $(i, j) \in \mathcal{F}^{(s)}$ or if $i = j$
and $i$ has no outgoing scheduled link in slot $s$, and $0$ otherwise. -/
noncomputable def schedMatrix (net : MeshNetwork V) (s : Fin net.period) : Matrix V V ℝ := by
  classical
  exact fun i j ↦
    if (net.schedEdges s).Adj i j ∨ (i = j ∧ ∀ v : V, ¬ (net.schedEdges s).Adj i v) then 1 else 0

/-- Definitional formula for `schedMatrix`. -/
lemma schedMatrix_def (net : MeshNetwork V) (s : Fin net.period) (i j : V) :
    schedMatrix net s i j =
      by classical
         exact if (net.schedEdges s).Adj i j ∨
           (i = j ∧ ∀ v : V, ¬ (net.schedEdges s).Adj i v) then 1 else 0 := rfl

/-- Realized single-slot transition matrix $\tilde{F}^{(t;\tilde{G})} \in \{0,1\}^{V \times V}$
(`\eqref{eq:net_realize_matrix}`): entry $(i, j)$ is $1$ if
$(i, j) \in \mathcal{F}^{(t)} \cap \tilde{\mathcal{E}}$ or if $i = j$ and no outgoing link from
$i$ is both scheduled and up at slot $t$, and $0$ otherwise. -/
noncomputable def realizedSlotMatrix (net : MeshNetwork V) (t : ℕ) (H : Realization net) :
    Matrix V V ℝ := by
  classical
  exact fun i j ↦
    if (activeLinks net t H).Adj i j ∨ (i = j ∧ ∀ v : V, ¬ (activeLinks net t H).Adj i v)
    then 1 else 0

/-- Definitional formula for `realizedSlotMatrix`. -/
lemma realizedSlotMatrix_def (net : MeshNetwork V) (t : ℕ) (H : Realization net) (i j : V) :
    realizedSlotMatrix net t H i j =
      by classical
         exact if (activeLinks net t H).Adj i j ∨
           (i = j ∧ ∀ v : V, ¬ (activeLinks net t H).Adj i v) then 1 else 0 := rfl

/-- At any slot $t$, the scheduled matrix `schedMatrix net (slotIndex net t)` coincides with the
realized slot matrix under the all-links-up topology `⟨net.graph, le_rfl⟩`. -/
theorem schedMatrix_eq_realizedSlotMatrix_top (net : MeshNetwork V) (t : ℕ) :
    schedMatrix net (slotIndex net t) = realizedSlotMatrix net t ⟨net.graph, le_rfl⟩ := by
  classical
  ext i j
  simp only [schedMatrix_def, realizedSlotMatrix_def, activeLinks_adj]
  have hiff : ∀ u v : V,
      ((net.schedEdges (slotIndex net t)).Adj u v ∧ net.graph.Adj u v) ↔
        (net.schedEdges (slotIndex net t)).Adj u v :=
    fun u v ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, net.schedEdges_le (slotIndex net t) h⟩⟩
  simp only [hiff]

/-- Every entry of `realizedSlotMatrix net t H` is the Kronecker indicator `if nextHop = j`. -/
theorem realizedSlotMatrix_eq_ite_nextHop (net : MeshNetwork V) (t : ℕ) (H : Realization net)
    (i j : V) :
    realizedSlotMatrix net t H i j = if nextHop net t H i = j then 1 else 0 := by
  classical
  simp only [realizedSlotMatrix_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ((nextHop_eq_iff net t H i j).mpr h1))
  · exact False.elim (h1 ((nextHop_eq_iff net t H i j).mp h2))
  · rfl

/-- Every entry of `realizedSlotMatrix` is nonnegative. -/
theorem realizedSlotMatrix_nonneg (net : MeshNetwork V) (t : ℕ) (H : Realization net) (i j : V) :
    0 ≤ realizedSlotMatrix net t H i j := by
  rw [realizedSlotMatrix_eq_ite_nextHop]
  split_ifs <;> norm_num

/-- Each row of `realizedSlotMatrix` sums to $1$ (`IsStochasticMatrix`). -/
theorem isStochasticMatrix_realizedSlotMatrix (net : MeshNetwork V) (t : ℕ) (H : Realization net) :
    ProbabilityTheory.IsStochasticMatrix (realizedSlotMatrix net t H) := by
  refine ⟨fun i j ↦ realizedSlotMatrix_nonneg net t H i j, fun i ↦ ?_⟩
  simp [realizedSlotMatrix_eq_ite_nextHop]

/-- Every scheduled single-slot transition matrix $F^{(s)}$ is row-stochastic. -/
theorem isStochasticMatrix_schedMatrix (net : MeshNetwork V) (s : Fin net.period) :
    ProbabilityTheory.IsStochasticMatrix (schedMatrix net s) := by
  have hslot : slotIndex net (s.1 + 1) = s := by
    ext
    simp [slotIndex_of_pos net (Nat.succ_pos s.1), Nat.mod_eq_of_lt s.2]
  rw [← hslot, schedMatrix_eq_realizedSlotMatrix_top]
  exact isStochasticMatrix_realizedSlotMatrix net (s.1 + 1) ⟨net.graph, le_rfl⟩

/-- Multi-slot realized transition product over $d$ consecutive slots starting at $t$:
$\prod_{r=0}^{d-1} \tilde{F}^{(t+r;\tilde{G})}$. -/
noncomputable def realizedStepsMatrix (net : MeshNetwork V) (t : ℕ) (H : Realization net) :
    ℕ → Matrix V V ℝ
  | 0 => 1
  | d + 1 => realizedSlotMatrix net t H * realizedStepsMatrix net (t + 1) H d

/-- At $0$ steps, `realizedStepsMatrix` is the identity matrix. -/
@[simp]
lemma realizedStepsMatrix_zero (net : MeshNetwork V) (t : ℕ) (H : Realization net) :
    realizedStepsMatrix net t H 0 = 1 := rfl

/-- One-step recursion for `realizedStepsMatrix`. -/
@[simp]
lemma realizedStepsMatrix_succ (net : MeshNetwork V) (t : ℕ) (H : Realization net) (d : ℕ) :
    realizedStepsMatrix net t H (d + 1) =
      realizedSlotMatrix net t H * realizedStepsMatrix net (t + 1) H d := rfl

/-- Entry $(i, j)$ of `realizedStepsMatrix net t H d` is $1$ if `routeSteps net t H d i = j` and
$0$ otherwise. -/
theorem realizedStepsMatrix_eq_ite_routeSteps (net : MeshNetwork V) (t : ℕ) (H : Realization net)
    (d : ℕ) (i j : V) :
    realizedStepsMatrix net t H d i j = if routeSteps net t H d i = j then 1 else 0 := by
  induction d generalizing t i with
  | zero =>
    simp only [realizedStepsMatrix_zero, routeSteps_zero, Matrix.one_apply]
    split_ifs <;> simp_all
  | succ d ih =>
    rw [realizedStepsMatrix_succ, Matrix.mul_apply, routeSteps_succ]
    simp_rw [realizedSlotMatrix_eq_ite_nextHop, ih]
    rw [Finset.sum_eq_single (nextHop net t H i)]
    · simp
    · intro x _ hx
      simp [hx.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- Multi-slot realized transition matrix $\tilde{F}^{(t, t'; \tilde{G})} =
\tilde{F}^{(t;\tilde{G})} \tilde{F}^{(t+1;\tilde{G})} \cdots \tilde{F}^{(t';\tilde{G})}$
for $t \le t'$ (and the identity matrix when $t' < t$). -/
noncomputable def realizedWindowMatrix (net : MeshNetwork V) (t t' : ℕ) (H : Realization net) :
    Matrix V V ℝ :=
  if t ≤ t' then realizedStepsMatrix net t H (t' + 1 - t) else 1

/-- Definitional formula for `realizedWindowMatrix`. -/
lemma realizedWindowMatrix_def (net : MeshNetwork V) (t t' : ℕ) (H : Realization net) :
    realizedWindowMatrix net t t' H =
      if t ≤ t' then realizedStepsMatrix net t H (t' + 1 - t) else 1 := rfl

/-- **Deadline delivery characterization (`Section 2.1`, lines 214–217)**: because the sink $b$ has
no outgoing links, a packet sent from source $a$ at slot $t \le t'$ reaches $b$ at or before slot
$t'$ (within $d \le t' + 1 - t$ hops) iff $\tilde{F}^{(t, t'; \tilde{G})}_{ab} = 1$. -/
theorem realizedWindowMatrix_source_sink_eq_one_iff_exists_reach (net : MeshNetwork V)
    {t t' : ℕ} (ht : t ≤ t') (H : Realization net) :
    realizedWindowMatrix net t t' H net.source net.sink = 1 ↔
      ∃ d ≤ t' + 1 - t, routeSteps net t H d net.source = net.sink := by
  rw [realizedWindowMatrix_def, ite_eq_left ht, realizedStepsMatrix_eq_ite_routeSteps]
  constructor
  · intro h
    by_cases hreach : routeSteps net t H (t' + 1 - t) net.source = net.sink
    · exact ⟨t' + 1 - t, le_rfl, hreach⟩
    · simp [hreach] at h
  · rintro ⟨d, hd, hreach⟩
    have hfull : routeSteps net t H (t' + 1 - t) net.source = net.sink := by
      have hsplit : t' + 1 - t = d + (t' + 1 - t - d) := (Nat.add_sub_of_le hd).symm
      rw [hsplit, routeSteps_add, hreach, routeSteps_sink]
    simp [hfull]

/-- Packet delivery indicator $\delta_\kappa(\tilde{\nu}; \tilde{G}) \in \{0, 1\}$
(`\eqref{eq:indicate_pkt_dlvry_match}`): returns $1$ iff the binary delivery outcome
$\tilde{\nu} \in \{\mathrm{false}, \mathrm{true}\}$ matches whether
$\tilde{F}^{(t_\kappa, t_\kappa'; \tilde{G})}_{ab} = 1$. -/
noncomputable def pktDeliveryMatch (net : MeshNetwork V) (genTime deadline : ℕ → ℕ)
    (κ : ℕ) (ν : Bool) (H : Realization net) : ℝ :=
  if ν = decide (realizedWindowMatrix net (genTime κ) (deadline κ) H net.source net.sink = 1)
  then 1 else 0

/-- Definitional formula for `pktDeliveryMatch`. -/
lemma pktDeliveryMatch_def (net : MeshNetwork V) (genTime deadline : ℕ → ℕ)
    (κ : ℕ) (ν : Bool) (H : Realization net) :
    pktDeliveryMatch net genTime deadline κ ν H =
      if ν = decide (realizedWindowMatrix net (genTime κ) (deadline κ) H net.source net.sink = 1)
      then 1 else 0 := rfl

/-- `pktDeliveryMatch` is always nonnegative. -/
theorem pktDeliveryMatch_nonneg (net : MeshNetwork V) (genTime deadline : ℕ → ℕ)
    (κ : ℕ) (ν : Bool) (H : Realization net) :
    0 ≤ pktDeliveryMatch net genTime deadline κ ν H := by
  rw [pktDeliveryMatch_def]; split_ifs <;> norm_num

/-- `pktDeliveryMatch` is always at most $1$. -/
theorem pktDeliveryMatch_le_one (net : MeshNetwork V) (genTime deadline : ℕ → ℕ)
    (κ : ℕ) (ν : Bool) (H : Realization net) :
    pktDeliveryMatch net genTime deadline κ ν H ≤ 1 := by
  rw [pktDeliveryMatch_def]; split_ifs <;> norm_num

/-- Sum of `pktDeliveryMatch` over `false` and `true` is always $1$. -/
@[simp]
theorem pktDeliveryMatch_sum_bool (net : MeshNetwork V) (genTime deadline : ℕ → ℕ)
    (κ : ℕ) (H : Realization net) :
    pktDeliveryMatch net genTime deadline κ true H +
      pktDeliveryMatch net genTime deadline κ false H = 1 := by
  simp only [pktDeliveryMatch_def]
  cases decide (realizedWindowMatrix net (genTime κ) (deadline κ) H net.source net.sink = 1) <;>
    norm_num

/-- Sum of `pktDeliveryMatch` over `ν : Bool` is always $1$. -/
theorem pktDeliveryMatch_sum_fintype_bool (net : MeshNetwork V) (genTime deadline : ℕ → ℕ)
    (κ : ℕ) (H : Realization net) :
    (∑ ν : Bool, pktDeliveryMatch net genTime deadline κ ν H) = 1 := by
  rw [Fintype.sum_bool]
  exact pktDeliveryMatch_sum_bool net genTime deadline κ H

end RoutingMatrices

end Papers.arxiv_1103_5405
