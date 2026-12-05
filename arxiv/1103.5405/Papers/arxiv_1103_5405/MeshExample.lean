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

public import Papers.arxiv_1103_5405.SeparationPrinciple
public import Papers.arxiv_1103_5405.SuboptimalCost

import Mathlib.Data.Matrix.Basic

/-!
# Five-Node Wireless Mesh Network and Rotating $2 \times 2$ LTI Plant Example

Concrete instantiation and intended-domain non-vacuity verification for Section 5
(`\label{sec:ex_sim}`, `Figure 6` / `\label{fig:ex_mesh_net}`, `Figure 7` /
`\label{fig:mesh_net_pkt_pred}`) of Phoebus Chen, Chithrupa Ramesh, and Karl H. Johansson,
*Network Estimation and Packet Delivery Prediction for Control over Wireless Mesh Networks*
(`arXiv:1103.5405v1`):

- The 5-node, 7-link directed acyclic wireless mesh network (`exampleMesh : MeshNetwork (Fin 5)`)
  with periodic 4-slot TDMA unicast schedule, Gilbert–Elliott link parameters $p^{\mathrm{u}} =
  0.0135$ and $p^{\mathrm{d}} = 0.0015$ (steady-state link availability $p_l = 0.9$), $2^7 = 128$
  topology realizations, and single-link failure behavior when link $(3, b)$ fails.
- The $2 \times 2$ state-flipping/expanding LTI plant $(A, B, R_w, R_0, Q_0, Q_1, Q_2)$ with
  horizon $N = 3$ and nontrivial stochastic `PacketDropLQGSystem` witnesses realizing both the
  plant/noise covariances and the exact correlated GEIHS packet-delivery joint distribution of the
  5-node mesh network.

## Main declarations

- `Papers.arxiv_1103_5405.exampleMesh`: 5-node, 7-link TDMA wireless mesh network
  (`Figure 6` / `\label{fig:ex_mesh_net}`).
- `Papers.arxiv_1103_5405.card_realization_exampleMesh`: verification that there are $2^7 = 128$
  topology realizations.
- `Papers.arxiv_1103_5405.realizedWindowMatrix_exampleMesh_top`,
  `Papers.arxiv_1103_5405.pktDeliveryMatch_exampleMesh_top`: all-links-up packet delivery
  verification for every packet $k$ within the 10-slot window $[409 k, 409 k + 9]$.
- `Papers.arxiv_1103_5405.exampleMeshLink3bFail`,
  `Papers.arxiv_1103_5405.realizedWindowMatrix_exampleMesh_link3b_fail`,
  `Papers.arxiv_1103_5405.pktDeliveryMatch_exampleMesh_link3b_fail`,
  `Papers.arxiv_1103_5405.pktDeliveryMatch_exampleMesh_link3b_fail_samples`: packet delivery
  characterization when link $(3, b)$ (`(2, 4)`) fails (`Section 5`, lines 40–44; `Figure 7`).
- `Papers.arxiv_1103_5405.examplePu`, `Papers.arxiv_1103_5405.examplePd`,
  `Papers.arxiv_1103_5405.geSteadyProb_exampleMesh_eq`,
  `Papers.arxiv_1103_5405.isProbDist_geInitPredEst_exampleMesh`,
  `Papers.arxiv_1103_5405.isStochasticMatrix_geTopoTransition_exampleMesh`,
  `Papers.arxiv_1103_5405.isProbDist_geJointDist_exampleMesh`.
- `Papers.arxiv_1103_5405.examplePlantA`, `Papers.arxiv_1103_5405.examplePlantB`,
  `Papers.arxiv_1103_5405.examplePlantRw`, `Papers.arxiv_1103_5405.examplePlantR0`,
  `Papers.arxiv_1103_5405.examplePlantQ0`, `Papers.arxiv_1103_5405.examplePlantQ1`,
  `Papers.arxiv_1103_5405.examplePlantQ2`,
  `Papers.arxiv_1103_5405.exists_example_packetDropLQGSystem_of_isProbDist`,
  `Papers.arxiv_1103_5405.exists_nontrivial_example_packetDropLQGSystem`,
  `Papers.arxiv_1103_5405.exists_geihs_example_packetDropLQGSystem`.

## Source correspondence

- `sections/examples_simulations.tex` (`\label{sec:ex_sim}`, `Figure 6` / `\label{fig:ex_mesh_net}`,
  `Figure 7` / `\label{fig:mesh_net_pkt_pred}`, `figures/5node_mesh_topo.png`,
  `figures/5node_mesh_sched2.png`, lines 7–140).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1103_5405

/-! ### Five-Node Wireless Mesh Network (`Figure 6` / `\label{fig:ex_mesh_net}`) -/

section FiveNodeMesh

/-- Routing digraph $G = (\mathcal{V}, \mathcal{E})$ of the 5-node mesh network in
`Figure 6` (`5node_mesh_topo.png`), with vertices `0 = a` (source), `1 = node 2`, `2 = node 3`,
`3 = node 4`, and `4 = b` (sink), and 7 directed edges
`(0, 2), (0, 1), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)`. -/
def exampleMeshGraph : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨
    (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4)

instance : DecidableRel exampleMeshGraph.Adj := fun i j ↦ by
  dsimp only [exampleMeshGraph]
  infer_instance

/-- Scheduled links $\mathcal{F}^{(s)} \subseteq \mathcal{E}$ in each of the $T = 4$ TDMA slots
(`5node_mesh_sched2.png`):
- slot `0` (slot 1): `{(0, 2), (1, 3)}`,
- slot `1` (slot 2): `{(0, 3), (2, 4)}`,
- slot `2` (slot 3): `{(0, 1), (3, 4)}`,
- slot `3` (slot 4): `{(1, 2)}`. -/
def exampleSchedEdges : Fin 4 → Digraph (Fin 5)
  | 0 => ⟨fun i j ↦ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)⟩
  | 1 => ⟨fun i j ↦ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 4)⟩
  | 2 => ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)⟩
  | 3 => ⟨fun i j ↦ i = 1 ∧ j = 2⟩

lemma exampleMeshGraph_acyclic : exampleMeshGraph.IsAcyclic := by
  intro v p
  have hlt : ∀ {a b : Fin 5}, exampleMeshGraph.Adj a b → a.1 < b.1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [exampleMeshGraph] at hab ⊢
  have htr : ∀ {a b : Fin 5}, Relation.TransGen exampleMeshGraph.Adj a b → a.1 < b.1 := by
    intro a b hab
    induction hab with
    | single h => exact hlt h
    | tail _ h ih => exact Nat.lt_trans ih (hlt h)
  exact Nat.lt_irrefl v.1 (htr p)

lemma exampleMeshGraph_connected :
    exampleMeshGraph.toSimpleGraphInclusive.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : exampleMeshGraph.toSimpleGraphInclusive.Adj 0 1 := by
    simp [Digraph.toSimpleGraphInclusive, exampleMeshGraph]
  have h12 : exampleMeshGraph.toSimpleGraphInclusive.Adj 1 2 := by
    simp [Digraph.toSimpleGraphInclusive, exampleMeshGraph]
  have h13 : exampleMeshGraph.toSimpleGraphInclusive.Adj 1 3 := by
    simp [Digraph.toSimpleGraphInclusive, exampleMeshGraph]
  have h24 : exampleMeshGraph.toSimpleGraphInclusive.Adj 2 4 := by
    simp [Digraph.toSimpleGraphInclusive, exampleMeshGraph]
  have hreach0 : ∀ x : Fin 5, exampleMeshGraph.toSimpleGraphInclusive.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans h13.reachable
    · exact (h01.reachable.trans h12.reachable).trans h24.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- The 5-node, 7-link TDMA wireless mesh network from `Section 5` (`Figure 6` /
`\label{fig:ex_mesh_net}`). -/
def exampleMesh : MeshNetwork (Fin 5) where
  graph := exampleMeshGraph
  acyclic := exampleMeshGraph_acyclic
  connected := exampleMeshGraph_connected
  source := 0
  sink := 4
  sink_isSink := fun v hadj ↦ by
    fin_cases v <;> simp [exampleMeshGraph] at hadj
  eq_sink_of_isSink := fun v hv ↦ by
    fin_cases v
    · exact False.elim (hv.not_adj 1 (by simp [exampleMeshGraph]))
    · exact False.elim (hv.not_adj 2 (by simp [exampleMeshGraph]))
    · exact False.elim (hv.not_adj 4 (by simp [exampleMeshGraph]))
    · exact False.elim (hv.not_adj 4 (by simp [exampleMeshGraph]))
    · rfl
  period := 4
  period_pos := by norm_num
  schedEdges := exampleSchedEdges
  schedEdges_le := fun s i j hadj ↦ by
    fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [exampleSchedEdges, exampleMeshGraph] at hadj ⊢
  unicast := fun s i j v hij hiv ↦ by
    fin_cases s <;> fin_cases i <;> fin_cases j <;> fin_cases v <;>
      simp [exampleSchedEdges] at hij hiv ⊢

noncomputable instance : Fintype (Realization exampleMesh) :=
  Fintype.ofFinite _

/-- The 5-node routing graph has $E = 7$ directed edges. -/
theorem exampleMesh_arcCount : exampleMesh.graph.arcCount = 7 := by
  have hset : exampleMesh.graph.arcSet =
      {((0 : Fin 5), (2 : Fin 5)), ((0 : Fin 5), (1 : Fin 5)), ((0 : Fin 5), (3 : Fin 5)),
       ((1 : Fin 5), (2 : Fin 5)), ((1 : Fin 5), (3 : Fin 5)), ((2 : Fin 5), (4 : Fin 5)),
       ((3 : Fin 5), (4 : Fin 5))} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [exampleMesh, exampleMeshGraph]
  rw [Digraph.arcCount_eq_ncard, hset]
  simp [Set.ncard_insert_of_notMem, Set.ncard_singleton]

/-- The 5-node mesh network has $2^7 = 128$ topology realizations. -/
theorem card_realization_exampleMesh :
    Fintype.card (Realization exampleMesh) = 128 := by
  rw [card_realization_eq_two_pow, exampleMesh_arcCount]
  norm_num

/-- Gilbert–Elliott up-transition probability $p^{\mathrm{u}} = 0.0135$ (`Section 5`, line 18). -/
noncomputable def examplePu (_ : exampleMesh.graph.arcSet) : ℝ := 135 / 10000

/-- Gilbert–Elliott down-transition probability $p^{\mathrm{d}} = 0.0015$ (`Section 5`, line 18). -/
noncomputable def examplePd (_ : exampleMesh.graph.arcSet) : ℝ := 15 / 10000

/-- Packet generation time slot $t_k = 409 k$ (`Section 5`, line 12). -/
def exampleGenTime (k : ℕ) : ℕ := 409 * k

/-- Packet delivery deadline slot $t_k' = 409 k + 9$ (`Section 5`, line 17). -/
def exampleDeadline (k : ℕ) : ℕ := 409 * k + 9

private lemma nextHop_exampleMesh_top (t : ℕ) (i : Fin 5) :
    nextHop exampleMesh t ⟨exampleMesh.graph, le_rfl⟩ i =
      match t % 4, i with
      | 1, 0 => 2
      | 1, 1 => 3
      | 2, 0 => 3
      | 2, 2 => 4
      | 3, 0 => 1
      | 3, 3 => 4
      | 0, 1 => 2
      | _, _ => i := by
  rw [nextHop_eq_iff, activeLinks_def]
  have hmod : t % 4 < 4 := Nat.mod_lt t (by norm_num)
  generalize hk : t % 4 = r at hmod ⊢
  have hk' : (t + 3) % 4 = (r + 3) % 4 := by omega
  interval_cases r <;> fin_cases i <;>
    simp [slotIndex_def, hk', exampleMesh, exampleSchedEdges, exampleMeshGraph]

private lemma routeSteps_exampleMesh_top_four (t : ℕ) :
    routeSteps exampleMesh t ⟨exampleMesh.graph, le_rfl⟩ 4 0 = 4 := by
  simp only [routeSteps_succ, routeSteps_zero, nextHop_exampleMesh_top]
  have h1 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
  have h2 : (t + 1 + 1) % 4 = (t % 4 + 2) % 4 := by omega
  have h3 : (t + 1 + 1 + 1) % 4 = (t % 4 + 3) % 4 := by omega
  rw [h1, h2, h3]
  set r := t % 4
  have hr : r < 4 := Nat.mod_lt t (by norm_num)
  interval_cases r <;> rfl

/-- When all 7 links are up (`H = exampleMesh.graph`), every packet $k$ generated at
$t_k = 409 k$ reaches the sink node $b = 4$ within 4 hops and remains there at the deadline
$t_k' = 409 k + 9$, so $\tilde{F}^{(t_k, t_k'; G)}_{0, 4} = 1$. -/
theorem realizedWindowMatrix_exampleMesh_top (k : ℕ) :
    realizedWindowMatrix exampleMesh (exampleGenTime k) (exampleDeadline k)
      ⟨exampleMesh.graph, le_rfl⟩ 0 4 = 1 := by
  have hle : exampleGenTime k ≤ exampleDeadline k := by
    dsimp only [exampleGenTime, exampleDeadline]
    omega
  have hdur : exampleDeadline k + 1 - exampleGenTime k = 10 := by
    dsimp only [exampleGenTime, exampleDeadline]
    omega
  have hreach : routeSteps exampleMesh (exampleGenTime k) ⟨exampleMesh.graph, le_rfl⟩ 10 0 = 4 := by
    have hsplit : (10 : ℕ) = 4 + 6 := rfl
    rw [hsplit, routeSteps_add, routeSteps_exampleMesh_top_four]
    exact routeSteps_sink exampleMesh (exampleGenTime k + 4) ⟨exampleMesh.graph, le_rfl⟩ 6
  rw [realizedWindowMatrix_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)), hdur,
    realizedStepsMatrix_eq_ite_routeSteps, hreach, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]

/-- Under the full topology realization `H = exampleMesh.graph`, the binary delivery indicator
$\delta_k(\mathrm{true}; G)$ equals $1$ for every packet $k$. -/
theorem pktDeliveryMatch_exampleMesh_top (k : ℕ) :
    pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline k true
      ⟨exampleMesh.graph, le_rfl⟩ = 1 := by
  rw [pktDeliveryMatch_def]
  have hwin : realizedWindowMatrix exampleMesh (exampleGenTime k) (exampleDeadline k)
      ⟨exampleMesh.graph, le_rfl⟩ exampleMesh.source exampleMesh.sink = 1 :=
    realizedWindowMatrix_exampleMesh_top k
  simp [hwin]

/-- Topology realization of `exampleMesh` where link $(3, b)$ (i.e. `(2, 4)`) has failed and
all other 6 links remain up (`Section 5`, line 41). -/
def exampleMeshLink3bFail : Realization exampleMesh where
  val := ⟨fun i j ↦ exampleMeshGraph.Adj i j ∧ ¬ (i = 2 ∧ j = 4)⟩
  property _ _ h := h.1

private lemma nextHop_exampleMesh_link3bFail (t : ℕ) (i : Fin 5) :
    nextHop exampleMesh t exampleMeshLink3bFail i =
      match t % 4, i with
      | 1, 0 => 2
      | 1, 1 => 3
      | 2, 0 => 3
      | 3, 0 => 1
      | 3, 3 => 4
      | 0, 1 => 2
      | _, _ => i := by
  rw [nextHop_eq_iff, activeLinks_def]
  have hmod : t % 4 < 4 := Nat.mod_lt t (by norm_num)
  generalize hk : t % 4 = r at hmod ⊢
  have hk' : (t + 3) % 4 = (r + 3) % 4 := by omega
  interval_cases r <;> fin_cases i <;>
    simp [slotIndex_def, hk', exampleMesh, exampleSchedEdges, exampleMeshLink3bFail,
      exampleMeshGraph]

private lemma routeSteps_exampleMesh_link3bFail_node2 (t d : ℕ) :
    routeSteps exampleMesh t exampleMeshLink3bFail d 2 = 2 := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [routeSteps_succ]
    have h2 : nextHop exampleMesh t exampleMeshLink3bFail 2 = 2 := by
      rw [nextHop_exampleMesh_link3bFail]
      have hmod : t % 4 < 4 := Nat.mod_lt t (by norm_num)
      generalize t % 4 = r at hmod ⊢
      interval_cases r <;> rfl
    rw [h2, ih]

private lemma routeSteps_exampleMesh_link3bFail_two (t : ℕ) :
    routeSteps exampleMesh t exampleMeshLink3bFail 2 0 = if t % 4 = 2 then 4 else 2 := by
  simp only [routeSteps_succ, routeSteps_zero, nextHop_exampleMesh_link3bFail]
  have h1 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
  rw [h1]
  set r := t % 4
  have hr : r < 4 := Nat.mod_lt t (by norm_num)
  interval_cases r <;> rfl

/-- When link $(3, b)$ fails while the remaining 6 links stay up, packet $k$ generated at
$t_k = 409 k$ with deadline $t_k' = 409 k + 9$ reaches the sink $b = 4$ iff
$t_k \equiv 2 \pmod 4$ (equivalently $k \equiv 2 \pmod 4$, schedule slot $2$), and otherwise
stalls at node $3$ (`Section 5`, lines 40–44 and 58–60; `Figure 7`). -/
theorem realizedWindowMatrix_exampleMesh_link3b_fail (k : ℕ) :
    realizedWindowMatrix exampleMesh (exampleGenTime k) (exampleDeadline k)
      exampleMeshLink3bFail 0 4 = if (409 * k) % 4 = 2 then 1 else 0 := by
  have hle : exampleGenTime k ≤ exampleDeadline k := by
    dsimp only [exampleGenTime, exampleDeadline]; omega
  have hdur : exampleDeadline k + 1 - exampleGenTime k = 10 := by
    dsimp only [exampleGenTime, exampleDeadline]; omega
  rw [realizedWindowMatrix_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)), hdur,
    realizedStepsMatrix_eq_ite_routeSteps]
  have hsplit : (10 : ℕ) = 2 + 8 := rfl
  rw [hsplit, routeSteps_add, routeSteps_exampleMesh_link3bFail_two]
  by_cases hmod : (409 * k) % 4 = 2
  · have h2 : (if exampleGenTime k % 4 = 2 then (4 : Fin 5) else 2) = 4 := by
      dsimp only [exampleGenTime]
      exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmod))
    have hreach : routeSteps exampleMesh (exampleGenTime k + 2) exampleMeshLink3bFail 8
        (if exampleGenTime k % 4 = 2 then 4 else 2) = 4 := by
      rw [h2]
      exact routeSteps_sink exampleMesh (exampleGenTime k + 2) exampleMeshLink3bFail 8
    rw [hreach]
    simp [hmod]
  · have h2 : (if exampleGenTime k % 4 = 2 then (4 : Fin 5) else 2) = 2 := by
      dsimp only [exampleGenTime]
      exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hmod h))
    have hreach : routeSteps exampleMesh (exampleGenTime k + 2) exampleMeshLink3bFail 8
        (if exampleGenTime k % 4 = 2 then 4 else 2) = 2 := by
      rw [h2]
      exact routeSteps_exampleMesh_link3bFail_node2 (exampleGenTime k + 2) 8
    rw [hreach]
    simp [hmod]

/-- Under link-$(3, b)$ failure, the binary delivery indicator
$\delta_k(\nu; \tilde{G}_{\mathrm{fail}})$ equals $1$ when
$\nu = \mathrm{decide}(k \bmod 4 = 2)$. -/
theorem pktDeliveryMatch_exampleMesh_link3b_fail (k : ℕ) :
    pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline k (decide (k % 4 = 2))
      exampleMeshLink3bFail = 1 := by
  rw [pktDeliveryMatch_def]
  have hwin : realizedWindowMatrix exampleMesh (exampleGenTime k) (exampleDeadline k)
      exampleMeshLink3bFail exampleMesh.source exampleMesh.sink =
      if (409 * k) % 4 = 2 then 1 else 0 :=
    realizedWindowMatrix_exampleMesh_link3b_fail k
  have hmod : (409 * k) % 4 = k % 4 := by omega
  change (if decide (k % 4 = 2) = decide (realizedWindowMatrix exampleMesh (exampleGenTime k)
      (exampleDeadline k) exampleMeshLink3bFail exampleMesh.source exampleMesh.sink = 1)
    then (1 : ℝ) else 0) = 1
  rw [hwin, hmod]
  by_cases hk : k % 4 = 2 <;> simp [hk]

/-- Concrete verification of the Section 5 / Figure 7 link-$(3, b)$ failure trajectory:
packets $k \in \{5, 7, 8, 9, 11\}$ drop (`false`) while packets $k \in \{6, 10\}$ deliver
(`true`). -/
theorem pktDeliveryMatch_exampleMesh_link3b_fail_samples :
    pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline 5 false
        exampleMeshLink3bFail = 1 ∧
      pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline 6 true
        exampleMeshLink3bFail = 1 ∧
      pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline 7 false
        exampleMeshLink3bFail = 1 ∧
      pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline 8 false
        exampleMeshLink3bFail = 1 ∧
      pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline 9 false
        exampleMeshLink3bFail = 1 ∧
      pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline 10 true
        exampleMeshLink3bFail = 1 ∧
      pktDeliveryMatch exampleMesh exampleGenTime exampleDeadline 11 false
        exampleMeshLink3bFail = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show decide (5 % 4 = 2) = false from by decide] using
      pktDeliveryMatch_exampleMesh_link3b_fail 5
  · simpa [show decide (6 % 4 = 2) = true from by decide] using
      pktDeliveryMatch_exampleMesh_link3b_fail 6
  · simpa [show decide (7 % 4 = 2) = false from by decide] using
      pktDeliveryMatch_exampleMesh_link3b_fail 7
  · simpa [show decide (8 % 4 = 2) = false from by decide] using
      pktDeliveryMatch_exampleMesh_link3b_fail 8
  · simpa [show decide (9 % 4 = 2) = false from by decide] using
      pktDeliveryMatch_exampleMesh_link3b_fail 9
  · simpa [show decide (10 % 4 = 2) = true from by decide] using
      pktDeliveryMatch_exampleMesh_link3b_fail 10
  · simpa [show decide (11 % 4 = 2) = false from by decide] using
      pktDeliveryMatch_exampleMesh_link3b_fail 11

/-- Every link in the 5-node mesh network has steady-state availability
$p_l = p^{\mathrm{u}} / (p^{\mathrm{u}} + p^{\mathrm{d}}) = 0.9$. -/
theorem geSteadyProb_exampleMesh_eq (e : exampleMesh.graph.arcSet) :
    geSteadyProb exampleMesh examplePu examplePd e = 9 / 10 := by
  rw [geSteadyProb_def]
  dsimp only [examplePu, examplePd]
  norm_num

/-- The initial GEIHS prior distribution $\beta_{0|-1}$ on the 128 topology realizations of
`exampleMesh` is a valid probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_geInitPredEst_exampleMesh :
    ProbabilityTheory.IsProbDist (geInitPredEst exampleMesh examplePu examplePd) :=
  isProbDist_geInitPredEst exampleMesh
    (fun _ ↦ by dsimp only [examplePu]; norm_num)
    (fun _ ↦ by dsimp only [examplePd]; norm_num)
    (fun _ ↦ by dsimp only [examplePu, examplePd]; norm_num)

/-- The $128 \times 128$ GEIHS Markov topology transition matrix $\Gamma$ on `exampleMesh` is
row-stochastic (`ProbabilityTheory.IsStochasticMatrix`). -/
theorem isStochasticMatrix_geTopoTransition_exampleMesh :
    ProbabilityTheory.IsStochasticMatrix (geTopoTransition exampleMesh examplePu examplePd) :=
  isStochasticMatrix_geTopoTransition exampleMesh
    (fun _ ↦ by dsimp only [examplePu]; norm_num)
    (fun _ ↦ by dsimp only [examplePu]; norm_num)
    (fun _ ↦ by dsimp only [examplePd]; norm_num)
    (fun _ ↦ by dsimp only [examplePd]; norm_num)

/-- The full-horizon $N$-step GEIHS packet-delivery joint distribution on `exampleMesh` is a valid
probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_geJointDist_exampleMesh (N : ℕ) :
    ProbabilityTheory.IsProbDist
      (geJointDist exampleMesh exampleGenTime exampleDeadline examplePu examplePd N) :=
  isProbDist_geJointDist exampleMesh exampleGenTime exampleDeadline
    (fun _ ↦ by dsimp only [examplePu]; norm_num)
    (fun _ ↦ by dsimp only [examplePu]; norm_num)
    (fun _ ↦ by dsimp only [examplePd]; norm_num)
    (fun _ ↦ by dsimp only [examplePd]; norm_num)
    (fun _ ↦ by dsimp only [examplePu, examplePd]; norm_num) N

end FiveNodeMesh

/-! ### Rotating $2 \times 2$ LTI Plant and Joint Non-Vacuity Witness (`Section 5`, lines 81–104) -/

section RotatingPlant

/-- State transition matrix $A = \begin{bmatrix} 0 & 1.5 \\ 1.5 & 0 \end{bmatrix}$
(`Section 5`, line 84). -/
noncomputable def examplePlantA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then (3 / 2 : ℝ) else 0

/-- Control input matrix $B = \begin{bmatrix} 5 & 0 \\ 0 & 0.2 \end{bmatrix}$
(`Section 5`, line 87). -/
noncomputable def examplePlantB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![5, (1 / 5 : ℝ)]

/-- Process noise covariance $R_w = 0.1 I_2$ (`Section 5`, line 90). -/
noncomputable def examplePlantRw : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Initial state covariance $R_0 = 10 I_2$ (`Section 5`, line 93). -/
noncomputable def examplePlantR0 : Matrix (Fin 2) (Fin 2) ℝ :=
  (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Terminal state cost weight $Q_0 = 10 I_2$ (`Section 5`, line 99). -/
noncomputable def examplePlantQ0 : Matrix (Fin 2) (Fin 2) ℝ :=
  (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Stage state cost weight $Q_1 = I_2$ (`Section 5`, line 96). -/
def examplePlantQ1 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Stage control input cost weight $Q_2 = I_2$ (`Section 5`, line 96). -/
def examplePlantQ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Positive semidefiniteness of $R_w = 0.1 I_2$. -/
theorem posSemidef_examplePlantRw : examplePlantRw.PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num)

/-- Positive semidefiniteness of $R_0 = 10 I_2$. -/
theorem posSemidef_examplePlantR0 : examplePlantR0.PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num)

/-- Positive semidefiniteness of $Q_0 = 10 I_2$. -/
theorem posSemidef_examplePlantQ0 : examplePlantQ0.PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num)

/-- Positive semidefiniteness of $Q_1 = I_2$. -/
theorem posSemidef_examplePlantQ1 : examplePlantQ1.PosSemidef :=
  Matrix.PosSemidef.one

/-- Strict positive definiteness of $Q_2 = I_2$. -/
theorem posDef_examplePlantQ2 : examplePlantQ2.PosDef :=
  Matrix.PosDef.one

@[ext]
private structure ExampleSample where
  x0Bits : Fin 2 → Bool
  wBits : Fin 3 → Fin 2 → Bool
  nuBits : Fin 3 → Bool

private def exampleSampleEquiv :
    ExampleSample ≃ (Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool) × (Fin 3 → Bool) where
  toFun ω := (ω.x0Bits, ω.wBits, ω.nuBits)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype ExampleSample :=
  Fintype.ofEquiv _ exampleSampleEquiv.symm

private instance : DecidableEq ExampleSample :=
  Equiv.decidableEq exampleSampleEquiv

private instance : MeasurableSpace ExampleSample := ⊤

private instance : MeasurableSingletonClass ExampleSample := ⟨fun _ ↦ trivial⟩

private noncomputable def exampleSampleWeight (pNu : (Fin 3 → Bool) → ℝ)
    (ω : ExampleSample) : ℝ≥0∞ :=
  ((256 : ℝ≥0∞)⁻¹) * ENNReal.ofReal (pNu ω.nuBits)

private noncomputable def exampleSampleMeasureOf (pNu : (Fin 3 → Bool) → ℝ) :
    Measure ExampleSample :=
  Measure.sum fun ω : ExampleSample ↦ exampleSampleWeight pNu ω • Measure.dirac ω

private lemma exampleSampleMeasureOf_apply (pNu : (Fin 3 → Bool) → ℝ) (S : Set ExampleSample) :
    exampleSampleMeasureOf pNu S =
      ∑ ω : ExampleSample, S.indicator (exampleSampleWeight pNu) ω := by
  have hS : MeasurableSet S := trivial
  rw [exampleSampleMeasureOf, Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases hω : ω ∈ S <;> simp [hω]

private lemma sum_ofReal_eq_one_of_isProbDist {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ∑ x : X, ENNReal.ofReal (p x) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp.1 x), hp.2, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_exampleSampleMeasureOf {pNu : (Fin 3 → Bool) → ℝ}
    (hpNu : ProbabilityTheory.IsProbDist pNu) :
    IsProbabilityMeasure (exampleSampleMeasureOf pNu) := by
  refine ⟨?_⟩
  rw [exampleSampleMeasureOf_apply]
  simp only [Set.indicator_univ]
  refine (Fintype.sum_equiv exampleSampleEquiv _
    (fun p : (Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool) × (Fin 3 → Bool) ↦
      ((256 : ℝ≥0∞)⁻¹) * ENNReal.ofReal (pNu p.2.2))
    fun _ ↦ rfl).trans ?_
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, sum_ofReal_eq_one_of_isProbDist hpNu, mul_one]
  have h4 : (Fintype.card (Fin 2 → Bool) : ℝ≥0∞) = 4 := by
    norm_num [Fintype.card_fun, Fintype.card_bool]
  have h64 : (Fintype.card (Fin 3 → Fin 2 → Bool) : ℝ≥0∞) = 64 := by
    norm_num [Fintype.card_fun, Fintype.card_bool]
  rw [h4, h64]
  have h256 : (4 : ℝ≥0∞) * 64 = 256 := by norm_num
  rw [h256]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def exampleX0 (ω : ExampleSample) (i : Fin 2) : ℝ :=
  if ω.x0Bits i then Real.sqrt 10 else -Real.sqrt 10

private noncomputable def exampleW (n : Fin 3) (ω : ExampleSample) (i : Fin 2) : ℝ :=
  if ω.wBits n i then Real.sqrt (1 / 10) else -Real.sqrt (1 / 10)

private def exampleNu (ω : ExampleSample) : Fin 3 → Bool :=
  ω.nuBits

private lemma indepFun_factor_prod_map {pNu : (Fin 3 → Bool) → ℝ}
    {α β γ δ : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (e : ExampleSample ≃ α × β) (w₁ : α → ℝ≥0∞) (w₂ : β → ℝ≥0∞)
    (hfac : ∀ ω, exampleSampleWeight pNu ω = w₁ (e ω).1 * w₂ (e ω).2)
    (hw₁ : ∑ a : α, w₁ a = 1) (hw₂ : ∑ b : β, w₂ b = 1)
    (f : α → γ) (g : β → δ) (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f (e ω).1) (fun ω ↦ g (e ω).2) (exampleSampleMeasureOf pNu) := by
  have h12 : IndepFun (fun ω ↦ (e ω).1) (fun ω ↦ (e ω).2) (exampleSampleMeasureOf pNu) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    classical
    have hrect : ∀ (S : Set α) (T : Set β),
        exampleSampleMeasureOf pNu {ω : ExampleSample | (e ω).1 ∈ S ∧ (e ω).2 ∈ T} =
          (∑ a : α, if a ∈ S then w₁ a else 0) * (∑ b : β, if b ∈ T then w₂ b else 0) := by
      intro S T
      rw [exampleSampleMeasureOf_apply]
      refine (Fintype.sum_equiv e _
        (fun p : α × β ↦
          (if p.1 ∈ S then w₁ p.1 else 0) * (if p.2 ∈ T then w₂ p.2 else 0))
        fun ω ↦ ?_).trans ?_
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hfac ω]
        split_ifs <;> simp_all
      · rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hpre_inter :
        ((fun ω ↦ (e ω).1) ⁻¹' A ∩ (fun ω ↦ (e ω).2) ⁻¹' B) =
          {ω : ExampleSample | (e ω).1 ∈ A ∧ (e ω).2 ∈ B} := rfl
    have hpre_A : ((fun ω ↦ (e ω).1) ⁻¹' A) =
        {ω : ExampleSample | (e ω).1 ∈ A ∧ (e ω).2 ∈ (Set.univ : Set β)} := by
      ext ω; simp
    have hpre_B : ((fun ω ↦ (e ω).2) ⁻¹' B) =
        {ω : ExampleSample | (e ω).1 ∈ (Set.univ : Set α) ∧ (e ω).2 ∈ B} := by
      ext ω; simp
    rw [hpre_inter, hpre_A, hpre_B, hrect A B, hrect A Set.univ, hrect Set.univ B]
    simp only [Set.mem_univ, ↓reduceIte, hw₁, hw₂, mul_one, one_mul]
  exact h12.comp hf hg

/-- **Parametric intended-domain joint non-vacuity witness**: for any valid 3-step packet-delivery
joint distribution `pNu` on `Fin 3 → Bool`, there exists a probability space $(\Omega, P)$ and a
nontrivial 3-step `PacketDropLQGSystem` realizing the exact Section 5 rotating $2 \times 2$ LTI
plant $(A, B, R_w, R_0, Q_0, Q_1, Q_2)$ with nonzero covariances $R_0 = 10 I_2$, $R_w = 0.1 I_2$,
and exact packet-delivery joint distribution `sys.pSeq = pNu`. -/
theorem exists_example_packetDropLQGSystem_of_isProbDist
    (pNu : (Fin 3 → Bool) → ℝ) (hpNu : ProbabilityTheory.IsProbDist pNu) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (hP : @IsProbabilityMeasure Ω mΩ P)
      (sys : @PacketDropLQGSystem Ω (Fin 2) (Fin 2) mΩ _ _ P hP 3),
      sys.A = examplePlantA ∧ sys.B = examplePlantB ∧
      sys.Rw = examplePlantRw ∧ sys.R0 = examplePlantR0 ∧
      sys.Q0 = examplePlantQ0 ∧ sys.Q1 = examplePlantQ1 ∧ sys.Q2 = examplePlantQ2 ∧
      sys.pSeq = pNu := by
  have hProb : IsProbabilityMeasure (exampleSampleMeasureOf pNu) :=
    isProbabilityMeasure_exampleSampleMeasureOf hpNu
  have hsum_univ : ∀ f : ExampleSample → ℝ,
      (∫ ω, f ω ∂exampleSampleMeasureOf pNu) =
        ∑ ω : ExampleSample, ((1 / 256 : ℝ) * pNu ω.nuBits) * f ω := by
    intro f
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hsing : exampleSampleMeasureOf pNu {ω} = exampleSampleWeight pNu ω := by
      rw [exampleSampleMeasureOf_apply]
      simp [Set.indicator_apply]
    rw [measureReal_def, hsing, exampleSampleWeight, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (hpNu.1 ω.nuBits), smul_eq_mul, one_div]
  have hsum_x0 : ∀ g : (Fin 2 → Bool) → ℝ,
      (∑ ω : ExampleSample, ((1 / 256 : ℝ) * pNu ω.nuBits) * g ω.x0Bits) =
        ∑ x0b : Fin 2 → Bool, (1 / 4 : ℝ) * g x0b := by
    intro g
    refine (Fintype.sum_equiv exampleSampleEquiv
      (fun ω : ExampleSample ↦ ((1 / 256 : ℝ) * pNu ω.nuBits) * g ω.x0Bits)
      (fun p : (Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool) × (Fin 3 → Bool) ↦
        ((1 / 256 : ℝ) * pNu p.2.2) * g p.1)
      fun _ ↦ rfl).trans ?_
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x0b _ ↦ ?_
    have hinner :
        (∑ nub : Fin 3 → Bool, ((1 / 256 : ℝ) * pNu nub) * g x0b) = (1 / 256 : ℝ) * g x0b := by
      have hfac : ∀ nub : Fin 3 → Bool,
          ((1 / 256 : ℝ) * pNu nub) * g x0b = pNu nub * ((1 / 256 : ℝ) * g x0b) := by
        intro _; ring
      simp_rw [hfac, ← Finset.sum_mul, hpNu.2, one_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Fintype.card_fun, Fintype.card_bool]
    ring
  have hsum_w : ∀ (n : Fin 3) (g : (Fin 2 → Bool) → ℝ),
      (∑ ω : ExampleSample, ((1 / 256 : ℝ) * pNu ω.nuBits) * g (ω.wBits n)) =
        ∑ wn : Fin 2 → Bool, (1 / 4 : ℝ) * g wn := by
    intro n g
    refine (Fintype.sum_equiv exampleSampleEquiv
      (fun ω : ExampleSample ↦ ((1 / 256 : ℝ) * pNu ω.nuBits) * g (ω.wBits n))
      (fun p : (Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool) × (Fin 3 → Bool) ↦
        ((1 / 256 : ℝ) * pNu p.2.2) * g (p.2.1 n))
      fun _ ↦ rfl).trans ?_
    simp only [Fintype.sum_prod_type]
    have hinner : ∀ wb : Fin 3 → Fin 2 → Bool,
        (∑ nub : Fin 3 → Bool, ((1 / 256 : ℝ) * pNu nub) * g (wb n)) =
          (1 / 256 : ℝ) * g (wb n) := by
      intro wb
      have hfac : ∀ nub : Fin 3 → Bool,
          ((1 / 256 : ℝ) * pNu nub) * g (wb n) = pNu nub * ((1 / 256 : ℝ) * g (wb n)) := by
        intro _; ring
      simp_rw [hfac, ← Finset.sum_mul, hpNu.2, one_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc2 : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by
      norm_num [Fintype.card_fun, Fintype.card_bool]
    simp only [hc2]
    have hsplit :
        (∑ wb : Fin 3 → Fin 2 → Bool, (1 / 256 : ℝ) * g (wb n)) =
          ∑ p : (Fin 2 → Bool) × ({j : Fin 3 // j ≠ n} → Fin 2 → Bool),
            (1 / 256 : ℝ) * g p.1 := by
      refine Fintype.sum_equiv (Equiv.piSplitAt n (fun _ : Fin 3 ↦ Fin 2 → Bool)) _ _ fun wb ↦ ?_
      simp [Equiv.piSplitAt]
    rw [hsplit]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc3 : (Fintype.card ({j : Fin 3 // j ≠ n} → Fin 2 → Bool) : ℝ) = 16 := by
      have hcard_sub : Fintype.card {j : Fin 3 // j ≠ n} = 2 := by
        rw [Fintype.card_subtype_compl]
        simp
      norm_num [Fintype.card_fun, Fintype.card_bool, hcard_sub]
    simp only [hc3]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun wn _ ↦ ?_
    ring
  have hsum_fin2 : ∀ g : (Fin 2 → Bool) → ℝ,
      (∑ x : Fin 2 → Bool, g x) =
        g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
    intro g
    have h1 := ((Fin.consEquiv (fun _ : Fin 2 ↦ Bool)).sum_comp g).symm
    have h2 : ∀ b0 : Bool,
        (∑ t : Fin 1 → Bool, g ((Fin.consEquiv (fun _ : Fin 2 ↦ Bool)) (b0, t))) =
          g ![b0, false] + g ![b0, true] := by
      intro b0
      have h2' := ((Equiv.funUnique (Fin 1) Bool).symm.sum_comp
        (fun t : Fin 1 → Bool ↦ g ((Fin.consEquiv (fun _ : Fin 2 ↦ Bool)) (b0, t)))).symm
      rw [h2', Fintype.sum_bool]
      have hvec : ∀ b1 : Bool,
          (Fin.consEquiv (fun _ : Fin 2 ↦ Bool)) (b0, (Equiv.funUnique (Fin 1) Bool).symm b1) =
            ![b0, b1] := by
        intro b1
        funext i
        fin_cases i <;> rfl
      rw [hvec true, hvec false]
      ring
    rw [h1, Fintype.sum_prod_type, Fintype.sum_bool, h2 true, h2 false]
    ring
  have hsq10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hsq01 : Real.sqrt (1 / 10) * Real.sqrt (1 / 10) = 1 / 10 :=
    Real.mul_self_sqrt (by norm_num)
  let sys0 : PacketDropLQGSystem ExampleSample (Fin 2) (Fin 2) (exampleSampleMeasureOf pNu) 3 :=
    { A := examplePlantA
      B := examplePlantB
      R0 := examplePlantR0
      Rw := examplePlantRw
      Q0 := examplePlantQ0
      Q1 := examplePlantQ1
      Q2 := examplePlantQ2
      hR0 := posSemidef_examplePlantR0
      hRw := posSemidef_examplePlantRw
      hQ0 := posSemidef_examplePlantQ0
      hQ1 := posSemidef_examplePlantQ1
      hQ2 := posDef_examplePlantQ2
      x0 := exampleX0
      w := exampleW
      ν := exampleNu
      pSeq := pNu
      hx0_meas := fun _ _ ↦ trivial
      hw_meas := fun _ _ _ ↦ trivial
      hν_meas := fun _ _ ↦ trivial
      hx0_lp := fun _ ↦ MemLp.of_discrete
      hw_lp := fun _ _ ↦ MemLp.of_discrete
      hx0_mean := by
        ext i
        rw [vecMean_apply, hsum_univ]
        simp only [exampleX0]
        rw [hsum_x0 (fun x0b ↦ if x0b i = true then Real.sqrt 10 else -Real.sqrt 10), hsum_fin2]
        fin_cases i <;> simp
      hw_mean := fun n ↦ by
        ext i
        rw [vecMean_apply, hsum_univ]
        simp only [exampleW]
        rw [hsum_w n (fun wn ↦ if wn i = true then Real.sqrt (1 / 10) else -Real.sqrt (1 / 10)),
          hsum_fin2]
        fin_cases i <;> simp
      hx0_cov := by
        ext i j
        rw [vecSecondMoment_apply, hsum_univ]
        simp only [exampleX0]
        rw [hsum_x0 (fun x0b ↦
          (if x0b i = true then Real.sqrt 10 else -Real.sqrt 10) *
            (if x0b j = true then Real.sqrt 10 else -Real.sqrt 10)),
          hsum_fin2, examplePlantR0]
        fin_cases i <;> fin_cases j <;> simp <;> linarith [hsq10]
      hw_cov := fun n ↦ by
        ext i j
        rw [vecSecondMoment_apply, hsum_univ]
        simp only [exampleW]
        rw [hsum_w n (fun wn ↦
          (if wn i = true then Real.sqrt (1 / 10) else -Real.sqrt (1 / 10)) *
            (if wn j = true then Real.sqrt (1 / 10) else -Real.sqrt (1 / 10))),
          hsum_fin2, examplePlantRw]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
            Bool.false_eq_true, mul_neg, neg_mul, neg_neg, zero_ne_one, one_ne_zero] <;>
          linarith [hsq01]
      hpSeq_prob := fun s ↦ by
        rw [measureReal_def, exampleSampleMeasureOf_apply]
        have hmeas :
            (∑ ω : ExampleSample,
                (exampleNu ⁻¹' {s}).indicator (exampleSampleWeight pNu) ω) =
              ENNReal.ofReal (pNu s) := by
          refine (Fintype.sum_equiv exampleSampleEquiv _
            (fun p : (Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool) × (Fin 3 → Bool) ↦
              if p.2.2 = s then ((256 : ℝ≥0∞)⁻¹) * ENNReal.ofReal (pNu p.2.2) else 0)
            fun ω ↦ by
              by_cases h : ω.nuBits = s <;>
                simp [exampleNu, exampleSampleWeight, exampleSampleEquiv, h]).trans ?_
          simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h4 : (Fintype.card (Fin 2 → Bool) : ℝ≥0∞) = 4 := by
            norm_num [Fintype.card_fun, Fintype.card_bool]
          have h64 : (Fintype.card (Fin 3 → Fin 2 → Bool) : ℝ≥0∞) = 64 := by
            norm_num [Fintype.card_fun, Fintype.card_bool]
          rw [h4, h64, ← mul_assoc, ← mul_assoc]
          have h256 : (4 : ℝ≥0∞) * 64 = 256 := by norm_num
          rw [h256, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        rw [hmeas, ENNReal.toReal_ofReal (hpNu.1 s)]
      hind_w_past := fun n ↦ by
        classical
        let eSplit : ExampleSample ≃
            ((Fin 2 → Bool) × ({j : Fin 3 // j ≠ n} → Fin 2 → Bool) × (Fin 3 → Bool)) ×
              (Fin 2 → Bool) :=
          { toFun := fun ω ↦
              ((ω.x0Bits, (fun j : {j : Fin 3 // j ≠ n} ↦ ω.wBits j.1), ω.nuBits), ω.wBits n)
            invFun := fun p ↦
              ⟨p.1.1,
               (fun j : Fin 3 ↦ if h : j = n then p.2 else p.1.2.1 ⟨j, h⟩),
               p.1.2.2⟩
            left_inv := fun ⟨x0b, wb, nub⟩ ↦ by
              ext j i
              · rfl
              · simp only
                by_cases hj : j = n <;> simp [hj]
              · rfl
            right_inv := by
              rintro ⟨⟨x0b, wrest, nub⟩, wn⟩
              refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_
              · funext ⟨j, hj⟩
                simp [hj]
              · simp }
        let m1 : MeasurableSpace
            ((Fin 2 → Bool) × ({j : Fin 3 // j ≠ n} → Fin 2 → Bool) × (Fin 3 → Bool)) := ⊤
        have ms1 : @MeasurableSingletonClass
            ((Fin 2 → Bool) × ({j : Fin 3 // j ≠ n} → Fin 2 → Bool) × (Fin 3 → Bool)) m1 :=
          ⟨fun _ ↦ trivial⟩
        have hinv256 : (256 : ℝ≥0∞)⁻¹ = (64 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        exact @indepFun_factor_prod_map pNu _ _ _ _ _ _ m1 _ _ _ eSplit
          (fun p ↦ ((64 : ℝ≥0∞)⁻¹) * ENNReal.ofReal (pNu p.2.2))
          (fun _ ↦ (4 : ℝ≥0∞)⁻¹)
          (fun ω ↦ by
            simp only [exampleSampleWeight, eSplit, Equiv.coe_fn_mk, hinv256]
            ac_rfl)
          (by
            simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, sum_ofReal_eq_one_of_isProbDist hpNu, mul_one]
            have h4 : (Fintype.card (Fin 2 → Bool) : ℝ≥0∞) = 4 := by
              norm_num [Fintype.card_fun, Fintype.card_bool]
            have h16 : (Fintype.card ({j : Fin 3 // j ≠ n} → Fin 2 → Bool) : ℝ≥0∞) = 16 := by
              have hcard_sub : Fintype.card {j : Fin 3 // j ≠ n} = 2 := by
                rw [Fintype.card_subtype_compl]
                simp
              norm_num [Fintype.card_fun, Fintype.card_bool, hcard_sub]
            rw [h4, h16]
            have h64 : (4 : ℝ≥0∞) * 16 = 64 := by norm_num
            rw [h64]
            exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num))
          (by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have h4 : (Fintype.card (Fin 2 → Bool) : ℝ≥0∞) = 4 := by
              norm_num [Fintype.card_fun, Fintype.card_bool]
            rw [h4]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
          (fun p ↦ ((fun i ↦ if p.1 i then Real.sqrt 10 else -Real.sqrt 10),
            (fun j : Fin n.1 ↦ fun i ↦
              if p.2.1 ⟨⟨j.1, Nat.lt_trans j.2 n.2⟩, by intro h; simp [Fin.ext_iff] at h; omega⟩ i
              then Real.sqrt (1 / 10) else -Real.sqrt (1 / 10)),
            p.2.2))
          (fun wn i ↦ if wn i then Real.sqrt (1 / 10) else -Real.sqrt (1 / 10))
          (@measurable_of_countable _ _ m1 _ _ ms1 _)
          (measurable_of_countable _)
      hind_xw_ν := by
        let eProd : ExampleSample ≃
            ((Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool)) × (Fin 3 → Bool) :=
          { toFun := fun ω ↦ ((ω.x0Bits, ω.wBits), ω.nuBits)
            invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
            left_inv := fun ⟨_, _, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        let m1 : MeasurableSpace ((Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool)) := ⊤
        have ms1 : @MeasurableSingletonClass ((Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool)) m1 :=
          ⟨fun _ ↦ trivial⟩
        exact @indepFun_factor_prod_map pNu _ _ _ _ _ _ m1 _ _ _ eProd
          (fun _ ↦ (256 : ℝ≥0∞)⁻¹)
          (fun nub ↦ ENNReal.ofReal (pNu nub))
          (fun _ ↦ rfl)
          (by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hc : (Fintype.card ((Fin 2 → Bool) × (Fin 3 → Fin 2 → Bool)) : ℝ≥0∞) = 256 := by
              norm_num [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
            rw [hc]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
          (sum_ofReal_eq_one_of_isProbDist hpNu)
          (fun p ↦ ((fun i ↦ if p.1 i then Real.sqrt 10 else -Real.sqrt 10),
            fun j : Fin 3 ↦ fun i ↦ if p.2 j i then Real.sqrt (1 / 10) else -Real.sqrt (1 / 10)))
          (fun nub ↦ nub)
          (@measurable_of_countable _ _ m1 _ _ ms1 _)
          (measurable_of_countable _) }
  exact ⟨ExampleSample, inferInstance, exampleSampleMeasureOf pNu, hProb,
    sys0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Intended-domain joint non-vacuity witness**: there exists a probability space $(\Omega, P)$
and a nontrivial 3-step `PacketDropLQGSystem` realizing the exact Section 5 rotating $2 \times 2$
LTI plant $(A, B, R_w, R_0, Q_0, Q_1, Q_2)$ with nonzero covariances $R_0 = 10 I_2$,
$R_w = 0.1 I_2$. -/
theorem exists_nontrivial_example_packetDropLQGSystem :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (hP : @IsProbabilityMeasure Ω mΩ P)
      (sys : @PacketDropLQGSystem Ω (Fin 2) (Fin 2) mΩ _ _ P hP 3),
      sys.A = examplePlantA ∧ sys.B = examplePlantB ∧
      sys.Rw = examplePlantRw ∧ sys.R0 = examplePlantR0 ∧
      sys.Q0 = examplePlantQ0 ∧ sys.Q1 = examplePlantQ1 ∧ sys.Q2 = examplePlantQ2 := by
  have hunif : ProbabilityTheory.IsProbDist (fun _ : Fin 3 → Bool ↦ (1 / 8 : ℝ)) := by
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Fintype.card_fun, Fintype.card_bool]
  obtain ⟨Ω, mΩ, P, hP, sys, hA, hB, hRw, hR0, hQ0, hQ1, hQ2, _⟩ :=
    exists_example_packetDropLQGSystem_of_isProbDist (fun _ ↦ (1 / 8 : ℝ)) hunif
  exact ⟨Ω, mΩ, P, hP, sys, hA, hB, hRw, hR0, hQ0, hQ1, hQ2⟩

/-- **GEIHS-coupled end-to-end non-vacuity witness**: there exists a probability space
$(\Omega, P)$ and a nontrivial 3-step `PacketDropLQGSystem` realizing the exact Section 5
rotating $2 \times 2$ LTI plant $(A, B, R_w, R_0, Q_0, Q_1, Q_2)$ coupled to the exact correlated
GEIHS packet-delivery joint distribution of the 5-node wireless mesh network `exampleMesh`, on
which the FPD causal control policy minimizes expected LQG cost over all causal policies. -/
theorem exists_geihs_example_packetDropLQGSystem :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (hP : @IsProbabilityMeasure Ω mΩ P)
      (sys : @PacketDropLQGSystem Ω (Fin 2) (Fin 2) mΩ _ _ P hP 3),
      sys.A = examplePlantA ∧ sys.B = examplePlantB ∧
      sys.Rw = examplePlantRw ∧ sys.R0 = examplePlantR0 ∧
      sys.Q0 = examplePlantQ0 ∧ sys.Q1 = examplePlantQ1 ∧ sys.Q2 = examplePlantQ2 ∧
      sys.pSeq = geJointDist exampleMesh exampleGenTime exampleDeadline examplePu examplePd 3 ∧
      ∀ π : CausalControlPolicy Ω (Fin 2) (Fin 2) P sys,
        lqgExpectedCost sys (fpdPolicy sys) ≤ lqgExpectedCost sys π := by
  obtain ⟨Ω, mΩ, P, hP, sys, hA, hB, hRw, hR0, hQ0, hQ1, hQ2, hpSeq⟩ :=
    exists_example_packetDropLQGSystem_of_isProbDist
      (geJointDist exampleMesh exampleGenTime exampleDeadline examplePu examplePd 3)
      (isProbDist_geJointDist_exampleMesh 3)
  exact ⟨Ω, mΩ, P, hP, sys, hA, hB, hRw, hR0, hQ0, hQ1, hQ2, hpSeq,
    fun π ↦ lqgExpectedCost_fpdPolicy_le sys π⟩

end RotatingPlant

end Papers.arxiv_1103_5405
