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

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_1103_5405.FPDRecursion

/-!
# Stochastic Packet-Drop LQG Plant Dynamics and Causal Control Policies

Formalization of the discrete-time stochastic LQG plant model with actuation packet drops
(`\eqref{Eq:StateSpace}`), causal controller information sets
$\mathcal{I}_n^{\mathcal{C}} = \{x_0^n, u_0^{n-1}, \nu_0^{n-1}\}$ (`\eqref{Eq:Ic}`),
history-conditioned trajectory measurability and $L^2(P)$ regularity on positive-probability
delivery prefixes, linear state-feedback policies (including the FPD policy), and expected
finite-horizon LQG cost functional (`\eqref{Eq:LQGCriterion}`) from Sections 2.1 and 2.3 of
Phoebus Chen, Chithrupa Ramesh,
and Karl H. Johansson, *Network Estimation and Packet Delivery Prediction for Control over
Wireless Mesh Networks* (`arXiv:1103.5405v1`).

## Main declarations

- **Stochastic Plant Dynamics & Causal Information Set (`\eqref{Eq:StateSpace}`, `\eqref{Eq:Ic}`)**:
  `Papers.arxiv_1103_5405.PacketDropLQGSystem`,
  `Papers.arxiv_1103_5405.PacketDropLQGSystem.hind_xw_prefix_ν`,
  `Papers.arxiv_1103_5405.PacketDropLQGSystem.pSeq_nonneg`,
  `Papers.arxiv_1103_5405.PacketDropLQGSystem.real_preimage_prefixOf`,
  `Papers.arxiv_1103_5405.PacketDropLQGSystem.pSeq_sum_eq_one`,
  `Papers.arxiv_1103_5405.PacketDropLQGSystem.prefixProb_zero`,
  `Papers.arxiv_1103_5405.prefixTrajectoryMap`,
  `Papers.arxiv_1103_5405.closedLoopStateOfLaw`,
  `Papers.arxiv_1103_5405.closedLoopControlOfLaw`,
  `Papers.arxiv_1103_5405.stateGivenHistOfLaw`,
  `Papers.arxiv_1103_5405.controlGivenHistOfLaw`,
  `Papers.arxiv_1103_5405.CausalControlPolicy`,
  `Papers.arxiv_1103_5405.closedLoopState`,
  `Papers.arxiv_1103_5405.closedLoopControl`,
  `Papers.arxiv_1103_5405.stateGivenHist`,
  `Papers.arxiv_1103_5405.controlGivenHist`,
  `Papers.arxiv_1103_5405.closedLoopState_succ`,
  `Papers.arxiv_1103_5405.stateGivenHist_succ`.
- **Measurability, $L^2(P)$ Regularity, and Policies
  (`\eqref{Eq:OptL}`, `\eqref{Eq:LQGCriterion}`)**:
  `Papers.arxiv_1103_5405.measurable_stateGivenHist`,
  `Papers.arxiv_1103_5405.measurable_controlGivenHist`,
  `Papers.arxiv_1103_5405.memLp_closedLoopControl`,
  `Papers.arxiv_1103_5405.memLp_closedLoopState`,
  `Papers.arxiv_1103_5405.memLp_controlGivenHist_of_pos`,
  `Papers.arxiv_1103_5405.memLp_stateGivenHist_of_pos`,
  `Papers.arxiv_1103_5405.memLp_stateGivenHist_snoc_of_pos`,
  `Papers.arxiv_1103_5405.linearGainPolicy`,
  `Papers.arxiv_1103_5405.fpdPolicy`,
  `Papers.arxiv_1103_5405.lqgExpectedCost`.

## Source correspondence

- `sections/problem_formulation.tex` (`\eqref{Eq:StateSpace}`, `\eqref{Eq:Ic}`,
  `\eqref{Eq:LQGCriterion}`, lines 46–61, 290–321).
- `sections/controller_synthesis.tex` (`\eqref{Eq:OptL}`, lines 22–26).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1103_5405

/-! ### Private Measure-Theoretic Helpers -/

section PrivateMeasureHelpers

private lemma memLp_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} (M : Matrix ι κ ℝ) {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (i : ι) :
    MemLp (fun ω ↦ (M *ᵥ X ω) i) 2 P := by
  have hpt : (fun ω ↦ (M *ᵥ X ω) i) = fun ω ↦ ∑ j : κ, M i j * X ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hpt]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul (M i j)

private lemma prefixProb_init_pos {N : ℕ} {pSeq : (Fin N → Bool) → ℝ}
    (hp : ∀ s, 0 ≤ pSeq s) {n : ℕ} (hn : n + 1 ≤ N) {hist : Fin (n + 1) → Bool}
    (hpos : 0 < prefixProb pSeq hn hist) :
    0 < prefixProb pSeq (le_of_lt (Nat.lt_of_succ_le hn)) (Fin.init hist) := by
  have hlt : n < N := Nat.lt_of_succ_le hn
  rw [← prefixProb_snoc_sum pSeq hlt (Fin.init hist)]
  have h1 := prefixProb_nonneg hp (Nat.succ_le_of_lt hlt) (Fin.snoc (Fin.init hist) true)
  have h0 := prefixProb_nonneg hp (Nat.succ_le_of_lt hlt) (Fin.snoc (Fin.init hist) false)
  cases hb : hist (Fin.last n)
  · have hsnoc : Fin.snoc (Fin.init hist) false = hist := by
      rw [← hb]; exact Fin.snoc_init_self hist
    rw [hsnoc]
    linarith
  · have hsnoc : Fin.snoc (Fin.init hist) true = hist := by
      rw [← hb]; exact Fin.snoc_init_self hist
    rw [hsnoc]
    linarith

end PrivateMeasureHelpers

/-! ### Stochastic Plant Dynamics and Causal $L^2(P)$ Control Policies
(`\eqref{Eq:StateSpace}`, `\eqref{Eq:Ic}`) -/

section StochasticSystem

/-- Stochastic networked LQG control system on a probability space `(Ω, P)` matching Section 2.1
(`\eqref{Eq:StateSpace}`) and Section 2.3 (`\eqref{Eq:Ic}`, `\eqref{Eq:LQGCriterion}`):
- initial state `x0 : Ω → ι → ℝ` in $L^2(P)$ with zero mean and second-moment matrix `R0`,
- process noise sequence `w : Fin N → Ω → ι → ℝ` in $L^2(P)$ with zero mean and second-moment
  matrix `Rw`,
- binary packet-delivery process `ν : Ω → Fin N → Bool` with joint pmf `pSeq`,
- mutual independence: `(x0, w)` is independent of `ν`, and at each step $n < N$, `w n` is
  independent of `(x0, w_{0..n-1}, ν)`. -/
structure PacketDropLQGSystem (Ω ι κ : Type*) [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) where
  /-- State transition matrix $A \in \mathbb{R}^{\iota \times \iota}$. -/
  A : Matrix ι ι ℝ
  /-- Control input matrix $B \in \mathbb{R}^{\iota \times \kappa}$. -/
  B : Matrix ι κ ℝ
  /-- Initial state covariance $R_0 \succeq 0$. -/
  R0 : Matrix ι ι ℝ
  /-- Process noise covariance $R_w \succeq 0$. -/
  Rw : Matrix ι ι ℝ
  /-- Terminal state weight $Q_0 \succeq 0$. -/
  Q0 : Matrix ι ι ℝ
  /-- Stage state weight $Q_1 \succeq 0$. -/
  Q1 : Matrix ι ι ℝ
  /-- Control input weight $Q_2 \succ 0$. -/
  Q2 : Matrix κ κ ℝ
  /-- Positive semidefiniteness of $R_0$. -/
  hR0 : R0.PosSemidef
  /-- Positive semidefiniteness of $R_w$. -/
  hRw : Rw.PosSemidef
  /-- Positive semidefiniteness of $Q_0$. -/
  hQ0 : Q0.PosSemidef
  /-- Positive semidefiniteness of $Q_1$. -/
  hQ1 : Q1.PosSemidef
  /-- Strict positive definiteness of $Q_2$. -/
  hQ2 : Q2.PosDef
  /-- Random initial state $x_0$. -/
  x0 : Ω → ι → ℝ
  /-- Random process noise sequence $w_0, \dots, w_{N-1}$. -/
  w : Fin N → Ω → ι → ℝ
  /-- Random binary packet-delivery sequence $\nu_0, \dots, \nu_{N-1}$. -/
  ν : Ω → Fin N → Bool
  /-- Joint packet-delivery probability mass function
  $p_{\mathrm{seq}} : \{0,1\}^N \to \mathbb{R}$. -/
  pSeq : (Fin N → Bool) → ℝ
  /-- Measurability of $x_0$. -/
  hx0_meas : Measurable x0
  /-- Measurability of each $w_n$. -/
  hw_meas : ∀ n : Fin N, Measurable (w n)
  /-- Measurability of $\nu$. -/
  hν_meas : Measurable ν
  /-- Coordinatewise square-integrability of $x_0$. -/
  hx0_lp : ∀ i, MemLp (fun ω ↦ x0 ω i) 2 P
  /-- Coordinatewise square-integrability of each $w_n$. -/
  hw_lp : ∀ (n : Fin N) (i : ι), MemLp (fun ω ↦ w n ω i) 2 P
  /-- Zero mean of $x_0$. -/
  hx0_mean : vecMean P x0 = 0
  /-- Zero mean of each $w_n$. -/
  hw_mean : ∀ n : Fin N, vecMean P (w n) = 0
  /-- Second-moment covariance $\E[x_0 x_0^T] = R_0$. -/
  hx0_cov : vecSecondMoment P x0 = R0
  /-- Second-moment covariance $\E[w_n w_n^T] = R_w$. -/
  hw_cov : ∀ n : Fin N, vecSecondMoment P (w n) = Rw
  /-- Exact match between `P` and `pSeq` on every binary delivery realization `s`. -/
  hpSeq_prob : ∀ s : Fin N → Bool, P.real (ν ⁻¹' {s}) = pSeq s
  /-- At step $n$, noise $w_n$ is independent of $(x_0, (w_0, \dots, w_{n-1}), \nu)$. -/
  hind_w_past : ∀ n : Fin N,
    IndepFun (fun ω ↦ (x0 ω, (fun j : Fin n.1 ↦ w ⟨j.1, Nat.lt_trans j.2 n.2⟩ ω), ν ω))
      (w n) P
  /-- Independence between $(x_0, w_0^{N-1})$ and the packet-delivery process $\nu$. -/
  hind_xw_ν : IndepFun (fun ω ↦ (x0 ω, fun j : Fin N ↦ w j ω)) ν P

/-- Independence between any prefix $(x_0, w_0^{n-1})$ ($n \le N$) and the packet-delivery
process $\nu$, obtained by composing `hind_xw_ν` with prefix restriction. -/
theorem PacketDropLQGSystem.hind_xw_prefix_ν {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (n : ℕ) (hn : n ≤ N) :
    IndepFun (fun ω ↦ (sys.x0 ω, fun j : Fin n ↦ sys.w (Fin.castLE hn j) ω)) sys.ν P := by
  let restrict : (ι → ℝ) × (Fin N → (ι → ℝ)) → (ι → ℝ) × (Fin n → (ι → ℝ)) :=
    fun p ↦ (p.1, fun j : Fin n ↦ p.2 (Fin.castLE hn j))
  have hrestrict : Measurable restrict :=
    measurable_fst.prodMk
      (Measurable.of_eval fun j ↦ (measurable_pi_apply (Fin.castLE hn j)).comp measurable_snd)
  exact sys.hind_xw_ν.comp hrestrict measurable_id

/-- Nonnegativity of `sys.pSeq`. -/
theorem PacketDropLQGSystem.pSeq_nonneg {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (s : Fin N → Bool) :
    0 ≤ sys.pSeq s := by
  rw [← sys.hpSeq_prob s]
  exact ENNReal.toReal_nonneg

/-- Prefix marginal probability equals the measure of `{ω | prefixOf hn (sys.ν ω) = hist}`. -/
theorem PacketDropLQGSystem.real_preimage_prefixOf {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) {n : ℕ} (hn : n ≤ N) (hist : Fin n → Bool) :
    P.real {ω | prefixOf hn (sys.ν ω) = hist} = prefixProb sys.pSeq hn hist := by
  classical
  have hunion : {ω | prefixOf hn (sys.ν ω) = hist} =
      ⋃ s ∈ Finset.univ.filter (fun s : Fin N → Bool ↦ prefixOf hn s = hist),
        sys.ν ⁻¹' {s} := by
    ext ω; simp
  rw [hunion, measureReal_biUnion_finset]
  · rw [prefixProb_def]
    simp only [sys.hpSeq_prob, Finset.sum_filter]
  · intro s₁ _ s₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  · intro s _
    exact sys.hν_meas (measurableSet_singleton s)

/-- Total mass of `sys.pSeq` equals $1$ because `P` is a probability measure. -/
theorem PacketDropLQGSystem.pSeq_sum_eq_one {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    (∑ s : Fin N → Bool, sys.pSeq s) = 1 := by
  have hunion : (⋃ s ∈ (Finset.univ : Finset (Fin N → Bool)), sys.ν ⁻¹' {s}) = Set.univ := by
    ext ω; simp
  have hmeas := measureReal_biUnion_finset (μ := P) (s := Finset.univ)
    (f := fun s : Fin N → Bool ↦ sys.ν ⁻¹' {s})
    (fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2))
    (fun s _ ↦ sys.hν_meas (measurableSet_singleton s))
  have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
  rw [hunion, huniv] at hmeas
  rw [hmeas]
  exact Finset.sum_congr rfl fun s _ ↦ (sys.hpSeq_prob s).symm

/-- `prefixProb sys.pSeq 0 (Nat.zero_le N) Fin.elim0 = 1`. -/
@[simp]
theorem PacketDropLQGSystem.prefixProb_zero {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    prefixProb sys.pSeq (Nat.zero_le N) Fin.elim0 = 1 := by
  have hconst : ∀ ω : Fin N → Bool, prefixOf (Nat.zero_le N) ω = Fin.elim0 := fun ω ↦ by
    ext i; exact Fin.elim0 i
  rw [prefixProb_def]
  simp [hconst, sys.pSeq_sum_eq_one]

/-- Simultaneous forward trajectory map `(x_0..x_k, u_0..u_{k-1})` determined by
`(x0, w_{0..k-1}, hist)` under `\eqref{Eq:StateSpace}` and `\eqref{Eq:Ic}`. -/
noncomputable def prefixTrajectoryMap {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (law : (n : ℕ) → (hn : n < N) →
      ((Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool)) → (κ → ℝ)) :
    (k : ℕ) → (hk : k ≤ N) →
      ((ι → ℝ) × (Fin k → (ι → ℝ)) × (Fin k → Bool)) →
        (Fin (k + 1) → (ι → ℝ)) × (Fin k → (κ → ℝ))
  | 0, _, (x0v, _, _) => (fun _ ↦ x0v, Fin.elim0)
  | k + 1, hk, (x0v, wv, hist) =>
      let hlt : k < N := Nat.lt_of_succ_le hk
      let prev := prefixTrajectoryMap sys law k (le_of_lt hlt)
        (x0v, Fin.init wv, Fin.init hist)
      let uk := law k hlt (prev.1, prev.2, Fin.init hist)
      let xnext := sys.A *ᵥ prev.1 (Fin.last k) +
        (if hist (Fin.last k) then sys.B *ᵥ uk else 0) + wv (Fin.last k)
      (Fin.snoc prev.1 xnext, Fin.snoc prev.2 uk)

/-- Closed-loop plant state $x_n(\omega)$ at step $n \le N$ generated by a raw causal feedback
law `law`. -/
noncomputable def closedLoopStateOfLaw {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (law : (n : ℕ) → (hn : n < N) →
      ((Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool)) → (κ → ℝ))
    (n : ℕ) (hn : n ≤ N) (ω : Ω) : ι → ℝ :=
  (prefixTrajectoryMap sys law n hn
    (sys.x0 ω, fun j : Fin n ↦ sys.w (Fin.castLE hn j) ω, prefixOf hn (sys.ν ω))).1
    (Fin.last n)

/-- Closed-loop control signal $u_n(\omega)$ at step $n < N$ generated by a raw causal feedback
law `law`. -/
noncomputable def closedLoopControlOfLaw {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (law : (n : ℕ) → (hn : n < N) →
      ((Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool)) → (κ → ℝ))
    (n : ℕ) (hn : n < N) (ω : Ω) : κ → ℝ :=
  let prev := prefixTrajectoryMap sys law n (le_of_lt hn)
    (sys.x0 ω, fun j : Fin n ↦ sys.w (Fin.castLE (le_of_lt hn) j) ω,
     prefixOf (le_of_lt hn) (sys.ν ω))
  law n hn (prev.1, prev.2, prefixOf (le_of_lt hn) (sys.ν ω))

/-- State at step $n \le N$ generated by `law` conditioned on a fixed delivery history
`hist : Fin n → Bool`. -/
noncomputable def stateGivenHistOfLaw {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (law : (n : ℕ) → (hn : n < N) →
      ((Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool)) → (κ → ℝ))
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) (ω : Ω) : ι → ℝ :=
  (prefixTrajectoryMap sys law n hn
    (sys.x0 ω, fun j : Fin n ↦ sys.w (Fin.castLE hn j) ω, hist)).1 (Fin.last n)

/-- Control at step $n < N$ generated by `law` conditioned on a fixed delivery history
`hist : Fin n → Bool`. -/
noncomputable def controlGivenHistOfLaw {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (law : (n : ℕ) → (hn : n < N) →
      ((Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool)) → (κ → ℝ))
    (n : ℕ) (hn : n < N) (hist : Fin n → Bool) (ω : Ω) : κ → ℝ :=
  let prev := prefixTrajectoryMap sys law n (le_of_lt hn)
    (sys.x0 ω, fun j : Fin n ↦ sys.w (Fin.castLE (le_of_lt hn) j) ω, hist)
  law n hn (prev.1, prev.2, hist)

/-- A causal control policy operating on the information set
$\mathcal{I}_n^{\mathcal{C}} = \{x_0^n, u_0^{n-1}, \nu_0^{n-1}\}$ (`\eqref{Eq:Ic}`) with
finite-energy ($L^2(P)$) closed-loop control signals. -/
structure CausalControlPolicy (Ω ι κ : Type*) [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) where
  /-- Feedback map at step $n < N$ on $\mathcal{I}_n^{\mathcal{C}} =
  (x_0^n, u_0^{n-1}, \nu_0^{n-1})$. -/
  law : (n : ℕ) → (hn : n < N) →
    ((Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool)) → (κ → ℝ)
  /-- Measurability of `law n hn`. -/
  measurable_law : ∀ (n : ℕ) (hn : n < N), Measurable (law n hn)
  /-- Coordinatewise square-integrability of the closed-loop control signal $u_n \in L^2(P)$. -/
  memLp_control : ∀ (n : ℕ) (hn : n < N) (j : κ),
    MemLp (fun ω ↦ closedLoopControlOfLaw sys law n hn ω j) 2 P

/-- Closed-loop plant state $x_n(\omega)$ at step $n \le N$ under causal policy `π`. -/
noncomputable def closedLoopState {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n ≤ N) (ω : Ω) : ι → ℝ :=
  closedLoopStateOfLaw sys π.law n hn ω

/-- Closed-loop control signal $u_n(\omega)$ at step $n < N$ under causal policy `π`. -/
noncomputable def closedLoopControl {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n < N) (ω : Ω) : κ → ℝ :=
  closedLoopControlOfLaw sys π.law n hn ω

/-- State at step $n \le N$ conditioned on a fixed delivery history `hist : Fin n → Bool`. -/
noncomputable def stateGivenHist {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) (ω : Ω) : ι → ℝ :=
  stateGivenHistOfLaw sys π.law n hn hist ω

/-- Control at step $n < N$ conditioned on a fixed delivery history `hist : Fin n → Bool`. -/
noncomputable def controlGivenHist {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n < N) (hist : Fin n → Bool) (ω : Ω) : κ → ℝ :=
  controlGivenHistOfLaw sys π.law n hn hist ω

/-- Definitional formula for `controlGivenHist`. -/
lemma controlGivenHist_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n < N) (hist : Fin n → Bool) (ω : Ω) :
    controlGivenHist sys π n hn hist ω =
      let prev := prefixTrajectoryMap sys π.law n (le_of_lt hn)
        (sys.x0 ω, fun j : Fin n ↦ sys.w (Fin.castLE (le_of_lt hn) j) ω, hist)
      π.law n hn (prev.1, prev.2, hist) := rfl

/-- Initial state identity $x_0 = \mathrm{sys.x0}$. -/
@[simp]
theorem closedLoopState_zero {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys) (ω : Ω) :
    closedLoopState sys π 0 (Nat.zero_le N) ω = sys.x0 ω := rfl

/-- Initial conditioned state identity. -/
@[simp]
theorem stateGivenHist_zero {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (hist : Fin 0 → Bool) (ω : Ω) :
    stateGivenHist sys π 0 (Nat.zero_le N) hist ω = sys.x0 ω := rfl

/-- Closed-loop plant state transition `\eqref{Eq:StateSpace}`. -/
theorem closedLoopState_succ {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    {n : ℕ} (hn : n < N) (ω : Ω) :
    closedLoopState sys π (n + 1) (Nat.succ_le_of_lt hn) ω =
      sys.A *ᵥ closedLoopState sys π n (le_of_lt hn) ω +
        (if sys.ν ω ⟨n, hn⟩ then sys.B *ᵥ closedLoopControl sys π n hn ω else 0) +
        sys.w ⟨n, hn⟩ ω := by
  simp only [closedLoopState, closedLoopControl, closedLoopStateOfLaw, closedLoopControlOfLaw,
    prefixTrajectoryMap, Fin.snoc_last]
  have hw : (Fin.init fun j : Fin (n + 1) ↦ sys.w (Fin.castLE (Nat.succ_le_of_lt hn) j) ω) =
      fun j : Fin n ↦ sys.w (Fin.castLE (le_of_lt hn) j) ω := by ext j; rfl
  have hh : Fin.init (prefixOf (Nat.succ_le_of_lt hn) (sys.ν ω)) =
      prefixOf (le_of_lt hn) (sys.ν ω) := by ext j; rfl
  rw [hw, hh]
  rfl

/-- Conditioned plant state transition along a fixed prefix `hist : Fin (n + 1) → Bool`. -/
theorem stateGivenHist_succ {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    {n : ℕ} (hn : n < N) (hist : Fin (n + 1) → Bool) (ω : Ω) :
    stateGivenHist sys π (n + 1) (Nat.succ_le_of_lt hn) hist ω =
      sys.A *ᵥ stateGivenHist sys π n (le_of_lt hn) (Fin.init hist) ω +
        (if hist (Fin.last n) then
          sys.B *ᵥ controlGivenHist sys π n hn (Fin.init hist) ω
        else 0) +
        sys.w ⟨n, hn⟩ ω := by
  simp only [stateGivenHist, controlGivenHist, stateGivenHistOfLaw, controlGivenHistOfLaw,
    prefixTrajectoryMap, Fin.snoc_last]
  have hw : (Fin.init fun j : Fin (n + 1) ↦ sys.w (Fin.castLE (Nat.succ_le_of_lt hn) j) ω) =
      fun j : Fin n ↦ sys.w (Fin.castLE (le_of_lt hn) j) ω := by ext j; rfl
  rw [hw]
  rfl

lemma closedLoopState_eq_stateGivenHist {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    {n : ℕ} (hn : n ≤ N) {hist : Fin n → Bool} {ω : Ω}
    (hω : prefixOf hn (sys.ν ω) = hist) :
    closedLoopState sys π n hn ω = stateGivenHist sys π n hn hist ω := by
  simp [closedLoopState, stateGivenHist, closedLoopStateOfLaw, stateGivenHistOfLaw, hω]

lemma closedLoopControl_eq_controlGivenHist {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    {n : ℕ} (hn : n < N) {hist : Fin n → Bool} {ω : Ω}
    (hω : prefixOf (le_of_lt hn) (sys.ν ω) = hist) :
    closedLoopControl sys π n hn ω = controlGivenHist sys π n hn hist ω := by
  simp [closedLoopControl, controlGivenHist, closedLoopControlOfLaw, controlGivenHistOfLaw, hω]

/-- Joint measurability of `prefixTrajectoryMap sys π.law k hk`. -/
theorem measurable_prefixTrajectoryMap {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (k : ℕ) (hk : k ≤ N) :
    Measurable (prefixTrajectoryMap sys π.law k hk) := by
  have hmeasA : Measurable (fun v : ι → ℝ ↦ sys.A *ᵥ v) :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)
  have hmeasB : Measurable (fun v : κ → ℝ ↦ sys.B *ᵥ v) :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)
  induction k with
  | zero =>
    refine Measurable.prodMk ?_ measurable_const
    exact Measurable.of_eval fun _ ↦ measurable_fst
  | succ k ih =>
    have hlt : k < N := Nat.lt_of_succ_le hk
    let Dom := (ι → ℝ) × (Fin (k + 1) → (ι → ℝ)) × (Fin (k + 1) → Bool)
    have hinit_w : Measurable (fun p : Dom ↦ Fin.init p.2.1) :=
      Measurable.of_eval fun j ↦ (measurable_pi_apply (Fin.castSucc j)).comp measurable_snd.fst
    have hinit_h : Measurable (fun p : Dom ↦ Fin.init p.2.2) :=
      Measurable.of_eval fun j ↦ (measurable_pi_apply (Fin.castSucc j)).comp measurable_snd.snd
    let prev : Dom → (Fin (k + 1) → (ι → ℝ)) × (Fin k → (κ → ℝ)) := fun p ↦
      prefixTrajectoryMap sys π.law k (le_of_lt hlt) (p.1, Fin.init p.2.1, Fin.init p.2.2)
    have hprev : Measurable prev :=
      (ih (le_of_lt hlt)).comp (measurable_fst.prodMk (hinit_w.prodMk hinit_h))
    let ufn : Dom → κ → ℝ := fun p ↦ π.law k hlt ((prev p).1, (prev p).2, Fin.init p.2.2)
    have hun : Measurable ufn :=
      (π.measurable_law k hlt).comp (hprev.fst.prodMk (hprev.snd.prodMk hinit_h))
    have hAx := hmeasA.comp ((measurable_pi_apply (Fin.last k)).comp hprev.fst)
    have hmeas_bit : MeasurableSet {p : Dom | p.2.2 (Fin.last k) = true} :=
      (measurableSet_singleton true : MeasurableSet ({true} : Set Bool)).preimage
        ((measurable_pi_apply (Fin.last k)).comp measurable_snd.snd)
    have hBu' : Measurable (fun p : Dom ↦
        if p.2.2 (Fin.last k) then sys.B *ᵥ ufn p else (0 : ι → ℝ)) := by
      have hite : Measurable (fun p : Dom ↦
          if p.2.2 (Fin.last k) = true then sys.B *ᵥ ufn p else (0 : ι → ℝ)) :=
        Measurable.ite hmeas_bit (hmeasB.comp hun) measurable_const
      simpa using hite
    have hwlast : Measurable (fun p : Dom ↦ p.2.1 (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp measurable_snd.fst
    have hxnext := (hAx.add hBu').add hwlast
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact hxnext
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hprev.fst
    · refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact hun
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hprev.snd

/-- Measurability of `stateGivenHist` as a function of `(x0, w_{0..n-1})`. -/
theorem measurable_stateGivenHist {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) :
    Measurable (stateGivenHist sys π n hn hist) := by
  have hpack : Measurable (fun p : (ι → ℝ) × (Fin n → (ι → ℝ)) ↦
      ((p.1, p.2, hist) : (ι → ℝ) × (Fin n → (ι → ℝ)) × (Fin n → Bool))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have h1 := ((measurable_pi_apply (Fin.last n)).comp
    (measurable_prefixTrajectoryMap sys π n hn).fst).comp hpack
  have hxw : Measurable (fun ω ↦ (sys.x0 ω, fun j : Fin n ↦ sys.w (Fin.castLE hn j) ω)) :=
    sys.hx0_meas.prodMk (Measurable.of_eval fun j ↦ sys.hw_meas (Fin.castLE hn j))
  exact h1.comp hxw

/-- Measurability of `controlGivenHist` as a function of `(x0, w_{0..n-1})`. -/
theorem measurable_controlGivenHist {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n < N) (hist : Fin n → Bool) :
    Measurable (controlGivenHist sys π n hn hist) := by
  have htr : Measurable (fun p : (ι → ℝ) × (Fin n → (ι → ℝ)) ↦
      prefixTrajectoryMap sys π.law n (le_of_lt hn) (p.1, p.2, hist)) :=
    (measurable_prefixTrajectoryMap sys π n (le_of_lt hn)).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hpack : Measurable (fun p : (ι → ℝ) × (Fin n → (ι → ℝ)) ↦
      ((prefixTrajectoryMap sys π.law n (le_of_lt hn) (p.1, p.2, hist)).1,
       (prefixTrajectoryMap sys π.law n (le_of_lt hn) (p.1, p.2, hist)).2,
       hist)) :=
    htr.fst.prodMk (htr.snd.prodMk measurable_const)
  have hlaw := (π.measurable_law n hn).comp hpack
  have hxw : Measurable (fun ω ↦
      (sys.x0 ω, fun j : Fin n ↦ sys.w (Fin.castLE (le_of_lt hn) j) ω)) :=
    sys.hx0_meas.prodMk (Measurable.of_eval fun j ↦ sys.hw_meas (Fin.castLE (le_of_lt hn) j))
  exact hlaw.comp hxw

/-- Coordinatewise $L^2(P)$ regularity of `closedLoopControl`. -/
theorem memLp_closedLoopControl {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n < N) (j : κ) :
    MemLp (fun ω ↦ closedLoopControl sys π n hn ω j) 2 P :=
  π.memLp_control n hn j

/-- Coordinatewise $L^2(P)$ regularity of `closedLoopState`. -/
theorem memLp_closedLoopState {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n ≤ N) (i : ι) :
    MemLp (fun ω ↦ closedLoopState sys π n hn ω i) 2 P := by
  induction n generalizing i with
  | zero => exact sys.hx0_lp i
  | succ n ih =>
    have hlt : n < N := Nat.lt_of_succ_le hn
    have hpt : (fun ω ↦ closedLoopState sys π (n + 1) hn ω i) =
        fun ω ↦ (sys.A *ᵥ closedLoopState sys π n (le_of_lt hlt) ω) i +
          {ω' | sys.ν ω' ⟨n, hlt⟩ = true}.indicator
            (fun ω' ↦ (sys.B *ᵥ closedLoopControl sys π n hlt ω') i) ω +
          sys.w ⟨n, hlt⟩ ω i := by
      ext ω
      have hs := congrFun (closedLoopState_succ sys π hlt ω) i
      simp only [Pi.add_apply] at hs
      rw [hs]
      by_cases hb : sys.ν ω ⟨n, hlt⟩ <;> simp [hb]
    rw [hpt]
    have hAx := memLp_mulVec sys.A (fun b ↦ ih (le_of_lt hlt) b) i
    have hmeas_bit : MeasurableSet {ω' | sys.ν ω' ⟨n, hlt⟩ = true} :=
      ((measurable_pi_apply (⟨n, hlt⟩ : Fin N)).comp sys.hν_meas) (measurableSet_singleton true)
    have hBu := (memLp_mulVec sys.B (memLp_closedLoopControl sys π n hlt) i).indicator
      hmeas_bit.nullMeasurableSet
    exact (hAx.add hBu).add (sys.hw_lp ⟨n, hlt⟩ i)

/-- Coordinatewise $L^2(P)$ regularity of `controlGivenHist` on any positive-probability delivery
prefix `hist`, derived directly from `π.memLp_control` and independence `sys.hind_xw_ν`. -/
theorem memLp_controlGivenHist_of_pos {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n < N) (hist : Fin n → Bool)
    (hpos : 0 < prefixProb sys.pSeq (le_of_lt hn) hist) (j : κ) :
    MemLp (fun ω ↦ controlGivenHist sys π n hn hist ω j) 2 P := by
  classical
  let u_hist : Ω → ℝ := fun ω ↦ controlGivenHist sys π n hn hist ω j
  let f : Ω → ℝ≥0∞ := fun ω ↦ ‖u_hist ω‖ₑ ^ (2 : ℕ)
  let E : Set Ω := {ω | prefixOf (le_of_lt hn) (sys.ν ω) = hist}
  let g : Ω → ℝ≥0∞ := E.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hpre_meas : Measurable (fun ω ↦ prefixOf (le_of_lt hn) (sys.ν ω)) :=
    Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp sys.hν_meas
  have hE_meas : MeasurableSet E := hpre_meas (measurableSet_singleton hist)
  have hu_meas : Measurable u_hist :=
    (measurable_pi_apply j).comp (measurable_controlGivenHist sys π n hn hist)
  have hf_meas : Measurable f := hu_meas.eNorm.pow_const 2
  have hg_meas : Measurable g := measurable_const.indicator hE_meas
  have hind_fg : IndepFun f g P := by
    let g_xw : (ι → ℝ) × (Fin n → (ι → ℝ)) → ℝ≥0∞ := fun p ↦
      let tr := prefixTrajectoryMap sys π.law n (le_of_lt hn) (p.1, p.2, hist)
      ‖π.law n hn (tr.1, tr.2, hist) j‖ₑ ^ (2 : ℕ)
    have htr_m : Measurable (fun p : (ι → ℝ) × (Fin n → (ι → ℝ)) ↦
        prefixTrajectoryMap sys π.law n (le_of_lt hn) (p.1, p.2, hist)) :=
      (measurable_prefixTrajectoryMap sys π n (le_of_lt hn)).comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hg_xw_m : Measurable g_xw :=
      ((measurable_pi_apply j).comp
        ((π.measurable_law n hn).comp
          (htr_m.fst.prodMk (htr_m.snd.prodMk measurable_const)))).eNorm.pow_const 2
    let g_ν : (Fin N → Bool) → ℝ≥0∞ := fun s ↦
      if prefixOf (le_of_lt hn) s = hist then 1 else 0
    have hg_ν_m : Measurable g_ν := measurable_of_countable g_ν
    have hind := (sys.hind_xw_prefix_ν n (le_of_lt hn)).comp hg_xw_m hg_ν_m
    have hg_eq : (g_ν ∘ sys.ν) = g := by
      ext ω
      by_cases hω : prefixOf (le_of_lt hn) (sys.ν ω) = hist <;> simp [g_ν, g, E, hω]
    rwa [hg_eq] at hind
  have hmul : (∫⁻ ω, (f * g) ω ∂P) = (∫⁻ ω, f ω ∂P) * (∫⁻ ω, g ω ∂P) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf_meas hg_meas hind_fg
  have hg_int : (∫⁻ ω, g ω ∂P) = P E := lintegral_indicator_one hE_meas
  have hle_pt : ∀ ω, (f * g) ω ≤ ‖closedLoopControl sys π n hn ω j‖ₑ ^ (2 : ℕ) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · have hcl := congrFun (closedLoopControl_eq_controlGivenHist sys π hn hω) j
      simp [f, g, u_hist, hω, hcl]
    · simp [g, hω]
  have hcl_lp := π.memLp_control n hn j
  have hcl_lt : ∫⁻ ω, ‖closedLoopControl sys π n hn ω j‖ₑ ^ (2 : ℕ) ∂P < ⊤ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
      hcl_lp.aestronglyMeasurable).mp hcl_lp.eLpNorm_lt_top
    simpa [closedLoopControl] using h
  have hprod_lt : (∫⁻ ω, f ω ∂P) * P E < ⊤ :=
    lt_of_le_of_lt (by rw [← hg_int, ← hmul]; exact lintegral_mono hle_pt) hcl_lt
  have hPE_ne_zero : P E ≠ 0 := by
    intro h0
    have hreal : P.real E = 0 := by simp [measureReal_def, h0]
    rw [sys.real_preimage_prefixOf (le_of_lt hn) hist] at hreal
    linarith
  have hf_lt : ∫⁻ ω, f ω ∂P < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hPE_ne_zero] at hprod_lt
    exact lt_irrefl ⊤ hprod_lt
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
    hu_meas.aestronglyMeasurable]
  simpa [f] using hf_lt

/-- Coordinatewise $L^2(P)$ regularity of `stateGivenHist` on any positive-probability delivery
prefix `hist`. -/
theorem memLp_stateGivenHist_of_pos {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool)
    (hpos : 0 < prefixProb sys.pSeq hn hist) (i : ι) :
    MemLp (fun ω ↦ stateGivenHist sys π n hn hist ω i) 2 P := by
  induction n generalizing i with
  | zero => exact sys.hx0_lp i
  | succ n ih =>
    have hlt : n < N := Nat.lt_of_succ_le hn
    have hpos_init : 0 < prefixProb sys.pSeq (le_of_lt hlt) (Fin.init hist) :=
      prefixProb_init_pos sys.pSeq_nonneg hn hpos
    have hpt : (fun ω ↦ stateGivenHist sys π (n + 1) hn hist ω i) =
        fun ω ↦ (sys.A *ᵥ stateGivenHist sys π n (le_of_lt hlt) (Fin.init hist) ω) i +
          (if hist (Fin.last n) then
            (sys.B *ᵥ controlGivenHist sys π n hlt (Fin.init hist) ω) i
          else 0) +
          sys.w ⟨n, hlt⟩ ω i := by
      ext ω
      have hs := congrFun (stateGivenHist_succ sys π hlt hist ω) i
      simp only [Pi.add_apply] at hs
      rw [hs]
      by_cases hb : hist (Fin.last n) <;> simp [hb]
    rw [hpt]
    have hAx := memLp_mulVec sys.A (fun b ↦ ih (le_of_lt hlt) (Fin.init hist) hpos_init b) i
    have hBu : MemLp (fun ω ↦ if hist (Fin.last n) then
        (sys.B *ᵥ controlGivenHist sys π n hlt (Fin.init hist) ω) i else 0) 2 P := by
      by_cases hb : hist (Fin.last n)
      · simpa [hb] using memLp_mulVec sys.B
          (memLp_controlGivenHist_of_pos sys π n hlt (Fin.init hist) hpos_init) i
      · simp [hb]
    exact (hAx.add hBu).add (sys.hw_lp ⟨n, hlt⟩ i)

/-- One-step $L^2(P)$ regularity of `stateGivenHist` along `Fin.snoc hist b` whenever the parent
prefix `hist` has positive probability (even if the single extension `Fin.snoc hist b` has
probability zero). -/
theorem memLp_stateGivenHist_snoc_of_pos {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool)
    (hpos : 0 < prefixProb sys.pSeq (le_of_lt hn) hist) (b : Bool) (i : ι) :
    MemLp (fun ω ↦ stateGivenHist sys π (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist b) ω i)
      2 P := by
  have hpt :
      (fun ω ↦ stateGivenHist sys π (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist b) ω i) =
      fun ω ↦ (sys.A *ᵥ stateGivenHist sys π n (le_of_lt hn) hist ω) i +
        (if b then (sys.B *ᵥ controlGivenHist sys π n hn hist ω) i else 0) +
        sys.w ⟨n, hn⟩ ω i := by
    ext ω
    have hs := congrFun (stateGivenHist_succ sys π hn (Fin.snoc hist b) ω) i
    simp only [Pi.add_apply, Fin.init_snoc, Fin.snoc_last] at hs
    rw [hs]
    cases b <;> simp
  rw [hpt]
  have hAx := memLp_mulVec sys.A (memLp_stateGivenHist_of_pos sys π n (le_of_lt hn) hist hpos) i
  have hBu : MemLp (fun ω ↦ if b then
      (sys.B *ᵥ controlGivenHist sys π n hn hist ω) i else 0) 2 P := by
    cases b
    · simp
    · simpa using memLp_mulVec sys.B (memLp_controlGivenHist_of_pos sys π n hn hist hpos) i
  exact (hAx.add hBu).add (sys.hw_lp ⟨n, hn⟩ i)

/-- Causal linear state-feedback policy $u_n = -L_n(\vect{\nu}_0^{n-1}) x_n$ for any
deterministic gain map `L : (n : ℕ) → n < N → (Fin n → Bool) → Matrix κ ι ℝ`. -/
noncomputable def linearGainPolicy {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (L : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ) :
    CausalControlPolicy Ω ι κ P sys where
  law n hn info := -(L n hn info.2.2 *ᵥ info.1 (Fin.last n))
  measurable_law n hn := by
    have hL : Measurable (fun info :
        (Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool) ↦ L n hn info.2.2) :=
      (measurable_of_countable (L n hn)).comp measurable_snd.snd
    have hx : Measurable (fun info :
        (Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool) ↦ info.1 (Fin.last n)) :=
      (measurable_pi_apply (Fin.last n)).comp measurable_fst
    refine Measurable.of_eval fun j ↦ Measurable.neg ?_
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hL)).mul
      ((measurable_pi_apply i).comp hx))
  memLp_control := by
    classical
    let lawL : (n : ℕ) → (hn : n < N) →
        ((Fin (n + 1) → (ι → ℝ)) × (Fin n → (κ → ℝ)) × (Fin n → Bool)) → (κ → ℝ) :=
      fun n hn info ↦ -(L n hn info.2.2 *ᵥ info.1 (Fin.last n))
    have hhist : ∀ (m : ℕ) (hm : m ≤ N) (h : Fin m → Bool),
        (∀ i : ι, MemLp (fun ω ↦ stateGivenHistOfLaw sys lawL m hm h ω i) 2 P) ∧
          (∀ (hm' : m < N) (j : κ),
            MemLp (fun ω ↦ controlGivenHistOfLaw sys lawL m hm' h ω j) 2 P) := by
      intro m
      induction m with
      | zero =>
        intro hm h
        have hxm : ∀ i : ι, MemLp (fun ω ↦ stateGivenHistOfLaw sys lawL 0 hm h ω i) 2 P :=
          fun i ↦ sys.hx0_lp i
        refine ⟨hxm, fun hm' j ↦ ?_⟩
        exact (memLp_mulVec (L 0 hm' h) hxm j).neg
      | succ m ih =>
        intro hm h
        have hlt : m < N := Nat.lt_of_succ_le hm
        obtain ⟨hxm, hum⟩ := ih (le_of_lt hlt) (Fin.init h)
        have hxm_succ :
            ∀ i : ι, MemLp (fun ω ↦ stateGivenHistOfLaw sys lawL (m + 1) hm h ω i) 2 P := by
          intro i
          have hpt : (fun ω ↦ stateGivenHistOfLaw sys lawL (m + 1) hm h ω i) =
              fun ω ↦ (sys.A *ᵥ stateGivenHistOfLaw sys lawL m (le_of_lt hlt) (Fin.init h) ω) i +
                (if h (Fin.last m) then
                  (sys.B *ᵥ controlGivenHistOfLaw sys lawL m hlt (Fin.init h) ω) i
                else 0) +
                sys.w ⟨m, hlt⟩ ω i := by
            ext ω
            simp only [stateGivenHistOfLaw, controlGivenHistOfLaw, prefixTrajectoryMap,
              Fin.snoc_last]
            have hw :
                (Fin.init fun j : Fin (m + 1) ↦ sys.w (Fin.castLE hm j) ω) =
                fun j : Fin m ↦ sys.w (Fin.castLE (le_of_lt hlt) j) ω := by ext j; rfl
            have hlast : Fin.castLE hm (Fin.last m) = ⟨m, hlt⟩ := rfl
            rw [hw, hlast]
            by_cases hb : h (Fin.last m) <;> simp [hb]
          rw [hpt]
          have hBu : MemLp (fun ω ↦ if h (Fin.last m) then
              (sys.B *ᵥ controlGivenHistOfLaw sys lawL m hlt (Fin.init h) ω) i else 0) 2 P := by
            by_cases hb : h (Fin.last m)
            · simpa [hb] using memLp_mulVec sys.B (hum hlt) i
            · simp [hb]
          exact ((memLp_mulVec sys.A hxm i).add hBu).add (sys.hw_lp ⟨m, hlt⟩ i)
        refine ⟨hxm_succ, fun hm' j ↦ ?_⟩
        exact (memLp_mulVec (L (m + 1) hm' h) hxm_succ j).neg
    intro n hn j
    have hsum : (fun ω ↦ closedLoopControlOfLaw sys lawL n hn ω j) =
        fun ω ↦ ∑ hist : Fin n → Bool,
          {ω' | prefixOf (le_of_lt hn) (sys.ν ω') = hist}.indicator
            (fun ω' ↦ controlGivenHistOfLaw sys lawL n hn hist ω' j) ω := by
      ext ω
      rw [Finset.sum_eq_single (prefixOf (le_of_lt hn) (sys.ν ω))]
      · simp [closedLoopControlOfLaw, controlGivenHistOfLaw]
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    refine memLp_finsetSum Finset.univ fun hist _ ↦ ?_
    have hmeas : MeasurableSet {ω' | prefixOf (le_of_lt hn) (sys.ν ω') = hist} :=
      (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp sys.hν_meas)
        (measurableSet_singleton hist)
    exact ((hhist n (le_of_lt hn) hist).2 hn j).indicator hmeas.nullMeasurableSet

/-- Control action of `linearGainPolicy` at step `n` along history `hist`. -/
@[simp]
theorem controlGivenHist_linearGainPolicy {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (L : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (n : ℕ) (hn : n < N) (hist : Fin n → Bool) (ω : Ω) :
    controlGivenHist sys (linearGainPolicy sys L) n hn hist ω =
      -(L n hn hist *ᵥ stateGivenHist sys (linearGainPolicy sys L) n (le_of_lt hn) hist ω) :=
  rfl

/-- The **FPD optimal causal control policy** (`Theorem 4.1`, `\eqref{Eq:OptL}`):
$u_k = -L_k(\vect{\nu}_0^{k-1}) x_k$. -/
noncomputable def fpdPolicy {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    CausalControlPolicy Ω ι κ P sys :=
  linearGainPolicy sys (fun _ hk hist ↦
    fpdGain sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq hk hist)

/-- Definitional formula for `fpdPolicy`. -/
lemma fpdPolicy_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    fpdPolicy sys =
      linearGainPolicy sys (fun _ hk hist ↦
        fpdGain sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq hk hist) := rfl

/-- Expected finite-horizon LQG cost functional (`\eqref{Eq:LQGCriterion}`):
$J(\pi) = \E_P\left[x_N^T Q_0 x_N + \sum_{n=0}^{N-1} \left(x_n^T Q_1 x_n +
\nu_n u_n^T Q_2 u_n\right)\right]$. -/
noncomputable def lqgExpectedCost {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys) : ℝ :=
  ∫ ω, (closedLoopState sys π N le_rfl ω ⬝ᵥ (sys.Q0 *ᵥ closedLoopState sys π N le_rfl ω) +
    ∑ n : Fin N,
      (closedLoopState sys π n.1 (le_of_lt n.2) ω ⬝ᵥ
          (sys.Q1 *ᵥ closedLoopState sys π n.1 (le_of_lt n.2) ω) +
        if sys.ν ω n then
          closedLoopControl sys π n.1 n.2 ω ⬝ᵥ (sys.Q2 *ᵥ closedLoopControl sys π n.1 n.2 ω)
        else 0)) ∂P

/-- Definitional formula for `lqgExpectedCost`. -/
lemma lqgExpectedCost_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys) :
    lqgExpectedCost sys π =
      ∫ ω, (closedLoopState sys π N le_rfl ω ⬝ᵥ (sys.Q0 *ᵥ closedLoopState sys π N le_rfl ω) +
        ∑ n : Fin N,
          (closedLoopState sys π n.1 (le_of_lt n.2) ω ⬝ᵥ
              (sys.Q1 *ᵥ closedLoopState sys π n.1 (le_of_lt n.2) ω) +
            if sys.ν ω n then
              closedLoopControl sys π n.1 n.2 ω ⬝ᵥ
                (sys.Q2 *ᵥ closedLoopControl sys π n.1 n.2 ω)
            else 0)) ∂P := rfl

end StochasticSystem

end Papers.arxiv_1103_5405
