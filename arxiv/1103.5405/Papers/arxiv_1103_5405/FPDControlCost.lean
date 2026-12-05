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

public import Papers.arxiv_1103_5405.FPDOptimality

/-!
# Stochastic Dynamic Programming Optimality of the FPD Controller

Formalization of the stochastic dynamic programming optimality theorem (`Theorem 4.1`) and exact
minimum finite-horizon LQG cost identity (`\eqref{Eq:LQGCriterion2}`)
from Section 4.1 of Phoebus Chen, Chithrupa Ramesh, and Karl H.
Johansson, *Network Estimation and Packet Delivery Prediction for Control over Wireless Mesh
Networks* (`arXiv:1103.5405v1`).

## Main declarations

- **History-Conditioned Quadratic Expectation & Scalar Trace Helpers**:
  `Papers.arxiv_1103_5405.integral_stateGivenHist_succ_quad`,
  `Papers.arxiv_1103_5405.scalar_zero_eq_sum_trace`.
- **History-Conditioned Bellman Value-to-Go (`\eqref{Eq:V_n}`)**:
  `Papers.arxiv_1103_5405.tailCostAux`,
  `Papers.arxiv_1103_5405.tailCostFrom`,
  `Papers.arxiv_1103_5405.tailCostFrom_terminal`,
  `Papers.arxiv_1103_5405.tailCostFrom_step`,
  `Papers.arxiv_1103_5405.lqgExpectedCost_eq_tailCostFrom_zero`.
- **Stochastic DP Optimality of FPD (`Theorem 4.1` / `\label{Thm:fpd}`,
  `\eqref{Eq:LQGCriterion2}`)**:
  `Papers.arxiv_1103_5405.fpdOptimalCost_eq_trace_init`,
  `Papers.arxiv_1103_5405.lqgExpectedCost_fpdPolicy_eq`,
  `Papers.arxiv_1103_5405.fpdOptimalCost_le_lqgExpectedCost`,
  `Papers.arxiv_1103_5405.lqgExpectedCost_fpdPolicy_le`.

## Source correspondence

- `sections/controller_synthesis.tex` (`Theorem 4.1` `\label{Thm:fpd}`, `\eqref{Eq:V_n}`,
  `\eqref{Eq:LQGCriterion2}`, lines 18–150).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1103_5405

/-! ### Measure-Theoretic, Prefix-Sum, and Quadratic-Form Helpers -/

section DPHelpers

private lemma measurable_mulVec {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    Measurable (fun v : κ → ℝ ↦ M *ᵥ v) :=
  Measurable.of_eval fun _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)

private lemma memLp_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} (M : Matrix ι κ ℝ) {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (i : ι) :
    MemLp (fun ω ↦ (M *ᵥ X ω) i) 2 P := by
  have hpt : (fun ω ↦ (M *ᵥ X ω) i) = fun ω ↦ ∑ j : κ, M i j * X ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hpt]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul (M i j)

private lemma integrable_dotProduct_mulVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (S : Matrix ι ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (S *ᵥ X ω)) P := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (S *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, S i j * (X ω i * X ω j) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hX i).integrable_mul (hX j)).const_mul (S i j)

private lemma integral_cross_zero_of_indep_mean_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω}
    {V W : Ω → ι → ℝ} (hV : ∀ i, MemLp (fun ω ↦ V ω i) 2 P)
    (hW : ∀ i, MemLp (fun ω ↦ W ω i) 2 P)
    (hV_meas : Measurable V) (hW_meas : Measurable W)
    (hind : IndepFun V W P) (hmean : vecMean P W = 0) :
    (∫ ω, V ω ⬝ᵥ W ω ∂P) = 0 := by
  have hpt : (fun ω ↦ V ω ⬝ᵥ W ω) = fun ω ↦ ∑ i : ι, V ω i * W ω i := by ext ω; rfl
  have hint : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun ω ↦ V ω i * W ω i) P :=
    fun i _ ↦ (hV i).integrable_mul (hW i)
  rw [hpt, integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi_ind : IndepFun (fun ω ↦ V ω i) (fun ω ↦ W ω i) P :=
    hind.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have hmul := hi_ind.integral_mul_eq_mul_integral
    ((measurable_pi_apply i).comp hV_meas).aestronglyMeasurable
    ((measurable_pi_apply i).comp hW_meas).aestronglyMeasurable
  have hw0 : (∫ ω, W ω i ∂P) = 0 := by simpa [vecMean_apply] using congrFun hmean i
  change ∫ ω, ((fun ω' ↦ V ω' i) * (fun ω' ↦ W ω' i)) ω ∂P = 0
  rw [hmul, hw0, mul_zero]

private def snocPairEquiv {k : ℕ} : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun h := (Fin.init h, h (Fin.last k))
  left_inv p := by ext <;> simp
  right_inv h := Fin.snoc_init_self h

private lemma sum_bool_prefix_snoc {k : ℕ} (f : (Fin (k + 1) → Bool) → ℝ) :
    (∑ hist : Fin k → Bool, (f (Fin.snoc hist true) + f (Fin.snoc hist false))) =
      ∑ hist' : Fin (k + 1) → Bool, f hist' := by
  rw [← Fintype.sum_equiv snocPairEquiv (fun p ↦ f (snocPairEquiv p)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun hist _ ↦ by rw [Fintype.sum_bool]; rfl

private lemma prefixProb_mul_condDeliverProb {N : ℕ} {pSeq : (Fin N → Bool) → ℝ}
    (hp : ∀ s, 0 ≤ pSeq s) {n : ℕ} (hn : n < N) (hist : Fin n → Bool) (b : Bool) :
    prefixProb pSeq (le_of_lt hn) hist * condDeliverProb pSeq hn hist b =
      prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist b) := by
  rw [condDeliverProb_def]
  by_cases hpos : 0 < prefixProb pSeq (le_of_lt hn) hist
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), mul_div_cancel₀ _ (ne_of_gt hpos)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), mul_zero]
    have heq0 : prefixProb pSeq (le_of_lt hn) hist = 0 :=
      le_antisymm (not_lt.mp hpos) (prefixProb_nonneg hp (le_of_lt hn) hist)
    have hsum := prefixProb_snoc_sum pSeq hn hist
    rw [heq0] at hsum
    have h1 := prefixProb_nonneg hp (Nat.succ_le_of_lt hn) (Fin.snoc hist true)
    have h0 := prefixProb_nonneg hp (Nat.succ_le_of_lt hn) (Fin.snoc hist false)
    cases b <;> linarith

private lemma condDeliverProb_eq_zero_of_snoc_not_pos {N : ℕ} {pSeq : (Fin N → Bool) → ℝ}
    (hp : ∀ s, 0 ≤ pSeq s) {n : ℕ} (hn : n < N) (hist : Fin n → Bool) (b : Bool)
    (hsnoc : ¬ 0 < prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist b)) :
    condDeliverProb pSeq hn hist b = 0 := by
  rw [condDeliverProb_def]
  split_ifs with hpos
  · have h0 : prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist b) = 0 :=
      le_antisymm (not_lt.mp hsnoc) (prefixProb_nonneg hp _ _)
    rw [h0, zero_div]
  · rfl

private lemma prefixProb_pos_of_snoc_pos {N : ℕ} {pSeq : (Fin N → Bool) → ℝ}
    (hp : ∀ s, 0 ≤ pSeq s) {n : ℕ} (hn : n < N) (hist : Fin n → Bool) (b : Bool)
    (hpos : 0 < prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist b)) :
    0 < prefixProb pSeq (le_of_lt hn) hist := by
  rw [← prefixProb_snoc_sum pSeq hn hist]
  have h1 := prefixProb_nonneg hp (Nat.succ_le_of_lt hn) (Fin.snoc hist true)
  have h0 := prefixProb_nonneg hp (Nat.succ_le_of_lt hn) (Fin.snoc hist false)
  cases b <;> linarith

section WithSystem

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}

private lemma measure_preimage_prefixOf_eq_zero_of_not_pos
    (sys : PacketDropLQGSystem Ω ι κ P N) {k : ℕ} (hk : k ≤ N) (hist : Fin k → Bool)
    (hnot : ¬ 0 < prefixProb sys.pSeq hk hist) :
    P {ω' | prefixOf hk (sys.ν ω') = hist} = 0 := by
  have h0 : prefixProb sys.pSeq hk hist = 0 :=
    le_antisymm (not_lt.mp hnot) (prefixProb_nonneg sys.pSeq_nonneg hk hist)
  have hreal : P.real {ω' | prefixOf hk (sys.ν ω') = hist} = 0 := by
    rw [sys.real_preimage_prefixOf hk hist, h0]
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top P _)

omit [IsProbabilityMeasure P] in
private lemma indicator_ae_eq_zero_of_measure_zero {E : Set Ω} (hE : P E = 0) (f : Ω → ℝ) :
    E.indicator f =ᵐ[P] fun _ ↦ (0 : ℝ) := by
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hE
  by_contra hmem
  exact hω (by simp [hmem])

private lemma measurable_prefixOf_nu (sys : PacketDropLQGSystem Ω ι κ P N) {k : ℕ} (hk : k ≤ N) :
    Measurable (fun ω ↦ prefixOf hk (sys.ν ω)) :=
  Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp sys.hν_meas

private lemma integral_prefixOf_indicator (sys : PacketDropLQGSystem Ω ι κ P N)
    {k : ℕ} (hk : k ≤ N) (hist : Fin k → Bool) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (hind : IndepFun (fun ω ↦ prefixOf hk (sys.ν ω)) Z P) :
    (∫ ω, {ω' | prefixOf hk (sys.ν ω') = hist}.indicator Z ω ∂P) =
      prefixProb sys.pSeq hk hist * ∫ ω, Z ω ∂P := by
  classical
  let indH : (Fin k → Bool) → ℝ := fun a ↦ if a = hist then 1 else 0
  have hindH_meas : Measurable indH := measurable_of_countable indH
  have hpre_meas := measurable_prefixOf_nu sys hk
  have hind' : IndepFun (indH ∘ fun ω ↦ prefixOf hk (sys.ν ω)) Z P :=
    hind.comp hindH_meas measurable_id
  have hmul := hind'.integral_mul_eq_mul_integral
    (hindH_meas.comp hpre_meas).aestronglyMeasurable hZ.aestronglyMeasurable
  have heq_lhs : {ω' | prefixOf hk (sys.ν ω') = hist}.indicator Z =
      (indH ∘ fun ω ↦ prefixOf hk (sys.ν ω)) * Z := by
    ext ω; by_cases h : prefixOf hk (sys.ν ω) = hist <;> simp [indH, h]
  have heq_prob : (∫ ω, (indH ∘ fun ω' ↦ prefixOf hk (sys.ν ω')) ω ∂P) =
      prefixProb sys.pSeq hk hist := by
    have hind_eq : (indH ∘ fun ω' ↦ prefixOf hk (sys.ν ω')) =
        ((fun ω' ↦ prefixOf hk (sys.ν ω')) ⁻¹' {hist}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : prefixOf hk (sys.ν ω) = hist <;> simp [indH, h]
    rw [hind_eq, integral_indicator_const _ (hpre_meas (measurableSet_singleton hist)),
      smul_eq_mul, mul_one, ← sys.real_preimage_prefixOf hk hist]
    rfl
  rw [heq_lhs, hmul, heq_prob]

private lemma measurable_prefixTrajectoryMap_fixedHist (sys : PacketDropLQGSystem Ω ι κ P N)
    (π : CausalControlPolicy Ω ι κ P sys) (r : ℕ) (hr : r ≤ N) (hh : Fin r → Bool) :
    Measurable (fun q : (ι → ℝ) × (Fin r → (ι → ℝ)) ↦
      prefixTrajectoryMap sys π.law r hr (q.1, q.2, hh)) :=
  (measurable_prefixTrajectoryMap sys π r hr).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

private lemma measurable_quad {α : Type*} [Fintype α] (Q : Matrix α α ℝ) :
    Measurable (fun v : α → ℝ ↦ v ⬝ᵥ (Q *ᵥ v)) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i).mul
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))

private lemma indepFun_stateGivenHist_quad (sys : PacketDropLQGSystem Ω ι κ P N)
    (π : CausalControlPolicy Ω ι κ P sys) {k : ℕ} (hk : k ≤ N) (hist : Fin k → Bool)
    (Q : Matrix ι ι ℝ) :
    IndepFun (fun ω ↦ prefixOf hk (sys.ν ω))
      (fun ω ↦ stateGivenHist sys π k hk hist ω ⬝ᵥ
        (Q *ᵥ stateGivenHist sys π k hk hist ω)) P := by
  have hg := (measurable_quad Q).comp ((measurable_pi_apply (Fin.last k)).comp
    (measurable_prefixTrajectoryMap_fixedHist sys π k hk hist).fst)
  have hp : Measurable (prefixOf hk : (Fin N → Bool) → (Fin k → Bool)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact ((sys.hind_xw_prefix_ν k hk).comp hg hp).symm

private lemma indepFun_controlGivenHist_quad (sys : PacketDropLQGSystem Ω ι κ P N)
    (π : CausalControlPolicy Ω ι κ P sys) {n : ℕ} (hn : n < N) (hist : Fin n → Bool)
    (Q : Matrix κ κ ℝ) :
    IndepFun (fun ω ↦ prefixOf (Nat.succ_le_of_lt hn) (sys.ν ω))
      (fun ω ↦ controlGivenHist sys π n hn hist ω ⬝ᵥ
        (Q *ᵥ controlGivenHist sys π n hn hist ω)) P := by
  have htr := measurable_prefixTrajectoryMap_fixedHist sys π n (le_of_lt hn) hist
  have hch : Measurable (fun _ : (ι → ℝ) × (Fin n → (ι → ℝ)) ↦ hist) := measurable_const
  have hu := (π.measurable_law n hn).comp (htr.fst.prodMk (htr.snd.prodMk hch))
  have hp : Measurable (prefixOf (Nat.succ_le_of_lt hn) : (Fin N → Bool) → (Fin (n + 1) → Bool)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact ((sys.hind_xw_prefix_ν n (le_of_lt hn)).comp ((measurable_quad Q).comp hu) hp).symm

end WithSystem

private lemma quad_add_symm_eq {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (v w : ι → ℝ) :
    (v + w) ⬝ᵥ (S *ᵥ (v + w)) =
      v ⬝ᵥ (S *ᵥ v) + 2 * ((S *ᵥ v) ⬝ᵥ w) + w ⬝ᵥ (S *ᵥ w) := by
  have hcross1 : v ⬝ᵥ (S *ᵥ w) = (S *ᵥ v) ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross1,
    dotProduct_comm w (S *ᵥ v)]
  ring

/-- One-step quadratic expectation identity for `stateGivenHist` along `Fin.snoc hist b` on any
positive-probability prefix `hist`, separating the deterministic state-control propagation from
the additive zero-mean process-noise trace term $\mathrm{tr}(S R_w)$. -/
theorem integral_stateGivenHist_succ_quad {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) (b : Bool)
    (hpos : 0 < prefixProb sys.pSeq (le_of_lt hn) hist)
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    (∫ ω, stateGivenHist sys π (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist b) ω ⬝ᵥ
        (S *ᵥ stateGivenHist sys π (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist b) ω) ∂P) =
      (∫ ω, (sys.A *ᵥ stateGivenHist sys π n (le_of_lt hn) hist ω +
          if b then sys.B *ᵥ controlGivenHist sys π n hn hist ω else 0) ⬝ᵥ
        (S *ᵥ (sys.A *ᵥ stateGivenHist sys π n (le_of_lt hn) hist ω +
          if b then sys.B *ᵥ controlGivenHist sys π n hn hist ω else 0)) ∂P) +
        (S * sys.Rw).trace := by
  let det : Ω → ι → ℝ := fun ω ↦
    sys.A *ᵥ stateGivenHist sys π n (le_of_lt hn) hist ω +
      if b then sys.B *ᵥ controlGivenHist sys π n hn hist ω else 0
  have hdet_lp : ∀ i, MemLp (fun ω ↦ det ω i) 2 P := fun i ↦ by
    have hA := memLp_mulVec sys.A (memLp_stateGivenHist_of_pos sys π n (le_of_lt hn) hist hpos) i
    have hB : MemLp (fun ω ↦
        (if b then sys.B *ᵥ controlGivenHist sys π n hn hist ω else (0 : ι → ℝ)) i) 2 P := by
      cases b
      · simp
      · simpa using memLp_mulVec sys.B (memLp_controlGivenHist_of_pos sys π n hn hist hpos) i
    exact hA.add hB
  have hSdet_lp : ∀ i, MemLp (fun ω ↦ (S *ᵥ det ω) i) 2 P := memLp_mulVec S hdet_lp
  have hdet_meas : Measurable det := by
    refine ((measurable_mulVec sys.A).comp
      (measurable_stateGivenHist sys π n (le_of_lt hn) hist)).add ?_
    cases b
    · simp
    · simp only [↓reduceIte]
      exact (measurable_mulVec sys.B).comp (measurable_controlGivenHist sys π n hn hist)
  have hind_Sdet : IndepFun (fun ω ↦ S *ᵥ det ω) (sys.w ⟨n, hn⟩) P := by
    have hind_past := (sys.hind_w_past ⟨n, hn⟩).comp
      (measurable_fst.prodMk measurable_snd.fst) measurable_id
    have htr_m := measurable_prefixTrajectoryMap_fixedHist sys π n (le_of_lt hn) hist
    let g_all : (ι → ℝ) × (Fin n → (ι → ℝ)) → ι → ℝ := fun p ↦
      let tr := prefixTrajectoryMap sys π.law n (le_of_lt hn) (p.1, p.2, hist)
      S *ᵥ (sys.A *ᵥ tr.1 (Fin.last n) + if b then sys.B *ᵥ π.law n hn (tr.1, tr.2, hist) else 0)
    have hg_all : Measurable g_all := by
      refine (measurable_mulVec S).comp
        (((measurable_mulVec sys.A).comp ((measurable_pi_apply (Fin.last n)).comp htr_m.fst)).add
          ?_)
      cases b
      · simp
      · simp only [↓reduceIte]
        exact (measurable_mulVec sys.B).comp
          ((π.measurable_law n hn).comp (htr_m.fst.prodMk (htr_m.snd.prodMk measurable_const)))
    exact hind_past.comp hg_all measurable_id
  have hcross : (∫ ω, (S *ᵥ det ω) ⬝ᵥ sys.w ⟨n, hn⟩ ω ∂P) = 0 :=
    integral_cross_zero_of_indep_mean_zero hSdet_lp (sys.hw_lp ⟨n, hn⟩)
      ((measurable_mulVec S).comp hdet_meas) (sys.hw_meas ⟨n, hn⟩) hind_Sdet (sys.hw_mean ⟨n, hn⟩)
  have hnoise : (∫ ω, sys.w ⟨n, hn⟩ ω ⬝ᵥ (S *ᵥ sys.w ⟨n, hn⟩ ω) ∂P) = (S * sys.Rw).trace := by
    rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment S
      (sys.hw_lp ⟨n, hn⟩), sys.hw_cov ⟨n, hn⟩]
  have hpt :
      (fun ω ↦ stateGivenHist sys π (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist b) ω ⬝ᵥ
        (S *ᵥ stateGivenHist sys π (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist b) ω)) =
      fun ω ↦ det ω ⬝ᵥ (S *ᵥ det ω) + 2 * ((S *ᵥ det ω) ⬝ᵥ sys.w ⟨n, hn⟩ ω) +
        sys.w ⟨n, hn⟩ ω ⬝ᵥ (S *ᵥ sys.w ⟨n, hn⟩ ω) := by
    ext ω; rw [stateGivenHist_succ, Fin.init_snoc, Fin.snoc_last]
    exact quad_add_symm_eq hS (det ω) (sys.w ⟨n, hn⟩ ω)
  have hint1 := integrable_dotProduct_mulVec S hdet_lp
  have hint2 : Integrable (fun ω ↦ 2 * ((S *ᵥ det ω) ⬝ᵥ sys.w ⟨n, hn⟩ ω)) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (hSdet_lp i).integrable_mul (sys.hw_lp ⟨n, hn⟩ i)).const_mul 2
  have hint3 := integrable_dotProduct_mulVec S (sys.hw_lp ⟨n, hn⟩)
  have h123 := integral_add (hint1.add hint2) hint3
  have h12 := integral_add hint1 hint2
  dsimp only [Pi.add_apply] at h123 h12
  rw [hpt, h123, h12, integral_const_mul, hcross, mul_zero, add_zero, hnoise]

/-- Telescoping identity expressing an affine cost-to-go scalar recursion $s_0$ as the horizon
sum of unconditional expected noise-trace terms $\sum_{n=0}^{N-1} \mathrm{tr}(\E[S_{n+1}] R_w)$. -/
theorem scalar_zero_eq_sum_trace {ι : Type*} [Fintype ι] {N : ℕ}
    {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    (hp0 : prefixProb pSeq (Nat.zero_le N) Fin.elim0 = 1)
    (S : (n : ℕ) → (hn : n ≤ N) → (Fin n → Bool) → Matrix ι ι ℝ)
    (s : (n : ℕ) → (hn : n ≤ N) → (Fin n → Bool) → ℝ)
    (Rw : Matrix ι ι ℝ)
    (hs_term : ∀ hist, s N le_rfl hist = 0)
    (hs_step : ∀ {n : ℕ} (hn : n < N) (hist : Fin n → Bool),
      s n (le_of_lt hn) hist =
        ((condDeliverProb pSeq hn hist true •
            S (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true) +
          condDeliverProb pSeq hn hist false •
            S (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false)) * Rw).trace +
        (condDeliverProb pSeq hn hist true *
            s (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true) +
          condDeliverProb pSeq hn hist false *
            s (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false))) :
    s 0 (Nat.zero_le N) Fin.elim0 =
      ∑ n : Fin N,
        ((∑ hist : Fin (n.1 + 1) → Bool,
            prefixProb pSeq (Nat.succ_le_of_lt n.2) hist •
              S (n.1 + 1) (Nat.succ_le_of_lt n.2) hist) * Rw).trace := by
  let W : (k : ℕ) → (hk : k ≤ N) → ℝ := fun k hk ↦
    ∑ hist : Fin k → Bool, prefixProb pSeq hk hist * s k hk hist
  have hW_step : ∀ (k : ℕ) (hk : k < N),
      W k (le_of_lt hk) =
        ((∑ hist' : Fin (k + 1) → Bool,
            prefixProb pSeq (Nat.succ_le_of_lt hk) hist' •
              S (k + 1) (Nat.succ_le_of_lt hk) hist') * Rw).trace +
          W (k + 1) (Nat.succ_le_of_lt hk) := by
    intro k hk
    dsimp only [W]
    rw [Finset.sum_mul, Matrix.trace_sum,
      ← sum_bool_prefix_snoc (fun hist' ↦
        (prefixProb pSeq (Nat.succ_le_of_lt hk) hist' •
          S (k + 1) (Nat.succ_le_of_lt hk) hist' * Rw).trace),
      ← sum_bool_prefix_snoc (fun hist' ↦
        prefixProb pSeq (Nat.succ_le_of_lt hk) hist' * s (k + 1) (Nat.succ_le_of_lt hk) hist'),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    rw [hs_step hk hist, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
      Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_add,
      ← mul_assoc, ← mul_assoc,
      prefixProb_mul_condDeliverProb hp hk hist true,
      prefixProb_mul_condDeliverProb hp hk hist false,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hW_prefix : ∀ (d : ℕ) (hd : d ≤ N),
      W 0 (Nat.zero_le N) =
        (∑ i : Fin d,
          ((∑ hist' : Fin (i.1 + 1) → Bool,
              prefixProb pSeq (by omega) hist' •
                S (i.1 + 1) (by omega) hist') * Rw).trace) +
          W d hd := by
    intro d; induction d with
    | zero => intro hd; simp
    | succ d ih =>
      intro hd; rw [ih (le_of_lt hd), hW_step d hd, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  have huniv0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun h _ ↦ Subsingleton.elim h Fin.elim0⟩
  have hW0 : W 0 (Nat.zero_le N) = s 0 (Nat.zero_le N) Fin.elim0 := by
    dsimp only [W]; rw [huniv0, Finset.sum_singleton, hp0, one_mul]
  have hWN : W N le_rfl = 0 :=
    Finset.sum_eq_zero fun hist _ ↦ by simp [hs_term hist]
  rw [← hW0, hW_prefix N le_rfl, hWN, add_zero]

end DPHelpers

/-! ### History-Conditioned Bellman Value-to-Go (`\eqref{Eq:V_n}`) -/

section BellmanValueToGo

/-- Auxiliary backward recursion computing the expected remaining LQG cost from step `n`
(`d + n = N`) conditioned on packet-delivery history `hist : Fin n → Bool`, returning `0` on
zero-probability prefixes. -/
noncomputable def tailCostAux {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys) :
    (d n : ℕ) → (hn : d + n = N) → (Fin n → Bool) → ℝ
  | 0, n, hn, hist =>
      let hle : n ≤ N := by omega
      if 0 < prefixProb sys.pSeq hle hist then
        ∫ ω, stateGivenHist sys π n hle hist ω ⬝ᵥ
          (sys.Q0 *ᵥ stateGivenHist sys π n hle hist ω) ∂P
      else 0
  | d + 1, n, hn, hist =>
      let hlt : n < N := by omega
      let hle : n ≤ N := le_of_lt hlt
      if 0 < prefixProb sys.pSeq hle hist then
        let v1 := tailCostAux sys π d (n + 1) (by omega) (Fin.snoc hist true)
        let v0 := tailCostAux sys π d (n + 1) (by omega) (Fin.snoc hist false)
        (∫ ω, (stateGivenHist sys π n hle hist ω ⬝ᵥ
            (sys.Q1 *ᵥ stateGivenHist sys π n hle hist ω) +
          condDeliverProb sys.pSeq hlt hist true *
            (controlGivenHist sys π n hlt hist ω ⬝ᵥ
              (sys.Q2 *ᵥ controlGivenHist sys π n hlt hist ω))) ∂P) +
          condDeliverProb sys.pSeq hlt hist true * v1 +
          condDeliverProb sys.pSeq hlt hist false * v0
      else 0

/-- Expected remaining LQG cost-to-go from step $n \le N$ conditioned on packet-delivery
prefix `hist : Fin n → Bool` (`\eqref{Eq:V_n}`). -/
noncomputable def tailCostFrom {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) : ℝ :=
  tailCostAux sys π (N - n) n (Nat.sub_add_cancel hn) hist

/-- Terminal boundary condition for `tailCostFrom` at step $N$ on a positive-probability
delivery realization `hist`. -/
theorem tailCostFrom_terminal {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    (hist : Fin N → Bool) (hpos : 0 < prefixProb sys.pSeq le_rfl hist) :
    tailCostFrom sys π N le_rfl hist =
      ∫ ω, stateGivenHist sys π N le_rfl hist ω ⬝ᵥ
        (sys.Q0 *ᵥ stateGivenHist sys π N le_rfl hist ω) ∂P := by
  simp [tailCostFrom, tailCostAux, hpos]

/-- One-step backward Bellman decomposition of `tailCostFrom` at step $n < N$ on a
positive-probability delivery prefix `hist`. -/
theorem tailCostFrom_step {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool)
    (hpos : 0 < prefixProb sys.pSeq (le_of_lt hn) hist) :
    tailCostFrom sys π n (le_of_lt hn) hist =
      (∫ ω, (stateGivenHist sys π n (le_of_lt hn) hist ω ⬝ᵥ
          (sys.Q1 *ᵥ stateGivenHist sys π n (le_of_lt hn) hist ω) +
        condDeliverProb sys.pSeq hn hist true *
          (controlGivenHist sys π n hn hist ω ⬝ᵥ
            (sys.Q2 *ᵥ controlGivenHist sys π n hn hist ω))) ∂P) +
        condDeliverProb sys.pSeq hn hist true *
          tailCostFrom sys π (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true) +
        condDeliverProb sys.pSeq hn hist false *
          tailCostFrom sys π (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false) := by
  have hd : N - n = (N - (n + 1)) + 1 := by omega
  simp only [tailCostFrom]
  generalize_proofs h1 h2 h3
  revert h1 h2 h3
  rw [hd]
  intro _ _ _
  simp only [tailCostAux, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]

/-- Decomposition of total expected LQG cost `lqgExpectedCost sys π` as the initial
history-conditioned cost-to-go `tailCostFrom sys π 0 (Nat.zero_le N) Fin.elim0`. -/
theorem lqgExpectedCost_eq_tailCostFrom_zero {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys) :
    lqgExpectedCost sys π = tailCostFrom sys π 0 (Nat.zero_le N) Fin.elim0 := by
  classical
  let qX (Q : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (Q *ᵥ v)
  let qU (v : κ → ℝ) : ℝ := v ⬝ᵥ (sys.Q2 *ᵥ v)
  have hstate_decomp : ∀ (k : ℕ) (hk : k ≤ N) (Q : Matrix ι ι ℝ),
      (∫ ω, qX Q (closedLoopState sys π k hk ω) ∂P) =
        ∑ hist : Fin k → Bool,
          prefixProb sys.pSeq hk hist * ∫ ω, qX Q (stateGivenHist sys π k hk hist ω) ∂P := by
    intro k hk Q
    have hsum_pt : (fun ω ↦ qX Q (closedLoopState sys π k hk ω)) =
        fun ω ↦ ∑ hist : Fin k → Bool, {ω' | prefixOf hk (sys.ν ω') = hist}.indicator
          (fun ω' ↦ qX Q (stateGivenHist sys π k hk hist ω')) ω := by
      ext ω
      rw [Finset.sum_eq_single (prefixOf hk (sys.ν ω))]
      · simp [closedLoopState_eq_stateGivenHist sys π hk rfl]
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hint : ∀ hist ∈ (Finset.univ : Finset (Fin k → Bool)),
        Integrable ({ω' | prefixOf hk (sys.ν ω') = hist}.indicator
          (fun ω' ↦ qX Q (stateGivenHist sys π k hk hist ω'))) P := fun hist _ ↦ by
      by_cases hpos : 0 < prefixProb sys.pSeq hk hist
      · exact (integrable_dotProduct_mulVec Q
            (memLp_stateGivenHist_of_pos sys π k hk hist hpos)).indicator
          (measurable_prefixOf_nu sys hk (measurableSet_singleton hist))
      · exact (integrable_zero _ _ P).congr
          (indicator_ae_eq_zero_of_measure_zero
            (measure_preimage_prefixOf_eq_zero_of_not_pos sys hk hist hpos) _).symm
    rw [hsum_pt, integral_finsetSum Finset.univ hint]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    by_cases hpos : 0 < prefixProb sys.pSeq hk hist
    · exact integral_prefixOf_indicator sys hk hist
        (integrable_dotProduct_mulVec Q (memLp_stateGivenHist_of_pos sys π k hk hist hpos))
        (indepFun_stateGivenHist_quad sys π hk hist Q)
    · have hp0 : prefixProb sys.pSeq hk hist = 0 :=
        le_antisymm (not_lt.mp hpos) (prefixProb_nonneg sys.pSeq_nonneg hk hist)
      rw [hp0, zero_mul]
      exact (integral_congr_ae (indicator_ae_eq_zero_of_measure_zero
        (measure_preimage_prefixOf_eq_zero_of_not_pos sys hk hist hpos) _)).trans
        (integral_zero Ω ℝ)
  have hctrl_decomp : ∀ (n : ℕ) (hn : n < N),
      (∫ ω, (if sys.ν ω ⟨n, hn⟩ then qU (closedLoopControl sys π n hn ω) else 0) ∂P) =
        ∑ hist : Fin n → Bool,
          prefixProb sys.pSeq (le_of_lt hn) hist *
            (condDeliverProb sys.pSeq hn hist true *
              ∫ ω, qU (controlGivenHist sys π n hn hist ω) ∂P) := by
    intro n hn
    let hk := Nat.succ_le_of_lt hn
    let initBool : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun h j ↦ h j.castSucc
    have hsum_pt : (fun ω ↦ if sys.ν ω ⟨n, hn⟩ then qU (closedLoopControl sys π n hn ω) else 0) =
        fun ω ↦ ∑ hist' : Fin (n + 1) → Bool, {ω' | prefixOf hk (sys.ν ω') = hist'}.indicator
          (fun ω' ↦ if hist' (Fin.last n) then
            qU (controlGivenHist sys π n hn (initBool hist') ω') else 0) ω := by
      ext ω
      rw [Finset.sum_eq_single (prefixOf hk (sys.ν ω))]
      · have hlast : prefixOf hk (sys.ν ω) (Fin.last n) = sys.ν ω ⟨n, hn⟩ := rfl
        have hinit : initBool (prefixOf hk (sys.ν ω)) = prefixOf (le_of_lt hn) (sys.ν ω) := rfl
        simp [hlast, hinit, closedLoopControl_eq_controlGivenHist sys π hn rfl]
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hint : ∀ hist' ∈ (Finset.univ : Finset (Fin (n + 1) → Bool)),
        Integrable ({ω' | prefixOf hk (sys.ν ω') = hist'}.indicator
          (fun ω' ↦ if hist' (Fin.last n) then
            qU (controlGivenHist sys π n hn (initBool hist') ω') else 0)) P := fun hist' _ ↦ by
      by_cases hpos' : 0 < prefixProb sys.pSeq hk hist'
      · have hpos_init : 0 < prefixProb sys.pSeq (le_of_lt hn) (initBool hist') := by
          have heq : initBool hist' = Fin.init hist' := rfl
          rw [heq]
          exact prefixProb_pos_of_snoc_pos sys.pSeq_nonneg hn (Fin.init hist')
            (hist' (Fin.last n)) (by rwa [Fin.snoc_init_self hist'])
        have hb : Integrable (fun ω' ↦ if hist' (Fin.last n) then
            qU (controlGivenHist sys π n hn (initBool hist') ω') else 0) P := by
          cases hist' (Fin.last n)
          · simp
          · simpa using integrable_dotProduct_mulVec sys.Q2
              (memLp_controlGivenHist_of_pos sys π n hn (initBool hist') hpos_init)
        exact hb.indicator (measurable_prefixOf_nu sys hk (measurableSet_singleton hist'))
      · exact (integrable_zero _ _ P).congr
          (indicator_ae_eq_zero_of_measure_zero
            (measure_preimage_prefixOf_eq_zero_of_not_pos sys hk hist' hpos') _).symm
    rw [hsum_pt, integral_finsetSum Finset.univ hint, ← sum_bool_prefix_snoc]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    have hinit_snoc : initBool (Fin.snoc hist true) = hist := by ext j; simp [initBool]
    simp only [Fin.snoc_last, hinit_snoc, ↓reduceIte, Bool.false_eq_true, Set.indicator_zero,
      integral_zero, add_zero, ← mul_assoc, prefixProb_mul_condDeliverProb sys.pSeq_nonneg hn hist]
    by_cases hpos1 : 0 < prefixProb sys.pSeq hk (Fin.snoc hist true)
    · exact integral_prefixOf_indicator sys hk (Fin.snoc hist true)
        (integrable_dotProduct_mulVec sys.Q2 (memLp_controlGivenHist_of_pos sys π n hn hist
          (prefixProb_pos_of_snoc_pos sys.pSeq_nonneg hn hist true hpos1)))
        (indepFun_controlGivenHist_quad sys π hn hist sys.Q2)
    · have hp0 : prefixProb sys.pSeq hk (Fin.snoc hist true) = 0 :=
        le_antisymm (not_lt.mp hpos1) (prefixProb_nonneg sys.pSeq_nonneg hk _)
      rw [hp0, zero_mul]
      exact (integral_congr_ae (indicator_ae_eq_zero_of_measure_zero
        (measure_preimage_prefixOf_eq_zero_of_not_pos sys hk (Fin.snoc hist true) hpos1) _)).trans
        (integral_zero Ω ℝ)
  let W : (k : ℕ) → (hk : k ≤ N) → ℝ := fun k hk ↦
    ∑ hist : Fin k → Bool, prefixProb sys.pSeq hk hist * tailCostFrom sys π k hk hist
  have hW_step : ∀ (k : ℕ) (hk : k < N),
      W k (le_of_lt hk) =
        ((∫ ω, qX sys.Q1 (closedLoopState sys π k (le_of_lt hk) ω) ∂P) +
          ∫ ω, (if sys.ν ω ⟨k, hk⟩ then qU (closedLoopControl sys π k hk ω) else 0) ∂P) +
          W (k + 1) (Nat.succ_le_of_lt hk) := by
    intro k hk
    rw [hstate_decomp k (le_of_lt hk) sys.Q1, hctrl_decomp k hk]
    dsimp only [W]
    rw [← sum_bool_prefix_snoc (fun hist' ↦
        prefixProb sys.pSeq (Nat.succ_le_of_lt hk) hist' *
          tailCostFrom sys π (k + 1) (Nat.succ_le_of_lt hk) hist'),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    by_cases hpos : 0 < prefixProb sys.pSeq (le_of_lt hk) hist
    · rw [tailCostFrom_step sys π hk hist hpos,
        integral_add (integrable_dotProduct_mulVec sys.Q1
            (memLp_stateGivenHist_of_pos sys π k (le_of_lt hk) hist hpos))
          ((integrable_dotProduct_mulVec sys.Q2
            (memLp_controlGivenHist_of_pos sys π k hk hist hpos)).const_mul _),
        integral_const_mul, mul_add, mul_add, mul_add,
        ← mul_assoc _ (condDeliverProb sys.pSeq hk hist true) (tailCostFrom _ _ _ _ _),
        ← mul_assoc _ (condDeliverProb sys.pSeq hk hist false) (tailCostFrom _ _ _ _ _),
        prefixProb_mul_condDeliverProb sys.pSeq_nonneg hk hist true,
        prefixProb_mul_condDeliverProb sys.pSeq_nonneg hk hist false]
      ring
    · have hp0 : prefixProb sys.pSeq (le_of_lt hk) hist = 0 :=
        le_antisymm (not_lt.mp hpos) (prefixProb_nonneg sys.pSeq_nonneg _ _)
      rw [← prefixProb_mul_condDeliverProb sys.pSeq_nonneg hk hist true,
        ← prefixProb_mul_condDeliverProb sys.pSeq_nonneg hk hist false, hp0]
      simp
  have hW_prefix : ∀ (d : ℕ) (hd : d ≤ N),
      W 0 (Nat.zero_le N) =
        (∑ i : Fin d,
          ((∫ ω, qX sys.Q1 (closedLoopState sys π i.1 (by omega) ω) ∂P) +
            ∫ ω, (if sys.ν ω ⟨i.1, by omega⟩ then
              qU (closedLoopControl sys π i.1 (by omega) ω) else 0) ∂P)) + W d hd := by
    intro d; induction d with
    | zero => intro hd; simp
    | succ d ih =>
      intro hd; rw [ih (le_of_lt hd), hW_step d hd, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  have huniv0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun h _ ↦ Subsingleton.elim h Fin.elim0⟩
  have hW0 : W 0 (Nat.zero_le N) = tailCostFrom sys π 0 (Nat.zero_le N) Fin.elim0 := by
    dsimp only [W]; rw [huniv0, Finset.sum_singleton, sys.prefixProb_zero, one_mul]
  have hWN : W N le_rfl = ∫ ω, qX sys.Q0 (closedLoopState sys π N le_rfl ω) ∂P := by
    rw [hstate_decomp N le_rfl sys.Q0]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    by_cases hpos : 0 < prefixProb sys.pSeq le_rfl hist
    · rw [tailCostFrom_terminal sys π hist hpos]
    · have hp0 : prefixProb sys.pSeq le_rfl hist = 0 :=
        le_antisymm (not_lt.mp hpos) (prefixProb_nonneg sys.pSeq_nonneg _ _)
      simp [hp0]
  have hint_term := integrable_dotProduct_mulVec sys.Q0 (memLp_closedLoopState sys π N le_rfl)
  have hint_s1 : ∀ n : Fin N, Integrable (fun ω ↦ qX sys.Q1
      (closedLoopState sys π n.1 (le_of_lt n.2) ω)) P := fun n ↦
    integrable_dotProduct_mulVec sys.Q1 (memLp_closedLoopState sys π n.1 (le_of_lt n.2))
  have hint_s2 : ∀ n : Fin N, Integrable (fun ω ↦ if sys.ν ω n then
      qU (closedLoopControl sys π n.1 n.2 ω) else 0) P := fun n ↦ by
    have heq : (fun ω ↦ if sys.ν ω n then qU (closedLoopControl sys π n.1 n.2 ω) else 0) =
        {ω | sys.ν ω n = true}.indicator (fun ω ↦ qU (closedLoopControl sys π n.1 n.2 ω)) := by
      ext ω; by_cases hb : sys.ν ω n <;> simp [hb]
    rw [heq]
    exact (integrable_dotProduct_mulVec sys.Q2 (memLp_closedLoopControl sys π n.1 n.2)).indicator
      (((measurable_pi_apply n).comp sys.hν_meas) (measurableSet_singleton true))
  have hint_stage : ∀ n ∈ (Finset.univ : Finset (Fin N)), Integrable (fun ω ↦
      qX sys.Q1 (closedLoopState sys π n.1 (le_of_lt n.2) ω) +
      if sys.ν ω n then qU (closedLoopControl sys π n.1 n.2 ω) else 0) P :=
    fun n _ ↦ (hint_s1 n).add (hint_s2 n)
  rw [lqgExpectedCost_def, integral_add hint_term (integrable_finsetSum Finset.univ hint_stage),
    integral_finsetSum Finset.univ hint_stage, ← hW0, hW_prefix N le_rfl, hWN, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ integral_add (hint_s1 n) (hint_s2 n)

end BellmanValueToGo

/-! ### Stochastic DP Optimality of FPD (`Theorem 4.1` / `\label{Thm:fpd}`) -/

section FPDOptimalityTheorems

/-- Exact initial-value representation of `fpdOptimalCost` (`\eqref{Eq:LQGCriterion2}`):
$J^* = \mathrm{tr}(S_0 R_0) + s_0$. -/
theorem fpdOptimalCost_eq_trace_init {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    fpdOptimalCost sys.A sys.B sys.Rw sys.R0 sys.Q0 sys.Q1 sys.Q2 sys.pSeq =
      (fpdCostMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq 0
          (Nat.zero_le N) Fin.elim0 * sys.R0).trace +
        fpdCostScalar sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq 0
          (Nat.zero_le N) Fin.elim0 := by
  rw [fpdOptimalCost_def]
  congr 1
  symm
  exact scalar_zero_eq_sum_trace (N := N) sys.pSeq_nonneg sys.prefixProb_zero
    (fpdCostMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq)
    (fpdCostScalar sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq)
    sys.Rw
    (fpdCostScalar_terminal sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq)
    (fun hn hist ↦ fpdCostScalar_step sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq hn hist)

private lemma tailCostFrom_fpd_bound_and_eq {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    (∀ (π : CausalControlPolicy Ω ι κ P sys) (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool),
      0 < prefixProb sys.pSeq hn hist →
      (fpdCostMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq n hn hist *
          vecSecondMoment P (stateGivenHist sys π n hn hist)).trace +
        fpdCostScalar sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq n hn hist ≤
        tailCostFrom sys π n hn hist) ∧
    (∀ (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool),
      0 < prefixProb sys.pSeq hn hist →
      tailCostFrom sys (fpdPolicy sys) n hn hist =
        (fpdCostMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq n hn hist *
            vecSecondMoment P (stateGivenHist sys (fpdPolicy sys) n hn hist)).trace +
          fpdCostScalar sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq n hn hist) := by
  let M := fpdCostMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq
  let sc := fpdCostScalar sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq
  have hQ0s : sys.Q0.IsSymm := sys.hQ0.isHermitian.isSymm
  have hQ1s : sys.Q1.IsSymm := sys.hQ1.isHermitian.isSymm
  have hQ2s : sys.Q2.IsSymm := sys.hQ2.posSemidef.isHermitian.isSymm
  suffices h : ∀ (d n : ℕ) (hn : n ≤ N) (hdn : d + n = N) (hist : Fin n → Bool),
      0 < prefixProb sys.pSeq hn hist →
      (∀ π : CausalControlPolicy Ω ι κ P sys,
        (M n hn hist * vecSecondMoment P (stateGivenHist sys π n hn hist)).trace + sc n hn hist ≤
          tailCostFrom sys π n hn hist) ∧
      (tailCostFrom sys (fpdPolicy sys) n hn hist =
        (M n hn hist * vecSecondMoment P (stateGivenHist sys (fpdPolicy sys) n hn hist)).trace +
          sc n hn hist) from
    ⟨fun π n hn hist hpos ↦ (h (N - n) n hn (Nat.sub_add_cancel hn) hist hpos).1 π,
     fun n hn hist hpos ↦ (h (N - n) n hn (Nat.sub_add_cancel hn) hist hpos).2⟩
  intro d; induction d with
  | zero =>
    intro n hn hdn hist hpos
    have hnN : n = N := by omega
    revert hn hist hpos; cases hnN; intro _ hist hpos
    constructor
    · intro π
      dsimp only [M, sc]
      rw [fpdCostMatrix_terminal, fpdCostScalar_terminal, tailCostFrom_terminal sys π hist hpos,
        add_zero, ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment sys.Q0
          (memLp_stateGivenHist_of_pos sys π N le_rfl hist hpos)]
    · dsimp only [M, sc]
      rw [fpdCostMatrix_terminal, fpdCostScalar_terminal,
        tailCostFrom_terminal sys (fpdPolicy sys) hist hpos, add_zero,
        ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment sys.Q0
          (memLp_stateGivenHist_of_pos sys (fpdPolicy sys) N le_rfl hist hpos)]
  | succ d ih =>
    intro n hn hdn hist hpos
    have hlt : n < N := by omega
    let hk' := Nat.succ_le_of_lt hlt
    set p1 := condDeliverProb sys.pSeq hlt hist true
    set p0 := condDeliverProb sys.pSeq hlt hist false
    set S1 := M (n + 1) hk' (Fin.snoc hist true)
    set S0 := M (n + 1) hk' (Fin.snoc hist false)
    set s1 := sc (n + 1) hk' (Fin.snoc hist true)
    set s0 := sc (n + 1) hk' (Fin.snoc hist false)
    set Sn := M n (le_of_lt hlt) hist
    set sn := sc n (le_of_lt hlt) hist
    let L := fpdGain sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq hlt hist
    let H := Matrix.lqrControlHessian sys.B sys.Q2 S1
    have hS1_symm := isSymm_fpdCostMatrix sys.A sys.B sys.Rw hQ0s hQ1s hQ2s sys.pSeq
      (n + 1) hk' (Fin.snoc hist true)
    have hS0_symm := isSymm_fpdCostMatrix sys.A sys.B sys.Rw hQ0s hQ1s hQ2s sys.pSeq
      (n + 1) hk' (Fin.snoc hist false)
    have hp1_nn := condDeliverProb_nonneg sys.pSeq_nonneg hlt hist true
    let xπ (π : CausalControlPolicy Ω ι κ P sys) := stateGivenHist sys π n (le_of_lt hlt) hist
    let uπ (π : CausalControlPolicy Ω ι κ P sys) := controlGivenHist sys π n hlt hist
    let x1π (π : CausalControlPolicy Ω ι κ P sys) (b : Bool) :=
      stateGivenHist sys π (n + 1) hk' (Fin.snoc hist b)
    have hstep_id : ∀ (π : CausalControlPolicy Ω ι κ P sys),
        (∫ ω, (xπ π ω ⬝ᵥ (sys.Q1 *ᵥ xπ π ω) + p1 * (uπ π ω ⬝ᵥ (sys.Q2 *ᵥ uπ π ω))) ∂P) +
        p1 * ((S1 * vecSecondMoment P (x1π π true)).trace + s1) +
        p0 * ((S0 * vecSecondMoment P (x1π π false)).trace + s0) =
        (Sn * vecSecondMoment P (xπ π)).trace + sn +
          p1 * ∫ ω, (uπ π ω + L *ᵥ xπ π ω) ⬝ᵥ (H *ᵥ (uπ π ω + L *ᵥ xπ π ω)) ∂P := by
      intro π
      have hx_lp := memLp_stateGivenHist_of_pos sys π n (le_of_lt hlt) hist hpos
      have hu_lp := memLp_controlGivenHist_of_pos sys π n hlt hist hpos
      have hx1_lp := memLp_stateGivenHist_snoc_of_pos sys π hlt hist hpos true
      have hx0_lp := memLp_stateGivenHist_snoc_of_pos sys π hlt hist hpos false
      rw [← ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment S1 hx1_lp,
        ← ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment S0 hx0_lp,
        integral_stateGivenHist_succ_quad sys π hlt hist true hpos hS1_symm,
        integral_stateGivenHist_succ_quad sys π hlt hist false hpos hS0_symm]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      let trc := (fpdCondExpMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq hlt hist *
        sys.Rw).trace
      have htr_exp : trc = p1 * (S1 * sys.Rw).trace + p0 * (S0 * sys.Rw).trace := by
        dsimp only [trc]
        rw [fpdCondExpMatrix_def, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      have hq1 := integrable_dotProduct_mulVec sys.Q1 hx_lp
      have hq2 := integrable_dotProduct_mulVec sys.Q2 hu_lp
      have hi1 : Integrable (fun ω ↦
          (sys.A *ᵥ xπ π ω + sys.B *ᵥ uπ π ω) ⬝ᵥ (S1 *ᵥ (sys.A *ᵥ xπ π ω + sys.B *ᵥ uπ π ω))) P :=
        integrable_dotProduct_mulVec S1 fun i ↦
          (memLp_mulVec sys.A hx_lp i).add (memLp_mulVec sys.B hu_lp i)
      have hi0 := integrable_dotProduct_mulVec S0 (memLp_mulVec sys.A hx_lp)
      have hSn := integrable_dotProduct_mulVec Sn hx_lp
      have hpen : Integrable (fun ω ↦ (uπ π ω + L *ᵥ xπ π ω) ⬝ᵥ (H *ᵥ (uπ π ω + L *ᵥ xπ π ω))) P :=
        integrable_dotProduct_mulVec H fun j ↦ (hu_lp j).add (memLp_mulVec L hx_lp j)
      have hfun :
          (fun ω ↦ xπ π ω ⬝ᵥ (sys.Q1 *ᵥ xπ π ω) +
            p1 * (uπ π ω ⬝ᵥ (sys.Q2 *ᵥ uπ π ω) +
              (sys.A *ᵥ xπ π ω + sys.B *ᵥ uπ π ω) ⬝ᵥ (S1 *ᵥ (sys.A *ᵥ xπ π ω + sys.B *ᵥ uπ π ω))
                + s1) +
            p0 * ((sys.A *ᵥ xπ π ω) ⬝ᵥ (S0 *ᵥ (sys.A *ᵥ xπ π ω)) + s0) + trc) =
          fun ω ↦ xπ π ω ⬝ᵥ (Sn *ᵥ xπ π ω) + sn +
            p1 * ((uπ π ω + L *ᵥ xπ π ω) ⬝ᵥ (H *ᵥ (uπ π ω + L *ᵥ xπ π ω))) :=
        funext fun ω ↦ fpd_bellman_step_completion_of_squares sys.A sys.B sys.Rw sys.hQ0 sys.hQ1
          sys.hQ2 sys.pSeq_nonneg hlt hist hpos (xπ π ω) (uπ π ω)
      have hint_eq := congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) hfun
      have hL1 := integral_add hq1 (hq2.const_mul p1)
      have hs1 := ((hq2.add hi1).add (integrable_const s1)).const_mul p1
      have hs0 := (hi0.add (integrable_const s0)).const_mul p0
      have hA1 := integral_add ((hq1.add hs1).add hs0) (integrable_const trc)
      have hA2 := integral_add (hq1.add hs1) hs0
      have hA3 := integral_add hq1 hs1
      have hA4 := integral_add (hq2.add hi1) (integrable_const s1)
      have hA5 := integral_add hq2 hi1
      have hA6 := integral_add hi0 (integrable_const s0)
      have hR1 := integral_add (hSn.add (integrable_const sn)) (hpen.const_mul p1)
      have hR2 := integral_add hSn (integrable_const sn)
      dsimp only [Pi.add_apply] at hL1 hA1 hA2 hA3 hA4 hA5 hA6 hR1 hR2
      rw [hA1, hA2, hA3, integral_const_mul, integral_const_mul, hA4, hA5, hA6, hR1, hR2,
        integral_const_mul, integral_const, integral_const, integral_const, integral_const,
        probReal_univ, htr_exp,
        ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment Sn hx_lp] at hint_eq
      simp only [one_smul] at hint_eq
      rw [hL1, integral_const_mul]
      linarith
    have hchild_le : ∀ (b : Bool) (π : CausalControlPolicy Ω ι κ P sys),
        condDeliverProb sys.pSeq hlt hist b *
          ((M (n + 1) hk' (Fin.snoc hist b) * vecSecondMoment P (x1π π b)).trace +
            sc (n + 1) hk' (Fin.snoc hist b)) ≤
        condDeliverProb sys.pSeq hlt hist b *
          tailCostFrom sys π (n + 1) hk' (Fin.snoc hist b) := fun b π ↦ by
      by_cases hposb : 0 < prefixProb sys.pSeq hk' (Fin.snoc hist b)
      · exact mul_le_mul_of_nonneg_left
          ((ih (n + 1) hk' (by omega) (Fin.snoc hist b) hposb).1 π)
          (condDeliverProb_nonneg sys.pSeq_nonneg hlt hist b)
      · simp [condDeliverProb_eq_zero_of_snoc_not_pos sys.pSeq_nonneg hlt hist b hposb]
    have hchild_eq : ∀ b : Bool,
        condDeliverProb sys.pSeq hlt hist b *
          tailCostFrom sys (fpdPolicy sys) (n + 1) hk' (Fin.snoc hist b) =
        condDeliverProb sys.pSeq hlt hist b *
          ((M (n + 1) hk' (Fin.snoc hist b) * vecSecondMoment P (x1π (fpdPolicy sys) b)).trace +
            sc (n + 1) hk' (Fin.snoc hist b)) := fun b ↦ by
      by_cases hposb : 0 < prefixProb sys.pSeq hk' (Fin.snoc hist b)
      · rw [(ih (n + 1) hk' (by omega) (Fin.snoc hist b) hposb).2]
      · simp [condDeliverProb_eq_zero_of_snoc_not_pos sys.pSeq_nonneg hlt hist b hposb]
    constructor
    · intro π
      rw [tailCostFrom_step sys π hlt hist hpos]
      have hpen_nn : 0 ≤ p1 * ∫ ω, (uπ π ω + L *ᵥ xπ π ω) ⬝ᵥ (H *ᵥ (uπ π ω + L *ᵥ xπ π ω)) ∂P := by
        refine mul_nonneg hp1_nn (integral_nonneg fun ω ↦ ?_)
        have hH := posDef_fpdControlHessian sys.A sys.B sys.Rw sys.hQ0 sys.hQ1 sys.hQ2
          sys.pSeq_nonneg hlt hist
        simpa only [Pi.zero_apply, star_trivial] using
          hH.posSemidef.dotProduct_mulVec_nonneg (uπ π ω + L *ᵥ xπ π ω)
      linarith [hchild_le true π, hchild_le false π, hstep_id π, hpen_nn]
    · rw [tailCostFrom_step sys (fpdPolicy sys) hlt hist hpos, hchild_eq true, hchild_eq false,
        hstep_id (fpdPolicy sys)]
      have hzero_u : ∀ ω, uπ (fpdPolicy sys) ω + L *ᵥ xπ (fpdPolicy sys) ω = 0 := fun ω ↦ by
        dsimp only [uπ, xπ]
        rw [fpdPolicy_def, controlGivenHist_linearGainPolicy, neg_add_cancel]
      simp [hzero_u, xπ]

/-- **Exact minimum finite-horizon LQG cost (`\eqref{Eq:LQGCriterion2}`)**: the FPD optimal
causal policy `fpdPolicy sys` achieves `fpdOptimalCost`. -/
theorem lqgExpectedCost_fpdPolicy_eq {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    lqgExpectedCost sys (fpdPolicy sys) =
      fpdOptimalCost sys.A sys.B sys.Rw sys.R0 sys.Q0 sys.Q1 sys.Q2 sys.pSeq := by
  have hpos0 : 0 < prefixProb sys.pSeq (Nat.zero_le N) Fin.elim0 := by
    rw [sys.prefixProb_zero]; exact zero_lt_one
  rw [lqgExpectedCost_eq_tailCostFrom_zero sys (fpdPolicy sys),
    (tailCostFrom_fpd_bound_and_eq sys).2 0 (Nat.zero_le N) Fin.elim0 hpos0,
    fpdOptimalCost_eq_trace_init sys]
  have hx0 : stateGivenHist sys (fpdPolicy sys) 0 (Nat.zero_le N) Fin.elim0 = sys.x0 := rfl
  rw [hx0, sys.hx0_cov]

/-- **Theorem 4.1 (`\label{Thm:fpd}`, lower bound)**: `fpdOptimalCost` is a universal lower
bound on the expected LQG cost `lqgExpectedCost sys π` of every causal control policy `π`
adapted to $\mathcal{I}_n^{\mathcal{C}}$. -/
theorem fpdOptimalCost_le_lqgExpectedCost {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys) :
    fpdOptimalCost sys.A sys.B sys.Rw sys.R0 sys.Q0 sys.Q1 sys.Q2 sys.pSeq ≤
      lqgExpectedCost sys π := by
  have hpos0 : 0 < prefixProb sys.pSeq (Nat.zero_le N) Fin.elim0 := by
    rw [sys.prefixProb_zero]; exact zero_lt_one
  rw [lqgExpectedCost_eq_tailCostFrom_zero sys π, fpdOptimalCost_eq_trace_init sys]
  have hx0 : stateGivenHist sys π 0 (Nat.zero_le N) Fin.elim0 = sys.x0 := rfl
  have hle := (tailCostFrom_fpd_bound_and_eq sys).1 π 0 (Nat.zero_le N) Fin.elim0 hpos0
  rwa [hx0, sys.hx0_cov] at hle

/-- **Theorem 4.1 (`\label{Thm:fpd}`, global optimality)**: the FPD causal control policy
`fpdPolicy sys` minimizes `lqgExpectedCost sys π` over all causal control policies `π`. -/
theorem lqgExpectedCost_fpdPolicy_le {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (π : CausalControlPolicy Ω ι κ P sys) :
    lqgExpectedCost sys (fpdPolicy sys) ≤ lqgExpectedCost sys π := by
  rw [lqgExpectedCost_fpdPolicy_eq sys]
  exact fpdOptimalCost_le_lqgExpectedCost sys π

end FPDOptimalityTheorems

end Papers.arxiv_1103_5405
