module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hwee Kuan Lee, "A Finite State Model for
   Time Travel", arXiv:1101.1927 (v1), https://arxiv.org/abs/1101.1927. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1101_1927.Defs
public import Papers.arxiv_1101_1927.ModelNormalization

/-!
# Grandfather Paradox in the Three-State Time-Travel Model

Formalizes the three-state grandfather paradox (Eqs. (13)–(15)), the exhaustive four-case
classification proving death at future time `k` with probability `1` (Eqs. (28)–(32)),
non-vacuity of all four cases, and the imperfect-kill and resurrection resolutions from Hwee
Kuan Lee, *A Finite State Model for Time Travel* (`arXiv:1101.1927v1`, Section II.E and
Appendix B / Section V), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1101_1927.threeStateKillMatrix`: the three-state killing matrix `S` (Eq. (14)).
- `Papers.arxiv_1101_1927.threeState_grandfather_tv_iff`: explicit consistency system
  (Eq. (15)).
- `Papers.arxiv_1101_1927.threeState_grandfather_case1`,
  `Papers.arxiv_1101_1927.threeState_grandfather_case2`,
  `Papers.arxiv_1101_1927.threeState_grandfather_case3`,
  `Papers.arxiv_1101_1927.threeState_grandfather_case4`: the four exhaustive cases.
- `Papers.arxiv_1101_1927.threeState_grandfather_sum_NV_eq_one`,
  `Papers.arxiv_1101_1927.threeState_grandfather_dead_prob_one`: universal certainty of death
  at `t = k` across all four cases (Eq. (30)).
- `Papers.arxiv_1101_1927.threeState_grandfather_imperfect_kill_witness`,
  `Papers.arxiv_1101_1927.threeState_grandfather_resurrection_witness`: concrete resolutions
  when `S ≠ threeStateKillMatrix` or resurrection is allowed.

## Source correspondence

- `9.tex`, Section II.E (Eqs. (13)–(15), four cases, and
  resolutions) and Appendix B (Section V, Eqs. (28)–(32)).
-/

public section

namespace Papers.arxiv_1101_1927

open Matrix ProbabilityTheory

section ThreeStateKillingMatrix

/-- Three-state killing matrix `S` (Eq. (14), Section II.E): sends every previous state
`(0 = dead, 1 = sick, 2 = healthy)` to the dead state `0` with probability `1`. -/
def threeStateKillMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r _ ↦ if r = 0 then 1 else 0

theorem threeStateKillMatrix_def :
    threeStateKillMatrix = Matrix.of fun r _ ↦ if r = 0 then 1 else 0 := by rfl

@[simp]
theorem threeStateKillMatrix_apply (r c : Fin 3) :
    threeStateKillMatrix r c = if r = 0 then 1 else 0 := by rfl

/-- The three-state killing matrix `threeStateKillMatrix` is column-stochastic. -/
theorem threeStateKillMatrix_mem_colStochastic :
    threeStateKillMatrix ∈ colStochastic ℝ (Fin 3) := by
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
  · simp only [threeStateKillMatrix_apply]
    split_ifs <;> norm_num
  · simp

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  omega

/-- Three-state grandfather consistency equations (Eq. (15), Section II.E): under column
normalization, no resurrection in `V` (`V 1 0 = 0`, `V 2 0 = 0`), and `N 1 0 = N 2 0 = 0`,
`SatisfiesTV T_hat V` holds iff the two equations in `a₁, a₂, b₁, b₂, α₀, β₀` hold. -/
theorem threeState_grandfather_tv_iff {V N : Matrix (Fin 3) (Fin 3) ℝ}
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hVcol : ∀ c : Fin 3, ∑ r : Fin 3, V r c = 1)
    (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hNcol : ∀ c : Fin 3, ∑ r : Fin 3, N r c = 1)
    (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b) :
    SatisfiesTV T_hat V ↔
      N 1 1 * (1 - V 0 1) + N 2 1 * (1 - V 0 2) = 0 ∧
        N 1 2 * (1 - V 0 1) + N 2 2 * (1 - V 0 2) = 0 := by
  have hScol : ∀ b : Fin 3, ∑ a : Fin 3, threeStateKillMatrix a b = 1 :=
    sum_col_of_mem_colStochastic threeStateKillMatrix_mem_colStochastic
  have hv00 : V 0 0 = 1 := by
    have h0 := hVcol 0
    rw [Fin.sum_univ_three, hV10, hV20] at h0
    linarith
  rw [threeState_tv_iff hN0 hS1 hS2 hNcol hScol hVcol]
  have hs0 : (N 1 0 - threeStateKillMatrix 1 0) * (V 0 1 - V 0 0) +
      (N 2 0 - threeStateKillMatrix 2 0) * (V 0 2 - V 0 0) = 0 := by
    simp [hN10, hN20]
  have hid1 : (N 1 1 - threeStateKillMatrix 1 1) * (V 0 1 - V 0 0) +
      (N 2 1 - threeStateKillMatrix 2 1) * (V 0 2 - V 0 0) =
      -(N 1 1 * (1 - V 0 1) + N 2 1 * (1 - V 0 2)) := by
    simp only [threeStateKillMatrix_apply, hv00]
    norm_num
    ring
  have hid2 : (N 1 2 - threeStateKillMatrix 1 2) * (V 0 1 - V 0 0) +
      (N 2 2 - threeStateKillMatrix 2 2) * (V 0 2 - V 0 0) =
      -(N 1 2 * (1 - V 0 1) + N 2 2 * (1 - V 0 2)) := by
    simp only [threeStateKillMatrix_apply, hv00]
    norm_num
    ring
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    rw [hid1] at h1
    rw [hid2] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ sPrev
    rcases fin3_cases sPrev with rfl | rfl | rfl
    · exact hs0
    · rw [hid1]; linarith
    · rw [hid2]; linarith

/-- Specialization of `threeState_grandfather_tv_iff` to column-stochastic `V` and `N`. -/
theorem threeState_grandfather_tv_iff_of_colStochastic {V N : Matrix (Fin 3) (Fin 3) ℝ}
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hV : V ∈ colStochastic ℝ (Fin 3)) (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b) :
    SatisfiesTV T_hat V ↔
      N 1 1 * (1 - V 0 1) + N 2 1 * (1 - V 0 2) = 0 ∧
        N 1 2 * (1 - V 0 1) + N 2 2 * (1 - V 0 2) = 0 :=
  threeState_grandfather_tv_iff (sum_col_of_mem_colStochastic hV) hV10 hV20
    (sum_col_of_mem_colStochastic hN) hN10 hN20 hN0 hS1 hS2

end ThreeStateKillingMatrix

section FourExhaustiveCases

private theorem col0_top_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ colStochastic ℝ (Fin 3)) (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) :
    M 0 0 = 1 := by
  have hsum := sum_col_of_mem_colStochastic hM 0
  rw [Fin.sum_univ_three, h10, h20] at hsum
  linarith

private theorem col_lower_eq_zero_of_top_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ colStochastic ℝ (Fin 3)) {c : Fin 3} (h0c : M 0 c = 1) :
    M 1 c = 0 ∧ M 2 c = 0 := by
  have hsum := sum_col_of_mem_colStochastic hM c
  rw [Fin.sum_univ_three, h0c] at hsum
  have h1c : 0 ≤ M 1 c := nonneg_of_mem_colStochastic hM
  have h2c : 0 ≤ M 2 c := nonneg_of_mem_colStochastic hM
  exact ⟨by linarith, by linarith⟩

private theorem eq_zero_of_nonneg_mul_add {x y a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hsum : x * a + y * b = 0) : x = 0 ∧ y = 0 := by
  have hxa : 0 ≤ x * a := mul_nonneg hx ha.le
  have hyb : 0 ≤ y * b := mul_nonneg hy hb.le
  have hx0 : x * a = 0 := by linarith
  have hy0 : y * b = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hx0).resolve_right ha.ne', (mul_eq_zero.mp hy0).resolve_right hb.ne'⟩

/-- Case 1 (Section II.E): when `V 0 1 = 1` and `V 0 2 = 1`, `V` equals `threeStateKillMatrix`
and `∑ sCurr, N sCurr sPrev * V 0 sCurr = 1` for every `sPrev`. -/
theorem threeState_grandfather_case1 {V N : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ colStochastic ℝ (Fin 3)) (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3))
    (hV01 : V 0 1 = 1) (hV02 : V 0 2 = 1) :
    V = threeStateKillMatrix ∧
      ∀ sPrev : Fin 3, ∑ sCurr : Fin 3, N sCurr sPrev * V 0 sCurr = 1 := by
  have hv00 : V 0 0 = 1 := col0_top_eq_one hV hV10 hV20
  obtain ⟨hv11, hv21⟩ := col_lower_eq_zero_of_top_one hV hV01
  obtain ⟨hv12, hv22⟩ := col_lower_eq_zero_of_top_one hV hV02
  refine ⟨?_, fun sPrev ↦ ?_⟩
  · ext r c
    rcases fin3_cases r with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;>
      simp [hv00, hV10, hV20, hV01, hv11, hv21, hV02, hv12, hv22]
  · rw [Fin.sum_univ_three, hv00, hV01, hV02]
    have hNsum := sum_col_of_mem_colStochastic hN sPrev
    rw [Fin.sum_univ_three] at hNsum
    linarith

/-- Case 1 automatically satisfies `SatisfiesTV T_hat V`. -/
theorem threeState_grandfather_case1_satisfiesTV {V N : Matrix (Fin 3) (Fin 3) ℝ}
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hVcol : ∀ c : Fin 3, ∑ r : Fin 3, V r c = 1)
    (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hNcol : ∀ c : Fin 3, ∑ r : Fin 3, N r c = 1)
    (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b)
    (hV01 : V 0 1 = 1) (hV02 : V 0 2 = 1) :
    SatisfiesTV T_hat V := by
  rw [threeState_grandfather_tv_iff hVcol hV10 hV20 hNcol hN10 hN20 hN0 hS1 hS2, hV01, hV02]
  norm_num

/-- Case 2 (Section II.E and Appendix B / Section V.A, Eqs. (28)–(30)): when `V 0 1 = 1` and
`V 0 2 < 1`, `N 2 1 = N 2 2 = 0`, `V 1 1 = V 2 1 = 0`, and
`∑ sCurr, N sCurr sPrev * V 0 sCurr = 1` for every `sPrev`. -/
theorem threeState_grandfather_case2 {V N : Matrix (Fin 3) (Fin 3) ℝ}
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hV : V ∈ colStochastic ℝ (Fin 3)) (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b)
    (hTV : SatisfiesTV T_hat V)
    (hV01 : V 0 1 = 1) (hV02 : V 0 2 < 1) :
    N 2 1 = 0 ∧ N 2 2 = 0 ∧ V 1 1 = 0 ∧ V 2 1 = 0 ∧
      ∀ sPrev : Fin 3, ∑ sCurr : Fin 3, N sCurr sPrev * V 0 sCurr = 1 := by
  obtain ⟨hg1, hg2⟩ :=
    (threeState_grandfather_tv_iff_of_colStochastic hV hV10 hV20 hN hN10 hN20 hN0 hS1 hS2).mp hTV
  have hsub : 1 - V 0 2 ≠ 0 := by linarith
  rw [hV01, sub_self, mul_zero, zero_add, mul_eq_zero] at hg1 hg2
  have hn21 : N 2 1 = 0 := hg1.resolve_right hsub
  have hn22 : N 2 2 = 0 := hg2.resolve_right hsub
  obtain ⟨hv11, hv21⟩ := col_lower_eq_zero_of_top_one hV hV01
  have hv00 : V 0 0 = 1 := col0_top_eq_one hV hV10 hV20
  refine ⟨hn21, hn22, hv11, hv21, fun sPrev ↦ ?_⟩
  have hNsum := sum_col_of_mem_colStochastic hN sPrev
  rcases fin3_cases sPrev with rfl | rfl | rfl <;>
    rw [Fin.sum_univ_three] at hNsum <;>
    rw [Fin.sum_univ_three, hv00, hV01]
  · rw [hN10, hN20] at hNsum ⊢; linarith
  · rw [hn21] at hNsum ⊢; linarith
  · rw [hn22] at hNsum ⊢; linarith

/-- Case 3 (Section II.E and Appendix B / Section V.B, Eqs. (30)–(32)): when `V 0 1 < 1` and
`V 0 2 = 1`, `N 1 1 = N 1 2 = 0`, `V 1 2 = V 2 2 = 0`, and
`∑ sCurr, N sCurr sPrev * V 0 sCurr = 1` for every `sPrev`. -/
theorem threeState_grandfather_case3 {V N : Matrix (Fin 3) (Fin 3) ℝ}
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hV : V ∈ colStochastic ℝ (Fin 3)) (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b)
    (hTV : SatisfiesTV T_hat V)
    (hV01 : V 0 1 < 1) (hV02 : V 0 2 = 1) :
    N 1 1 = 0 ∧ N 1 2 = 0 ∧ V 1 2 = 0 ∧ V 2 2 = 0 ∧
      ∀ sPrev : Fin 3, ∑ sCurr : Fin 3, N sCurr sPrev * V 0 sCurr = 1 := by
  obtain ⟨hg1, hg2⟩ :=
    (threeState_grandfather_tv_iff_of_colStochastic hV hV10 hV20 hN hN10 hN20 hN0 hS1 hS2).mp hTV
  have hsub : 1 - V 0 1 ≠ 0 := by linarith
  rw [hV02, sub_self, mul_zero, add_zero, mul_eq_zero] at hg1 hg2
  have hn11 : N 1 1 = 0 := hg1.resolve_right hsub
  have hn12 : N 1 2 = 0 := hg2.resolve_right hsub
  obtain ⟨hv12, hv22⟩ := col_lower_eq_zero_of_top_one hV hV02
  have hv00 : V 0 0 = 1 := col0_top_eq_one hV hV10 hV20
  refine ⟨hn11, hn12, hv12, hv22, fun sPrev ↦ ?_⟩
  have hNsum := sum_col_of_mem_colStochastic hN sPrev
  rcases fin3_cases sPrev with rfl | rfl | rfl <;>
    rw [Fin.sum_univ_three] at hNsum <;>
    rw [Fin.sum_univ_three, hv00, hV02]
  · rw [hN10, hN20] at hNsum ⊢; linarith
  · rw [hn11] at hNsum ⊢; linarith
  · rw [hn12] at hNsum ⊢; linarith

/-- Case 4 (Section II.E): when `V 0 1 < 1` and `V 0 2 < 1`, `N 1 1 = N 2 1 = N 1 2 = N 2 2 = 0`,
`N = threeStateKillMatrix`, and `∑ sCurr, N sCurr sPrev * V 0 sCurr = 1` for every `sPrev`. -/
theorem threeState_grandfather_case4 {V N : Matrix (Fin 3) (Fin 3) ℝ}
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hV : V ∈ colStochastic ℝ (Fin 3)) (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b)
    (hTV : SatisfiesTV T_hat V)
    (hV01 : V 0 1 < 1) (hV02 : V 0 2 < 1) :
    N 1 1 = 0 ∧ N 2 1 = 0 ∧ N 1 2 = 0 ∧ N 2 2 = 0 ∧ N = threeStateKillMatrix ∧
      ∀ sPrev : Fin 3, ∑ sCurr : Fin 3, N sCurr sPrev * V 0 sCurr = 1 := by
  obtain ⟨hg1, hg2⟩ :=
    (threeState_grandfather_tv_iff_of_colStochastic hV hV10 hV20 hN hN10 hN20 hN0 hS1 hS2).mp hTV
  have hsub1 : 0 < 1 - V 0 1 := by linarith
  have hsub2 : 0 < 1 - V 0 2 := by linarith
  obtain ⟨hn11, hn21⟩ := eq_zero_of_nonneg_mul_add
    (nonneg_of_mem_colStochastic hN) (nonneg_of_mem_colStochastic hN) hsub1 hsub2 hg1
  obtain ⟨hn12, hn22⟩ := eq_zero_of_nonneg_mul_add
    (nonneg_of_mem_colStochastic hN) (nonneg_of_mem_colStochastic hN) hsub1 hsub2 hg2
  have hn00 : N 0 0 = 1 := col0_top_eq_one hN hN10 hN20
  have hn01 : N 0 1 = 1 := by
    have hsum := sum_col_of_mem_colStochastic hN 1
    rw [Fin.sum_univ_three, hn11, hn21] at hsum
    linarith
  have hn02 : N 0 2 = 1 := by
    have hsum := sum_col_of_mem_colStochastic hN 2
    rw [Fin.sum_univ_three, hn12, hn22] at hsum
    linarith
  have hNeq : N = threeStateKillMatrix := by
    ext r c
    rcases fin3_cases r with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;>
      simp [hn00, hN10, hN20, hn01, hn11, hn21, hn02, hn12, hn22]
  have hv00 : V 0 0 = 1 := col0_top_eq_one hV hV10 hV20
  refine ⟨hn11, hn21, hn12, hn22, hNeq, fun sPrev ↦ ?_⟩
  rw [Fin.sum_univ_three, hNeq]
  simp [hv00]

/-- Unconditional combination of Cases 1–4 (Section II.E and Appendix B): under no resurrection
in `V` and `N 1 0 = N 2 0 = 0`, `SatisfiesTV T_hat V` forces
`∑ sCurr, N sCurr sPrev * V 0 sCurr = 1` for every `sPrev`. -/
theorem threeState_grandfather_sum_NV_eq_one {V N : Matrix (Fin 3) (Fin 3) ℝ}
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hV : V ∈ colStochastic ℝ (Fin 3)) (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b)
    (hTV : SatisfiesTV T_hat V) :
    ∀ sPrev : Fin 3, ∑ sCurr : Fin 3, N sCurr sPrev * V 0 sCurr = 1 := by
  have hv01_le : V 0 1 ≤ 1 := le_one_of_mem_colStochastic hV
  have hv02_le : V 0 2 ≤ 1 := le_one_of_mem_colStochastic hV
  rcases lt_or_eq_of_le hv01_le with hv01_lt | hv01_eq <;>
    rcases lt_or_eq_of_le hv02_le with hv02_lt | hv02_eq
  · exact (threeState_grandfather_case4 hV hV10 hV20 hN hN10 hN20 hN0 hS1 hS2 hTV
      hv01_lt hv02_lt).2.2.2.2.2
  · exact (threeState_grandfather_case3 hV hV10 hV20 hN hN10 hN20 hN0 hS1 hS2 hTV
      hv01_lt hv02_eq).2.2.2.2
  · exact (threeState_grandfather_case2 hV hV10 hV20 hN hN10 hN20 hN0 hS1 hS2 hTV
      hv01_eq hv02_lt).2.2.2.2
  · exact (threeState_grandfather_case1 hV hV10 hV20 hN hv01_eq hv02_eq).2

end FourExhaustiveCases

section DeadAtFutureAndLoop

/-- Preclusion of the three-state grandfather paradox (Section II.E and Appendix B / Section V,
Eq. (30)): across all four cases, the agent is dead at future time `k` (`π k = 0`) with
probability `1` and never sends the killing signal (`π k ≠ 0`) with probability `0`. -/
theorem threeState_grandfather_dead_prob_one {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)}
    (hik : i₀.succ ≤ k) {p : Fin 3 → ℝ} (hp : IsProbDist p)
    {T : Fin m → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 3))
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ} {N V : Matrix (Fin 3) (Fin 3) ℝ}
    (hVeq : loopForwardMatrix T i₀ k = V)
    (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b)
    (hTV : SatisfiesTV T_hat V) :
    (∑ π : Fin (m + 1) → Fin 3 with π k = 0, loopPathProb i₀ k p T T_hat π = 1) ∧
      (∑ π : Fin (m + 1) → Fin 3 with π k ≠ 0, loopPathProb i₀ k p T T_hat π = 0) := by
  have hV : V ∈ colStochastic ℝ (Fin 3) := by
    rw [← hVeq]
    exact loopForwardMatrix_mem_colStochastic hT i₀ k
  have hNV := threeState_grandfather_sum_NV_eq_one hV hV10 hV20 hN hN10 hN20 hN0 hS1 hS2 hTV
  have hdead :
      ∑ π : Fin (m + 1) → Fin 3 with π k = 0, loopPathProb i₀ k p T T_hat π = 1 := by
    rw [loopPathProb_marginal_k hik p hT T_hat 0]
    have hinner : ∀ sPrev : Fin 3,
        (∑ sCurr : Fin 3, T_hat sCurr sPrev 0 * loopForwardMatrix T i₀ k 0 sCurr) = 1 := by
      intro sPrev
      simp_rw [hN0, hVeq]
      exact hNV sPrev
    simp_rw [hinner, mul_one]
    exact (isProbDist_prefixDist hT hp i₀).sum_eq_one
  have htot : ∑ π : Fin (m + 1) → Fin 3, loopPathProb i₀ k p T T_hat π = 1 := by
    apply sum_loopPathProb_eq_one_of_satisfiesTV hik hp hT
    rwa [hVeq]
  have hsplit :
      (∑ π : Fin (m + 1) → Fin 3 with π k = 0, loopPathProb i₀ k p T T_hat π) +
          (∑ π : Fin (m + 1) → Fin 3 with π k ≠ 0, loopPathProb i₀ k p T T_hat π) =
        ∑ π : Fin (m + 1) → Fin 3, loopPathProb i₀ k p T T_hat π := by
    simpa only [ne_eq] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun π : Fin (m + 1) → Fin 3 ↦ π k = 0) (loopPathProb i₀ k p T T_hat)
  refine ⟨hdead, by linarith⟩

/-- Case 4 post-loop certainty (Section II.E): when `V 0 1 < 1` and `V 0 2 < 1`, `N` collapses to
`threeStateKillMatrix` and the agent is already dead at `t = i₀.succ` with probability `1`. -/
theorem threeState_grandfather_case4_dead_at_loop_prob_one {m : ℕ} {i₀ : Fin m}
    {k : Fin (m + 1)} (hik : i₀.succ ≤ k) {p : Fin 3 → ℝ} (hp : IsProbDist p)
    {T : Fin m → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 3))
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ} {N V : Matrix (Fin 3) (Fin 3) ℝ}
    (hVeq : loopForwardMatrix T i₀ k = V)
    (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b)
    (hTV : SatisfiesTV T_hat V)
    (hV01 : V 0 1 < 1) (hV02 : V 0 2 < 1) :
    (∑ π : Fin (m + 1) → Fin 3 with π i₀.succ = 0, loopPathProb i₀ k p T T_hat π = 1) ∧
      (∑ π : Fin (m + 1) → Fin 3 with π i₀.succ ≠ 0, loopPathProb i₀ k p T T_hat π = 0) := by
  have hV : V ∈ colStochastic ℝ (Fin 3) := by
    rw [← hVeq]
    exact loopForwardMatrix_mem_colStochastic hT i₀ k
  have hNeq : N = threeStateKillMatrix :=
    (threeState_grandfather_case4 hV hV10 hV20 hN hN10 hN20 hN0 hS1 hS2 hTV hV01 hV02).2.2.2.2.1
  have halive :
      ∑ π : Fin (m + 1) → Fin 3 with π i₀.succ ≠ 0, loopPathProb i₀ k p T T_hat π = 0 := by
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    rw [Finset.mem_filter] at hπ
    have hne : π i₀.succ ≠ 0 := hπ.2
    rw [loopPathProb_apply]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hT0 : ∀ x : Fin 3, T_hat (π i₀.succ) (π i₀.castSucc) x = 0 := by
      intro x
      rcases fin3_cases x with rfl | rfl | rfl
      · rw [hN0, hNeq, threeStateKillMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      · rw [hS1, threeStateKillMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      · rw [hS2, threeStateKillMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact hT0 (π k)
  have htot : ∑ π : Fin (m + 1) → Fin 3, loopPathProb i₀ k p T T_hat π = 1 := by
    apply sum_loopPathProb_eq_one_of_satisfiesTV hik hp hT
    rwa [hVeq]
  have hsplit :
      (∑ π : Fin (m + 1) → Fin 3 with π i₀.succ = 0, loopPathProb i₀ k p T T_hat π) +
          (∑ π : Fin (m + 1) → Fin 3 with π i₀.succ ≠ 0, loopPathProb i₀ k p T T_hat π) =
        ∑ π : Fin (m + 1) → Fin 3, loopPathProb i₀ k p T T_hat π := by
    simpa only [ne_eq] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun π : Fin (m + 1) → Fin 3 ↦ π i₀.succ = 0) (loopPathProb i₀ k p T T_hat)
  exact ⟨by linarith, halive⟩

end DeadAtFutureAndLoop

section ResolutionsAndNonVacuity

private theorem loopForwardMatrix_two_zero_two (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) :
    loopForwardMatrix T 0 2 = T 1 := by
  rw [loopForwardMatrix_def, intervalTransition_def]
  change stepRangeProd T 1 1 = T 1
  rw [stepRangeProd_succ_of_lt T (by decide : 1 + 0 < 2), stepRangeProd_zero, Matrix.mul_one]
  rfl

private theorem isLoopCondProb_of_threeState {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    {N S : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hS : S ∈ colStochastic ℝ (Fin 3))
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = S a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = S a b) :
    IsLoopCondProb T_hat := by
  rw [isLoopCondProb_iff]
  refine ⟨fun a b c ↦ ?_, fun b c ↦ ?_⟩
  · rcases fin3_cases c with rfl | rfl | rfl
    · rw [hN0]; exact nonneg_of_mem_colStochastic hN
    · rw [hS1]; exact nonneg_of_mem_colStochastic hS
    · rw [hS2]; exact nonneg_of_mem_colStochastic hS
  · rcases fin3_cases c with rfl | rfl | rfl
    · simp_rw [hN0]; exact sum_col_of_mem_colStochastic hN b
    · simp_rw [hS1]; exact sum_col_of_mem_colStochastic hS b
    · simp_rw [hS2]; exact sum_col_of_mem_colStochastic hS b

private theorem threeState_kill_marginal_k_two (p : Fin 3 → ℝ)
    {T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3))
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b) :
    ∑ π : Fin 3 → Fin 3 with π 2 = 0, loopPathProb (0 : Fin 2) (2 : Fin 3) p T T_hat π =
      ∑ sPrev : Fin 3, p sPrev * ∑ sCurr : Fin 3, N sCurr sPrev * T 1 0 sCurr := by
  have hik : (0 : Fin 2).succ ≤ (2 : Fin 3) := by decide
  rw [loopPathProb_marginal_k hik p hT T_hat 0, prefixDist_zero, loopForwardMatrix_two_zero_two]
  refine Finset.sum_congr rfl fun sPrev _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun sCurr _ ↦ ?_
  rw [hN0]

private theorem realizes_case_witness {V N : Matrix (Fin 3) (Fin 3) ℝ}
    (cond : Matrix (Fin 3) (Fin 3) ℝ → Prop)
    (hV : V ∈ colStochastic ℝ (Fin 3)) (hV10 : V 1 0 = 0) (hV20 : V 2 0 = 0)
    (hN : N ∈ colStochastic ℝ (Fin 3)) (hN10 : N 1 0 = 0) (hN20 : N 2 0 = 0)
    (hGF : N 1 1 * (1 - V 0 1) + N 2 1 * (1 - V 0 2) = 0 ∧
      N 1 2 * (1 - V 0 1) + N 2 2 * (1 - V 0 2) = 0)
    (hcond : cond V) :
    ∃ (p : Fin 3 → ℝ) (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ) (N' : Matrix (Fin 3) (Fin 3) ℝ),
      IsProbDist p ∧
        (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3)) ∧
        loopForwardMatrix T 0 2 1 0 = 0 ∧
        loopForwardMatrix T 0 2 2 0 = 0 ∧
        N' ∈ colStochastic ℝ (Fin 3) ∧
        N' 1 0 = 0 ∧ N' 2 0 = 0 ∧
        (∀ a b : Fin 3, T_hat a b 0 = N' a b) ∧
        (∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b) ∧
        (∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b) ∧
        IsLoopCondProb T_hat ∧
        SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
        cond (loopForwardMatrix T 0 2) := by
  let p : Fin 3 → ℝ := Pi.single 2 1
  let T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ if j = 0 then 1 else V
  let T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun a b c ↦ if c = 0 then N a b else threeStateKillMatrix a b
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3) := by
    intro j
    fin_cases j
    · simp [T]
    · simpa [T] using hV
  have hVeq : loopForwardMatrix T 0 2 = V := by simp [loopForwardMatrix_two_zero_two, T]
  have hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b := fun a b ↦ by simp [T_hat]
  have hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b := fun a b ↦ by simp [T_hat]
  have hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b := fun a b ↦ by simp [T_hat]
  refine ⟨p, T, T_hat, N, isProbDist_pi_single 2, hT, ?_, ?_, hN, hN10, hN20, hN0, hS1, hS2,
    isLoopCondProb_of_threeState hN threeStateKillMatrix_mem_colStochastic hN0 hS1 hS2, ?_, ?_⟩
  · rwa [hVeq]
  · rwa [hVeq]
  · rw [hVeq]
    exact (threeState_grandfather_tv_iff_of_colStochastic hV hV10 hV20 hN hN10 hN20
      hN0 hS1 hS2).mpr hGF
  · rwa [hVeq]

/-- Non-vacuity of all four cases of Section II.E: each of Cases 1–4 is realized on a concrete
three-state loop chain (`m = 2`, `i₀ = 0`, `k = 2`) satisfying every hypothesis of
`threeState_grandfather_dead_prob_one`. -/
theorem threeState_grandfather_cases_nonvacuous :
    let realizes (cond : Matrix (Fin 3) (Fin 3) ℝ → Prop) : Prop :=
      ∃ (p : Fin 3 → ℝ) (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
        (T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ),
        IsProbDist p ∧
          (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3)) ∧
          loopForwardMatrix T 0 2 1 0 = 0 ∧
          loopForwardMatrix T 0 2 2 0 = 0 ∧
          N ∈ colStochastic ℝ (Fin 3) ∧
          N 1 0 = 0 ∧ N 2 0 = 0 ∧
          (∀ a b : Fin 3, T_hat a b 0 = N a b) ∧
          (∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b) ∧
          (∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b) ∧
          IsLoopCondProb T_hat ∧
          SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
          cond (loopForwardMatrix T 0 2)
    realizes (fun V ↦ V 0 1 = 1 ∧ V 0 2 = 1) ∧
      realizes (fun V ↦ V 0 1 = 1 ∧ V 0 2 < 1) ∧
      realizes (fun V ↦ V 0 1 < 1 ∧ V 0 2 = 1) ∧
      realizes (fun V ↦ V 0 1 < 1 ∧ V 0 2 < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact realizes_case_witness (fun V ↦ V 0 1 = 1 ∧ V 0 2 = 1)
      threeStateKillMatrix_mem_colStochastic (by simp) (by simp)
      (Submonoid.one_mem _) (by simp) (by simp) (by simp) (by simp)
  · let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r c ↦ if c = 2 then (if r = 2 then 1 else 0) else (if r = 0 then 1 else 0)
    let N : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r c ↦
        if c = 0 then (if r = 0 then 1 else 0) else (if r = 2 then 0 else (1 / 2 : ℝ))
    have hV : V ∈ colStochastic ℝ (Fin 3) := by
      rw [mem_colStochastic_iff_sum]
      refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
      · fin_cases r <;> fin_cases c <;> simp [V]
      · fin_cases c <;> simp [V]
    have hN : N ∈ colStochastic ℝ (Fin 3) := by
      rw [mem_colStochastic_iff_sum]
      refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
      · fin_cases r <;> fin_cases c <;> simp [N]
      · fin_cases c <;> simp [N, Fin.sum_univ_three] <;> norm_num
    exact realizes_case_witness (fun M ↦ M 0 1 = 1 ∧ M 0 2 < 1)
      hV (by simp [V]) (by simp [V]) hN (by simp [N]) (by simp [N])
      (by simp [V, N]) (by simp [V])
  · let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r c ↦ if c = 1 then (if r = 1 then 1 else 0) else (if r = 0 then 1 else 0)
    let N : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r c ↦
        if c = 0 then (if r = 0 then 1 else 0) else (if r = 1 then 0 else (1 / 2 : ℝ))
    have hV : V ∈ colStochastic ℝ (Fin 3) := by
      rw [mem_colStochastic_iff_sum]
      refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
      · fin_cases r <;> fin_cases c <;> simp [V]
      · fin_cases c <;> simp [V]
    have hN : N ∈ colStochastic ℝ (Fin 3) := by
      rw [mem_colStochastic_iff_sum]
      refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
      · fin_cases r <;> fin_cases c <;> simp [N]
      · fin_cases c <;> simp [N, Fin.sum_univ_three] <;> norm_num
    exact realizes_case_witness (fun M ↦ M 0 1 < 1 ∧ M 0 2 = 1)
      hV (by simp [V]) (by simp [V]) hN (by simp [N]) (by simp [N])
      (by simp [V, N]) (by simp [V])
  · exact realizes_case_witness (fun M ↦ M 0 1 < 1 ∧ M 0 2 < 1)
      (Submonoid.one_mem _) (by simp) (by simp)
      threeStateKillMatrix_mem_colStochastic (by simp) (by simp) (by simp) (by simp)

/-- Resolution 1 (Section II.E): relaxing `S = threeStateKillMatrix` (imperfect killing) allows a
consistent three-state time-travel chain with no resurrection (`V 1 0 = 0`, `V 2 0 = 0`), `N ≠ S`,
and strictly positive survival probability at `t = k`. -/
theorem threeState_grandfather_imperfect_kill_witness :
    ∃ (p : Fin 3 → ℝ) (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ) (N S : Matrix (Fin 3) (Fin 3) ℝ),
      IsProbDist p ∧
        (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3)) ∧
        N ∈ colStochastic ℝ (Fin 3) ∧
        N 1 0 = 0 ∧ N 2 0 = 0 ∧
        S ∈ colStochastic ℝ (Fin 3) ∧
        (∀ a b : Fin 3, T_hat a b 0 = N a b) ∧
        (∀ a b : Fin 3, T_hat a b 1 = S a b) ∧
        (∀ a b : Fin 3, T_hat a b 2 = S a b) ∧
        IsLoopCondProb T_hat ∧
        loopForwardMatrix T 0 2 1 0 = 0 ∧
        loopForwardMatrix T 0 2 2 0 = 0 ∧
        S ≠ threeStateKillMatrix ∧
        N ≠ S ∧
        SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
        IsProbDist (loopPathProb (0 : Fin 2) (2 : Fin 3) p T T_hat) ∧
        ∑ π : Fin 3 → Fin 3 with π 2 = 0,
          loopPathProb (0 : Fin 2) (2 : Fin 3) p T T_hat π < 1 := by
  let p : Fin 3 → ℝ := Pi.single 2 1
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r c ↦
      if c = 0 then (if r = 0 then 1 else 0)
      else if c = 1 then (if r = 2 then 0 else (1 / 2 : ℝ))
      else (if r = 2 then 1 else 0)
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r c ↦
      if c = 0 then (if r = 0 then 1 else 0) else (if r = 2 then 0 else (1 / 2 : ℝ))
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r c ↦
      if c = 0 then (if r = 0 then 1 else 0)
      else if r = 0 then (3 / 4 : ℝ) else if r = 2 then (1 / 4 : ℝ) else 0
  let T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ if j = 0 then 1 else V
  let T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c ↦ if c = 0 then N a b else S a b
  have hp : IsProbDist p := isProbDist_pi_single 2
  have hV : V ∈ colStochastic ℝ (Fin 3) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases r <;> fin_cases c <;> simp [V]
    · fin_cases c <;> simp [V, Fin.sum_univ_three]; norm_num
  have hS : S ∈ colStochastic ℝ (Fin 3) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases r <;> fin_cases c <;> simp [S]
    · fin_cases c <;> simp [S, Fin.sum_univ_three] <;> norm_num
  have hN : N ∈ colStochastic ℝ (Fin 3) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases r <;> fin_cases c <;> simp [N] <;> norm_num
    · fin_cases c <;> simp [N, Fin.sum_univ_three] <;> norm_num
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3) := by
    intro j
    fin_cases j
    · simp [T]
    · simpa [T] using hV
  have hVeq : loopForwardMatrix T 0 2 = V := by simp [loopForwardMatrix_two_zero_two, T]
  have hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b := fun a b ↦ by simp [T_hat]
  have hS1 : ∀ a b : Fin 3, T_hat a b 1 = S a b := fun a b ↦ by simp [T_hat]
  have hS2 : ∀ a b : Fin 3, T_hat a b 2 = S a b := fun a b ↦ by simp [T_hat]
  have hLoop : IsLoopCondProb T_hat := isLoopCondProb_of_threeState hN hS hN0 hS1 hS2
  have hTV : SatisfiesTV T_hat (loopForwardMatrix T 0 2) := by
    rw [hVeq, threeState_tv_iff_of_colStochastic hN0 hS1 hS2 hN hS hV]
    intro sPrev
    fin_cases sPrev <;> simp [N, S, V] <;> norm_num
  have hik : (0 : Fin 2).succ ≤ (2 : Fin 3) := by decide
  refine ⟨p, T, T_hat, N, S, hp, hT, hN, ?_, ?_, hS, hN0, hS1, hS2, hLoop, ?_, ?_, ?_, ?_,
    hTV, isProbDist_loopPathProb hik hp hT hLoop hTV, ?_⟩
  · simp [N]
  · simp [N]
  · rw [loopForwardMatrix_two_zero_two]; simp [T, V]
  · rw [loopForwardMatrix_two_zero_two]; simp [T, V]
  · intro hEq
    have h11 := congrFun (congrFun hEq 1) 1
    simp [S] at h11
  · intro hEq
    have h11 := congrFun (congrFun hEq 1) 1
    simp [N, S] at h11
  · rw [threeState_kill_marginal_k_two p hT hN0]
    simp [p, T, V, Fin.sum_univ_three, N]
    norm_num

/-- Resolution 2 (Section II.E): allowing resurrection (`0 < V 1 0 + V 2 0`) with the exact
killing matrix `S = threeStateKillMatrix` permits a consistent three-state time-travel chain with
`N ≠ S` and strictly positive survival probability at `t = k`. -/
theorem threeState_grandfather_resurrection_witness :
    ∃ (p : Fin 3 → ℝ) (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ),
      IsProbDist p ∧
        (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3)) ∧
        N ∈ colStochastic ℝ (Fin 3) ∧
        N 1 0 = 0 ∧ N 2 0 = 0 ∧
        (∀ a b : Fin 3, T_hat a b 0 = N a b) ∧
        (∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b) ∧
        (∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b) ∧
        IsLoopCondProb T_hat ∧
        0 < loopForwardMatrix T 0 2 1 0 + loopForwardMatrix T 0 2 2 0 ∧
        N ≠ threeStateKillMatrix ∧
        SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
        IsProbDist (loopPathProb (0 : Fin 2) (2 : Fin 3) p T T_hat) ∧
        ∑ π : Fin 3 → Fin 3 with π 2 = 0,
          loopPathProb (0 : Fin 2) (2 : Fin 3) p T T_hat π < 1 := by
  let p : Fin 3 → ℝ := Pi.single 2 1
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r _ ↦ if r = 1 then 0 else (1 / 2 : ℝ)
  let N : Matrix (Fin 3) (Fin 3) ℝ := 1
  let T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ if j = 0 then 1 else V
  let T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun a b c ↦ if c = 0 then N a b else threeStateKillMatrix a b
  have hp : IsProbDist p := isProbDist_pi_single 2
  have hV : V ∈ colStochastic ℝ (Fin 3) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases r <;> simp [V]
    · simp [V, Fin.sum_univ_three]
      norm_num
  have hN : N ∈ colStochastic ℝ (Fin 3) := Submonoid.one_mem _
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3) := by
    intro j
    fin_cases j
    · simp [T]
    · simpa [T] using hV
  have hVeq : loopForwardMatrix T 0 2 = V := by simp [loopForwardMatrix_two_zero_two, T]
  have hN0 : ∀ a b : Fin 3, T_hat a b 0 = N a b := fun a b ↦ by simp [T_hat]
  have hS1 : ∀ a b : Fin 3, T_hat a b 1 = threeStateKillMatrix a b := fun a b ↦ by simp [T_hat]
  have hS2 : ∀ a b : Fin 3, T_hat a b 2 = threeStateKillMatrix a b := fun a b ↦ by simp [T_hat]
  have hLoop : IsLoopCondProb T_hat :=
    isLoopCondProb_of_threeState hN threeStateKillMatrix_mem_colStochastic hN0 hS1 hS2
  have hTV : SatisfiesTV T_hat (loopForwardMatrix T 0 2) := by
    rw [hVeq, threeState_tv_iff_of_colStochastic hN0 hS1 hS2 hN
      threeStateKillMatrix_mem_colStochastic hV]
    intro sPrev
    simp [V]
  have hik : (0 : Fin 2).succ ≤ (2 : Fin 3) := by decide
  refine ⟨p, T, T_hat, N, hp, hT, hN, ?_, ?_, hN0, hS1, hS2, hLoop, ?_, ?_, hTV,
    isProbDist_loopPathProb hik hp hT hLoop hTV, ?_⟩
  · simp [N]
  · simp [N]
  · rw [loopForwardMatrix_two_zero_two]
    simp [T, V]
  · intro hEq
    have h11 := congrFun (congrFun hEq 1) 1
    simp [N] at h11
  · rw [threeState_kill_marginal_k_two p hT hN0]
    simp [p, T, V, Fin.sum_univ_three, N]
    norm_num

end ResolutionsAndNonVacuity

end Papers.arxiv_1101_1927
