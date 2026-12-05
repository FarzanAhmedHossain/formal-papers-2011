module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Waheed U. Bajwa, Robert
   Calderbank, "Frame Coherence and Sparse Signal Processing", arXiv:1105.4279 (v1),
   https://arxiv.org/abs/1105.4279, DOI: https://doi.org/10.1109/ISIT.2011.6034214. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1105_4279.Defs
public import Papers.arxiv_1105_4279.AverageCoherence
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Probability.Concentration.GaussianLinearForm

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Section II-A: Normalized Gaussian Frames (`arXiv:1105.4279v1`)

This module formalizes Section II-A ("Normalized Gaussian frames", lines 550–570) of Dustin G.
Mixon, Waheed U. Bajwa, and Robert Calderbank, *"Frame Coherence and Sparse Signal Processing"*,
Proc. IEEE Int. Symp. Information Theory (ISIT), 2011, pp. 663–667 (`arXiv:1105.4279v1`):

1. **Column normalization (`normalizeColumns`)**: normalizes each column `g_j` of a real `m × n`
   matrix `G` to `f_j = ‖g_j‖⁻¹ • g_j`, with API (`frameCol_normalizeColumns`,
   `isUnitNormFrame_normalizeColumns`, `spectralNorm_normalizeColumns_le`,
   `normalizeColumns_flipFrame`).
2. **Standard Gaussian matrix marginals and sign-flip invariance**: each column of
   `stdGaussianMatrix M N` is standard Gaussian, any two distinct columns are independent, and
   column sign-flipping `G ↦ flipFrame G ε` preserves `stdGaussianMatrix M N`
   (`measurePreserving_flipFrame_stdGaussianMatrix`).
3. **Real Rademacher average-coherence bound (`card_flipFrame_averageCoherence_gt_real_le`)**:
   for any real `M × N` matrix `F`, at most `2 N exp(-(N - 1) / (2 M)) 2^N` sign patterns `ε`
   satisfy `ν_{F D_ε} > μ_{F D_ε} / √M`.
4. **Theorem 2 (`geometry_of_normalized_gaussian_frames`, lines 560–570)**: for `2 ≤ N` and
   `60 log N ≤ M ≤ (N - 1) / (4 log N)`, a normalized Gaussian frame `F = normalizeColumns G` is
   unit norm and simultaneously satisfies
   (i) `μ_F ≤ √(15 log N) / (√M - √(12 log N))`,
   (ii) `ν_F ≤ √(15 log N) / (M - √(12 M log N))`, and
   (iii) `‖F‖₂ ≤ (√M + √N + √(2 log N)) / √(M - √(8 M log N))`
   with probability exceeding `1 - 11 N⁻¹` (both canonical `stdGaussianMatrix M N` and general
   `HasLaw` forms).
-/

public section

namespace Papers.arxiv_1105_4279

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. Column Normalization API -/

/-- Column-wise Euclidean normalization `f_j := g_j / ‖g_j‖` of a real matrix `G : Matrix m n ℝ`
(line 563). -/
noncomputable def normalizeColumns {m n : Type*} [Fintype m] (G : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (‖frameCol G j‖)⁻¹ * G i j

theorem normalizeColumns_def {m n : Type*} [Fintype m] (G : Matrix m n ℝ) :
    normalizeColumns G = Matrix.of fun i j ↦ (‖frameCol G j‖)⁻¹ * G i j := by rfl

@[simp]
theorem normalizeColumns_apply {m n : Type*} [Fintype m] (G : Matrix m n ℝ) (i : m) (j : n) :
    normalizeColumns G i j = (‖frameCol G j‖)⁻¹ * G i j := by rfl

theorem normalizeColumns_eq_mul_diagonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℝ) :
    normalizeColumns G = G * Matrix.diagonal (fun j ↦ (‖frameCol G j‖)⁻¹) := by
  ext i j; rw [normalizeColumns_apply, Matrix.mul_diagonal, mul_comm]

theorem frameCol_normalizeColumns {m n : Type*} [Fintype m] (G : Matrix m n ℝ) (j : n) :
    frameCol (normalizeColumns G) j = (‖frameCol G j‖)⁻¹ • frameCol G j := by
  ext i; simp [normalizeColumns_apply]

theorem norm_frameCol_normalizeColumns {m n : Type*} [Fintype m] (G : Matrix m n ℝ) {j : n}
    (hj : frameCol G j ≠ 0) :
    ‖frameCol (normalizeColumns G) j‖ = 1 := by
  rw [frameCol_normalizeColumns, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hj)]

theorem isUnitNormFrame_normalizeColumns {m n : Type*} [Fintype m] (G : Matrix m n ℝ)
    (hG : ∀ j : n, frameCol G j ≠ 0) :
    IsUnitNormFrame (normalizeColumns G) := by
  rw [isUnitNormFrame_iff]; exact fun j ↦ norm_frameCol_normalizeColumns G (hG j)

theorem spectralNorm_normalizeColumns_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℝ) {c : ℝ} (hc : 0 < c) (hcol : ∀ j : n, c ≤ ‖frameCol G j‖) :
    spectralNorm (normalizeColumns G) ≤ spectralNorm G / c := by
  rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm, normalizeColumns_eq_mul_diagonal,
    div_eq_mul_inv]
  refine (Matrix.l2_opNorm_mul G (Matrix.diagonal fun j ↦ (‖frameCol G j‖)⁻¹)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg G)
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hc.le)]
  intro j
  rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
  exact inv_anti₀ hc (hcol j)

theorem normalizeColumns_flipFrame {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℝ) (ε : n → Bool) :
    normalizeColumns (flipFrame G ε) = flipFrame (normalizeColumns G) ε := by
  ext i j
  rw [normalizeColumns_apply, (flipFrame_isWigglingEquivalent G ε).norm_frameCol_eq j,
    flipFrame_def, flipFrame_def, Matrix.mul_diagonal, Matrix.mul_diagonal, normalizeColumns_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

private lemma continuous_frameCol {M N : ℕ} (j : Fin N) :
    Continuous (fun G : Matrix (Fin M) (Fin N) ℝ ↦ frameCol G j) := by
  have hfn : (fun G : Matrix (Fin M) (Fin N) ℝ ↦ frameCol G j) =
      fun G ↦ (EuclideanSpace.equiv (Fin M) ℝ).symm (fun i : Fin M ↦ G i j) := by
    funext G; exact frameCol_def G j
  rw [hfn]
  exact (EuclideanSpace.equiv (Fin M) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i))

private lemma measurable_normalizeColumns (M N : ℕ) :
    Measurable (normalizeColumns (m := Fin M) (n := Fin N)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable (fun G : Matrix (Fin M) (Fin N) ℝ ↦ (‖frameCol G j‖)⁻¹ * G i j)
  exact ((continuous_frameCol j).norm.measurable.inv).mul Matrix.measurable_apply

private lemma continuous_finset_sup_nnreal {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ≥0) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s _ ih =>
    simp only [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_worstCaseCoherence (M N : ℕ) :
    Continuous (worstCaseCoherence (𝕜 := ℝ) (m := Fin M) (n := Fin N)) := by
  have hfn : worstCaseCoherence (𝕜 := ℝ) (m := Fin M) (n := Fin N) =
      fun F ↦ (((Finset.univ : Finset (Fin N)).offDiag.sup
        (fun p ↦ ‖⟪frameCol F p.1, frameCol F p.2⟫_ℝ‖₊) : ℝ≥0) : ℝ) := by
    funext F; exact worstCaseCoherence_def F
  rw [hfn]
  exact NNReal.continuous_coe.comp (continuous_finset_sup_nnreal
    (Finset.univ : Finset (Fin N)).offDiag
    (fun (p : Fin N × Fin N) F ↦ ‖⟪frameCol F p.1, frameCol F p.2⟫_ℝ‖₊)
    fun p _ ↦ ((continuous_frameCol p.1).inner (continuous_frameCol p.2)).nnNorm)

private lemma continuous_averageCoherence (M N : ℕ) :
    Continuous (averageCoherence (𝕜 := ℝ) (m := Fin M) (n := Fin N)) := by
  have hfn : averageCoherence (𝕜 := ℝ) (m := Fin M) (n := Fin N) =
      fun F ↦ ((Fintype.card (Fin N) : ℝ) - 1)⁻¹ *
        (((Finset.univ : Finset (Fin N)).sup
          (fun i ↦ ‖∑ j ∈ Finset.univ.erase i,
            ⟪frameCol F i, frameCol F j⟫_ℝ‖₊) : ℝ≥0) : ℝ) := by
    funext F; exact averageCoherence_def F
  rw [hfn]
  refine continuous_const.mul (NNReal.continuous_coe.comp (continuous_finset_sup_nnreal _
    (fun i F ↦ ‖∑ j ∈ Finset.univ.erase i, ⟪frameCol F i, frameCol F j⟫_ℝ‖₊) fun i _ ↦ ?_))
  exact (continuous_finset_sum_real _ (fun j F ↦ ⟪frameCol F i, frameCol F j⟫_ℝ)
    fun j _ ↦ (continuous_frameCol i).inner (continuous_frameCol j)).nnNorm

private lemma continuous_spectralNorm (M N : ℕ) :
    Continuous (spectralNorm (𝕜 := ℝ) (m := Fin M) (n := Fin N)) := by
  have hfn : spectralNorm (𝕜 := ℝ) (m := Fin M) (n := Fin N) = fun F ↦ ‖F‖ := by
    funext F; exact spectralNorm_eq_l2_opNorm F
  rw [hfn]; exact continuous_norm

/-! ### 2. Standard Gaussian Matrix Marginals and Sign-Flip Invariance -/

private lemma measurePreserving_col0_stdGaussianMatrix_one (M : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin M) (Fin 1) ℝ ↦ fun k : Fin M ↦ G k 0)
      (stdGaussianMatrix M 1) (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  let e : Fin M ≃ Fin M × Fin 1 := (Equiv.prodUnique (Fin M) (Fin 1)).symm
  have hcong := (measurePreserving_piCongrLeft (fun _ : Fin M × Fin 1 ↦ gaussianReal 0 1) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
  convert hcong.comp (measurePreserving_entry_stdGaussianMatrix M 1) using 1
  funext G k
  simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

private lemma measurePreserving_frameCol0_stdGaussianMatrix_one (M : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin M) (Fin 1) ℝ ↦ frameCol G 0)
      (stdGaussianMatrix M 1) (stdGaussian (EuclideanSpace ℝ (Fin M))) := by
  have htoLp : MeasurePreserving (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M))
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin M))) :=
    ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
  convert htoLp.comp (measurePreserving_col0_stdGaussianMatrix_one M) using 1
  funext G; exact frameCol_def G 0

private lemma measurePreserving_frameCol_stdGaussianMatrix (M N : ℕ) (j : Fin N) :
    MeasurePreserving (fun G : Matrix (Fin M) (Fin N) ℝ ↦ frameCol G j)
      (stdGaussianMatrix M N) (stdGaussian (EuclideanSpace ℝ (Fin M))) := by
  let R : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun a _ ↦ if a = j then 1 else 0
  have hR : Rᵀ * R = 1 := by ext u v; fin_cases u; fin_cases v; simp [R, Matrix.mul_apply]
  convert (measurePreserving_frameCol0_stdGaussianMatrix_one M).comp
    (measurePreserving_mul_right_stdGaussianMatrix (m := M) hR) using 1
  funext G; ext i; simp [R, frameCol_apply, Matrix.mul_apply]

private lemma hasLaw_frameCol_stdGaussianMatrix (M N : ℕ) (j : Fin N) :
    HasLaw (fun G : Matrix (Fin M) (Fin N) ℝ ↦ frameCol G j)
      (stdGaussian (EuclideanSpace ℝ (Fin M))) (stdGaussianMatrix M N) :=
  let hmp := measurePreserving_frameCol_stdGaussianMatrix M N j
  ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

private lemma measurePreserving_transpose_stdGaussianMatrix (m n : ℕ) :
    MeasurePreserving (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ)
      (stdGaussianMatrix m n) (stdGaussianMatrix n m) :=
  ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    Matrix.measurable_apply (i := j) (j := i), map_transpose_stdGaussianMatrix m n⟩

private lemma measurePreserving_twoCols_stdGaussianMatrix (M N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun G : Matrix (Fin M) (Fin N) ℝ ↦ (frameCol G i, fun k : Fin M ↦ G k j))
      (stdGaussianMatrix M N)
      ((stdGaussian (EuclideanSpace ℝ (Fin M))).prod
        (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) := by
  let R : Matrix (Fin N) (Fin 2) ℝ :=
    Matrix.of fun a b ↦ if b = 0 then (if a = i then 1 else 0) else (if a = j then 1 else 0)
  have hR : Rᵀ * R = 1 := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.one_apply, R, Matrix.of_apply]
    fin_cases u <;> fin_cases v
    · simp
    · simp [hij.symm]
    · simp [hij]
    · simp
  have h1 := (measurePreserving_transpose_stdGaussianMatrix M 2).comp
    (measurePreserving_mul_right_stdGaussianMatrix (m := M) hR)
  have h2 := (measurePreserving_splitRows_stdGaussianMatrix 1 1 M).comp h1
  have h3 := ((measurePreserving_transpose_stdGaussianMatrix 1 M).prod
    (measurePreserving_transpose_stdGaussianMatrix 1 M)).comp h2
  have h4 := ((measurePreserving_frameCol0_stdGaussianMatrix_one M).prod
    (measurePreserving_col0_stdGaussianMatrix_one M)).comp h3
  convert h4 using 1
  funext G; refine Prod.ext ?_ ?_
  · ext k; simp [Function.swap, R, frameCol_apply, Matrix.mul_apply]
  · funext k; simp [Function.swap, R, Matrix.mul_apply]

/-- Column sign-flipping `G ↦ flipFrame G ε` preserves `stdGaussianMatrix M N` for every fixed
sign pattern `ε : Fin N → Bool`. -/
theorem measurePreserving_flipFrame_stdGaussianMatrix (M N : ℕ) (ε : Fin N → Bool) :
    MeasurePreserving (fun G : Matrix (Fin M) (Fin N) ℝ ↦ flipFrame G ε)
      (stdGaussianMatrix M N) (stdGaussianMatrix M N) := by
  let R : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun j ↦ rademacherSign (ε j))
  have hR : Rᵀ * R = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    have hsq : (fun j : Fin N ↦ rademacherSign (ε j) * rademacherSign (ε j)) = fun _ ↦ 1 := by
      funext j; rw [← sq, rademacherSign_sq]
    rw [hsq, Matrix.diagonal_one]
  simpa only [flipFrame_def, R, RCLike.ofReal_real_eq_id, id_eq] using
    measurePreserving_mul_right_stdGaussianMatrix (m := M) hR

/-! ### 3. Real Rademacher Average-Coherence Tail Bound -/

private lemma rademacher_exp_sum_real_le (a t : ℝ) :
    (∑ b : Bool, Real.exp (t * (rademacherSign b * a))) ≤ 2 * Real.exp (t ^ 2 * a ^ 2 / 2) := by
  have hc : 0 ≤ 2 * |a| := by positivity
  have hosc : ∀ x ∈ (Finset.univ : Finset Bool), ∀ y ∈ (Finset.univ : Finset Bool),
      |rademacherSign x * a - rademacherSign y * a| ≤ 2 * |a| := by
    intro x _ y _
    cases x <;> cases y <;> simp only [rademacherSign_true, rademacherSign_false, one_mul,
      neg_one_mul, sub_self, abs_zero, hc, sub_neg_eq_add]
    · rw [show -a - a = (-2) * a by ring, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    · rw [show a + a = 2 * a by ring, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hhoeff := ProbabilityTheory.finset_exp_mul_sub_mean_le Finset.univ_nonempty hc hosc t
  have hmean : (∑ y : Bool, rademacherSign y * a) = 0 := by simp
  have hcard : ((Finset.univ : Finset Bool).card : ℝ) = 2 := by norm_num
  rw [hmean, hcard, zero_div] at hhoeff; simp only [sub_zero] at hhoeff
  have hexp : t ^ 2 * (2 * |a|) ^ 2 / 8 = t ^ 2 * a ^ 2 / 2 := by rw [mul_pow, sq_abs]; ring
  rw [hexp, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hhoeff; linarith

private lemma rademacher_mgf_real_le {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) (t : ℝ) :
    (∑ ε : n → Bool, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j)) ≤
      (Fintype.card (n → Bool) : ℝ) * Real.exp ((t ^ 2 / 2) * ∑ j : n, a j ^ 2) := by
  have lhs_eq : (∑ ε : n → Bool, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j)) =
      ∏ j : n, ∑ b : Bool, Real.exp (t * (rademacherSign b * a j)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ by rw [Finset.mul_sum, Real.exp_sum]
  have rhs_eq : (Fintype.card (n → Bool) : ℝ) * Real.exp ((t ^ 2 / 2) * ∑ j : n, a j ^ 2) =
      ∏ j : n, (2 * Real.exp (t ^ 2 * a j ^ 2 / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [lhs_eq, rhs_eq]
  gcongr with j _
  exact rademacher_exp_sum_real_le (a j) t

private lemma rademacher_tail_real_scaled {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ)
    {B c s : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hs : 0 < s) (hsum : (∑ j : n, a j ^ 2) ≤ s * B ^ 2) :
    ((Finset.univ.filter (fun ε : n → Bool ↦
      c * B < ∑ j : n, rademacherSign (ε j) * a j)).card : ℝ) ≤
      (Fintype.card (n → Bool) : ℝ) * Real.exp (- (c ^ 2 / (2 * s))) := by
  by_cases hB0 : B = 0
  · subst hB0
    have ha0 (j : n) : a j = 0 := by
      have hle := Finset.single_le_sum (fun k _ ↦ sq_nonneg (a k)) (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans (by simpa using hsum)) (sq_nonneg _))
    have hemp : Finset.univ.filter (fun ε : n → Bool ↦
        c * 0 < ∑ j : n, rademacherSign (ε j) * a j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro ε _; simp [ha0]
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    set t : ℝ := c / (s * B)
    have ht : 0 ≤ t := div_nonneg hc (mul_pos hs hB_pos).le
    set S := Finset.univ.filter (fun ε : n → Bool ↦ c * B < ∑ j : n, rademacherSign (ε j) * a j)
    have hmarkov : (S.card : ℝ) * Real.exp (c ^ 2 / s) ≤
        ∑ ε : n → Bool, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j) := by
      calc (S.card : ℝ) * Real.exp (c ^ 2 / s)
          = ∑ _ε ∈ S, Real.exp (c ^ 2 / s) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ε ∈ S, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j) := by
            refine Finset.sum_le_sum fun ε hε ↦ Real.exp_le_exp.mpr ?_
            have htc : c ^ 2 / s = t * (c * B) := by dsimp [t]; field_simp [hs.ne', hB_pos.ne']
            rw [htc]; exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hε).2.le ht
        _ ≤ ∑ ε : n → Bool, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hmgf := (hmarkov.trans (rademacher_mgf_real_le a t)).trans <|
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by positivity))) (Nat.cast_nonneg _)
    have hexp_eq : (t ^ 2 / 2) * (s * B ^ 2) = c ^ 2 / (2 * s) := by
      dsimp [t]; field_simp [hs.ne', hB_pos.ne']
    rw [hexp_eq, ← le_div_iff₀ (Real.exp_pos (c ^ 2 / s)), mul_div_assoc, ← Real.exp_sub,
      show c ^ 2 / (2 * s) - c ^ 2 / s = - (c ^ 2 / (2 * s)) by ring] at hmgf
    exact hmgf

private lemma rademacher_abs_tail_real_scaled {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ)
    {B c s : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hs : 0 < s) (hsum : (∑ j : n, a j ^ 2) ≤ s * B ^ 2) :
    ((Finset.univ.filter (fun ε : n → Bool ↦
      c * B < |∑ j : n, rademacherSign (ε j) * a j|)).card : ℝ) ≤
      2 * (Fintype.card (n → Bool) : ℝ) * Real.exp (- (c ^ 2 / (2 * s))) := by
  classical
  set S_pos := Finset.univ.filter (fun ε : n → Bool ↦ c * B < ∑ j : n, rademacherSign (ε j) * a j)
  set S_neg := Finset.univ.filter (fun ε : n → Bool ↦
    c * B < ∑ j : n, rademacherSign (ε j) * (-a j))
  have hsub : Finset.univ.filter (fun ε : n → Bool ↦
      c * B < |∑ j : n, rademacherSign (ε j) * a j|) ⊆ S_pos ∪ S_neg := by
    intro ε hε; rw [Finset.mem_filter] at hε
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_abs.mp hε.2 with h1 | h2
    · exact Or.inl ⟨Finset.mem_univ ε, h1⟩
    · refine Or.inr ⟨Finset.mem_univ ε, h2.trans_eq ?_⟩
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcard : ((Finset.univ.filter (fun ε : n → Bool ↦
      c * B < |∑ j : n, rademacherSign (ε j) * a j|)).card : ℝ) ≤
      (S_pos.card : ℝ) + (S_neg.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S_pos S_neg)
  have hpos := rademacher_tail_real_scaled a hB hc hs hsum
  have hneg := rademacher_tail_real_scaled (fun j ↦ -a j) hB hc hs (by simpa using hsum)
  linarith

/-- **Real Rademacher average-coherence bound**: for any real `M × N` matrix `F` (`M ≥ 1`, `N > 1`),
at most `2 N exp(-(N - 1) / (2 M)) 2^N` sign patterns `ε : n → Bool` yield a flipped frame
`flipFrame F ε` with `ν_{flipFrame F ε} > μ_{flipFrame F ε} / √M`. -/
theorem card_flipFrame_averageCoherence_gt_real_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n ℝ) (hM : 1 ≤ Fintype.card m) (hN : 1 < Fintype.card n) :
    ((Finset.univ.filter (fun ε : n → Bool ↦
      worstCaseCoherence (flipFrame F ε) / Real.sqrt (Fintype.card m) <
        averageCoherence (flipFrame F ε))).card : ℝ) ≤
      2 * (Fintype.card n : ℝ) * (Fintype.card (n → Bool) : ℝ) *
        Real.exp (- (((Fintype.card n : ℝ) - 1) / (2 * (Fintype.card m : ℝ)))) := by
  classical
  set M : ℝ := (Fintype.card m : ℝ)
  set N : ℝ := (Fintype.card n : ℝ)
  set B : ℝ := worstCaseCoherence F
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hN1_pos : 0 < N - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hN)
  have hB : 0 ≤ B := worstCaseCoherence_nonneg F
  set badCol : n → Finset (n → Bool) := fun i ↦
    Finset.univ.filter (fun ε : n → Bool ↦
      (N - 1) * (B / Real.sqrt M) <
        ‖∑ j ∈ Finset.univ.erase i,
          ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_ℝ‖)
  have hsub : Finset.univ.filter (fun ε : n → Bool ↦
      worstCaseCoherence (flipFrame F ε) / Real.sqrt M < averageCoherence (flipFrame F ε)) ⊆
      Finset.univ.biUnion badCol := by
    intro ε hε
    have hlt := (Finset.mem_filter.mp hε).2
    rw [(flipFrame_isWigglingEquivalent F ε).worstCaseCoherence_eq] at hlt
    have hnot : ¬ (∀ i : n, ‖∑ j ∈ Finset.univ.erase i,
        ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_ℝ‖ ≤
        (N - 1) * (B / Real.sqrt M)) :=
      fun hall ↦ hlt.not_ge ((averageCoherence_le_iff hN (by positivity)).mpr hall)
    push Not at hnot; rcases hnot with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hi⟩⟩
  have hcol_bound (i : n) : ((badCol i).card : ℝ) ≤
      2 * (Fintype.card (n → Bool) : ℝ) * Real.exp (- ((N - 1) / (2 * M))) := by
    set c : ℝ := (N - 1) / Real.sqrt M
    have hc : 0 ≤ c := div_nonneg hN1_pos.le (Real.sqrt_nonneg _)
    set a : n → ℝ := fun j ↦ if j = i then 0 else ⟪frameCol F i, frameCol F j⟫_ℝ
    have hsum_a : (∑ j : n, a j ^ 2) ≤ (N - 1) * B ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [a, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      calc ∑ j ∈ Finset.univ.erase i, (if j = i then 0 else ⟪frameCol F i, frameCol F j⟫_ℝ) ^ 2
          ≤ ∑ _j ∈ Finset.univ.erase i, B ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            simp only [hne, ↓reduceIte]; rw [← sq_abs, ← Real.norm_eq_abs]
            exact (sq_le_sq₀ (norm_nonneg _) hB).mpr
              (norm_inner_le_worstCaseCoherence F hne.symm)
        _ = (N - 1) * B ^ 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hbad_eq : badCol i = Finset.univ.filter (fun ε : n → Bool ↦
        c * B < |∑ j : n, rademacherSign (ε j) * a j|) := by
      ext ε
      simp only [badCol, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [norm_sum_inner_flipFrame_erase, Real.norm_eq_abs]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      have hsum_eq : (∑ j ∈ Finset.univ.erase i,
          rademacherSign (ε j) * ⟪frameCol F i, frameCol F j⟫_ℝ) =
          ∑ j : n, rademacherSign (ε j) * a j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [a, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hsum_eq, show (N - 1) * (B / Real.sqrt M) = c * B by dsimp [c]; ring]
    rw [hbad_eq]
    have htail := rademacher_abs_tail_real_scaled a hB hc hN1_pos hsum_a
    have hexp : c ^ 2 / (2 * (N - 1)) = (N - 1) / (2 * M) := by
      dsimp [c]; rw [div_pow, Real.sq_sqrt hM_pos.le]; field_simp [hN1_pos.ne', hM_pos.ne']
    rwa [hexp] at htail
  have hcard : ((Finset.univ.filter (fun ε : n → Bool ↦
      worstCaseCoherence (flipFrame F ε) / Real.sqrt M <
        averageCoherence (flipFrame F ε))).card : ℝ) ≤
      ∑ i : n, ((badCol i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc ((Finset.univ.filter (fun ε : n → Bool ↦
          worstCaseCoherence (flipFrame F ε) / Real.sqrt M <
            averageCoherence (flipFrame F ε))).card : ℝ)
      ≤ ∑ i : n, ((badCol i).card : ℝ) := hcard
    _ ≤ ∑ _i : n, (2 * (Fintype.card (n → Bool) : ℝ) * Real.exp (- ((N - 1) / (2 * M)))) :=
        Finset.sum_le_sum fun i _ ↦ hcol_bound i
    _ = 2 * N * (Fintype.card (n → Bool) : ℝ) * Real.exp (- ((N - 1) / (2 * M))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### 4. The Four Tail Bounds for Standard Gaussian Matrices -/

/-- **Event `E₁` (spectral norm of `G`)**: for `M ≥ 1` and `N ≥ 1`,
`P(‖G‖₂ > √M + √N + √(2 log N)) ≤ N⁻¹`. -/
theorem measureReal_spectralNorm_stdGaussianMatrix_gt_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (stdGaussianMatrix M N).real
      {G | Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N) < spectralNorm G} ≤
      (N : ℝ)⁻¹ := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  let Iₘ : Matrix (Fin M) (Fin M) ℝ := 1
  let Iₙ : Matrix (Fin N) (Fin N) ℝ := 1
  have hnorm_m : ‖Iₘ.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    change ‖Iₘ‖ = 1
    rw [show Iₘ = Matrix.diagonal (fun _ : Fin M ↦ (1 : ℝ)) from Matrix.diagonal_one.symm,
      Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  have hnorm_n : ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    change ‖Iₙ‖ = 1
    rw [show Iₙ = Matrix.diagonal (fun _ : Fin N ↦ (1 : ℝ)) from Matrix.diagonal_one.symm,
      Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  have htr_m : (Iₘᵀ * Iₘ).trace = (M : ℝ) := by simp [Iₘ, Matrix.trace_one, Fintype.card_fin]
  have htr_n : (Iₙᵀ * Iₙ).trace = (N : ℝ) := by simp [Iₙ, Matrix.trace_one, Fintype.card_fin]
  have hbound := measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le Iₘ Iₙ
    (u := Real.sqrt (2 * Real.log N)) (Real.sqrt_nonneg _)
  have hset : {G : Matrix (Fin M) (Fin N) ℝ |
      Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N) < spectralNorm G} =
      {G | ‖Iₘ.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Iₙᵀ * Iₙ).trace +
          Real.sqrt (Iₘᵀ * Iₘ).trace * ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ +
          Real.sqrt (2 * Real.log N) * ‖Iₘ.toEuclideanLin.toContinuousLinearMap‖ *
            ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ <
        ‖(Iₘ * G * Iₙ).toEuclideanLin.toContinuousLinearMap‖} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    rw [hnorm_m, hnorm_n, htr_m, htr_n, spectralNorm_def]
    simp only [Iₘ, Iₙ, Matrix.one_mul, Matrix.mul_one]
    constructor <;> intro h <;> linarith
  have hexp : Real.exp (-(Real.sqrt (2 * Real.log N)) ^ 2 / 2) = (N : ℝ)⁻¹ := by
    rw [Real.sq_sqrt (by positivity), show -(2 * Real.log N) / 2 = -Real.log N by ring,
      Real.exp_neg, Real.exp_log hN_pos]
  rw [hset, ← hexp]
  exact hbound

private lemma real_sqrt_nat_mul_eq {k : ℕ} {x : ℝ} :
    (k : ℝ) * Real.sqrt x = Real.sqrt ((k : ℝ) ^ 2 * x) := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)]

/-- **Event `E₂` (lower tail for all column norms)**: for `N ≥ 1`,
`P(∃ j, ‖g_j‖² < M - √(8 M log N)) ≤ N⁻¹`. -/
theorem measureReal_exists_norm_frameCol_sq_lt_le (M : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (stdGaussianMatrix M N).real
      {G | ∃ j : Fin N, ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)} ≤
      (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hcol (j : Fin N) :
      (stdGaussianMatrix M N).real
        {G | ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)} ≤
        ((N : ℝ) ^ 2)⁻¹ := by
    have hlaw := hasLaw_frameCol_stdGaussianMatrix M N j
    have hq := hlaw.measureReal_inner_toEuclideanLin_lt_stdGaussian_le
      (S := (1 : Matrix (Fin M) (Fin M) ℝ)) Matrix.PosSemidef.one
      (t := 2 * Real.log N) (by positivity)
    have hone (v : EuclideanSpace ℝ (Fin M)) :
        (1 : Matrix (Fin M) (Fin M) ℝ).toEuclideanLin v = v := by
      ext i
      change ((1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ v.ofLp) i = v.ofLp i
      simp
    have hset : {G : Matrix (Fin M) (Fin N) ℝ |
        ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)} =
        {G | ⟪frameCol G j, (1 : Matrix (Fin M) (Fin M) ℝ).toEuclideanLin (frameCol G j)⟫_ℝ <
          (1 : Matrix (Fin M) (Fin M) ℝ).trace -
            2 * Real.sqrt (((1 : Matrix (Fin M) (Fin M) ℝ) * 1).trace * (2 * Real.log N))} := by
      ext G
      simp only [Set.mem_ofPred_eq, hone, real_inner_self_eq_norm_sq, Matrix.mul_one,
        Matrix.trace_one, Fintype.card_fin]
      have hsq8 : 2 * Real.sqrt ((M : ℝ) * (2 * Real.log N)) =
          Real.sqrt (8 * (M : ℝ) * Real.log N) := by
        simpa only [Nat.cast_ofNat] using
          (real_sqrt_nat_mul_eq (k := 2) (x := (M : ℝ) * (2 * Real.log N))).trans
            (by congr 1; ring)
      rw [hsq8]
    have hexp : Real.exp (-(2 * Real.log N)) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log N = ((2 : ℕ) : ℝ) * Real.log N by norm_num,
        Real.exp_nat_mul, Real.exp_log hN_pos]
    rw [hset, ← hexp]
    exact hq
  have hunion : {G : Matrix (Fin M) (Fin N) ℝ |
      ∃ j : Fin N, ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)} =
      ⋃ j ∈ (Finset.univ : Finset (Fin N)),
        {G | ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)} := by
    ext G; simp
  rw [hunion]
  calc (stdGaussianMatrix M N).real
        (⋃ j ∈ (Finset.univ : Finset (Fin N)),
          {G | ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)})
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin N)),
          (stdGaussianMatrix M N).real
            {G | ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin N)), ((N : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (N : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

private lemma measureReal_inner_normalized_pair_gt_le (M N : ℕ) {i j : Fin N} (hij : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix M N).real
      {G | frameCol G i ≠ 0 ∧ t < |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  let μ₁ : Measure (EuclideanSpace ℝ (Fin M)) := stdGaussian (EuclideanSpace ℝ (Fin M))
  let μ₂ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let S : Set (EuclideanSpace ℝ (Fin M) × (Fin M → ℝ)) :=
    {p | p.1 ≠ 0 ∧ t < |∑ k : Fin M, ((‖p.1‖)⁻¹ * p.1.ofLp k) * p.2 k|}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin M) × (Fin M → ℝ) | p.1 ≠ 0} :=
      (isClosed_singleton.preimage continuous_fst).isOpen_compl.measurableSet
    have hsum : Measurable (fun p : EuclideanSpace ℝ (Fin M) × (Fin M → ℝ) ↦
        |∑ k : Fin M, ((‖p.1‖)⁻¹ * p.1.ofLp k) * p.2 k|) := by
      refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun k _ ↦ ?_)
      have hu : Measurable (fun p : EuclideanSpace ℝ (Fin M) × (Fin M → ℝ) ↦ p.1.ofLp k) :=
        ((continuous_apply k).comp
          ((EuclideanSpace.equiv (Fin M) ℝ).continuous.comp continuous_fst)).measurable
      have hv : Measurable (fun p : EuclideanSpace ℝ (Fin M) × (Fin M → ℝ) ↦ p.2 k) :=
        ((continuous_apply k).comp continuous_snd).measurable
      exact ((continuous_fst.norm.measurable.inv).mul hu).mul hv
    exact h1.inter (measurableSet_lt measurable_const hsum)
  have hpre : {G : Matrix (Fin M) (Fin N) ℝ |
      frameCol G i ≠ 0 ∧ t < |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|} =
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦ (frameCol G i, fun k : Fin M ↦ G k j)) ⁻¹' S := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    have hinner_eq : ⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ =
        ∑ k : Fin M, (‖frameCol G i‖⁻¹ * (frameCol G i).ofLp k) * G k j := by
      rw [frameCol_normalizeColumns, inner_smul_left, inner_frameCol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [starRingEnd_apply, star_trivial, frameCol_apply]
      ring
    rw [hinner_eq]
  have hmp := measurePreserving_twoCols_stdGaussianMatrix M N hij
  have hslice (u : EuclideanSpace ℝ (Fin M)) :
      μ₂ (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
    by_cases hu : u = 0
    · have hemp : Prod.mk u ⁻¹' S = ∅ := by ext v; simp [S, hu]
      rw [hemp, measure_empty]; positivity
    · let a : Fin M → ℝ := fun k ↦ (‖u‖)⁻¹ * u.ofLp k
      have hvar : ∑ k : Fin M, (a k) ^ 2 * ((1 : ℝ≥0) : ℝ) ≤ 1 := by
        have hsum_eq : ∑ k : Fin M, (a k) ^ 2 * ((1 : ℝ≥0) : ℝ) =
            (‖u‖)⁻¹ ^ 2 * ∑ k : Fin M, ‖u.ofLp k‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [a, NNReal.coe_one, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [hsum_eq, ← EuclideanSpace.norm_sq_eq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
      have hindep : iIndepFun (fun (k : Fin M) (v : Fin M → ℝ) ↦ v k) μ₂ :=
        iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
      have hlaw (k : Fin M) : HasLaw (fun v : Fin M → ℝ ↦ v k) (gaussianReal 0 1) μ₂ :=
        ⟨(measurable_pi_apply k).aemeasurable,
          (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) k).map_eq⟩
      have hreal := measureReal_abs_sum_mul_ge_le_of_hasLaw_gaussianReal hindep hlaw a Finset.univ
        ht zero_lt_one hvar
      have hlt_real : μ₂.real (Prod.mk u ⁻¹' S) ≤ 2 * Real.exp (-t ^ 2 / 2) := by
        refine (measureReal_mono (s₂ := {v : Fin M → ℝ | t ≤ |∑ k : Fin M, a k * v k|})
          (fun v hv ↦ by simpa [S, a] using le_of_lt (Set.mem_preimage.mp hv).2)).trans ?_
        simpa [mul_one] using hreal
      rw [← MeasureTheory.ofReal_measureReal (measure_ne_top μ₂ _)]
      exact ENNReal.ofReal_le_ofReal hlt_real
  have hprod_le : (μ₁.prod μ₂) S ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
    rw [Measure.prod_apply hS_meas]
    calc ∫⁻ u, μ₂ (Prod.mk u ⁻¹' S) ∂μ₁
        ≤ ∫⁻ _u, ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) ∂μ₁ := lintegral_mono hslice
      _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by simp
  rw [hpre, Measure.real, hmp.measure_preimage hS_meas.nullMeasurableSet]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Event `E₃` (pairwise inner products between normalized and unnormalized distinct columns)**:
for `N ≥ 2`, `P(∃ i ≠ j, g_i ≠ 0 ∧ |⟨f_i, g_j⟩| > √(15 log N)) ≤ N⁻¹`. -/
theorem measureReal_exists_inner_normalized_gt_le (M : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (stdGaussianMatrix M N).real
      {G | ∃ i j : Fin N, i ≠ j ∧ frameCol G i ≠ 0 ∧
        Real.sqrt (15 * Real.log N) < |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|} ≤
      (N : ℝ)⁻¹ := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hunion : {G : Matrix (Fin M) (Fin N) ℝ |
      ∃ i j : Fin N, i ≠ j ∧ frameCol G i ≠ 0 ∧
        Real.sqrt (15 * Real.log N) < |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|} =
      ⋃ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        {G | frameCol G p.1 ≠ 0 ∧ Real.sqrt (15 * Real.log N) <
          |⟪frameCol (normalizeColumns G) p.1, frameCol G p.2⟫_ℝ|} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_offDiag, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, j, hij, hi, hlt⟩; exact ⟨(i, j), hij, hi, hlt⟩
    · rintro ⟨⟨i, j⟩, hij, hi, hlt⟩; exact ⟨i, j, hij, hi, hlt⟩
  have hexp_le : Real.exp (-(Real.sqrt (15 * Real.log N)) ^ 2 / 2) ≤ ((N : ℝ) ^ 4)⁻¹ := by
    rw [Real.sq_sqrt (by positivity)]
    have hle : -(15 * Real.log N) / 2 ≤ -((4 : ℕ) * Real.log N) := by push_cast; linarith
    calc Real.exp (-(15 * Real.log N) / 2)
        ≤ Real.exp (-((4 : ℕ) * Real.log N)) := Real.exp_le_exp.mpr hle
      _ = ((N : ℝ) ^ 4)⁻¹ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN_pos]
  have hcard_le : ((Finset.univ : Finset (Fin N)).offDiag.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hnat : (Finset.univ : Finset (Fin N)).offDiag.card ≤ N * N := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]; exact Nat.sub_le _ _
    have hcast : ((Finset.univ : Finset (Fin N)).offDiag.card : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
      exact_mod_cast hnat
    linarith [sq (N : ℝ)]
  rw [hunion]
  calc (stdGaussianMatrix M N).real
        (⋃ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          {G | frameCol G p.1 ≠ 0 ∧ Real.sqrt (15 * Real.log N) <
            |⟪frameCol (normalizeColumns G) p.1, frameCol G p.2⟫_ℝ|})
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          (stdGaussianMatrix M N).real
            {G | frameCol G p.1 ≠ 0 ∧ Real.sqrt (15 * Real.log N) <
              |⟪frameCol (normalizeColumns G) p.1, frameCol G p.2⟫_ℝ|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          (2 * Real.exp (-(Real.sqrt (15 * Real.log N)) ^ 2 / 2)) :=
        Finset.sum_le_sum fun p hp ↦
          measureReal_inner_normalized_pair_gt_le M N (Finset.mem_offDiag.mp hp).2.2
            (Real.sqrt_nonneg _)
    _ = ((Finset.univ : Finset (Fin N)).offDiag.card : ℝ) *
          (2 * Real.exp (-(Real.sqrt (15 * Real.log N)) ^ 2 / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * (2 * ((N : ℝ) ^ 4)⁻¹) :=
        mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
          (by positivity) (by positivity)
    _ ≤ (N : ℝ)⁻¹ := by
        rw [show (N : ℝ) ^ 2 * (2 * ((N : ℝ) ^ 4)⁻¹) = 2 / (N : ℝ) ^ 2 by
          field_simp [hN_pos.ne']]
        rw [div_le_iff₀ (pow_pos hN_pos 2), inv_mul_eq_div, le_div_iff₀ hN_pos]
        nlinarith

/-- **Event `E₄` (average coherence via sign-flip invariance and real Rademacher Hoeffding)**:
for `M ≥ 1`, `N ≥ 2`, and `M ≤ (N - 1) / (4 log N)`,
`P(ν_F > μ_F / √M) ≤ 2 N⁻¹`. -/
theorem measureReal_averageCoherence_normalizeColumns_gt_le {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N)
    (hM_hi : (M : ℝ) ≤ ((N : ℝ) - 1) / (4 * Real.log (N : ℝ))) :
    (stdGaussianMatrix M N).real
      {G | worstCaseCoherence (normalizeColumns G) / Real.sqrt M <
        averageCoherence (normalizeColumns G)} ≤
      2 * (N : ℝ)⁻¹ := by
  classical
  let μ : Measure (Matrix (Fin M) (Fin N) ℝ) := stdGaussianMatrix M N
  let A : Set (Matrix (Fin M) (Fin N) ℝ) :=
    {G | worstCaseCoherence (normalizeColumns G) / Real.sqrt M <
      averageCoherence (normalizeColumns G)}
  let oneFn : Matrix (Fin M) (Fin N) ℝ → ℝ := 1
  have hA_meas : MeasurableSet A :=
    measurableSet_lt
      (((continuous_worstCaseCoherence M N).measurable.comp
        (measurable_normalizeColumns M N)).div_const (Real.sqrt M))
      ((continuous_averageCoherence M N).measurable.comp (measurable_normalizeColumns M N))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hcard_bool_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]; positivity
  have hflip_pre (ε : Fin N → Bool) :
      μ.real A = ∫ G, ((fun G ↦ flipFrame G ε) ⁻¹' A).indicator oneFn G ∂μ := by
    have hmp := measurePreserving_flipFrame_stdGaussianMatrix M N ε
    have hpre_meas : MeasurableSet ((fun G ↦ flipFrame G ε) ⁻¹' A) := hmp.measurable hA_meas
    rw [show ∫ G, ((fun G ↦ flipFrame G ε) ⁻¹' A).indicator oneFn G ∂μ =
        μ.real ((fun G ↦ flipFrame G ε) ⁻¹' A) from integral_indicator_one hpre_meas,
      Measure.real, Measure.real, hmp.measure_preimage hA_meas.nullMeasurableSet]
  have hint_ind (ε : Fin N → Bool) :
      Integrable (fun G ↦ ((fun G ↦ flipFrame G ε) ⁻¹' A).indicator oneFn G) μ :=
    (integrable_const (1 : ℝ)).indicator
      ((measurePreserving_flipFrame_stdGaussianMatrix M N ε).measurable hA_meas)
  have hsum_eq : (Fintype.card (Fin N → Bool) : ℝ) * μ.real A =
      ∫ G, (∑ ε : Fin N → Bool,
        ((fun G ↦ flipFrame G ε) ⁻¹' A).indicator oneFn G) ∂μ := by
    rw [integral_finsetSum Finset.univ fun ε _ ↦ hint_ind ε]
    simp_rw [← hflip_pre, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let C : ℝ := 2 * (N : ℝ) * (Fintype.card (Fin N → Bool) : ℝ) *
    Real.exp (- (((N : ℝ) - 1) / (2 * (M : ℝ))))
  have hpt (G : Matrix (Fin M) (Fin N) ℝ) :
      (∑ ε : Fin N → Bool, ((fun G ↦ flipFrame G ε) ⁻¹' A).indicator oneFn G) ≤ C := by
    have hcard_eq : (∑ ε : Fin N → Bool,
        ((fun G ↦ flipFrame G ε) ⁻¹' A).indicator oneFn G) =
        ((Finset.univ.filter (fun ε : Fin N → Bool ↦
          worstCaseCoherence (flipFrame (normalizeColumns G) ε) / Real.sqrt M <
            averageCoherence (flipFrame (normalizeColumns G) ε))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      by_cases hmem : flipFrame G ε ∈ A
      · have hmem' : worstCaseCoherence (flipFrame (normalizeColumns G) ε) / Real.sqrt M <
            averageCoherence (flipFrame (normalizeColumns G) ε) := by
          simpa only [A, Set.mem_ofPred_eq, normalizeColumns_flipFrame] using hmem
        have hGmem : G ∈ (fun G ↦ flipFrame G ε) ⁻¹' A := hmem
        rw [Set.indicator_of_mem hGmem, show oneFn G = 1 from rfl]
        simp [hmem']
      · have hmem' : ¬ (worstCaseCoherence (flipFrame (normalizeColumns G) ε) / Real.sqrt M <
            averageCoherence (flipFrame (normalizeColumns G) ε)) := by
          simpa only [A, Set.mem_ofPred_eq, normalizeColumns_flipFrame] using hmem
        rw [Set.indicator_of_notMem (show G ∉ (fun G ↦ flipFrame G ε) ⁻¹' A from hmem)]
        simp [hmem']
    rw [hcard_eq]
    have hM_card : 1 ≤ Fintype.card (Fin M) := by simpa [Fintype.card_fin] using hM
    have hN_card : 1 < Fintype.card (Fin N) := by simpa [Fintype.card_fin] using (by omega : 1 < N)
    simpa only [Fintype.card_fin, C] using
      card_flipFrame_averageCoherence_gt_real_le (normalizeColumns G) hM_card hN_card
  have hint_sum : Integrable (fun G ↦ ∑ ε : Fin N → Bool,
      ((fun G ↦ flipFrame G ε) ⁻¹' A).indicator oneFn G) μ :=
    integrable_finsetSum Finset.univ fun ε _ ↦ hint_ind ε
  have hint_le : (Fintype.card (Fin N → Bool) : ℝ) * μ.real A ≤ C := by
    rw [hsum_eq]
    calc ∫ G, (∑ ε : Fin N → Bool, ((fun G ↦ flipFrame G ε) ⁻¹' A).indicator oneFn G) ∂μ
        ≤ ∫ _G, C ∂μ := integral_mono hint_sum (integrable_const C) hpt
      _ = C := by simp [μ]
  have hmu_le : μ.real A ≤ 2 * (N : ℝ) * Real.exp (- (((N : ℝ) - 1) / (2 * (M : ℝ)))) := by
    have hmul : (Fintype.card (Fin N → Bool) : ℝ) * μ.real A ≤
        (Fintype.card (Fin N → Bool) : ℝ) *
          (2 * (N : ℝ) * Real.exp (- (((N : ℝ) - 1) / (2 * (M : ℝ))))) := by
      dsimp [C] at hint_le; linarith
    exact le_of_mul_le_mul_left hmul hcard_bool_pos
  have hexp_le : Real.exp (- (((N : ℝ) - 1) / (2 * (M : ℝ)))) ≤ ((N : ℝ) ^ 2)⁻¹ := by
    have h4M : 4 * (M : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (N : ℝ))).mp hM_hi
      linarith
    have h2log : 2 * Real.log (N : ℝ) ≤ ((N : ℝ) - 1) / (2 * (M : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))]; linarith
    calc Real.exp (- (((N : ℝ) - 1) / (2 * (M : ℝ))))
        ≤ Real.exp (-((2 : ℕ) * Real.log (N : ℝ))) := by
          apply Real.exp_le_exp.mpr; push_cast; linarith
      _ = ((N : ℝ) ^ 2)⁻¹ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN_pos]
  calc μ.real A
      ≤ 2 * (N : ℝ) * Real.exp (- (((N : ℝ) - 1) / (2 * (M : ℝ)))) := hmu_le
    _ ≤ 2 * (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 2 * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']

/-! ### 5. Theorem 2: Geometry of Normalized Gaussian Frames (lines 560–570) -/

private lemma sqrt_sub_sqrt_twelve_log_le_sqrt_sub_sqrt_eight {M N : ℕ}
    (hlog : 0 < Real.log (N : ℝ)) (hM_lo : 60 * Real.log (N : ℝ) ≤ (M : ℝ)) :
    0 < Real.sqrt M - Real.sqrt (12 * Real.log N) ∧
      0 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N) ∧
      Real.sqrt M - Real.sqrt (12 * Real.log N) ≤
        Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hpos1 : 0 < Real.sqrt M - Real.sqrt (12 * Real.log N) :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  have hpos2 : 0 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N) :=
    sub_pos.mpr ((Real.sqrt_lt' hM_pos).mpr (by nlinarith))
  refine ⟨hpos1, hpos2, ?_⟩
  rw [Real.le_sqrt hpos1.le hpos2.le]
  have hsq_lhs : (Real.sqrt M - Real.sqrt (12 * Real.log N)) ^ 2 =
      (M : ℝ) + 12 * Real.log N - 2 * Real.sqrt (12 * (M : ℝ) * Real.log N) := by
    have hmul : Real.sqrt M * Real.sqrt (12 * Real.log N) =
        Real.sqrt (12 * (M : ℝ) * Real.log N) := by
      rw [← Real.sqrt_mul hM_pos.le]; congr 1; ring
    nlinarith [Real.sq_sqrt hM_pos.le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 12 * Real.log N),
      hmul]
  have h1 : 12 * Real.log N ≤ 2 * Real.sqrt ((M : ℝ) * Real.log N) := by
    rw [show 2 * Real.sqrt ((M : ℝ) * Real.log N) = Real.sqrt (4 * (M : ℝ) * Real.log N) by
      simpa only [Nat.cast_ofNat] using
        (real_sqrt_nat_mul_eq (k := 2) (x := (M : ℝ) * Real.log N)).trans (by congr 1; ring)]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : Real.sqrt (8 * (M : ℝ) * Real.log N) ≤ 3 * Real.sqrt ((M : ℝ) * Real.log N) := by
    rw [show 3 * Real.sqrt ((M : ℝ) * Real.log N) = Real.sqrt (9 * (M : ℝ) * Real.log N) by
      simpa only [Nat.cast_ofNat] using
        (real_sqrt_nat_mul_eq (k := 3) (x := (M : ℝ) * Real.log N)).trans (by congr 1; ring)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : 5 * Real.sqrt ((M : ℝ) * Real.log N) ≤ 2 * Real.sqrt (12 * (M : ℝ) * Real.log N) := by
    rw [show 5 * Real.sqrt ((M : ℝ) * Real.log N) = Real.sqrt (25 * (M : ℝ) * Real.log N) by
      simpa only [Nat.cast_ofNat] using
        (real_sqrt_nat_mul_eq (k := 5) (x := (M : ℝ) * Real.log N)).trans (by congr 1; ring)]
    rw [show 2 * Real.sqrt (12 * (M : ℝ) * Real.log N) = Real.sqrt (48 * (M : ℝ) * Real.log N) by
      simpa only [Nat.cast_ofNat] using
        (real_sqrt_nat_mul_eq (k := 2) (x := 12 * (M : ℝ) * Real.log N)).trans (by congr 1; ring)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

private lemma measurableSet_gaussianFrameGoodEvent (M N : ℕ) :
    MeasurableSet {G : Matrix (Fin M) (Fin N) ℝ |
      let F := normalizeColumns G
      IsUnitNormFrame F ∧
        worstCaseCoherence F ≤
          Real.sqrt (15 * Real.log N) / (Real.sqrt M - Real.sqrt (12 * Real.log N)) ∧
        averageCoherence F ≤
          Real.sqrt (15 * Real.log N) / ((M : ℝ) - Real.sqrt (12 * (M : ℝ) * Real.log N)) ∧
        spectralNorm F ≤
          (Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N)) /
            Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N))} := by
  have hnorm_meas : Measurable (normalizeColumns (m := Fin M) (n := Fin N)) :=
    measurable_normalizeColumns M N
  have hunit :
      MeasurableSet {G : Matrix (Fin M) (Fin N) ℝ | IsUnitNormFrame (normalizeColumns G)} := by
    have heq : {G : Matrix (Fin M) (Fin N) ℝ | IsUnitNormFrame (normalizeColumns G)} =
        ⋂ j : Fin N, {G | ‖frameCol (normalizeColumns G) j‖ = 1} := by
      ext G; simp [isUnitNormFrame_iff]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun ((continuous_frameCol j).norm.measurable.comp hnorm_meas)
        measurable_const
  have hmu : MeasurableSet {G : Matrix (Fin M) (Fin N) ℝ |
      worstCaseCoherence (normalizeColumns G) ≤
        Real.sqrt (15 * Real.log N) / (Real.sqrt M - Real.sqrt (12 * Real.log N))} :=
    measurableSet_le ((continuous_worstCaseCoherence M N).measurable.comp hnorm_meas)
      measurable_const
  have hnu : MeasurableSet {G : Matrix (Fin M) (Fin N) ℝ |
      averageCoherence (normalizeColumns G) ≤
        Real.sqrt (15 * Real.log N) / ((M : ℝ) - Real.sqrt (12 * (M : ℝ) * Real.log N))} :=
    measurableSet_le ((continuous_averageCoherence M N).measurable.comp hnorm_meas)
      measurable_const
  have hspec : MeasurableSet {G : Matrix (Fin M) (Fin N) ℝ |
      spectralNorm (normalizeColumns G) ≤
        (Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N)) /
          Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N))} :=
    measurableSet_le ((continuous_spectralNorm M N).measurable.comp hnorm_meas) measurable_const
  exact hunit.inter (hmu.inter (hnu.inter hspec))

/-- **Theorem 2 (`thm.normalized gaussian frames`, lines 560–570)**:
Let `G` be a real `M × N` standard Gaussian matrix (`stdGaussianMatrix M N`), and let
`F := normalizeColumns G` be the normalized Gaussian frame with columns `f_n = g_n / ‖g_n‖`.
Provided `N ≥ 2` and `60 log N ≤ M ≤ (N - 1) / (4 log N)`, then with probability strictly
exceeding `1 - 11 N⁻¹`, `F` is a unit norm frame and simultaneously satisfies:
1. `μ_F ≤ √(15 log N) / (√M - √(12 log N))`,
2. `ν_F ≤ √(15 log N) / (M - √(12 M log N))`,
3. `‖F‖₂ ≤ (√M + √N + √(2 log N)) / √(M - √(8 M log N))`. -/
theorem geometry_of_normalized_gaussian_frames {M N : ℕ} (hN : 2 ≤ N)
    (hM_lo : 60 * Real.log (N : ℝ) ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ ((N : ℝ) - 1) / (4 * Real.log (N : ℝ))) :
    1 - 11 * (N : ℝ)⁻¹ <
      (stdGaussianMatrix M N).real {G |
        let F := normalizeColumns G
        IsUnitNormFrame F ∧
          worstCaseCoherence F ≤
            Real.sqrt (15 * Real.log N) / (Real.sqrt M - Real.sqrt (12 * Real.log N)) ∧
          averageCoherence F ≤
            Real.sqrt (15 * Real.log N) / ((M : ℝ) - Real.sqrt (12 * (M : ℝ) * Real.log N)) ∧
          spectralNorm F ≤
            (Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N)) /
              Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N))} := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM : 1 ≤ M := by
    by_contra hM0; have : M = 0 := by omega
    subst this; simp at hM_pos
  obtain ⟨hden1_pos, hrad_pos, hden_le⟩ :=
    sqrt_sub_sqrt_twelve_log_le_sqrt_sub_sqrt_eight hlog_pos hM_lo
  have hsqrt_rad_pos : 0 < Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)) :=
    Real.sqrt_pos.mpr hrad_pos
  let B₁ : Set (Matrix (Fin M) (Fin N) ℝ) :=
    {G | Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N) < spectralNorm G}
  let B₂ : Set (Matrix (Fin M) (Fin N) ℝ) :=
    {G | ∃ j : Fin N, ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)}
  let B₃ : Set (Matrix (Fin M) (Fin N) ℝ) :=
    {G | ∃ i j : Fin N, i ≠ j ∧ frameCol G i ≠ 0 ∧
      Real.sqrt (15 * Real.log N) < |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|}
  let B₄ : Set (Matrix (Fin M) (Fin N) ℝ) :=
    {G | worstCaseCoherence (normalizeColumns G) / Real.sqrt M <
      averageCoherence (normalizeColumns G)}
  let Good : Set (Matrix (Fin M) (Fin N) ℝ) := {G |
    let F := normalizeColumns G
    IsUnitNormFrame F ∧
      worstCaseCoherence F ≤
        Real.sqrt (15 * Real.log N) / (Real.sqrt M - Real.sqrt (12 * Real.log N)) ∧
      averageCoherence F ≤
        Real.sqrt (15 * Real.log N) / ((M : ℝ) - Real.sqrt (12 * (M : ℝ) * Real.log N)) ∧
      spectralNorm F ≤
        (Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N)) /
          Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N))}
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_lt measurable_const (continuous_spectralNorm M N).measurable
  have hB₂_meas : MeasurableSet B₂ := by
    have heq : B₂ = ⋃ j : Fin N,
        {G | ‖frameCol G j‖ ^ 2 < (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)} := by
      ext G; simp [B₂]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦
      measurableSet_lt ((continuous_frameCol j).norm.pow 2).measurable measurable_const
  have hB₃_meas : MeasurableSet B₃ := by
    have heq : B₃ = ⋃ i : Fin N, ⋃ j : Fin N,
        {G | i ≠ j ∧ frameCol G i ≠ 0 ∧
          Real.sqrt (15 * Real.log N) < |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|} := by
      ext G; simp [B₃]
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hne : MeasurableSet {G : Matrix (Fin M) (Fin N) ℝ | frameCol G i ≠ 0} :=
        (isClosed_singleton.preimage (continuous_frameCol i)).isOpen_compl.measurableSet
      have hinner : Measurable (fun G : Matrix (Fin M) (Fin N) ℝ ↦
          |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|) :=
        continuous_abs.measurable.comp <|
          (continuous_inner (𝕜 := ℝ)).measurable.comp <|
            ((continuous_frameCol i).measurable.comp (measurable_normalizeColumns M N)).prodMk
              (continuous_frameCol j).measurable
      have hlt : MeasurableSet {G : Matrix (Fin M) (Fin N) ℝ |
          Real.sqrt (15 * Real.log N) < |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|} :=
        measurableSet_lt measurable_const hinner
      have hset : {G : Matrix (Fin M) (Fin N) ℝ | i ≠ j ∧ frameCol G i ≠ 0 ∧
            Real.sqrt (15 * Real.log N) < |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|} =
          {G | frameCol G i ≠ 0} ∩
            {G | Real.sqrt (15 * Real.log N) <
              |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ|} := by
        ext G; simp [hij]
      rw [hset]
      exact hne.inter hlt
  have hB₄_meas : MeasurableSet B₄ :=
    measurableSet_lt
      (((continuous_worstCaseCoherence M N).measurable.comp
        (measurable_normalizeColumns M N)).div_const (Real.sqrt M))
      ((continuous_averageCoherence M N).measurable.comp (measurable_normalizeColumns M N))
  have hsub : (B₁ ∪ B₂ ∪ B₃ ∪ B₄)ᶜ ⊆ Good := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hG
    rcases hG with ⟨⟨⟨hnot1, hnot2⟩, hnot3⟩, hnot4⟩
    have hspecG : spectralNorm G ≤ Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N) :=
      not_lt.mp hnot1
    have hcol_sq (j : Fin N) :
        (M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N) ≤ ‖frameCol G j‖ ^ 2 := by
      by_contra hlt; exact hnot2 ⟨j, not_le.mp hlt⟩
    have hcol_norm (j : Fin N) :
        Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)) ≤ ‖frameCol G j‖ :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hcol_sq j⟩
    have hcol_ne (j : Fin N) : frameCol G j ≠ 0 :=
      norm_ne_zero_iff.mp (hsqrt_rad_pos.trans_le (hcol_norm j)).ne'
    have hunit : IsUnitNormFrame (normalizeColumns G) :=
      isUnitNormFrame_normalizeColumns G hcol_ne
    have hmu : worstCaseCoherence (normalizeColumns G) ≤
        Real.sqrt (15 * Real.log N) / (Real.sqrt M - Real.sqrt (12 * Real.log N)) := by
      rw [worstCaseCoherence_le_iff (div_nonneg (Real.sqrt_nonneg _) hden1_pos.le)]
      intro i j hij
      have hpair : |⟪frameCol (normalizeColumns G) i, frameCol G j⟫_ℝ| ≤
          Real.sqrt (15 * Real.log N) := by
        by_contra hlt; exact hnot3 ⟨i, j, hij, hcol_ne i, not_le.mp hlt⟩
      rw [frameCol_normalizeColumns G j, inner_smul_right, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (norm_nonneg _), inv_mul_eq_div]
      exact div_le_div₀ (Real.sqrt_nonneg _) hpair hden1_pos (hden_le.trans (hcol_norm j))
    have hnu : averageCoherence (normalizeColumns G) ≤
        Real.sqrt (15 * Real.log N) / ((M : ℝ) - Real.sqrt (12 * (M : ℝ) * Real.log N)) := by
      have hden_eq : (Real.sqrt M - Real.sqrt (12 * Real.log N)) * Real.sqrt M =
          (M : ℝ) - Real.sqrt (12 * (M : ℝ) * Real.log N) := by
        rw [sub_mul, Real.mul_self_sqrt hM_pos.le,
          ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 12 * Real.log N)]
        congr 2; ring
      calc averageCoherence (normalizeColumns G)
          ≤ worstCaseCoherence (normalizeColumns G) / Real.sqrt M := not_lt.mp hnot4
        _ ≤ (Real.sqrt (15 * Real.log N) / (Real.sqrt M - Real.sqrt (12 * Real.log N))) /
              Real.sqrt M := div_le_div_of_nonneg_right hmu (Real.sqrt_nonneg _)
        _ = Real.sqrt (15 * Real.log N) / ((M : ℝ) - Real.sqrt (12 * (M : ℝ) * Real.log N)) := by
            rw [div_div, hden_eq]
    have hspecF : spectralNorm (normalizeColumns G) ≤
        (Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N)) /
          Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N)) :=
      (spectralNorm_normalizeColumns_le G hsqrt_rad_pos hcol_norm).trans
        (div_le_div_of_nonneg_right hspecG hsqrt_rad_pos.le)
    exact ⟨hunit, hmu, hnu, hspecF⟩
  have hB_le : (stdGaussianMatrix M N).real (B₁ ∪ B₂ ∪ B₃ ∪ B₄) ≤ 5 * (N : ℝ)⁻¹ := by
    have h1 := measureReal_spectralNorm_stdGaussianMatrix_gt_le hM (by omega : 1 ≤ N)
    have h2 := measureReal_exists_norm_frameCol_sq_lt_le M (by omega : 1 ≤ N)
    have h3 := measureReal_exists_inner_normalized_gt_le M hN
    have h4 := measureReal_averageCoherence_normalizeColumns_gt_le hM hN hM_hi
    have hu1 := measureReal_union_le (μ := stdGaussianMatrix M N) (B₁ ∪ B₂ ∪ B₃) B₄
    have hu2 := measureReal_union_le (μ := stdGaussianMatrix M N) (B₁ ∪ B₂) B₃
    have hu3 := measureReal_union_le (μ := stdGaussianMatrix M N) B₁ B₂
    linarith
  have hcompl_eq : (stdGaussianMatrix M N).real (B₁ ∪ B₂ ∪ B₃ ∪ B₄)ᶜ =
      1 - (stdGaussianMatrix M N).real (B₁ ∪ B₂ ∪ B₃ ∪ B₄) :=
    probReal_compl_eq_one_sub (((hB₁_meas.union hB₂_meas).union hB₃_meas).union hB₄_meas)
  have hmono : (stdGaussianMatrix M N).real (B₁ ∪ B₂ ∪ B₃ ∪ B₄)ᶜ ≤
      (stdGaussianMatrix M N).real Good := measureReal_mono hsub
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  linarith

/-- **Theorem 2 (`thm.normalized gaussian frames`, general `HasLaw` form)**:
For any random `M × N` matrix `G` with law `stdGaussianMatrix M N` on a probability space
`(Ω, P)`, provided `N ≥ 2` and `60 log N ≤ M ≤ (N - 1) / (4 log N)`, the normalized Gaussian frame
`F = normalizeColumns G` is unit norm and satisfies bounds (i)–(iii) with probability strictly
exceeding `1 - 11 N⁻¹`. -/
theorem geometry_of_normalized_gaussian_frames_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {G : Ω → Matrix (Fin M) (Fin N) ℝ}
    (hG : HasLaw G (stdGaussianMatrix M N) P) (hN : 2 ≤ N)
    (hM_lo : 60 * Real.log (N : ℝ) ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ ((N : ℝ) - 1) / (4 * Real.log (N : ℝ))) :
    1 - 11 * (N : ℝ)⁻¹ <
      P.real {ω |
        let F := normalizeColumns (G ω)
        IsUnitNormFrame F ∧
          worstCaseCoherence F ≤
            Real.sqrt (15 * Real.log N) / (Real.sqrt M - Real.sqrt (12 * Real.log N)) ∧
          averageCoherence F ≤
            Real.sqrt (15 * Real.log N) / ((M : ℝ) - Real.sqrt (12 * (M : ℝ) * Real.log N)) ∧
          spectralNorm F ≤
            (Real.sqrt M + Real.sqrt N + Real.sqrt (2 * Real.log N)) /
              Real.sqrt ((M : ℝ) - Real.sqrt (8 * (M : ℝ) * Real.log N))} := by
  rw [hG.measureReal_eq (measurableSet_gaussianFrameGoodEvent M N)]
  exact geometry_of_normalized_gaussian_frames hN hM_lo hM_hi

end Papers.arxiv_1105_4279
