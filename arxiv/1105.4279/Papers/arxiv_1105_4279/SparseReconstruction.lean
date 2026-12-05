module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Waheed U. Bajwa, Robert
   Calderbank, "Frame Coherence and Sparse Signal Processing", arXiv:1105.4279 (v1),
   https://arxiv.org/abs/1105.4279, DOI: https://doi.org/10.1109/ISIT.2011.6034214. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1105_4279.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Papers.arxiv_1105_4279.WeakRIP
import Papers.arxiv_1105_4279.RandomSubdictionary
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import PaperLib.Probability.Concentration.GaussianLinearForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section V-B: Reconstruction of Sparse Signals from Noisy Measurements (`arXiv:1105.4279v1`)

This module formalizes Section V-B (*Reconstruction of sparse signals from noisy measurements*,
lines 772–848) of Dustin G. Mixon, Waheed U. Bajwa, and Robert Calderbank, *"Frame Coherence and
Sparse Signal Processing"*, Proc. IEEE Int. Symp. Information Theory (ISIT), 2011, pp. 663–667
(`arXiv:1105.4279v1`).

## Main declarations

* `Papers.«arxiv-1105.4279».uniformPermMeasure`: uniform probability measure on
  `Equiv.Perm (Fin N)` modelling a support `𝒦` drawn uniformly at random from all `K`-subsets of
  `{1, …, N}`.
* `Papers.«arxiv-1105.4279».complexGaussianNoiseMeasure`: proper complex-Gaussian noise law
  `𝒞𝒩(0, σ² I_M)` on `Fin M → ℂ` via `TauCeti.Probability.properComplexGaussianMeasure`, with
  `integral_norm_sq_complexGaussianNoiseMeasure` verifying `𝔼[‖e‖²] = M σ²`.
* `Papers.«arxiv-1105.4279».aboveFloorApprox_is_best_T_term_approx`: verifies that
  `aboveFloorApprox F x σ t` achieves the best `T`-term approximation error for
  `T := |𝒯_σ(t) ∩ 𝒯_μ(t)|`.
* `Papers.«arxiv-1105.4279».ost_sparse_reconstruction`: **Theorem 15 (`thm:RSP`, lines 824–848)**
  on the canonical product space `uniformPermMeasure N × complexGaussianNoiseMeasure M σ`,
  establishing support inclusion `𝒯_σ(t) ∩ 𝒯_μ(t) ⊆ K̂ ⊆ 𝒦` and both `ℓ₂` reconstruction error
  bounds `(6)` (`thmeqn:RSP_2`) and `(7)` (`thmeqn:RSP_3`) with probability strictly exceeding
  `1 - 10 N⁻¹`.
* `Papers.«arxiv-1105.4279».ost_sparse_reconstruction_of_indep`: general probability space version
  for any independent uniform random permutation `π` and complex-Gaussian noise `e`.
-/

public section

namespace Papers.arxiv_1105_4279

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### Part 1: Canonical Probability Laws for Random Support and Complex-Gaussian Noise -/

private lemma toEuclideanLin_ofLp {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma norm_toEuclideanLin_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  A.toEuclideanLin.toContinuousLinearMap.le_opNorm x

/-- Discrete measurable space on `Equiv.Perm n` (scoped to `Papers.«arxiv-1105.4279»`). -/
scoped instance instMeasurableSpacePerm (n : Type*) : MeasurableSpace (Equiv.Perm n) := ⊤

/-- Discrete measurable space proof for `Equiv.Perm n` (scoped to `Papers.«arxiv-1105.4279»`). -/
scoped instance instDiscreteMeasurableSpacePerm (n : Type*) :
    DiscreteMeasurableSpace (Equiv.Perm n) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `Equiv.Perm (Fin N)`. -/
noncomputable def uniformPermMeasure (N : ℕ) : Measure (Equiv.Perm (Fin N)) :=
  ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) • Measure.count

theorem uniformPermMeasure_def (N : ℕ) :
    uniformPermMeasure N = ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) • Measure.count := by
  rfl

/-- Proof that `uniformPermMeasure N` is a probability measure. -/
theorem isProbabilityMeasure_uniformPermMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure N) := by
  refine ⟨?_⟩
  rw [uniformPermMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe, smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  · exact ENNReal.natCast_ne_top _

theorem uniformPermMeasure_real_eq {N : ℕ} (s : Set (Equiv.Perm (Fin N))) :
    (uniformPermMeasure N).real s =
      by classical exact ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ π ∈ s).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  classical
  rw [Measure.real, uniformPermMeasure_def, smul_apply, smul_eq_mul]
  have hs : s = (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ π ∈ s :
      Set (Equiv.Perm (Fin N))) := by ext π; simp
  conv_lhs => rw [hs]
  rw [Measure.count_apply_finset, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Proper complex-Gaussian noise law `𝒞𝒩(0, σ² I_M)` on `Fin M → ℂ` (i.i.d. zero-mean
complex-Gaussian entries of variance `σ²`, lines 787–789). -/
noncomputable def complexGaussianNoiseMeasure (M : ℕ) (σ : ℝ) : Measure (Fin M → ℂ) :=
  properComplexGaussianMeasure (0 : Fin M → ℂ)
    ((σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ))

theorem complexGaussianNoiseMeasure_def (M : ℕ) (σ : ℝ) :
    complexGaussianNoiseMeasure M σ =
      properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by rfl

/-- Product probability measure on `Equiv.Perm (Fin N) × (Fin M → ℂ)` with independent uniform
support permutation and proper complex-Gaussian noise. -/
noncomputable def ostProductMeasure (M N : ℕ) (σ : ℝ) :
    Measure (Equiv.Perm (Fin N) × (Fin M → ℂ)) :=
  (uniformPermMeasure N).prod (complexGaussianNoiseMeasure M σ)

theorem ostProductMeasure_def (M N : ℕ) (σ : ℝ) :
    ostProductMeasure M N σ = (uniformPermMeasure N).prod (complexGaussianNoiseMeasure M σ) := by
  rfl

private lemma posSemidef_sigma_sq_one (M : ℕ) (σ : ℝ) :
    ((σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- Expected noise energy `𝔼[‖e‖²] = M σ²` under `complexGaussianNoiseMeasure M σ`, confirming
`snr M x σ = ‖x‖² / 𝔼[‖e‖²]` (lines 799–800). -/
theorem integral_norm_sq_complexGaussianNoiseMeasure (M : ℕ) (σ : ℝ) :
    ∫ e, ‖WithLp.toLp 2 e‖ ^ 2 ∂(complexGaussianNoiseMeasure M σ) = (M : ℝ) * σ ^ 2 := by
  have hC := posSemidef_sigma_sq_one M σ
  have hpt (e : Fin M → ℂ) : ‖WithLp.toLp 2 e‖ ^ 2 = ∑ i : Fin M, ‖e i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  simp_rw [hpt]
  rw [complexGaussianNoiseMeasure_def, integral_finsetSum Finset.univ (fun i _ ↦ by
    simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) i)]
  have hterm (i : Fin M) :
      ∫ e, ‖e i‖ ^ 2 ∂properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) = σ ^ 2 := by
    simpa [Complex.real_smul, ← Complex.ofReal_pow] using
      integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin M → ℂ) hC i
  simp [hterm]

/-! ### Part 2: Complex-Gaussian Noise Inner-Product Tail Bound -/

private lemma complexGaussianRealCovariance_sigma_sq_one (M : ℕ) (σ : ℝ) :
    complexGaussianRealCovariance ((σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      ((σ / Real.sqrt 2) ^ 2) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [complexGaussianRealCovariance_inl_inl]
      by_cases hij : i = j <;>
        simp [hij, Complex.real_smul, -Complex.ofReal_pow, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    | inr j =>
      rw [complexGaussianRealCovariance_inl_inr]
      by_cases hij : i = j <;> simp [hij, Complex.real_smul, -Complex.ofReal_pow]
  | inr i =>
    cases j with
    | inl j =>
      rw [complexGaussianRealCovariance_inr_inl]
      by_cases hij : i = j <;> simp [hij, Complex.real_smul, -Complex.ofReal_pow]
    | inr j =>
      rw [complexGaussianRealCovariance_inr_inr]
      by_cases hij : i = j <;>
        simp [hij, Complex.real_smul, -Complex.ofReal_pow, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma complexGaussianNoiseMeasure_real_inner_ge_le {M : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℂ (Fin M)) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    (complexGaussianNoiseMeasure M σ).real {e : Fin M → ℂ | r ≤ ‖⟪v, WithLp.toLp 2 e⟫_ℂ‖} ≤
      4 * Real.exp (- r ^ 2 / (2 * σ ^ 2)) := by
  set μ := complexGaussianNoiseMeasure M σ
  have : IsProbabilityMeasure μ := by
    rw [show μ = properComplexGaussianMeasure _ _ from complexGaussianNoiseMeasure_def M σ]
    infer_instance
  set s : ℝ := σ / Real.sqrt 2
  have hs_pos : 0 < s := by positivity
  set E := EuclideanSpace ℝ (Fin M ⊕ Fin M)
  set S : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ :=
    (s ^ 2) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ)
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg s)
  have hmap_real : μ.map (complexToRealEuclidean (Fin M)) = multivariateGaussian (0 : E) S := by
    rw [show μ = properComplexGaussianMeasure _ _ from complexGaussianNoiseMeasure_def M σ,
      map_complexToRealEuclidean_properComplexGaussianMeasure,
      complexGaussianRealCovariance_sigma_sq_one M σ, map_zero]
  have hinner_tail (w : Fin M → ℂ) (hw : ‖WithLp.toLp 2 w‖ = 1) :
      μ.real {e : Fin M → ℂ | r / Real.sqrt 2 ≤ |(⟪WithLp.toLp 2 w, WithLp.toLp 2 e⟫_ℂ).re|} ≤
        2 * Real.exp (- r ^ 2 / (2 * σ ^ 2)) := by
    let u : E := complexToRealEuclidean (Fin M) w
    have hu_norm : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      have hw_sq : ∑ i : Fin M, ‖w i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hw, one_pow]
      rw [← hw_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [u, complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs,
        sq_abs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre_eq (e : Fin M → ℂ) :
        (⟪WithLp.toLp 2 w, WithLp.toLp 2 e⟫_ℂ).re = ⟪u, complexToRealEuclidean (Fin M) e⟫_ℝ := by
      rw [inner_complexToRealEuclidean]
      congr 1
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
    have hm_inner : Measurable (fun y : E ↦ ⟪u, y⟫_ℝ) := by fun_prop
    have hm_toReal : Measurable (complexToRealEuclidean (Fin M)) :=
      (complexToRealEuclidean (Fin M)).continuous.measurable
    have hm_mul : Measurable (fun x : ℝ ↦ s * x) := by fun_prop
    have hm_comp : Measurable (fun e : Fin M → ℂ ↦ ⟪u, complexToRealEuclidean (Fin M) e⟫_ℝ) :=
      hm_inner.comp hm_toReal
    have hlaw_u : (μ.map (fun e : Fin M → ℂ ↦ ⟪u, complexToRealEuclidean (Fin M) e⟫_ℝ)) =
        (gaussianReal 0 1).map (fun x : ℝ ↦ s * x) := by
      have h1 : (μ.map (fun e : Fin M → ℂ ↦ ⟪u, complexToRealEuclidean (Fin M) e⟫_ℝ)) =
          (μ.map (complexToRealEuclidean (Fin M))).map (fun y : E ↦ ⟪u, y⟫_ℝ) :=
        (Measure.map_map hm_inner hm_toReal).symm
      rw [h1, hmap_real, map_inner_multivariateGaussian (0 : E) u hS_psd, inner_zero_right]
      have hvar : (⟪u, S.toEuclideanLin u⟫_ℝ).toNNReal = ⟨s ^ 2, sq_nonneg s⟩ := by
        have hSu : S.toEuclideanLin u = (s ^ 2) • u := by
          ext k; simp [S, Matrix.toEuclideanLin]; rfl
        rw [hSu, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
        exact Real.toNNReal_of_nonneg (sq_nonneg s)
      rw [hvar, gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply Subtype.ext; simp [sq]
    let A : Set ℝ := {y : ℝ | r / Real.sqrt 2 ≤ |y|}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
    have hpre : {e : Fin M → ℂ | r / Real.sqrt 2 ≤ |(⟪WithLp.toLp 2 w, WithLp.toLp 2 e⟫_ℂ).re|} =
        (fun e : Fin M → ℂ ↦ ⟪u, complexToRealEuclidean (Fin M) e⟫_ℝ) ⁻¹' A := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, hre_eq e]
    rw [hpre, Measure.real, ← Measure.map_apply hm_comp hA_meas, hlaw_u,
      Measure.map_apply hm_mul hA_meas]
    have hpre_s : (fun x : ℝ ↦ s * x) ⁻¹' A = {x : ℝ | (r / σ) ≤ |x|} := by
      ext x
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, abs_mul, abs_of_pos hs_pos]
      constructor <;> intro h
      · rw [div_le_iff₀ hσ]
        have h1 : r / Real.sqrt 2 ≤ (σ / Real.sqrt 2) * |x| := h
        have h2 := (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp h1
        have h3 : (σ / Real.sqrt 2) * |x| * Real.sqrt 2 = |x| * σ := by
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        linarith
      · have h1 := (div_le_iff₀ hσ).mp h
        have h2 : r / Real.sqrt 2 ≤ (|x| * σ) / Real.sqrt 2 :=
          div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
        linarith [show (|x| * σ) / Real.sqrt 2 = (σ / Real.sqrt 2) * |x| by ring]
    rw [hpre_s]
    have hbound := gaussianLinearForm_stdNormal_witness.2.2 (r / σ) (div_nonneg hr hσ.le)
    have hexp_eq : -(r / σ) ^ 2 / 2 = -r ^ 2 / (2 * σ ^ 2) := by
      field_simp [hσ.ne']
    rw [hexp_eq] at hbound
    exact hbound
  have hsub : {e : Fin M → ℂ | r ≤ ‖⟪v, WithLp.toLp 2 e⟫_ℂ‖} ⊆
      {e : Fin M → ℂ | r / Real.sqrt 2 ≤ |(⟪v, WithLp.toLp 2 e⟫_ℂ).re|} ∪
      {e : Fin M → ℂ | r / Real.sqrt 2 ≤ |(⟪WithLp.toLp 2 (fun i ↦ Complex.I * v.ofLp i),
        WithLp.toLp 2 e⟫_ℂ).re|} := by
    intro e he
    simp only [Set.mem_union, Set.mem_ofPred_eq] at he ⊢
    by_contra hnot
    push Not at hnot
    have him_eq : (⟪WithLp.toLp 2 (fun i ↦ Complex.I * v.ofLp i), WithLp.toLp 2 e⟫_ℂ).re =
        (⟪v, WithLp.toLp 2 e⟫_ℂ).im := by
      have h1 : ⟪WithLp.toLp 2 (fun i ↦ Complex.I * v.ofLp i), WithLp.toLp 2 e⟫_ℂ =
          (-Complex.I) * ⟪v, WithLp.toLp 2 e⟫_ℂ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [map_mul, Complex.conj_I]; ring
      rw [h1]; simp
    rw [him_eq] at hnot
    have hre2 : (⟪v, WithLp.toLp 2 e⟫_ℂ).re ^ 2 < r ^ 2 / 2 := by
      have h1 := sq_lt_sq' (by linarith [abs_nonneg (⟪v, WithLp.toLp 2 e⟫_ℂ).re]) hnot.1
      rwa [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have him2 : (⟪v, WithLp.toLp 2 e⟫_ℂ).im ^ 2 < r ^ 2 / 2 := by
      have h1 := sq_lt_sq' (by linarith [abs_nonneg (⟪v, WithLp.toLp 2 e⟫_ℂ).im]) hnot.2
      rwa [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have hsq : ‖⟪v, WithLp.toLp 2 e⟫_ℂ‖ ^ 2 < r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; linarith
    have hlt := lt_of_pow_lt_pow_left₀ 2 hr hsq
    linarith
  have hv_re : ‖WithLp.toLp 2 v.ofLp‖ = 1 := hv
  have hv_im : ‖WithLp.toLp 2 (fun i ↦ Complex.I * v.ofLp i)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    have hv_sq : ∑ i : Fin M, ‖v.ofLp i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
    simpa [norm_mul, Complex.norm_I] using hv_sq
  have h1 := hinner_tail v.ofLp hv_re
  have h2 := hinner_tail (fun i ↦ Complex.I * v.ofLp i) hv_im
  have hunion : μ.real {e : Fin M → ℂ | r ≤ ‖⟪v, WithLp.toLp 2 e⟫_ℂ‖} ≤
      μ.real {e : Fin M → ℂ | r / Real.sqrt 2 ≤ |(⟪v, WithLp.toLp 2 e⟫_ℂ).re|} +
      μ.real {e : Fin M → ℂ | r / Real.sqrt 2 ≤ |(⟪WithLp.toLp 2 (fun i ↦ Complex.I * v.ofLp i),
        WithLp.toLp 2 e⟫_ℂ).re|} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

/-- Union-bound noise tail for a unit norm frame `F ∈ ℂ^{M × N}` under `𝒞𝒩(0, σ² I_M)`:
`P(∃ j : Fin N, 2 σ √(log N) < ‖⟨f_j, e⟩‖) ≤ 4 N⁻¹` whenever `2 ≤ N` and `0 < σ`. -/
theorem complexGaussianNoiseMeasure_exists_inner_gt_le {M N : ℕ} (hN : 2 ≤ N)
    {F : Matrix (Fin M) (Fin N) ℂ} (hF : IsUnitNormFrame F) {σ : ℝ} (hσ : 0 < σ) :
    (complexGaussianNoiseMeasure M σ).real
      {e : Fin M → ℂ | ∃ j : Fin N,
        2 * σ * Real.sqrt (Real.log (N : ℝ)) < ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖} ≤
      4 * (N : ℝ)⁻¹ := by
  have : IsProbabilityMeasure (complexGaussianNoiseMeasure M σ) := by
    rw [complexGaussianNoiseMeasure_def]; infer_instance
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  set r : ℝ := 2 * σ * Real.sqrt (Real.log (N : ℝ))
  have hr_nonneg : 0 ≤ r := by positivity
  have hset : {e : Fin M → ℂ | ∃ j : Fin N, r < ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin N)),
        {e : Fin M → ℂ | r ≤ ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖} := by
    intro e ⟨j, hj⟩
    exact Set.mem_biUnion (Finset.mem_univ j) hj.le
  have hexp : Real.exp (- r ^ 2 / (2 * σ ^ 2)) = (N : ℝ)⁻¹ ^ 2 := by
    have hr_sq : r ^ 2 = 4 * σ ^ 2 * Real.log (N : ℝ) := by
      simp only [r, mul_pow, Real.sq_sqrt hlog_pos.le]; ring
    have harg : - r ^ 2 / (2 * σ ^ 2) = - (2 * Real.log (N : ℝ)) := by
      rw [hr_sq]; field_simp [hσ.ne']; ring
    rw [harg, Real.exp_neg, show (2 : ℝ) * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by
      norm_num, Real.exp_nat_mul, Real.exp_log hN_pos, inv_pow]
  calc (complexGaussianNoiseMeasure M σ).real
        {e : Fin M → ℂ | ∃ j : Fin N, r < ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖}
      ≤ (complexGaussianNoiseMeasure M σ).real
          (⋃ j ∈ (Finset.univ : Finset (Fin N)),
            {e : Fin M → ℂ | r ≤ ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖}) :=
        measureReal_mono hset (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin N)),
          (complexGaussianNoiseMeasure M σ).real
            {e : Fin M → ℂ | r ≤ ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin N)), (4 * Real.exp (- r ^ 2 / (2 * σ ^ 2))) :=
        Finset.sum_le_sum fun j _ ↦
          complexGaussianNoiseMeasure_real_inner_ge_le hσ (frameCol F j) (hF.norm_frameCol j)
            hr_nonneg
    _ = (N : ℝ) * (4 * (N : ℝ)⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp]
    _ = 4 * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']

/-! ### Part 3: Deterministic Linear-Algebraic Guarantees for One-Step Thresholding -/

private lemma ostThreshold_eq_max {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    (F : Matrix (Fin M) (Fin N) ℂ) (x : Fin N → ℂ) {σ t : ℝ} (hσ : 0 < σ) :
    ostThreshold F x σ t =
      max ((10 / t) * worstCaseCoherence F * ‖WithLp.toLp 2 x‖ *
          Real.sqrt (2 * Real.log (N : ℝ)))
        ((2 / (1 - t)) * σ * Real.sqrt (Real.log (N : ℝ))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [ostThreshold_def, snr_def, Fintype.card_fin, Fintype.card_fin,
    mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
  congr 1
  · have hrad : (M : ℝ) * (‖WithLp.toLp 2 x‖ ^ 2 / ((M : ℝ) * σ ^ 2)) =
        (‖WithLp.toLp 2 x‖ / σ) ^ 2 := by
      field_simp [hM_pos.ne', hσ.ne']
    have hsqrt1 : Real.sqrt (2 * σ ^ 2 * Real.log (N : ℝ)) =
        σ * Real.sqrt (2 * Real.log (N : ℝ)) := by
      rw [show 2 * σ ^ 2 * Real.log (N : ℝ) = σ ^ 2 * (2 * Real.log (N : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
    rw [hrad, Real.sqrt_sq (div_nonneg (norm_nonneg _) hσ.le), hsqrt1]
    field_simp [hσ.ne']
  · have hsqrt1 : Real.sqrt (2 * σ ^ 2 * Real.log (N : ℝ)) =
        Real.sqrt 2 * σ * Real.sqrt (Real.log (N : ℝ)) := by
      rw [show 2 * σ ^ 2 * Real.log (N : ℝ) = 2 * σ ^ 2 * Real.log (N : ℝ) from rfl,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
    rw [hsqrt1]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 2 * σ * Real.sqrt (Real.log (N : ℝ)) * (Real.sqrt 2 / (1 - t))
        = (Real.sqrt 2 * Real.sqrt 2) / (1 - t) * σ * Real.sqrt (Real.log (N : ℝ)) := by ring
      _ = (2 / (1 - t)) * σ * Real.sqrt (Real.log (N : ℝ)) := by rw [h2]

/-- Characterization of `𝒯_σ(t) ∩ 𝒯_μ(t)` as the superlevel set `{j | 2 * λ < ‖x j‖}` for
`λ = ostThreshold F x σ t`. -/
theorem mem_floorInter_iff_two_mul_ostThreshold_lt {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    (F : Matrix (Fin M) (Fin N) ℂ) (x : Fin N → ℂ) {σ t : ℝ} (hσ : 0 < σ) (j : Fin N) :
    j ∈ noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t ↔
      2 * ostThreshold F x σ t < ‖x j‖ := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Finset.mem_inter, mem_noiseFloorSupport_iff, mem_selfInterferenceFloorSupport_iff,
    Fintype.card_fin, ostThreshold_eq_max hM hN F x hσ, mul_max_of_nonneg _ _ (by norm_num),
    max_lt_iff]
  have h1 : 2 * ((10 / t) * worstCaseCoherence F * ‖WithLp.toLp 2 x‖ *
      Real.sqrt (2 * Real.log (N : ℝ))) =
      (20 / t) * worstCaseCoherence F * ‖WithLp.toLp 2 x‖ *
        Real.sqrt (2 * Real.log (N : ℝ)) := by ring
  have h2 : 2 * ((2 / (1 - t)) * σ * Real.sqrt (Real.log (N : ℝ))) =
      (2 * Real.sqrt 2 / (1 - t)) * Real.sqrt (2 * σ ^ 2 * Real.log (N : ℝ)) := by
    have hsqrt1 : Real.sqrt (2 * σ ^ 2 * Real.log (N : ℝ)) =
        Real.sqrt 2 * σ * Real.sqrt (Real.log (N : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
    rw [hsqrt1]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 2 * ((2 / (1 - t)) * σ * Real.sqrt (Real.log (N : ℝ)))
        = (2 * (Real.sqrt 2 * Real.sqrt 2) / (1 - t)) * σ * Real.sqrt (Real.log (N : ℝ)) := by
          rw [hsq]; ring
      _ = (2 * Real.sqrt 2 / (1 - t)) * (Real.sqrt 2 * σ * Real.sqrt (Real.log (N : ℝ))) := by
          ring
  rw [h1, h2, and_comm]

/-- Best `T`-term approximation property of `aboveFloorApprox F x σ t` for
`T := |𝒯_σ(t) ∩ 𝒯_μ(t)|` (Section V-B, lines 841–856). -/
theorem aboveFloorApprox_is_best_T_term_approx {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    (F : Matrix (Fin M) (Fin N) ℂ) (x : Fin N → ℂ) {σ t : ℝ} (hσ : 0 < σ)
    (z : Fin N → ℂ)
    (hz : IsKSparse (noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t).card z) :
    ‖WithLp.toLp 2 (x - aboveFloorApprox F x σ t)‖ ≤ ‖WithLp.toLp 2 (x - z)‖ := by
  classical
  set A : Finset (Fin N) := noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t
  set B : Finset (Fin N) := supportFinset z
  have hBA : B.card ≤ A.card := isKSparse_iff.mp hz
  set τ : ℝ := 2 * ostThreshold F x σ t
  set τ₀ : ℝ := max 0 τ
  have hτ₀_nonneg : 0 ≤ τ₀ := le_max_left _ _
  have hmemA (j : Fin N) : j ∈ A ↔ τ < ‖x j‖ :=
    mem_floorInter_iff_two_mul_ostThreshold_lt hM hN F x hσ j
  have hA_ge (i : Fin N) (hi : i ∈ A) : τ₀ ^ 2 ≤ ‖x i‖ ^ 2 := by
    have h1 : τ₀ ≤ ‖x i‖ := max_le (norm_nonneg _) ((hmemA i).mp hi).le
    exact (sq_le_sq₀ hτ₀_nonneg (norm_nonneg _)).mpr h1
  have hA_le (j : Fin N) (hj : j ∉ A) : ‖x j‖ ^ 2 ≤ τ₀ ^ 2 := by
    have h1 : ‖x j‖ ≤ τ := not_lt.mp (fun h ↦ hj ((hmemA j).mpr h))
    exact (sq_le_sq₀ (norm_nonneg _) hτ₀_nonneg).mpr (h1.trans (le_max_right _ _))
  have hcard_sdiff : (B \ A).card ≤ (A \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter A B
    rw [Finset.inter_comm] at h2
    omega
  have hdiff : ∑ j ∈ B \ A, ‖x j‖ ^ 2 ≤ ∑ i ∈ A \ B, ‖x i‖ ^ 2 := by
    calc ∑ j ∈ B \ A, ‖x j‖ ^ 2
        ≤ ∑ _j ∈ B \ A, τ₀ ^ 2 := Finset.sum_le_sum fun j hj ↦ hA_le j (Finset.mem_sdiff.mp hj).2
      _ = ((B \ A).card : ℝ) * τ₀ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A \ B).card : ℝ) * τ₀ ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_sdiff) (sq_nonneg _)
      _ = ∑ _i ∈ A \ B, τ₀ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A \ B, ‖x i‖ ^ 2 := Finset.sum_le_sum fun i hi ↦ hA_ge i (Finset.mem_sdiff.mp hi).1
  have hLHS : ‖WithLp.toLp 2 (x - aboveFloorApprox F x σ t)‖ ^ 2 = ∑ j ∈ Aᶜ, ‖x j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsub : ∑ j : Fin N, ‖(x - aboveFloorApprox F x σ t) j‖ ^ 2 =
        ∑ j ∈ Aᶜ, ‖(x - aboveFloorApprox F x σ t) j‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ Aᶜ) fun j _ hj ↦ ?_).symm
      have hjA : j ∈ A := by simpa using hj
      have heq : (x - aboveFloorApprox F x σ t) j = 0 := by
        simp only [Pi.sub_apply, aboveFloorApprox_def, restrictToFinset_apply,
          show noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t = A from rfl,
          hjA, ↓reduceIte, sub_self]
      rw [heq, norm_zero, zero_pow two_ne_zero]
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjA : j ∉ A := by simpa using hj
    have heq : (x - aboveFloorApprox F x σ t) j = x j := by
      simp only [Pi.sub_apply, aboveFloorApprox_def, restrictToFinset_apply,
        show noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t = A from rfl,
        hjA, ↓reduceIte, sub_zero]
    rw [heq]
  have hRHS : ∑ j ∈ Bᶜ, ‖x j‖ ^ 2 ≤ ‖WithLp.toLp 2 (x - z)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∑ j ∈ Bᶜ, ‖(x - z) j‖ ^ 2 ≤ ∑ j : Fin N, ‖(x - z) j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj ↦ ?_)) hle
    have hzj : z j = 0 := by
      by_contra hne
      exact (Finset.mem_compl.mp hj) (mem_supportFinset_iff.mpr hne)
    simp [hzj]
  have hAc : Aᶜ = (Aᶜ ∩ Bᶜ) ∪ (B \ A) := by
    ext j; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hBc : Bᶜ = (Aᶜ ∩ Bᶜ) ∪ (A \ B) := by
    ext j; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisjA : Disjoint (Aᶜ ∩ Bᶜ) (B \ A) := Finset.disjoint_left.mpr fun j h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp h1).2) (Finset.mem_sdiff.mp h2).1
  have hdisjB : Disjoint (Aᶜ ∩ Bᶜ) (A \ B) := Finset.disjoint_left.mpr fun j h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp h1).1) (Finset.mem_sdiff.mp h2).1
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hLHS, hAc, Finset.sum_union hdisjA]
  calc ∑ j ∈ Aᶜ ∩ Bᶜ, ‖x j‖ ^ 2 + ∑ j ∈ B \ A, ‖x j‖ ^ 2
      ≤ ∑ j ∈ Aᶜ ∩ Bᶜ, ‖x j‖ ^ 2 + ∑ i ∈ A \ B, ‖x i‖ ^ 2 := by gcongr
    _ = ∑ j ∈ Bᶜ, ‖x j‖ ^ 2 := by rw [← Finset.sum_union hdisjB, ← hBc]
    _ ≤ ‖WithLp.toLp 2 (x - z)‖ ^ 2 := hRHS

private lemma ostProxy_eq_self_plus_noise {M N : ℕ} {F : Matrix (Fin M) (Fin N) ℂ}
    (hF : IsUnitNormFrame F) (x : Fin N → ℂ) (e : Fin M → ℂ) (j : Fin N) :
    ostProxy F (F *ᵥ x + e) j =
      x j + (∑ k ∈ Finset.univ.erase j, x k * ⟪frameCol F j, frameCol F k⟫_ℂ) +
        ⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ := by
  rw [ostProxy_apply, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec]
  congr 1
  · rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : (Fᴴ * F) j j * x j = x j := by
      rw [hF.conjTranspose_mul_self_apply_self, one_mul]
    rw [hdiag]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← inner_frameCol_eq_conjTranspose_mul, mul_comm]
  · simp [PiLp.inner_apply, RCLike.inner_apply, frameCol_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, mul_comm]

private lemma crossGram_norm_le {M N : ℕ} (F : Matrix (Fin M) (Fin N) ℂ)
    {Kset S : Finset (Fin N)} (hSK : S ⊆ Kset) (v : EuclideanSpace ℂ ↥(Kset \ S)) :
    ‖((subframeMatrix F S)ᴴ * subframeMatrix F (Kset \ S)).toEuclideanLin v‖ ≤
      ‖(subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1‖ * ‖v‖ := by
  let R : Finset (Fin N) := Kset \ S
  have hRK : R ⊆ Kset := Finset.sdiff_subset
  let extR : EuclideanSpace ℂ R → EuclideanSpace ℂ Kset :=
    fun u ↦ WithLp.toLp 2 (fun j : Kset ↦ if h : j.1 ∈ R then u.ofLp ⟨j.1, h⟩ else 0)
  have hextR_norm (u : EuclideanSpace ℂ R) : ‖extR u‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change ∑ j : Kset, ‖if h : j.1 ∈ R then u.ofLp ⟨j.1, h⟩ else 0‖ ^ 2 = ∑ j : R, ‖u.ofLp j‖ ^ 2
    have h1 : ∑ j : Kset, ‖if h : j.1 ∈ R then u.ofLp ⟨j.1, h⟩ else 0‖ ^ 2 =
        ∑ j ∈ Kset, ‖if h : j ∈ R then u.ofLp ⟨j, h⟩ else 0‖ ^ 2 :=
      Finset.sum_attach Kset fun j ↦ ‖if h : j ∈ R then u.ofLp ⟨j, h⟩ else 0‖ ^ 2
    rw [h1, ← Finset.sum_subset hRK (fun j _ hj ↦ by simp [hj]),
      ← Finset.sum_attach R (fun j ↦ ‖if h : j ∈ R then u.ofLp ⟨j, h⟩ else 0‖ ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  let resS : EuclideanSpace ℂ Kset → EuclideanSpace ℂ S :=
    fun w ↦ WithLp.toLp 2 (fun i : S ↦ w.ofLp ⟨i.1, hSK i.2⟩)
  have hresS_norm (w : EuclideanSpace ℂ Kset) : ‖resS w‖ ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change ∑ i : S, ‖w.ofLp ⟨i.1, hSK i.2⟩‖ ^ 2 ≤ ∑ j : Kset, ‖w.ofLp j‖ ^ 2
    have h1 : ∑ i : S, ‖w.ofLp ⟨i.1, hSK i.2⟩‖ ^ 2 =
        ∑ i ∈ S, if h : i ∈ Kset then ‖w.ofLp ⟨i, h⟩‖ ^ 2 else 0 := by
      rw [← Finset.sum_attach S]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hSK i.2]
    have h2 : ∑ j : Kset, ‖w.ofLp j‖ ^ 2 =
        ∑ j ∈ Kset, if h : j ∈ Kset then ‖w.ofLp ⟨j, h⟩‖ ^ 2 else 0 := by
      rw [← Finset.sum_attach Kset]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    rw [h1, h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSK fun _ hj _ ↦ by simp [hj]
  have hlin : ((subframeMatrix F S)ᴴ * subframeMatrix F R).toEuclideanLin v =
      resS (((subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1).toEuclideanLin (extR v)) := by
    ext i
    rw [toEuclideanLin_ofLp]
    change (((subframeMatrix F S)ᴴ * subframeMatrix F R) *ᵥ v.ofLp) i =
      (((subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1) *ᵥ (extR v).ofLp) ⟨i.1, hSK i.2⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, subframeMatrix_apply]
    have hsum1 :
        ∑ j : Kset, ((∑ m : Fin M, star (F m i.1) * F m j.1) - if (⟨i.1, hSK i.2⟩ : Kset) = j then
          (1 : ℂ) else 0) * (extR v).ofLp j =
        ∑ j ∈ Kset, if h : j ∈ R then
          ((∑ m : Fin M, star (F m i.1) * F m j) - if i.1 = j then (1 : ℂ) else 0) *
            v.ofLp ⟨j, h⟩ else 0 := by
      rw [← Finset.sum_attach Kset]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 ∈ R
      · have hne : (⟨i.1, hSK i.2⟩ : Kset) ≠ j := fun h ↦ by
          have : i.1 = j.1 := congrArg Subtype.val h
          exact (Finset.mem_sdiff.mp hj).2 (this ▸ i.2)
        have hne' : i.1 ≠ j.1 := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ i.2)
        simp [extR, hj, hne, hne']
      · simp [extR, hj]
    rw [hsum1, ← Finset.sum_subset hRK (fun j _ hj ↦ by simp [hj]), ← Finset.sum_attach R]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_sdiff.mp j.2).2 (h ▸ i.2)
    simp [j.2, hne]
  calc ‖((subframeMatrix F S)ᴴ * subframeMatrix F R).toEuclideanLin v‖
      = ‖resS (((subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1).toEuclideanLin (extR v))‖ :=
        by rw [hlin]
    _ ≤ ‖((subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1).toEuclideanLin (extR v)‖ :=
        hresS_norm _
    _ ≤ ‖(subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1‖ * ‖extR v‖ :=
        norm_toEuclideanLin_le _ _
    _ = ‖(subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1‖ * ‖v‖ := by rw [hextR_norm]

/-- **Deterministic OST guarantee** (core algebraic step of Theorem 15, `thm:RSP`, lines 824–848):
on the event where the noise projection, self-interference, and subdictionary conditioning bounds
hold simultaneously, Algorithm 2 achieves both support inclusion `𝒯_σ(t) ∩ 𝒯_μ(t) ⊆ K̂ ⊆ 𝒦` and
the `ℓ₂` reconstruction error bounds `(6)` (`thmeqn:RSP_2`) and `(7)` (`thmeqn:RSP_3`). -/
theorem ost_deterministic_guarantee {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    {F : Matrix (Fin M) (Fin N) ℂ} (hF : IsUnitNormFrame F)
    {x : Fin N → ℂ} {Kset : Finset (Fin N)} (hsupp : supportFinset x ⊆ Kset)
    {e : Fin M → ℂ} {σ t : ℝ} (hσ : 0 < σ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hnoise : ∀ j : Fin N, ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖ ≤
      2 * σ * Real.sqrt (Real.log (N : ℝ)))
    (hself : ∀ j : Fin N, ‖∑ k ∈ Finset.univ.erase j,
      x k * ⟪frameCol F j, frameCol F k⟫_ℂ‖ ≤ t * ostThreshold F x σ t)
    (hcond : ‖(subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1‖ ≤ Real.exp (-(1 / 2 : ℝ))) :
    let y := F *ᵥ x + e
    let lam := ostThreshold F x σ t
    let K_hat := ostSupport F y lam
    let x_hat := ostReconstruct F y lam
    (noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t ⊆ K_hat ∧ K_hat ⊆ Kset) ∧
    ‖WithLp.toLp 2 (x - x_hat)‖ ≤
      c2_ost * Real.sqrt (σ ^ 2 * (K_hat.card : ℝ) * Real.log (N : ℝ)) +
        c3_ost * ‖WithLp.toLp 2 (restrictToFinset x (Kset \ K_hat))‖ ∧
    ‖WithLp.toLp 2 (x - x_hat)‖ ≤
      c2_ost * Real.sqrt (σ ^ 2 * (Kset.card : ℝ) * Real.log (N : ℝ)) +
        c3_ost * ‖WithLp.toLp 2 (x - aboveFloorApprox F x σ t)‖ := by
  classical
  dsimp only
  set y : Fin M → ℂ := F *ᵥ x + e
  set lam : ℝ := ostThreshold F x σ t
  set S : Finset (Fin N) := ostSupport F y lam
  set x_hat : Fin N → ℂ := ostReconstruct F y lam
  set R : Finset (Fin N) := Kset \ S
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hnoise_lam : 2 * σ * Real.sqrt (Real.log (N : ℝ)) ≤ (1 - t) * lam := by
    have hmax : (2 / (1 - t)) * σ * Real.sqrt (Real.log (N : ℝ)) ≤ lam := by
      rw [show lam = ostThreshold F x σ t from rfl, ostThreshold_eq_max hM hN F x hσ]
      exact le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hmax h1mt_pos.le
    have hcancel : (1 - t) * ((2 / (1 - t)) * σ * Real.sqrt (Real.log (N : ℝ))) =
        2 * σ * Real.sqrt (Real.log (N : ℝ)) := by field_simp [h1mt_pos.ne']
    linarith
  have hA_sub_S : noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t ⊆ S := by
    intro j hj
    rw [mem_ostSupport_iff]
    have h2lam : 2 * lam < ‖x j‖ :=
      (mem_floorInter_iff_two_mul_ostThreshold_lt hM hN F x hσ j).mp hj
    have hz := ostProxy_eq_self_plus_noise hF x e j
    have htri : ‖x j‖ ≤ ‖ostProxy F y j‖ +
        ‖∑ k ∈ Finset.univ.erase j, x k * ⟪frameCol F j, frameCol F k⟫_ℂ‖ +
        ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖ := by
      have hdecomp : x j = ostProxy F y j +
          (-(∑ k ∈ Finset.univ.erase j, x k * ⟪frameCol F j, frameCol F k⟫_ℂ)) +
          (-⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ) := by rw [show y = F *ᵥ x + e from rfl, hz]; ring
      calc ‖x j‖
          ≤ ‖ostProxy F y j + (-(∑ k ∈ Finset.univ.erase j,
              x k * ⟪frameCol F j, frameCol F k⟫_ℂ))‖ +
              ‖-⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖ := by rw [hdecomp]; exact norm_add_le _ _
        _ ≤ ‖ostProxy F y j‖ + ‖-(∑ k ∈ Finset.univ.erase j,
              x k * ⟪frameCol F j, frameCol F k⟫_ℂ)‖ +
              ‖-⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖ := by gcongr; exact norm_add_le _ _
        _ = _ := by rw [norm_neg, norm_neg]
    linarith [hself j, hnoise j]
  have hS_sub_K : S ⊆ Kset := by
    intro j hj
    by_contra hjK
    have hxj : x j = 0 := by
      by_contra hne
      exact hjK (hsupp (mem_supportFinset_iff.mpr hne))
    have hgt : lam < ‖ostProxy F y j‖ := mem_ostSupport_iff.mp hj
    have hz : ostProxy F y j =
        (∑ k ∈ Finset.univ.erase j, x k * ⟪frameCol F j, frameCol F k⟫_ℂ) +
          ⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ := by
      rw [show y = F *ᵥ x + e from rfl, ostProxy_eq_self_plus_noise hF x e j, hxj, zero_add]
    have hle : ‖ostProxy F y j‖ ≤
        ‖∑ k ∈ Finset.univ.erase j, x k * ⟪frameCol F j, frameCol F k⟫_ℂ‖ +
          ‖⟪frameCol F j, WithLp.toLp 2 e⟫_ℂ‖ := by rw [hz]; exact norm_add_le _ _
    linarith [hself j, hnoise j]
  set F_S : Matrix (Fin M) S ℂ := subframeMatrix F S
  set F_R : Matrix (Fin M) R ℂ := subframeMatrix F R
  let x_S : S → ℂ := fun j ↦ x j.1
  let x_R : R → ℂ := fun j ↦ x j.1
  let x_hat_S : S → ℂ := F_S.pinv *ᵥ y
  have hFx_decomp : F *ᵥ x = F_S *ᵥ x_S + F_R *ᵥ x_R := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, F_S, F_R, subframeMatrix_apply, x_S, x_R]
    have h1 : ∑ j : Fin N, F i j * x j = ∑ j ∈ Kset, F i j * x j := by
      refine (Finset.sum_subset (Finset.subset_univ Kset) fun j _ hj ↦ ?_).symm
      have hxj : x j = 0 := by
        by_contra hne; exact hj (hsupp (mem_supportFinset_iff.mpr hne))
      simp [hxj]
    have hKR : Kset = S ∪ R := (Finset.union_sdiff_of_subset hS_sub_K).symm
    have hdisj : Disjoint S R := Finset.disjoint_sdiff
    rw [h1, hKR, Finset.sum_union hdisj, ← Finset.sum_coe_sort S, ← Finset.sum_coe_sort R]
  have hnormal : (F_Sᴴ * F_S) *ᵥ (x_hat_S - x_S) = (F_Sᴴ * F_R) *ᵥ x_R + F_Sᴴ *ᵥ e := by
    rw [Matrix.mulVec_sub, Matrix.conjTranspose_mul_self_mulVec_pinv F_S y,
      show y = F *ᵥ x + e from rfl, hFx_decomp, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  have hcond_S : ‖F_Sᴴ * F_S - (1 : Matrix S S ℂ)‖ ≤ Real.exp (-(1 / 2 : ℝ)) := by
    rw [show F_S = subframeMatrix F S from rfl, norm_subframe_gram_sub_one_eq_diagInd]
    calc ‖diagInd S * (Fᴴ * F - 1) * diagInd S‖
        ≤ ‖diagInd Kset * (Fᴴ * F - 1) * diagInd Kset‖ := norm_diagInd_mono _ hS_sub_K
      _ = ‖(subframeMatrix F Kset)ᴴ * subframeMatrix F Kset - 1‖ :=
          (norm_subframe_gram_sub_one_eq_diagInd F Kset).symm
      _ ≤ Real.exp (-(1 / 2 : ℝ)) := hcond
  set u : EuclideanSpace ℂ S := WithLp.toLp 2 (x_hat_S - x_S)
  have he_lt_one : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1me_pos : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := sub_pos.mpr he_lt_one
  have hlower : (1 - Real.exp (-(1 / 2 : ℝ))) * ‖u‖ ≤ ‖(F_Sᴴ * F_S).toEuclideanLin u‖ := by
    have hsub : u = (F_Sᴴ * F_S).toEuclideanLin u - (F_Sᴴ * F_S - 1).toEuclideanLin u := by
      ext j
      simp only [WithLp.ofLp_sub, toEuclideanLin_ofLp, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.sub_apply]
      ring
    have htri : ‖u‖ ≤ ‖(F_Sᴴ * F_S).toEuclideanLin u‖ + ‖(F_Sᴴ * F_S - 1).toEuclideanLin u‖ := by
      conv_lhs => rw [hsub]
      exact norm_sub_le _ _
    have hpert : ‖(F_Sᴴ * F_S - 1).toEuclideanLin u‖ ≤ Real.exp (-(1 / 2 : ℝ)) * ‖u‖ :=
      (norm_toEuclideanLin_le _ u).trans (mul_le_mul_of_nonneg_right hcond_S (norm_nonneg u))
    linarith
  have hnoise_proj : ‖WithLp.toLp 2 (F_Sᴴ *ᵥ e)‖ ≤
      2 * Real.sqrt (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have hcoord (j : S) : ‖(F_Sᴴ *ᵥ e) j‖ ^ 2 ≤ 4 * σ ^ 2 * Real.log (N : ℝ) := by
      have heq : (F_Sᴴ *ᵥ e) j = ⟪frameCol F j.1, WithLp.toLp 2 e⟫_ℂ := by
        simp [F_S, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, subframeMatrix_apply,
          PiLp.inner_apply, RCLike.inner_apply, frameCol_apply, mul_comm]
      rw [heq]
      have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hnoise j.1)
      have h2 : (2 * σ * Real.sqrt (Real.log (N : ℝ))) ^ 2 = 4 * σ ^ 2 * Real.log (N : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nonneg]; ring
      linarith
    calc ∑ j : S, ‖(F_Sᴴ *ᵥ e) j‖ ^ 2
        ≤ ∑ _j : S, (4 * σ ^ 2 * Real.log (N : ℝ)) := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (S.card : ℝ) * (4 * σ ^ 2 * Real.log (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = 2 ^ 2 * (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) := by ring
  have hcross : ‖(F_Sᴴ * F_R).toEuclideanLin (WithLp.toLp 2 x_R)‖ ≤
      Real.exp (-(1 / 2 : ℝ)) * ‖WithLp.toLp 2 x_R‖ :=
    (crossGram_norm_le F hS_sub_K (WithLp.toLp 2 x_R)).trans
      (mul_le_mul_of_nonneg_right hcond (norm_nonneg _))
  have hupper : ‖(F_Sᴴ * F_S).toEuclideanLin u‖ ≤
      Real.exp (-(1 / 2 : ℝ)) * ‖WithLp.toLp 2 x_R‖ +
        2 * Real.sqrt (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) := by
    have heq : (F_Sᴴ * F_S).toEuclideanLin u =
        (F_Sᴴ * F_R).toEuclideanLin (WithLp.toLp 2 x_R) + WithLp.toLp 2 (F_Sᴴ *ᵥ e) := by
      ext j
      rw [WithLp.ofLp_add, Pi.add_apply, toEuclideanLin_ofLp, toEuclideanLin_ofLp]
      simpa [u, Pi.add_apply] using congrFun hnormal j
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hcross hnoise_proj)
  have hu_le : ‖u‖ ≤
      c2_ost * Real.sqrt (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) +
        (Real.exp (-(1 / 2 : ℝ)) / (1 - Real.exp (-(1 / 2 : ℝ)))) * ‖WithLp.toLp 2 x_R‖ := by
    have h1 : (1 - Real.exp (-(1 / 2 : ℝ))) * ‖u‖ ≤
        2 * Real.sqrt (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) +
          Real.exp (-(1 / 2 : ℝ)) * ‖WithLp.toLp 2 x_R‖ := by linarith
    rw [c2_ost_def]
    have h2 := (le_div_iff₀' h1me_pos).mpr h1
    linarith [show (2 * Real.sqrt (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) +
          Real.exp (-(1 / 2 : ℝ)) * ‖WithLp.toLp 2 x_R‖) / (1 - Real.exp (-(1 / 2 : ℝ))) =
        2 / (1 - Real.exp (-(1 / 2 : ℝ))) * Real.sqrt (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) +
          Real.exp (-(1 / 2 : ℝ)) / (1 - Real.exp (-(1 / 2 : ℝ))) * ‖WithLp.toLp 2 x_R‖ by ring]
  have hxR_eq : ‖WithLp.toLp 2 x_R‖ = ‖WithLp.toLp 2 (restrictToFinset x R)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have h1 : ∑ j : Fin N, ‖restrictToFinset x R j‖ ^ 2 = ∑ j ∈ R, ‖x j‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ R) (fun j _ hj ↦ by simp [hj])]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    rw [h1, ← Finset.sum_attach R]; rfl
  have hsplit_norm : ‖WithLp.toLp 2 (x - x_hat)‖ ≤ ‖u‖ + ‖WithLp.toLp 2 x_R‖ := by
    refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsq_eq : ‖WithLp.toLp 2 (x - x_hat)‖ ^ 2 = ‖u‖ ^ 2 + ‖WithLp.toLp 2 x_R‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : ∑ j : Fin N, ‖(x - x_hat) j‖ ^ 2 = ∑ j ∈ Kset, ‖(x - x_hat) j‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ Kset) fun j _ hj ↦ ?_).symm
        have hxj : x j = 0 := by
          by_contra hne; exact hj (hsupp (mem_supportFinset_iff.mpr hne))
        have hjS : j ∉ S := fun h ↦ hj (hS_sub_K h)
        simp [x_hat, ostReconstruct_def, show ostSupport F y lam = S from rfl, hxj, hjS]
      rw [h1, (Finset.union_sdiff_of_subset hS_sub_K).symm, Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      · rw [← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hxj : (x - x_hat) j.1 = -(x_hat_S - x_S) j := by
          simp only [Pi.sub_apply, x_hat, ostReconstruct_def,
            show ostSupport F y lam = S from rfl, j.2, ↓reduceDIte, x_hat_S, x_S, F_S]
          ring
        change ‖(x - x_hat) j.1‖ ^ 2 = ‖(x_hat_S - x_S) j‖ ^ 2
        rw [hxj, norm_neg]
      · rw [← Finset.sum_attach R]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjS : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
        simp [x_hat, ostReconstruct_def, show ostSupport F y lam = S from rfl, hjS, x_R]
    rw [hsq_eq]
    nlinarith [norm_nonneg u, norm_nonneg (WithLp.toLp 2 x_R)]
  have hbound2 : ‖WithLp.toLp 2 (x - x_hat)‖ ≤
      c2_ost * Real.sqrt (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) +
        c3_ost * ‖WithLp.toLp 2 (restrictToFinset x R)‖ := by
    rw [c3_ost_def, ← hxR_eq]
    linarith
  have hbound3 : ‖WithLp.toLp 2 (x - x_hat)‖ ≤
      c2_ost * Real.sqrt (σ ^ 2 * (Kset.card : ℝ) * Real.log (N : ℝ)) +
        c3_ost * ‖WithLp.toLp 2 (x - aboveFloorApprox F x σ t)‖ := by
    have hc2_nonneg : 0 ≤ c2_ost := by rw [c2_ost_def]; positivity
    have hc3_nonneg : 0 ≤ c3_ost := by rw [c3_ost_def]; positivity
    have hsqrt_le : Real.sqrt (σ ^ 2 * (S.card : ℝ) * Real.log (N : ℝ)) ≤
        Real.sqrt (σ ^ 2 * (Kset.card : ℝ) * Real.log (N : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have hcard : (S.card : ℝ) ≤ (Kset.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS_sub_K)
      gcongr
    have htail_le : ‖WithLp.toLp 2 (restrictToFinset x R)‖ ≤
        ‖WithLp.toLp 2 (x - aboveFloorApprox F x σ t)‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hjR : j ∈ R
      · have hjA : j ∉ noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t :=
          fun h ↦ (Finset.mem_sdiff.mp hjR).2 (hA_sub_S h)
        simp only [Pi.sub_apply, restrictToFinset_apply, aboveFloorApprox_def, hjR, hjA,
          ↓reduceIte, sub_zero, le_rfl]
      · simp [restrictToFinset_apply, hjR]
    exact hbound2.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsqrt_le hc2_nonneg)
      (mul_le_mul_of_nonneg_left htail_le hc3_nonneg))
  exact ⟨⟨hA_sub_S, hS_sub_K⟩, hbound2, hbound3⟩

/-! ### Part 4: Self-Interference Union Bound and Permutation Good Event -/

private lemma card_le_mul_spectralNorm_sq {M N : ℕ} {F : Matrix (Fin M) (Fin N) ℂ}
    (hF : IsUnitNormFrame F) :
    (N : ℝ) ≤ (M : ℝ) * spectralNorm F ^ 2 := by
  have hrow (i : Fin M) : ∑ j : Fin N, ‖F i j‖ ^ 2 ≤ spectralNorm F ^ 2 := by
    let e : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (Pi.single i (1 : ℂ))
    have he : ‖e‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      change ∑ k : Fin M, ‖(Pi.single i (1 : ℂ) : Fin M → ℂ) k‖ ^ 2 = 1 ^ 2
      simp [Pi.single_apply, apply_ite norm]
    have hinner (j : Fin N) : ⟪e, frameCol F j⟫_ℂ = F i j := by
      simp [e, PiLp.inner_apply, RCLike.inner_apply]
    have hsum : ∑ j : Fin N, ‖F i j‖ ^ 2 = ‖(Fᴴ).toEuclideanLin e‖ ^ 2 := by
      simp_rw [← hinner]
      rw [sum_norm_inner_frameCol_sq_eq]
      congr 1
    rw [hsum]
    have hle := norm_toEuclideanLin_le Fᴴ e
    rw [he, mul_one, Matrix.l2_opNorm_conjTranspose, ← spectralNorm_eq_l2_opNorm] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (spectralNorm_nonneg F)).mpr hle
  have htot : (N : ℝ) = ∑ i : Fin M, ∑ j : Fin N, ‖F i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
      _ = ∑ j : Fin N, ‖frameCol F j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            rw [hF.norm_frameCol j, one_pow]
      _ = ∑ j : Fin N, ∑ i : Fin M, ‖F i j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦
            norm_frameCol_sq F j
  rw [htot]
  calc ∑ i : Fin M, ∑ j : Fin N, ‖F i j‖ ^ 2
      ≤ ∑ _i : Fin M, spectralNorm F ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (M : ℝ) * spectralNorm F ^ 2 := by simp

private lemma perm_selfInterference_all_gt_le {M N K : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    {F : Matrix (Fin M) (Fin N) ℂ} (hSCP : HasStrongCoherenceProperty F)
    (hK : (K : ℝ) ≤ (N : ℝ) / (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)))
    (x₀ : Fin N → ℂ) {S₀ : Finset (Fin N)} (hS₀_card : S₀.card = K)
    (hS₀_supp : supportFinset x₀ ⊆ S₀) :
    (uniformPermMeasure N).real
      {π : Equiv.Perm (Fin N) | ∃ j : Fin N,
        10 * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ * Real.sqrt (2 * Real.log (N : ℝ)) <
          ‖∑ k ∈ Finset.univ.erase j,
            permuteVec π x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ‖} ≤
      4 * (N : ℝ)⁻¹ := by
  classical
  have : IsProbabilityMeasure (uniformPermMeasure N) := isProbabilityMeasure_uniformPermMeasure N
  rcases hasStrongCoherenceProperty_iff.mp hSCP with ⟨hF, _, hSCP2⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog_gt_half : (1 / 2 : ℝ) < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hN_pos]
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (N : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; nlinarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set B : ℝ := 10 * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ * Real.sqrt (2 * Real.log (N : ℝ))
  by_cases hzero : worstCaseCoherence F = 0 ∨ ‖WithLp.toLp 2 x₀‖ = 0
  · have hempty : {π : Equiv.Perm (Fin N) | ∃ j : Fin N,
        B < ‖∑ k ∈ Finset.univ.erase j,
          permuteVec π x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ‖} = ∅ := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro j
      have hB0 : B = 0 := by rcases hzero with h | h <;> simp [B, h]
      have hsum0 : ∑ k ∈ Finset.univ.erase j,
          permuteVec π x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases hzero with hμ | hx
        · have hle : ‖⟪frameCol F j, frameCol F k⟫_ℂ‖ ≤ 0 := by
            rw [← hμ]; exact norm_inner_le_worstCaseCoherence F (Finset.ne_of_mem_erase hk).symm
          rw [norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)), mul_zero]
        · have hx0 : x₀ = 0 := by
            have := norm_eq_zero.mp hx
            funext r
            exact congrFun (congrArg WithLp.ofLp this) r
          simp [permuteVec_apply, hx0]
      rw [hB0, hsum0, norm_zero]
    rw [hempty, measureReal_empty]
    positivity
  · push Not at hzero
    have hμ_pos : 0 < worstCaseCoherence F :=
      lt_of_le_of_ne (worstCaseCoherence_nonneg F) hzero.1.symm
    have hx_pos : 0 < ‖WithLp.toLp 2 x₀‖ := lt_of_le_of_ne (norm_nonneg _) hzero.2.symm
    have hF_sq_pos : 0 < spectralNorm F ^ 2 := by
      have hle := card_le_mul_spectralNorm_sq hF
      nlinarith
    have hc1_gt : (100 : ℝ) < c1_ost := by rw [c1_ost_def]; linarith [Real.exp_one_gt_d9]
    have hden_pos : 0 < c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ) := by positivity
    have hK_le_M : (K : ℝ) ≤ (M : ℝ) := by
      have h1 : (K : ℝ) * (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)) ≤ (N : ℝ) :=
        (le_div_iff₀ hden_pos).mp hK
      have h2 : (K : ℝ) * (c1_ost ^ 2 * Real.log (N : ℝ)) * spectralNorm F ^ 2 ≤
          (M : ℝ) * spectralNorm F ^ 2 :=
        (by linarith :
          (K : ℝ) * (c1_ost ^ 2 * Real.log (N : ℝ)) * spectralNorm F ^ 2 ≤ (N : ℝ)).trans
          (card_le_mul_spectralNorm_sq hF)
      have h3 : (K : ℝ) * (c1_ost ^ 2 * Real.log (N : ℝ)) ≤ (M : ℝ) :=
        le_of_mul_le_mul_right h2 hF_sq_pos
      have h4 : (1 : ℝ) ≤ c1_ost ^ 2 * Real.log (N : ℝ) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    have hsqrt_KM : Real.sqrt (K : ℝ) / Real.sqrt (M : ℝ) ≤ Real.sqrt (2 * Real.log (N : ℝ)) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hM_pos), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hrew (π : Equiv.Perm (Fin N)) (i : Fin N) :
        ∑ k ∈ Finset.univ.erase (π i),
          permuteVec π x₀ k * ⟪frameCol F (π i), frameCol F k⟫_ℂ =
        selfInterference F x₀ (S₀.erase i) i π := by
      rw [selfInterference_def]
      have h1 : ∑ k ∈ Finset.univ.erase (π i),
          permuteVec π x₀ k * ⟪frameCol F (π i), frameCol F k⟫_ℂ =
          ∑ r ∈ Finset.univ.erase i, x₀ r * ⟪frameCol F (π i), frameCol F (π r)⟫_ℂ := by
        refine Finset.sum_bij (fun k _ ↦ π.symm k) (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ π.symm.injective h)
          (fun r hr ↦ ⟨π r, Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hr).1 (π.injective h), Finset.mem_univ _⟩,
            π.symm_apply_apply r⟩) (fun k _ ↦ ?_)
        · exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (by
            simpa using congrArg π h), Finset.mem_univ _⟩
        · simp [permuteVec_apply]
      rw [h1]
      refine (Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ S₀))
        fun r hr hrS ↦ ?_).symm
      have hrS₀ : r ∉ S₀ := fun h ↦ hrS (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1, h⟩)
      have hxr : x₀ r = 0 := by
        by_contra hne; exact hrS₀ (hS₀_supp (mem_supportFinset_iff.mpr hne))
      simp [hxr]
    have hcover : {π : Equiv.Perm (Fin N) | ∃ j : Fin N,
        B < ‖∑ k ∈ Finset.univ.erase j,
          permuteVec π x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ‖} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin N)),
          {π : Equiv.Perm (Fin N) | B ≤ ‖selfInterference F x₀ (S₀.erase i) i π‖} := by
      intro π ⟨j, hj⟩
      refine Set.mem_biUnion (Finset.mem_univ (π.symm j)) ?_
      change B ≤ ‖selfInterference F x₀ (S₀.erase (π.symm j)) (π.symm j) π‖
      have h := hrew π (π.symm j)
      rw [π.apply_symm_apply] at h
      rw [← h]
      exact hj.le
    set s : ℝ := 9 * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ * Real.sqrt (2 * Real.log (N : ℝ))
    set V : ℝ := worstCaseCoherence F ^ 2 * ‖WithLp.toLp 2 x₀‖ ^ 2
    have hs_nonneg : 0 ≤ s := by positivity
    have hV_pos : 0 < V := by positivity
    have hexp_le : Real.exp (- s ^ 2 / (16 * V)) ≤ (N : ℝ)⁻¹ ^ 2 := by
      have hs_sq : s ^ 2 = 162 * V * Real.log (N : ℝ) := by
        simp only [s, V, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.log (N : ℝ))]
        ring
      have harg : - s ^ 2 / (16 * V) ≤ - (((2 : ℕ) : ℝ) * Real.log (N : ℝ)) := by
        rw [hs_sq]
        have hsimpl : -(162 * V * Real.log (N : ℝ)) / (16 * V) =
            -(81 / 8 : ℝ) * Real.log (N : ℝ) := by
          field_simp [hV_pos.ne']; ring
        rw [hsimpl]; norm_num; linarith
      exact (Real.exp_le_exp.mpr harg).trans_eq (by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN_pos, inv_pow])
    have hi_bound (i : Fin N) :
        (uniformPermMeasure N).real
          {π : Equiv.Perm (Fin N) | B ≤ ‖selfInterference F x₀ (S₀.erase i) i π‖} ≤
        4 * (N : ℝ)⁻¹ ^ 2 := by
      rw [uniformPermMeasure_real_eq]
      have hmean_le :
          Real.sqrt ((S₀.erase i).card : ℝ) * ‖WithLp.toLp 2 x₀‖ * averageCoherence F + s ≤ B := by
        have hcard : ((S₀.erase i).card : ℝ) ≤ (K : ℝ) := by
          rw [← hS₀_card]; exact_mod_cast Finset.card_le_card (Finset.erase_subset i S₀)
        have havg : averageCoherence F ≤ worstCaseCoherence F / Real.sqrt (M : ℝ) := by
          simpa [Fintype.card_fin] using hSCP2
        have h1 : Real.sqrt ((S₀.erase i).card : ℝ) * ‖WithLp.toLp 2 x₀‖ * averageCoherence F ≤
            Real.sqrt (K : ℝ) * ‖WithLp.toLp 2 x₀‖ *
              (worstCaseCoherence F / Real.sqrt (M : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard) (norm_nonneg _))
            havg (averageCoherence_nonneg F (by simp; omega)) (by positivity)
        have h2 : Real.sqrt (K : ℝ) * ‖WithLp.toLp 2 x₀‖ *
              (worstCaseCoherence F / Real.sqrt (M : ℝ)) =
            (Real.sqrt (K : ℝ) / Real.sqrt (M : ℝ)) * worstCaseCoherence F *
              ‖WithLp.toLp 2 x₀‖ := by ring
        have h3 : (Real.sqrt (K : ℝ) / Real.sqrt (M : ℝ)) * worstCaseCoherence F *
              ‖WithLp.toLp 2 x₀‖ ≤
            Real.sqrt (2 * Real.log (N : ℝ)) * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_KM hμ_pos.le) hx_pos.le
        simp only [B, s]; linarith
      have hfilt_sub :
          Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦
            π ∈ {π : Equiv.Perm (Fin N) | B ≤ ‖selfInterference F x₀ (S₀.erase i) i π‖}) ⊆
          Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦
            Real.sqrt ((S₀.erase i).card : ℝ) * ‖WithLp.toLp 2 x₀‖ * averageCoherence F + s ≤
              ‖selfInterference F x₀ (S₀.erase i) i π‖) := fun π hπ ↦ by
        rw [Finset.mem_filter] at hπ ⊢
        exact ⟨Finset.mem_univ _, hmean_le.trans hπ.2⟩
      have hcard_le :
          ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
            π ∈ {π : Equiv.Perm (Fin N) | B ≤ ‖selfInterference F x₀ (S₀.erase i) i π‖}).card :
              ℝ) ≤
          ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
            Real.sqrt ((S₀.erase i).card : ℝ) * ‖WithLp.toLp 2 x₀‖ * averageCoherence F + s ≤
              ‖selfInterference F x₀ (S₀.erase i) i π‖).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hfilt_sub
      exact (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)).trans
        ((perm_selfInterference_norm_tail_le F (by simp; omega) x₀ (S₀.erase i)
          (Finset.notMem_erase i S₀) hs_nonneg hV_pos le_rfl).trans
          (mul_le_mul_of_nonneg_left hexp_le (by norm_num)))
    calc (uniformPermMeasure N).real
          {π : Equiv.Perm (Fin N) | ∃ j : Fin N,
            B < ‖∑ k ∈ Finset.univ.erase j,
              permuteVec π x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ‖}
        ≤ (uniformPermMeasure N).real
            (⋃ i ∈ (Finset.univ : Finset (Fin N)),
              {π : Equiv.Perm (Fin N) | B ≤ ‖selfInterference F x₀ (S₀.erase i) i π‖}) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)),
            (uniformPermMeasure N).real
              {π : Equiv.Perm (Fin N) | B ≤ ‖selfInterference F x₀ (S₀.erase i) i π‖} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin N)), (4 * (N : ℝ)⁻¹ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hi_bound i
      _ = (N : ℝ) * (4 * (N : ℝ)⁻¹ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 4 * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']

private lemma permGoodSet_real_ge {M N K : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    {F : Matrix (Fin M) (Fin N) ℂ} (hSCP : HasStrongCoherenceProperty F)
    (hK : (K : ℝ) ≤ (N : ℝ) / (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)))
    (x₀ : Fin N → ℂ) {S₀ : Finset (Fin N)} (hS₀_card : S₀.card = K)
    (hS₀_supp : supportFinset x₀ ⊆ S₀) :
    1 - 5 * (N : ℝ)⁻¹ ≤
      (uniformPermMeasure N).real
        {π : Equiv.Perm (Fin N) |
          (∀ j : Fin N,
            ‖∑ k ∈ Finset.univ.erase j,
              permuteVec π x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ‖ ≤
              10 * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ *
                Real.sqrt (2 * Real.log (N : ℝ))) ∧
          ‖(subframeMatrix F (S₀.image π))ᴴ * subframeMatrix F (S₀.image π) - 1‖ ≤
            Real.exp (-(1 / 2 : ℝ))} := by
  classical
  have : IsProbabilityMeasure (uniformPermMeasure N) := isProbabilityMeasure_uniformPermMeasure N
  rcases hasStrongCoherenceProperty_iff.mp hSCP with ⟨hF, hSCP1, _⟩
  set E_perm : Set (Equiv.Perm (Fin N)) :=
    {π : Equiv.Perm (Fin N) |
      (∀ j : Fin N,
        ‖∑ k ∈ Finset.univ.erase j,
          permuteVec π x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ‖ ≤
          10 * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ * Real.sqrt (2 * Real.log (N : ℝ))) ∧
      ‖(subframeMatrix F (S₀.image π))ᴴ * subframeMatrix F (S₀.image π) - 1‖ ≤
        Real.exp (-(1 / 2 : ℝ))}
  have hcompl : (uniformPermMeasure N).real E_perm = 1 - (uniformPermMeasure N).real E_permᶜ := by
    have h1 := probReal_compl_eq_one_sub (μ := uniformPermMeasure N)
      (s := E_perm) (MeasurableSet.of_discrete)
    linarith
  rw [hcompl]
  have hfail_le : (uniformPermMeasure N).real E_permᶜ ≤ 5 * (N : ℝ)⁻¹ := by
    have hsub : E_permᶜ ⊆
        {π : Equiv.Perm (Fin N) | ∃ j : Fin N,
          10 * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ * Real.sqrt (2 * Real.log (N : ℝ)) <
            ‖∑ k ∈ Finset.univ.erase j,
              permuteVec π x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ‖} ∪
        {π : Equiv.Perm (Fin N) |
          Real.exp (-(1 / 2 : ℝ)) <
            ‖(subframeMatrix F (S₀.image π))ᴴ * subframeMatrix F (S₀.image π) - 1‖} := by
      intro π hπ
      simp only [Set.mem_compl_iff, E_perm, Set.mem_ofPred_eq, not_and_or, not_forall,
        not_le] at hπ
      exact hπ
    have hself_fail := perm_selfInterference_all_gt_le hM hN hSCP hK x₀ hS₀_card hS₀_supp
    have hcond_fail : (uniformPermMeasure N).real
        {π : Equiv.Perm (Fin N) |
          Real.exp (-(1 / 2 : ℝ)) <
            ‖(subframeMatrix F (S₀.image π))ᴴ * subframeMatrix F (S₀.image π) - 1‖} ≤
        (N : ℝ)⁻¹ := by
      rcases Nat.eq_zero_or_pos K with rfl | hK1
      · have hS₀_empty : S₀ = ∅ := Finset.card_eq_zero.mp hS₀_card
        have hempty : {π : Equiv.Perm (Fin N) |
            Real.exp (-(1 / 2 : ℝ)) <
              ‖(subframeMatrix F (S₀.image π))ᴴ * subframeMatrix F (S₀.image π) - 1‖} = ∅ := by
          ext π
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          have hsub0 : (subframeMatrix F (S₀.image π))ᴴ *
              subframeMatrix F (S₀.image π) - 1 = 0 := by
            ext ⟨i, hi⟩; simp [hS₀_empty] at hi
          rw [hsub0, norm_zero]
          exact (Real.exp_pos _).le
        rw [hempty, measureReal_empty]
        positivity
      · have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hcoh : worstCaseCoherence F ≤ 1 / (10 * Real.log (N : ℝ)) := by
          have h1 : worstCaseCoherence F ≤ 1 / (164 * Real.log (N : ℝ)) := by
            simpa [Fintype.card_fin] using hSCP1
          exact h1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
        rw [uniformPermMeasure_real_eq]
        simpa [Set.mem_ofPred_eq] using
          perm_subframe_gram_sub_one_gt_le hF hcoh hK1 hK hS₀_card
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)
  linarith

/-! ### Part 5: Theorem 15 (`thm:RSP`) — Reconstruction of Sparse Signals via OST -/

/-- **Theorem 15 (`thm:RSP`, lines 824–848, general independent probability space version)**:
for any unit norm frame `F ∈ ℂ^{M × N}` satisfying the Strong Coherence Property, `t ∈ (0, 1)`,
noise scale `σ > 0`, sparsity `K ≤ N / (c₁² ‖F‖₂² log N)`, and independent uniform support
permutation `π` and complex-Gaussian noise `e ~ 𝒞𝒩(0, σ² I_M)`, Algorithm 2 (OST) with
threshold `λ = ostThreshold F x σ t` achieves support inclusion `𝒯_σ(t) ∩ 𝒯_μ(t) ⊆ K̂ ⊆ 𝒦` and
both `ℓ₂` reconstruction error bounds `(6)` (`thmeqn:RSP_2`) and `(7)` (`thmeqn:RSP_3`) with
probability strictly exceeding `1 - 10 N⁻¹`. -/
theorem ost_sparse_reconstruction_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N K : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    {F : Matrix (Fin M) (Fin N) ℂ} (hSCP : HasStrongCoherenceProperty F)
    {σ t : ℝ} (hσ : 0 < σ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hK : (K : ℝ) ≤ (N : ℝ) / (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)))
    (x₀ : Fin N → ℂ) {S₀ : Finset (Fin N)} (hS₀_card : S₀.card = K)
    (hS₀_supp : supportFinset x₀ ⊆ S₀)
    {π : Ω → Equiv.Perm (Fin N)} {e : Ω → Fin M → ℂ}
    (hπ : HasLaw π (uniformPermMeasure N) P)
    (he : HasLaw e (complexGaussianNoiseMeasure M σ) P)
    (hindep : IndepFun π e P) :
    1 - 10 * (N : ℝ)⁻¹ <
      P.real
        {ω : Ω |
          let x := permuteVec (π ω) x₀
          let Kset := S₀.image (π ω)
          let y := F *ᵥ x + e ω
          let lam := ostThreshold F x σ t
          let K_hat := ostSupport F y lam
          let x_hat := ostReconstruct F y lam
          (noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t ⊆ K_hat ∧ K_hat ⊆ Kset) ∧
          ‖WithLp.toLp 2 (x - x_hat)‖ ≤
            c2_ost * Real.sqrt (σ ^ 2 * (K_hat.card : ℝ) * Real.log (N : ℝ)) +
              c3_ost * ‖WithLp.toLp 2 (restrictToFinset x (Kset \ K_hat))‖ ∧
          ‖WithLp.toLp 2 (x - x_hat)‖ ≤
            c2_ost * Real.sqrt (σ ^ 2 * (K : ℝ) * Real.log (N : ℝ)) +
              c3_ost * ‖WithLp.toLp 2 (x - aboveFloorApprox F x σ t)‖} := by
  classical
  have : IsProbabilityMeasure (uniformPermMeasure N) := isProbabilityMeasure_uniformPermMeasure N
  have : IsProbabilityMeasure (complexGaussianNoiseMeasure M σ) := by
    rw [complexGaussianNoiseMeasure_def]; infer_instance
  rcases hasStrongCoherenceProperty_iff.mp hSCP with ⟨hF, _, _⟩
  set E_perm : Set (Equiv.Perm (Fin N)) :=
    {p : Equiv.Perm (Fin N) |
      (∀ j : Fin N,
        ‖∑ k ∈ Finset.univ.erase j,
          permuteVec p x₀ k * ⟪frameCol F j, frameCol F k⟫_ℂ‖ ≤
          10 * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ * Real.sqrt (2 * Real.log (N : ℝ))) ∧
      ‖(subframeMatrix F (S₀.image p))ᴴ * subframeMatrix F (S₀.image p) - 1‖ ≤
        Real.exp (-(1 / 2 : ℝ))}
  set E_noise : Set (Fin M → ℂ) :=
    {v : Fin M → ℂ | ∀ j : Fin N,
      ‖⟪frameCol F j, WithLp.toLp 2 v⟫_ℂ‖ ≤ 2 * σ * Real.sqrt (Real.log (N : ℝ))}
  have hE_perm_meas : MeasurableSet E_perm := MeasurableSet.of_discrete
  have hE_noise_meas : MeasurableSet E_noise := by
    have heq : E_noise = ⋂ j : Fin N,
        {v : Fin M → ℂ | ‖⟪frameCol F j, WithLp.toLp 2 v⟫_ℂ‖ ≤
          2 * σ * Real.sqrt (Real.log (N : ℝ))} := by
      ext v; simp [E_noise]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ measurableSet_le ?_ measurable_const
    have heq_f : (fun v : Fin M → ℂ ↦ ‖⟪frameCol F j, WithLp.toLp 2 v⟫_ℂ‖) =
        fun v : Fin M → ℂ ↦ ‖∑ i : Fin M, star (F i j) * v i‖ := by
      funext v; congr 1
      simp [PiLp.inner_apply, RCLike.inner_apply, frameCol_apply, mul_comm]
    rw [heq_f]
    have hcont : Continuous fun v : Fin M → ℂ ↦ ‖∑ i : Fin M, star (F i j) * v i‖ := by fun_prop
    exact hcont.measurable
  have hsub : π ⁻¹' E_perm ∩ e ⁻¹' E_noise ⊆
      {ω : Ω |
        let x := permuteVec (π ω) x₀
        let Kset := S₀.image (π ω)
        let y := F *ᵥ x + e ω
        let lam := ostThreshold F x σ t
        let K_hat := ostSupport F y lam
        let x_hat := ostReconstruct F y lam
        (noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t ⊆ K_hat ∧ K_hat ⊆ Kset) ∧
        ‖WithLp.toLp 2 (x - x_hat)‖ ≤
          c2_ost * Real.sqrt (σ ^ 2 * (K_hat.card : ℝ) * Real.log (N : ℝ)) +
            c3_ost * ‖WithLp.toLp 2 (restrictToFinset x (Kset \ K_hat))‖ ∧
        ‖WithLp.toLp 2 (x - x_hat)‖ ≤
          c2_ost * Real.sqrt (σ ^ 2 * (K : ℝ) * Real.log (N : ℝ)) +
            c3_ost * ‖WithLp.toLp 2 (x - aboveFloorApprox F x σ t)‖} := by
    intro ω ⟨hω_p, hω_e⟩
    simp only [Set.mem_preimage, E_perm, E_noise, Set.mem_ofPred_eq] at hω_p hω_e ⊢
    set x := permuteVec (π ω) x₀
    set Kset := S₀.image (π ω)
    have hsupp_x : supportFinset x ⊆ Kset := by
      intro j hj
      have hx0 : x₀ ((π ω).symm j) ≠ 0 := by
        simpa [x, permuteVec_apply] using mem_supportFinset_iff.mp hj
      exact Finset.mem_image.mpr ⟨(π ω).symm j, hS₀_supp (mem_supportFinset_iff.mpr hx0),
        (π ω).apply_symm_apply j⟩
    have hcard_K : Kset.card = K :=
      (Finset.card_image_of_injective S₀ (π ω).injective).trans hS₀_card
    have hself_lam (j : Fin N) :
        ‖∑ k ∈ Finset.univ.erase j, x k * ⟪frameCol F j, frameCol F k⟫_ℂ‖ ≤
          t * ostThreshold F x σ t := by
      have hmax : (10 / t) * worstCaseCoherence F * ‖WithLp.toLp 2 x‖ *
          Real.sqrt (2 * Real.log (N : ℝ)) ≤ ostThreshold F x σ t := by
        rw [ostThreshold_eq_max hM hN F x hσ]; exact le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_left hmax ht.1.le
      have hcancel : t * ((10 / t) * worstCaseCoherence F * ‖WithLp.toLp 2 x‖ *
          Real.sqrt (2 * Real.log (N : ℝ))) =
          10 * worstCaseCoherence F * ‖WithLp.toLp 2 x₀‖ * Real.sqrt (2 * Real.log (N : ℝ)) := by
        rw [show ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 x₀‖ from norm_toLp_permuteVec (π ω) x₀]
        field_simp [ht.1.ne']
      exact (hω_p.1 j).trans (by linarith)
    have hdet := ost_deterministic_guarantee hM hN hF hsupp_x hσ ht hω_e hself_lam hω_p.2
    simpa only [hcard_K] using hdet
  have hprod : P.real (π ⁻¹' E_perm ∩ e ⁻¹' E_noise) =
      (uniformPermMeasure N).real E_perm * (complexGaussianNoiseMeasure M σ).real E_noise := by
    rw [Measure.real, hindep.measure_inter_preimage_eq_mul _ _ hE_perm_meas hE_noise_meas,
      ENNReal.toReal_mul]
    have h1 : P (π ⁻¹' E_perm) = uniformPermMeasure N E_perm := by
      rw [← hπ.map_eq, Measure.map_apply_of_aemeasurable hπ.aemeasurable hE_perm_meas]
    have h2 : P (e ⁻¹' E_noise) = complexGaussianNoiseMeasure M σ E_noise := by
      rw [← he.map_eq, Measure.map_apply_of_aemeasurable he.aemeasurable hE_noise_meas]
    rw [h1, h2]; rfl
  have ha_ge : 1 - 5 * (N : ℝ)⁻¹ ≤ (uniformPermMeasure N).real E_perm :=
    permGoodSet_real_ge hM hN hSCP hK x₀ hS₀_card hS₀_supp
  have hb_ge : 1 - 4 * (N : ℝ)⁻¹ ≤ (complexGaussianNoiseMeasure M σ).real E_noise := by
    have hcompl := probReal_compl_eq_one_sub (μ := complexGaussianNoiseMeasure M σ) hE_noise_meas
    have hfail : (complexGaussianNoiseMeasure M σ).real E_noiseᶜ ≤ 4 * (N : ℝ)⁻¹ := by
      have heq : E_noiseᶜ = {v : Fin M → ℂ | ∃ j : Fin N,
          2 * σ * Real.sqrt (Real.log (N : ℝ)) < ‖⟪frameCol F j, WithLp.toLp 2 v⟫_ℂ‖} := by
        ext v; simp [E_noise]
      rw [heq]
      exact complexGaussianNoiseMeasure_exists_inner_gt_le hN hF hσ
    linarith
  have ha_le : (uniformPermMeasure N).real E_perm ≤ 1 := measureReal_le_one
  have hb_le : (complexGaussianNoiseMeasure M σ).real E_noise ≤ 1 := measureReal_le_one
  have hN_inv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hmul_ge : 1 - 10 * (N : ℝ)⁻¹ <
      (uniformPermMeasure N).real E_perm * (complexGaussianNoiseMeasure M σ).real E_noise := by
    nlinarith
  exact hmul_ge.trans_le (hprod ▸ measureReal_mono hsub)

/-- **Theorem 15 (`thm:RSP`, lines 824–848, canonical product probability space version)** on
`ostProductMeasure M N σ = uniformPermMeasure N × complexGaussianNoiseMeasure M σ`. -/
theorem ost_sparse_reconstruction {M N K : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    {F : Matrix (Fin M) (Fin N) ℂ} (hSCP : HasStrongCoherenceProperty F)
    {σ t : ℝ} (hσ : 0 < σ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hK : (K : ℝ) ≤ (N : ℝ) / (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)))
    (x₀ : Fin N → ℂ) {S₀ : Finset (Fin N)} (hS₀_card : S₀.card = K)
    (hS₀_supp : supportFinset x₀ ⊆ S₀) :
    1 - 10 * (N : ℝ)⁻¹ <
      (ostProductMeasure M N σ).real
        {ω : Equiv.Perm (Fin N) × (Fin M → ℂ) |
          let x := permuteVec ω.1 x₀
          let Kset := S₀.image ω.1
          let y := F *ᵥ x + ω.2
          let lam := ostThreshold F x σ t
          let K_hat := ostSupport F y lam
          let x_hat := ostReconstruct F y lam
          (noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t ⊆ K_hat ∧ K_hat ⊆ Kset) ∧
          ‖WithLp.toLp 2 (x - x_hat)‖ ≤
            c2_ost * Real.sqrt (σ ^ 2 * (K_hat.card : ℝ) * Real.log (N : ℝ)) +
              c3_ost * ‖WithLp.toLp 2 (restrictToFinset x (Kset \ K_hat))‖ ∧
          ‖WithLp.toLp 2 (x - x_hat)‖ ≤
            c2_ost * Real.sqrt (σ ^ 2 * (K : ℝ) * Real.log (N : ℝ)) +
              c3_ost * ‖WithLp.toLp 2 (x - aboveFloorApprox F x σ t)‖} := by
  have : IsProbabilityMeasure (uniformPermMeasure N) := isProbabilityMeasure_uniformPermMeasure N
  have : IsProbabilityMeasure (complexGaussianNoiseMeasure M σ) := by
    rw [complexGaussianNoiseMeasure_def]; infer_instance
  have : IsProbabilityMeasure (ostProductMeasure M N σ) := by
    rw [ostProductMeasure_def]; infer_instance
  have hπ : HasLaw Prod.fst (uniformPermMeasure N) (ostProductMeasure M N σ) :=
    { aemeasurable := measurable_fst.aemeasurable
      map_eq := by rw [ostProductMeasure_def, Measure.map_fst_prod]; simp }
  have he : HasLaw Prod.snd (complexGaussianNoiseMeasure M σ) (ostProductMeasure M N σ) :=
    { aemeasurable := measurable_snd.aemeasurable
      map_eq := by rw [ostProductMeasure_def, Measure.map_snd_prod]; simp }
  have hindep : IndepFun Prod.fst Prod.snd (ostProductMeasure M N σ) := by
    rw [ostProductMeasure_def, indepFun_iff_measure_inter_preimage_eq_mul]
    intro s₁ s₂ _ _
    rw [show Prod.fst ⁻¹' s₁ ∩ Prod.snd ⁻¹' s₂ = s₁ ×ˢ s₂ from rfl,
      show Prod.fst ⁻¹' s₁ = s₁ ×ˢ Set.univ from by ext ⟨a, b⟩; simp,
      show Prod.snd ⁻¹' s₂ = Set.univ ×ˢ s₂ from by ext ⟨a, b⟩; simp,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      mul_one, one_mul]
  exact ost_sparse_reconstruction_of_indep hM hN hSCP hσ ht hK x₀ hS₀_card hS₀_supp hπ he hindep

end Papers.arxiv_1105_4279
