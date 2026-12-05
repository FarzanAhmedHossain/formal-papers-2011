module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punyashloka Biswal, "Hypercontractivity and
   its applications", arXiv:1101.2913, https://arxiv.org/abs/1101.2913. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Analysis.LpNorm
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.BooleanAnalysis.ReverseHypercontractivity
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1101_2913.CorrelatedGaussianCLT

/-!
# Gaussian Reverse Hypercontractivity and Isoperimetry

This module formalizes Section 4.2 of Punyashloka Biswal,
*"Hypercontractivity and its applications"* (`arXiv:1101.2913`):

* **Theorem 10 (Borell's reverse hypercontractivity, `main.tex:485–488`)**:
  * `borell_reverse_hypercontractivity_literal_false`: disproves the literal parameter condition
    `ρ^(-4) ≥ (p - 1)/(q - 1)` in `main.tex:486` via the smooth strictly positive function
    `f(x) = exp(x₀)` at `d = 1, ρ = 1, p = 1/2, q = -1`.
  * `borell_reverse_hypercontractivity_repaired`: proves the sharp repaired condition
    `ρ^2 ≤ (1 - p)/(1 - q)` (`0 ≤ ρ ≤ 1`, `q < p ≤ 1`, `p ≠ 0`, `q ≠ 0`), lifting discrete
    reverse hypercontractivity (`Cslib.BitString.lpNorm_mul_lpNorm_le_expect_mul_noiseOp*`)
    through the `2d`-dimensional correlated Rademacher CLT (`tendsto_integral_corrRadLaw`).
* **Theorem 11 (Sherman's Gaussian isoperimetry, `main.tex:498–526`)**:
  * `sherman_gaussian_isoperimetry_mul` and `sherman_gaussian_isoperimetry`:
    `Pr_u[Pr_{u'}[ρ u + √(1 - ρ²) u' ∈ A] ≤ τ] ≤ τ^(1 - ρ) / γ_d(A)` for every measurable set
    `A ⊆ ℝ^d`, `0 ≤ ρ ≤ 1`, and `τ > 0`.
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Filter MeasureTheory ProbabilityTheory Cslib Cslib.BitString
open scoped BigOperators ENNReal NNReal Real Topology BoundedContinuousFunction

/-! ### Standard Gaussian Product Measure and `L^p` Functional -/

/-- Standard `d`-dimensional Gaussian product measure `𝓝(0, 1)^d` on `Fin d → ℝ`. -/
noncomputable abbrev stdGaussianPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

/-- Product-box measure formula for `stdGaussianPi d`. -/
public theorem stdGaussianPi_pi (d : ℕ) (s : Fin d → Set ℝ) :
    stdGaussianPi d (Set.univ.pi s) = ∏ i : Fin d, gaussianReal 0 1 (s i) :=
  Measure.pi_pi _ _

/-- Gaussian `L^p` functional `‖f‖_p = (∫ |f(x)|^p dγ_d)^(1/p)` for `p : ℝ` (used for `p < 1`
including negative exponents in Borell's reverse hypercontractivity, `main.tex:485–490`). -/
@[expose] noncomputable def gaussianLpNorm {d : ℕ} (p : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ x, |f x| ^ p ∂(stdGaussianPi d)) ^ p⁻¹

private theorem probReal_le_one' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [← probReal_univ (μ := μ)]
  exact measureReal_mono (Set.subset_univ s)

/-! ### Case-1 Disproof of the Literal Condition in Theorem 10 (`main.tex:486`) -/

/-- **Counterexample to literal Theorem 10 (`main.tex:486`)**: the printed condition
`ρ^(-4) ≥ (p - 1)/(q - 1)` is false at `d = 1`, `p = 1/2`, `q = -1`, `ρ = 1` for the smooth
strictly positive function `f(x) = exp(x₀)`. Here `1^(-4) = 1 ≥ (-1/2)/(-2) = 1/4`, while
`S_1 f = f` has `‖S_1 f‖_{-1} = exp(-1/2) < exp(1/4) = ‖f‖_{1/2}`. -/
public theorem borell_reverse_hypercontractivity_literal_false :
    ∃ (d : ℕ) (p q ρ : ℝ) (f : (Fin d → ℝ) → ℝ),
      q < p ∧ p ≤ 1 ∧ p ≠ 0 ∧ q ≠ 0 ∧ 0 ≤ ρ ∧ (p - 1) / (q - 1) ≤ ρ ^ (-4 : ℝ) ∧
        Continuous f ∧ (∀ x, 0 < f x) ∧
        gaussianLpNorm q (gaussianNoiseOp ρ f) < gaussianLpNorm p f := by
  refine ⟨1, 1 / 2, -1, 1, fun x ↦ Real.exp (x 0), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.continuous_exp.comp (continuous_apply 0),
    fun _ ↦ Real.exp_pos _, ?_⟩
  rw [gaussianNoiseOp_one]
  have hnorm (r : ℝ) (hr : r ≠ 0) :
      gaussianLpNorm r (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) = Real.exp (r / 2) := by
    rw [gaussianLpNorm]
    have hpt (x : Fin 1 → ℝ) : |Real.exp (x 0)| ^ r = Real.exp (r * x 0) := by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
    simp_rw [hpt]
    have hmp : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) (stdGaussianPi 1) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
    have hint : (∫ x, Real.exp (r * x 0) ∂(stdGaussianPi 1)) =
        ∫ t, Real.exp (r * t) ∂(gaussianReal 0 1) := by
      have hg : Continuous (fun t : ℝ ↦ Real.exp (r * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hm : AEMeasurable (fun x : Fin 1 → ℝ ↦ x 0) (stdGaussianPi 1) :=
        (continuous_apply (0 : Fin 1)).measurable.aemeasurable
      rw [← hmp.map_eq, integral_map hm hg.aestronglyMeasurable]
    rw [hint]
    have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hmgf := mgf_gaussianReal hlaw r
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf
    rw [hmgf, ← Real.exp_mul]
    congr 1
    field_simp [hr]
  rw [hnorm (-1) (by norm_num), hnorm (1 / 2) (by norm_num)]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-! ### Lifting Discrete Reverse Hypercontractivity to Gaussian Space -/

/-- Two-function Borell reverse hypercontractivity for bounded continuous positive functions
on `ℝ^d`, obtained by passing `Cslib.BitString.lpNorm_mul_lpNorm_le_expect_mul_noiseOp*` through
the correlated Rademacher CLT (`tendsto_integral_corrRadLaw`). -/
private theorem borell_two_fn_continuous {d : ℕ} {r s ρ c C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ_rs : ρ ≤ √(r * s))
    (hrs : ((-1 < r ∧ r ≤ 0) ∧ (-1 < s ∧ s ≤ 0)) ∨
           (r < -1 ∧ (-1 < s ∧ s ≤ 0) ∧ r * s ≤ 1) ∨
           ((-1 < r ∧ r ≤ 0) ∧ s < -1 ∧ r * s ≤ 1))
    (hc : 0 < c) {f g : (Fin d → ℝ) → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bd : ∀ x, c ≤ f x ∧ f x ≤ C) (hg_bd : ∀ x, c ≤ g x ∧ g x ≤ C) :
    gaussianLpNorm (1 + r) f * gaussianLpNorm (1 + s) g ≤
      ∫ p, f p.1 * g p.2 ∂(correlatedGaussianPi (Fin d) ρ) := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  have hC : 0 < C := lt_of_lt_of_le hc (hf_bd 0).1 |>.trans_le (hf_bd 0).2
  -- Construct the 3 bounded continuous test functions on `EuclideanSpace ℝ (Fin d × Fin 2)`
  let φf : EuclideanSpace ℝ (Fin d × Fin 2) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun v ↦ |f (eucToCorr d v).1| ^ (1 + r),
        (hf_cont.comp (continuous_fst.comp (continuous_eucToCorr d))).abs.rpow_const fun v ↦
          Or.inl (abs_pos.mpr (lt_of_lt_of_le hc (hf_bd _).1).ne').ne'⟩
      (max (c ^ (1 + r)) (C ^ (1 + r))) fun v w ↦ by
        have hbd (x : EuclideanSpace ℝ (Fin d × Fin 2)) :
            0 ≤ |f (eucToCorr d x).1| ^ (1 + r) ∧
              |f (eucToCorr d x).1| ^ (1 + r) ≤ max (c ^ (1 + r)) (C ^ (1 + r)) := by
          refine ⟨Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
          have hx1 : c ≤ |f (eucToCorr d x).1| := by
            rw [abs_of_pos (lt_of_lt_of_le hc (hf_bd _).1)]; exact (hf_bd _).1
          have hx2 : |f (eucToCorr d x).1| ≤ C := by
            rw [abs_of_pos (lt_of_lt_of_le hc (hf_bd _).1)]; exact (hf_bd _).2
          rcases le_or_gt 0 (1 + r) with hexp | hexp
          · exact (Real.rpow_le_rpow (abs_nonneg _) hx2 hexp).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos hc hx1 hexp.le).trans (le_max_left _ _)
        rw [Real.dist_eq, abs_le]
        simp only [ContinuousMap.coe_mk]
        have h1 := hbd v; have h2 := hbd w
        constructor <;> linarith
  let φg : EuclideanSpace ℝ (Fin d × Fin 2) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun v ↦ |g (eucToCorr d v).2| ^ (1 + s),
        (hg_cont.comp (continuous_snd.comp (continuous_eucToCorr d))).abs.rpow_const fun v ↦
          Or.inl (abs_pos.mpr (lt_of_lt_of_le hc (hg_bd _).1).ne').ne'⟩
      (max (c ^ (1 + s)) (C ^ (1 + s))) fun v w ↦ by
        have hbd (x : EuclideanSpace ℝ (Fin d × Fin 2)) :
            0 ≤ |g (eucToCorr d x).2| ^ (1 + s) ∧
              |g (eucToCorr d x).2| ^ (1 + s) ≤ max (c ^ (1 + s)) (C ^ (1 + s)) := by
          refine ⟨Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
          have hx1 : c ≤ |g (eucToCorr d x).2| := by
            rw [abs_of_pos (lt_of_lt_of_le hc (hg_bd _).1)]; exact (hg_bd _).1
          have hx2 : |g (eucToCorr d x).2| ≤ C := by
            rw [abs_of_pos (lt_of_lt_of_le hc (hg_bd _).1)]; exact (hg_bd _).2
          rcases le_or_gt 0 (1 + s) with hexp | hexp
          · exact (Real.rpow_le_rpow (abs_nonneg _) hx2 hexp).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos hc hx1 hexp.le).trans (le_max_left _ _)
        rw [Real.dist_eq, abs_le]
        simp only [ContinuousMap.coe_mk]
        have h1 := hbd v; have h2 := hbd w
        constructor <;> linarith
  let φfg : EuclideanSpace ℝ (Fin d × Fin 2) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun v ↦ f (eucToCorr d v).1 * g (eucToCorr d v).2,
        (hf_cont.comp (continuous_fst.comp (continuous_eucToCorr d))).mul
          (hg_cont.comp (continuous_snd.comp (continuous_eucToCorr d)))⟩
      (C * C) fun v w ↦ by
        have hbd (x : EuclideanSpace ℝ (Fin d × Fin 2)) :
            0 ≤ f (eucToCorr d x).1 * g (eucToCorr d x).2 ∧
              f (eucToCorr d x).1 * g (eucToCorr d x).2 ≤ C * C := by
          have hf1 := (hf_bd (eucToCorr d x).1).1; have hf2 := (hf_bd (eucToCorr d x).1).2
          have hg1 := (hg_bd (eucToCorr d x).2).1; have hg2 := (hg_bd (eucToCorr d x).2).2
          exact ⟨mul_nonneg (hc.le.trans hf1) (hc.le.trans hg1),
            mul_le_mul hf2 hg2 (hc.le.trans hg1) hC.le⟩
        rw [Real.dist_eq, abs_le]
        simp only [ContinuousMap.coe_mk]
        have h1 := hbd v; have h2 := hbd w
        constructor <;> linarith
  -- Finite-m discrete reverse hypercontractivity expressed as integrals over `corrRadLaw d m ρ`
  have hstep (m : ℕ) :
      (∫ v, φf v ∂(corrRadLaw d m ρ)) ^ (1 + r)⁻¹ *
          (∫ v, φg v ∂(corrRadLaw d m ρ)) ^ (1 + s)⁻¹ ≤
        ∫ v, φfg v ∂(corrRadLaw d m ρ) := by
    let fm : (Fin d × Fin (m + 1) → Bool) → ℝ := fun x ↦ f (radCoord d m x)
    let gm : (Fin d × Fin (m + 1) → Bool) → ℝ := fun y ↦ g (radCoord d m y)
    have hfm_pos : ∀ x, 0 < fm x := fun x ↦ lt_of_lt_of_le hc (hf_bd _).1
    have hgm_pos : ∀ y, 0 < gm y := fun y ↦ lt_of_lt_of_le hc (hg_bd _).1
    have hdisc :
        Cslib.lpNorm (1 + r) fm * Cslib.lpNorm (1 + s) gm ≤ 𝔼 x, fm x * noiseOp ρ gm x := by
      rcases hrs with ⟨⟨hrl, hru⟩, ⟨hsl, hsu⟩⟩ | ⟨hrl, ⟨hsl, hsu⟩, hprod⟩ | ⟨⟨hrl, hru⟩, hsl, hprod⟩
      · exact lpNorm_mul_lpNorm_le_expect_mul_noiseOp hrl hru hsl hsu hρ0 hρ_rs
          (fun x ↦ (hfm_pos x).le) (fun y ↦ (hgm_pos y).le)
      · exact lpNorm_mul_lpNorm_le_expect_mul_noiseOp_of_lt_neg_one hrl hsl hsu hprod hρ0 hρ_rs
          hfm_pos (fun y ↦ (hgm_pos y).le)
      · exact lpNorm_mul_lpNorm_le_expect_mul_noiseOp_of_neg_one_lt_of_lt_neg_one hrl hru hsl
          hprod hρ0 hρ_rs (fun x ↦ (hfm_pos x).le) hgm_pos
    have hI_fg : ∫ v, φfg v ∂(corrRadLaw d m ρ) = 𝔼 x, fm x * noiseOp ρ gm x := by
      rw [integral_corrRadLaw d m hρ_abs, expect_mul_noiseOp_eq_sum_bitCorrWeight]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [φfg, eucToCorr_corrToEuc, fm, gm, smul_eq_mul]
    have hI_f : ∫ v, φf v ∂(corrRadLaw d m ρ) = 𝔼 x, |fm x| ^ (1 + r) := by
      have h1 := expect_mul_noiseOp_eq_sum_bitCorrWeight ρ (fun x ↦ |fm x| ^ (1 + r)) (fun _ ↦ 1)
      simp only [noiseOp_const, mul_one] at h1
      rw [h1, integral_corrRadLaw d m hρ_abs]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [φf, eucToCorr_corrToEuc, fm, smul_eq_mul]
    have hI_g : ∫ v, φg v ∂(corrRadLaw d m ρ) = 𝔼 y, |gm y| ^ (1 + s) := by
      have h1 := expect_mul_noiseOp_eq_sum_bitCorrWeight ρ (fun _ ↦ 1) (fun y ↦ |gm y| ^ (1 + s))
      rw [expect_mul_noiseOp_comm] at h1
      simp only [noiseOp_const, one_mul] at h1
      rw [h1, integral_corrRadLaw d m hρ_abs]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [φg, eucToCorr_corrToEuc, gm, smul_eq_mul]
    rw [hI_f, hI_g, hI_fg]
    simpa only [Cslib.lpNorm] using hdisc
  -- Pass `m → ∞` using weak convergence
  have hlim_f := tendsto_integral_corrRadLaw d hρ_abs φf
  have hlim_g := tendsto_integral_corrRadLaw d hρ_abs φg
  have hlim_fg := tendsto_integral_corrRadLaw d hρ_abs φfg
  -- Evaluate the three limit integrals on `corrGaussEucLaw d ρ`
  have hval_f : ∫ v, φf v ∂(corrGaussEucLaw d ρ) = ∫ x, |f x| ^ (1 + r) ∂(stdGaussianPi d) := by
    rw [integral_corrGaussEucLaw]
    have hpt (p : (Fin d → ℝ) × (Fin d → ℝ)) : φf (corrToEuc d p) = |f p.1| ^ (1 + r) := by
      simp [φf, eucToCorr_corrToEuc]
    simp_rw [hpt]
    have hmp := measurePreserving_fst_correlatedGaussianPi (ι := Fin d) ρ
    rw [stdGaussianPi, ← hmp.map_eq, integral_map measurable_fst.aemeasurable
      (hf_cont.abs.rpow_const fun x ↦
        Or.inl (abs_pos.mpr (lt_of_lt_of_le hc (hf_bd x).1).ne').ne').aestronglyMeasurable]
  have hval_g : ∫ v, φg v ∂(corrGaussEucLaw d ρ) = ∫ y, |g y| ^ (1 + s) ∂(stdGaussianPi d) := by
    rw [integral_corrGaussEucLaw]
    have hpt (p : (Fin d → ℝ) × (Fin d → ℝ)) : φg (corrToEuc d p) = |g p.2| ^ (1 + s) := by
      simp [φg, eucToCorr_corrToEuc]
    simp_rw [hpt]
    have hmp := measurePreserving_snd_correlatedGaussianPi (ι := Fin d) hρ_abs
    rw [stdGaussianPi, ← hmp.map_eq, integral_map measurable_snd.aemeasurable
      (hg_cont.abs.rpow_const fun y ↦
        Or.inl (abs_pos.mpr (lt_of_lt_of_le hc (hg_bd y).1).ne').ne').aestronglyMeasurable]
  have hval_fg :
      ∫ v, φfg v ∂(corrGaussEucLaw d ρ) =
        ∫ p, f p.1 * g p.2 ∂(correlatedGaussianPi (Fin d) ρ) := by
    rw [integral_corrGaussEucLaw]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp [φfg, eucToCorr_corrToEuc]
  have hpos_f : 0 < ∫ x, |f x| ^ (1 + r) ∂(stdGaussianPi d) := by
    have hmin_pos : 0 < min (c ^ (1 + r)) (C ^ (1 + r)) :=
      lt_min (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hC _)
    have hle : (∫ _x, min (c ^ (1 + r)) (C ^ (1 + r)) ∂(stdGaussianPi d)) ≤
        ∫ x, |f x| ^ (1 + r) ∂(stdGaussianPi d) := by
      refine integral_mono (integrable_const _) ?_ fun x ↦ ?_
      · exact Integrable.of_bound
          ((hf_cont.abs.rpow_const fun x ↦
            Or.inl (abs_pos.mpr (lt_of_lt_of_le hc (hf_bd x).1).ne').ne').aestronglyMeasurable)
          (max (c ^ (1 + r)) (C ^ (1 + r))) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            have hx1 : c ≤ |f x| := by
              rw [abs_of_pos (lt_of_lt_of_le hc (hf_bd x).1)]; exact (hf_bd x).1
            have hx2 : |f x| ≤ C := by
              rw [abs_of_pos (lt_of_lt_of_le hc (hf_bd x).1)]; exact (hf_bd x).2
            rcases le_or_gt 0 (1 + r) with hexp | hexp
            · exact (Real.rpow_le_rpow (abs_nonneg _) hx2 hexp).trans (le_max_right _ _)
            · exact (Real.rpow_le_rpow_of_nonpos hc hx1 hexp.le).trans (le_max_left _ _))
      · have hx1 : c ≤ |f x| := by
          rw [abs_of_pos (lt_of_lt_of_le hc (hf_bd x).1)]; exact (hf_bd x).1
        have hx2 : |f x| ≤ C := by
          rw [abs_of_pos (lt_of_lt_of_le hc (hf_bd x).1)]; exact (hf_bd x).2
        rcases le_or_gt 0 (1 + r) with hexp | hexp
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc.le hx1 hexp)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hc hx1) hx2 hexp.le)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact hmin_pos.trans_le hle
  have hpos_g : 0 < ∫ y, |g y| ^ (1 + s) ∂(stdGaussianPi d) := by
    have hmin_pos : 0 < min (c ^ (1 + s)) (C ^ (1 + s)) :=
      lt_min (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hC _)
    have hle : (∫ _y, min (c ^ (1 + s)) (C ^ (1 + s)) ∂(stdGaussianPi d)) ≤
        ∫ y, |g y| ^ (1 + s) ∂(stdGaussianPi d) := by
      refine integral_mono (integrable_const _) ?_ fun y ↦ ?_
      · exact Integrable.of_bound
          ((hg_cont.abs.rpow_const fun y ↦
            Or.inl (abs_pos.mpr (lt_of_lt_of_le hc (hg_bd y).1).ne').ne').aestronglyMeasurable)
          (max (c ^ (1 + s)) (C ^ (1 + s))) (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            have hy1 : c ≤ |g y| := by
              rw [abs_of_pos (lt_of_lt_of_le hc (hg_bd y).1)]; exact (hg_bd y).1
            have hy2 : |g y| ≤ C := by
              rw [abs_of_pos (lt_of_lt_of_le hc (hg_bd y).1)]; exact (hg_bd y).2
            rcases le_or_gt 0 (1 + s) with hexp | hexp
            · exact (Real.rpow_le_rpow (abs_nonneg _) hy2 hexp).trans (le_max_right _ _)
            · exact (Real.rpow_le_rpow_of_nonpos hc hy1 hexp.le).trans (le_max_left _ _))
      · have hy1 : c ≤ |g y| := by
          rw [abs_of_pos (lt_of_lt_of_le hc (hg_bd y).1)]; exact (hg_bd y).1
        have hy2 : |g y| ≤ C := by
          rw [abs_of_pos (lt_of_lt_of_le hc (hg_bd y).1)]; exact (hg_bd y).2
        rcases le_or_gt 0 (1 + s) with hexp | hexp
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc.le hy1 hexp)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hc hy1) hy2 hexp.le)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact hmin_pos.trans_le hle
  rw [hval_f] at hlim_f
  rw [hval_g] at hlim_g
  rw [hval_fg] at hlim_fg
  have hlim_LHS :
      Tendsto
        (fun m : ℕ ↦
          (∫ v, φf v ∂(corrRadLaw d m ρ)) ^ (1 + r)⁻¹ *
            (∫ v, φg v ∂(corrRadLaw d m ρ)) ^ (1 + s)⁻¹)
        atTop (𝓝 (gaussianLpNorm (1 + r) f * gaussianLpNorm (1 + s) g)) :=
    (hlim_f.rpow_const (Or.inl hpos_f.ne')).mul (hlim_g.rpow_const (Or.inl hpos_g.ne'))
  exact le_of_tendsto_of_tendsto hlim_LHS hlim_fg (Eventually.of_forall hstep)

/-! ### Extension from Continuous to Bounded `AEStronglyMeasurable` Functions -/

private theorem abs_rpow_sub_rpow_le {c C α x y : ℝ} (hc : 0 < c) (hx1 : c ≤ x) (hx2 : x ≤ C)
    (hy1 : c ≤ y) (hy2 : y ≤ C) :
    |x ^ α - y ^ α| ≤ (|α| * max (c ^ (α - 1)) (C ^ (α - 1))) * |x - y| := by
  have hdiff : ∀ z ∈ Set.Icc c C,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ α) (α * z ^ (α - 1)) (Set.Icc c C) z := fun z hz ↦
    (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hc hz.1).ne')).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Icc c C, ‖α * z ^ (α - 1)‖ ≤ |α| * max (c ^ (α - 1)) (C ^ (α - 1)) := by
    intro z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hc.le.trans hz.1) _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_or_gt 0 (α - 1) with hexp | hexp
    · exact (Real.rpow_le_rpow (hc.le.trans hz.1) hz.2 hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc hz.1 hexp.le).trans (le_max_left _ _)
  have hlip := (convex_Icc c C).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound
    ⟨hy1, hy2⟩ ⟨hx1, hx2⟩
  simpa only [Real.norm_eq_abs] using hlip

private theorem exists_continuous_clamp_approx {d : ℕ} {c C : ℝ} (hcC : c ≤ C)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : AEStronglyMeasurable f (stdGaussianPi d))
    (hf_bd : ∀ᵐ x ∂(stdGaussianPi d), c ≤ f x ∧ f x ≤ C) :
    ∃ fn : ℕ → (Fin d → ℝ) → ℝ,
      (∀ n, Continuous (fn n)) ∧
      (∀ n x, c ≤ fn n x ∧ fn n x ≤ C) ∧
      Tendsto (fun n : ℕ ↦ ∫ x, |f x - fn n x| ∂(stdGaussianPi d)) atTop (𝓝 0) := by
  have hf_mem : MemLp f 1 (stdGaussianPi d) :=
    MemLp.of_bound hf_meas (max |c| |C|) (hf_bd.mono fun x ⟨h1, h2⟩ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_le_abs c, le_max_left |c| |C|]
      · linarith [le_abs_self C, le_max_right |c| |C|])
  have hex (n : ℕ) : ∃ g : (Fin d → ℝ) → ℝ,
      Continuous g ∧ (∀ x, c ≤ g x ∧ g x ≤ C) ∧
        ∫ x, |f x - g x| ∂(stdGaussianPi d) ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
    have hε : ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    obtain ⟨g0, _, hnorm, hg0_cont, hg0_mem⟩ :=
      hf_mem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε
    let g : (Fin d → ℝ) → ℝ := fun x ↦ max c (min C (g0 x))
    have hg_cont : Continuous g := continuous_const.max (continuous_const.min hg0_cont)
    refine ⟨g, hg_cont, fun x ↦ ⟨le_max_left _ _, max_le hcC (min_le_left _ _)⟩, ?_⟩
    have hg_int : Integrable (fun x ↦ |f x - g x|) (stdGaussianPi d) :=
      Integrable.of_bound
        (continuous_abs.comp_aestronglyMeasurable (hf_meas.sub hg_cont.aestronglyMeasurable))
        (2 * max |c| |C|) (hf_bd.mono fun x ⟨h1, h2⟩ ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          have hg1 : c ≤ g x := le_max_left _ _
          have hg2 : g x ≤ C := max_le hcC (min_le_left _ _)
          rw [abs_le]
          constructor <;> linarith [neg_le_abs c, le_abs_self C, le_max_left |c| |C|,
            le_max_right |c| |C|])
    have hg0_int : Integrable (fun x ↦ |f x - g0 x|) (stdGaussianPi d) :=
      ((hf_mem.integrable le_rfl).sub (hg0_mem.integrable le_rfl)).abs
    have hle_pt : ∀ᵐ x ∂(stdGaussianPi d), |f x - g x| ≤ |f x - g0 x| :=
      hf_bd.mono fun x ⟨h1, h2⟩ ↦ by
        simp only [g]
        rcases le_total (g0 x) C with hC_le | hC_gt
        · rw [min_eq_right hC_le]
          rcases le_total c (g0 x) with hc_le | hc_gt
          · rw [max_eq_right hc_le]
          · rw [max_eq_left hc_gt, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith
        · rw [min_eq_left hC_gt, max_eq_right hcC, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
    have h1 := integral_mono_ae hg_int hg0_int hle_pt
    have h2 : ∫ x, |f x - g0 x| ∂(stdGaussianPi d) =
        (eLpNorm (f - g0) 1 (stdGaussianPi d)).toReal := by
      have hsub_m := hf_mem.aestronglyMeasurable.sub hg0_mem.aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hsub_m,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
          hg0_int.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      simp [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
    have h3 : (eLpNorm (f - g0) 1 (stdGaussianPi d)).toReal ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
      have htop : ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
      have := ENNReal.toReal_mono htop hnorm
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  choose fn hfn_cont hfn_bd hfn_int using hex
  refine ⟨fn, hfn_cont, hfn_bd, ?_⟩
  have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
    (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) hfn_int

/-- Two-function Borell reverse hypercontractivity for bounded `AEStronglyMeasurable` positive
functions on `ℝ^d`. -/
private theorem borell_two_fn_measurable {d : ℕ} {r s ρ c C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ_rs : ρ ≤ √(r * s))
    (hrs : ((-1 < r ∧ r ≤ 0) ∧ (-1 < s ∧ s ≤ 0)) ∨
           (r < -1 ∧ (-1 < s ∧ s ≤ 0) ∧ r * s ≤ 1) ∨
           ((-1 < r ∧ r ≤ 0) ∧ s < -1 ∧ r * s ≤ 1))
    (hc : 0 < c) (hcC : c ≤ C) {f g : (Fin d → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f (stdGaussianPi d))
    (hg_meas : AEStronglyMeasurable g (stdGaussianPi d))
    (hf_bd : ∀ᵐ x ∂(stdGaussianPi d), c ≤ f x ∧ f x ≤ C)
    (hg_bd : ∀ᵐ x ∂(stdGaussianPi d), c ≤ g x ∧ g x ≤ C) :
    gaussianLpNorm (1 + r) f * gaussianLpNorm (1 + s) g ≤
      ∫ p, f p.1 * g p.2 ∂(correlatedGaussianPi (Fin d) ρ) := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  obtain ⟨fn, hfn_cont, hfn_bd, hfn_lim⟩ := exists_continuous_clamp_approx hcC hf_meas hf_bd
  obtain ⟨gn, hgn_cont, hgn_bd, hgn_lim⟩ := exists_continuous_clamp_approx hcC hg_meas hg_bd
  have hrpow_lim (α : ℝ) (u : (Fin d → ℝ) → ℝ) (un : ℕ → (Fin d → ℝ) → ℝ)
      (hu_meas : AEStronglyMeasurable u (stdGaussianPi d))
      (hu_bd : ∀ᵐ x ∂(stdGaussianPi d), c ≤ u x ∧ u x ≤ C)
      (hun_cont : ∀ n, Continuous (un n))
      (hun_bd : ∀ n x, c ≤ un n x ∧ un n x ≤ C)
      (hun_lim : Tendsto (fun n : ℕ ↦ ∫ x, |u x - un n x| ∂(stdGaussianPi d)) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ ∫ x, |un n x| ^ α ∂(stdGaussianPi d)) atTop
        (𝓝 (∫ x, |u x| ^ α ∂(stdGaussianPi d))) := by
    set L := |α| * max (c ^ (α - 1)) (C ^ (α - 1))
    have hL : 0 ≤ L := by positivity
    have hbd_int (v : (Fin d → ℝ) → ℝ) (hv_m : AEStronglyMeasurable v (stdGaussianPi d))
        (hv_b : ∀ᵐ x ∂(stdGaussianPi d), c ≤ v x ∧ v x ≤ C) :
        Integrable (fun x ↦ |v x| ^ α) (stdGaussianPi d) := by
      have hm : AEStronglyMeasurable (fun x ↦ |v x| ^ α) (stdGaussianPi d) :=
        ((continuous_abs.comp_aestronglyMeasurable hv_m).aemeasurable.pow_const
          α).aestronglyMeasurable
      refine Integrable.of_bound hm (max (c ^ α) (C ^ α)) ?_
      filter_upwards [hv_b] with x ⟨h1, h2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_pos (lt_of_lt_of_le hc h1)]
      rcases le_or_gt 0 α with hα | hα
      · exact (Real.rpow_le_rpow (hc.le.trans h1) h2 hα).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hc h1 hα.le).trans (le_max_left _ _)
    have hdiff_le (n : ℕ) :
        |(∫ x, |un n x| ^ α ∂(stdGaussianPi d)) - ∫ x, |u x| ^ α ∂(stdGaussianPi d)| ≤
          L * ∫ x, |u x - un n x| ∂(stdGaussianPi d) := by
      have hi1 := hbd_int (un n) (hun_cont n).aestronglyMeasurable (ae_of_all _ (hun_bd n))
      have hi2 := hbd_int u hu_meas hu_bd
      rw [← integral_sub hi1 hi2]
      calc |∫ x, (|un n x| ^ α - |u x| ^ α) ∂(stdGaussianPi d)|
          ≤ ∫ x, |(|un n x| ^ α) - |u x| ^ α| ∂(stdGaussianPi d) := abs_integral_le_integral_abs
        _ ≤ ∫ x, L * |u x - un n x| ∂(stdGaussianPi d) := by
            refine integral_mono_ae (hi1.sub hi2).abs ?_ ?_
            · exact (Integrable.of_bound
                (continuous_abs.comp_aestronglyMeasurable
                  (hu_meas.sub (hun_cont n).aestronglyMeasurable))
                (2 * max |c| |C|) (hu_bd.mono fun x ⟨h1, h2⟩ ↦ by
                  rw [Real.norm_eq_abs, abs_abs, abs_le]
                  simp only [Pi.sub_apply]
                  have h3 := hun_bd n x
                  constructor <;> linarith [neg_le_abs c, le_abs_self C, le_max_left |c| |C|,
                    le_max_right |c| |C|])).const_mul L
            · filter_upwards [hu_bd] with x ⟨h1, h2⟩
              have h3 := hun_bd n x
              rw [abs_of_pos (lt_of_lt_of_le hc h3.1), abs_of_pos (lt_of_lt_of_le hc h1)]
              have hlip := abs_rpow_sub_rpow_le (α := α) hc h3.1 h3.2 h1 h2
              rwa [abs_sub_comm (un n x) (u x)] at hlip
        _ = L * ∫ x, |u x - un n x| ∂(stdGaussianPi d) := integral_const_mul L _
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hLlim : Tendsto (fun n : ℕ ↦ L * ∫ x, |u x - un n x| ∂(stdGaussianPi d)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := L)).mul hun_lim
    rw [Metric.tendsto_atTop] at hLlim
    obtain ⟨N, hN⟩ := hLlim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hL (integral_nonneg fun _ ↦ abs_nonneg _))] at h1
    exact (hdiff_le n).trans_lt h1
  have hlim_f := hrpow_lim (1 + r) f fn hf_meas hf_bd hfn_cont hfn_bd hfn_lim
  have hlim_g := hrpow_lim (1 + s) g gn hg_meas hg_bd hgn_cont hgn_bd hgn_lim
  have hpos_int (α : ℝ) (u : (Fin d → ℝ) → ℝ)
      (hu_m : AEStronglyMeasurable u (stdGaussianPi d))
      (hu_b : ∀ᵐ x ∂(stdGaussianPi d), c ≤ u x ∧ u x ≤ C) :
      0 < ∫ x, |u x| ^ α ∂(stdGaussianPi d) := by
    have hmin_pos : 0 < min (c ^ α) (C ^ α) :=
      lt_min (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hC _)
    have hle : (∫ _x, min (c ^ α) (C ^ α) ∂(stdGaussianPi d)) ≤
        ∫ x, |u x| ^ α ∂(stdGaussianPi d) := by
      refine integral_mono_ae (integrable_const _) ?_ ?_
      · have hm : AEStronglyMeasurable (fun x ↦ |u x| ^ α) (stdGaussianPi d) :=
          ((continuous_abs.comp_aestronglyMeasurable hu_m).aemeasurable.pow_const
            α).aestronglyMeasurable
        refine Integrable.of_bound hm (max (c ^ α) (C ^ α)) ?_
        filter_upwards [hu_b] with x ⟨h1, h2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_pos (lt_of_lt_of_le hc h1)]
        rcases le_or_gt 0 α with hα | hα
        · exact (Real.rpow_le_rpow (hc.le.trans h1) h2 hα).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hc h1 hα.le).trans (le_max_left _ _)
      · filter_upwards [hu_b] with x ⟨h1, h2⟩
        rw [abs_of_pos (lt_of_lt_of_le hc h1)]
        rcases le_or_gt 0 α with hα | hα
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc.le h1 hα)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hc.trans_le h1) h2 hα.le)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact hmin_pos.trans_le hle
  have hpos_f := hpos_int (1 + r) f hf_meas hf_bd
  have hpos_g := hpos_int (1 + s) g hg_meas hg_bd
  have hlim_LHS :
      Tendsto (fun n : ℕ ↦ gaussianLpNorm (1 + r) (fn n) * gaussianLpNorm (1 + s) (gn n))
        atTop (𝓝 (gaussianLpNorm (1 + r) f * gaussianLpNorm (1 + s) g)) :=
    (hlim_f.rpow_const (Or.inl hpos_f.ne')).mul (hlim_g.rpow_const (Or.inl hpos_g.ne'))
  have hlim_RHS :
      Tendsto (fun n : ℕ ↦ ∫ p, fn n p.1 * gn n p.2 ∂(correlatedGaussianPi (Fin d) ρ))
        atTop (𝓝 (∫ p, f p.1 * g p.2 ∂(correlatedGaussianPi (Fin d) ρ))) := by
    have hmp1 := measurePreserving_fst_correlatedGaussianPi (ι := Fin d) ρ
    have hmp2 := measurePreserving_snd_correlatedGaussianPi (ι := Fin d) hρ_abs
    have hf_ae : ∀ᵐ p ∂(correlatedGaussianPi (Fin d) ρ), c ≤ f p.1 ∧ f p.1 ≤ C :=
      hmp1.quasiMeasurePreserving.ae hf_bd
    have hg_ae : ∀ᵐ p ∂(correlatedGaussianPi (Fin d) ρ), c ≤ g p.2 ∧ g p.2 ≤ C :=
      hmp2.quasiMeasurePreserving.ae hg_bd
    have hf1_m : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ f p.1)
        (correlatedGaussianPi (Fin d) ρ) :=
      hf_meas.comp_quasiMeasurePreserving hmp1.quasiMeasurePreserving
    have hg2_m : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ g p.2)
        (correlatedGaussianPi (Fin d) ρ) :=
      hg_meas.comp_quasiMeasurePreserving hmp2.quasiMeasurePreserving
    have hfg_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ f p.1 * g p.2)
        (correlatedGaussianPi (Fin d) ρ) := by
      refine Integrable.of_bound (hf1_m.mul hg2_m) (C * C) ?_
      filter_upwards [hf_ae, hg_ae] with p ⟨h1, h2⟩ ⟨h3, h4⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc.le.trans h1) (hc.le.trans h3))]
      exact mul_le_mul h2 h4 (hc.le.trans h3) hC.le
    have hdiff (n : ℕ) :
        |(∫ p, fn n p.1 * gn n p.2 ∂(correlatedGaussianPi (Fin d) ρ)) -
            ∫ p, f p.1 * g p.2 ∂(correlatedGaussianPi (Fin d) ρ)| ≤
          C * (∫ x, |f x - fn n x| ∂(stdGaussianPi d)) +
            C * (∫ y, |g y - gn n y| ∂(stdGaussianPi d)) := by
      have hfngn_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fn n p.1 * gn n p.2)
          (correlatedGaussianPi (Fin d) ρ) :=
        Integrable.of_bound
          (((hfn_cont n).comp continuous_fst).mul
            ((hgn_cont n).comp continuous_snd)).aestronglyMeasurable
          (C * C) (ae_of_all _ fun p ↦ by
            have h1 := hfn_bd n p.1; have h2 := hgn_bd n p.2
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc.le.trans h1.1) (hc.le.trans h2.1))]
            exact mul_le_mul h1.2 h2.2 (hc.le.trans h2.1) hC.le)
      have he1_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ C * |f p.1 - fn n p.1|)
          (correlatedGaussianPi (Fin d) ρ) := by
        refine (Integrable.of_bound
          (continuous_abs.comp_aestronglyMeasurable
            (hf1_m.sub ((hfn_cont n).comp continuous_fst).aestronglyMeasurable))
          (2 * C) ?_).const_mul C
        filter_upwards [hf_ae] with p ⟨h1, h2⟩
        have h3 := hfn_bd n p.1
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        simp only [Pi.sub_apply, Function.comp_apply]
        constructor <;> linarith
      have he2_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ C * |g p.2 - gn n p.2|)
          (correlatedGaussianPi (Fin d) ρ) := by
        refine (Integrable.of_bound
          (continuous_abs.comp_aestronglyMeasurable
            (hg2_m.sub ((hgn_cont n).comp continuous_snd).aestronglyMeasurable))
          (2 * C) ?_).const_mul C
        filter_upwards [hg_ae] with p ⟨h1, h2⟩
        have h3 := hgn_bd n p.2
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        simp only [Pi.sub_apply, Function.comp_apply]
        constructor <;> linarith
      rw [← integral_sub hfngn_int hfg_int]
      calc |∫ p, (fn n p.1 * gn n p.2 - f p.1 * g p.2) ∂(correlatedGaussianPi (Fin d) ρ)|
          ≤ ∫ p, |fn n p.1 * gn n p.2 - f p.1 * g p.2| ∂(correlatedGaussianPi (Fin d) ρ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p, (C * |f p.1 - fn n p.1| + C * |g p.2 - gn n p.2|)
              ∂(correlatedGaussianPi (Fin d) ρ) := by
            refine integral_mono_ae (hfngn_int.sub hfg_int).abs (he1_int.add he2_int) ?_
            filter_upwards [hf_ae, hg_ae] with p ⟨h1, h2⟩ ⟨h3, h4⟩
            have h5 := hfn_bd n p.1; have h6 := hgn_bd n p.2
            have hrew : fn n p.1 * gn n p.2 - f p.1 * g p.2 =
                (fn n p.1 - f p.1) * gn n p.2 + f p.1 * (gn n p.2 - g p.2) := by ring
            rw [hrew]
            calc |(fn n p.1 - f p.1) * gn n p.2 + f p.1 * (gn n p.2 - g p.2)|
                ≤ |(fn n p.1 - f p.1) * gn n p.2| + |f p.1 * (gn n p.2 - g p.2)| :=
                  abs_add_le _ _
              _ = |f p.1 - fn n p.1| * gn n p.2 + f p.1 * |g p.2 - gn n p.2| := by
                  rw [abs_mul, abs_mul, abs_sub_comm (fn n p.1), abs_sub_comm (gn n p.2),
                    abs_of_nonneg (hc.le.trans h6.1), abs_of_nonneg (hc.le.trans h1)]
              _ ≤ |f p.1 - fn n p.1| * C + C * |g p.2 - gn n p.2| := by
                  linarith [mul_le_mul_of_nonneg_left h6.2 (abs_nonneg (f p.1 - fn n p.1)),
                    mul_le_mul_of_nonneg_right h2 (abs_nonneg (g p.2 - gn n p.2))]
              _ = C * |f p.1 - fn n p.1| + C * |g p.2 - gn n p.2| := by ring
        _ = (∫ p, C * |f p.1 - fn n p.1| ∂(correlatedGaussianPi (Fin d) ρ)) +
              ∫ p, C * |g p.2 - gn n p.2| ∂(correlatedGaussianPi (Fin d) ρ) :=
            integral_add he1_int he2_int
        _ = C * (∫ x, |f x - fn n x| ∂(stdGaussianPi d)) +
              C * (∫ y, |g y - gn n y| ∂(stdGaussianPi d)) := by
            rw [integral_const_mul, integral_const_mul]
            congr 1
            · congr 1
              have hm1 : AEStronglyMeasurable (fun x ↦ |f x - fn n x|)
                  ((correlatedGaussianPi (Fin d) ρ).map Prod.fst) := by
                rw [hmp1.map_eq]
                exact continuous_abs.comp_aestronglyMeasurable
                  (hf_meas.sub (hfn_cont n).aestronglyMeasurable)
              rw [stdGaussianPi, ← hmp1.map_eq, integral_map measurable_fst.aemeasurable hm1]
            · congr 1
              have hm2 : AEStronglyMeasurable (fun y ↦ |g y - gn n y|)
                  ((correlatedGaussianPi (Fin d) ρ).map Prod.snd) := by
                rw [hmp2.map_eq]
                exact continuous_abs.comp_aestronglyMeasurable
                  (hg_meas.sub (hgn_cont n).aestronglyMeasurable)
              rw [stdGaussianPi, ← hmp2.map_eq, integral_map measurable_snd.aemeasurable hm2]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum : Tendsto (fun n : ℕ ↦
        C * (∫ x, |f x - fn n x| ∂(stdGaussianPi d)) +
          C * (∫ y, |g y - gn n y| ∂(stdGaussianPi d))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C)).mul hfn_lim).add
        ((tendsto_const_nhds (x := C)).mul hgn_lim)
    rw [Metric.tendsto_atTop] at hsum
    obtain ⟨N, hN⟩ := hsum ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
      (mul_nonneg hC.le (integral_nonneg fun _ ↦ abs_nonneg _))
      (mul_nonneg hC.le (integral_nonneg fun _ ↦ abs_nonneg _)))] at h1
    exact (hdiff n).trans_lt h1
  exact le_of_tendsto_of_tendsto hlim_LHS hlim_RHS
    (Eventually.of_forall fun n ↦
      borell_two_fn_continuous hρ0 hρ1 hρ_rs hrs hc (hfn_cont n) (hgn_cont n)
        (hfn_bd n) (hgn_bd n))

/-! ### Theorem 10 (Repaired): Borell's Reverse Hypercontractivity (`main.tex:485–488`) -/

/-- **Theorem 10 (Borell's reverse hypercontractivity, repaired sharp condition,
`main.tex:485–488`)**: for any `q < p ≤ 1` with `p ≠ 0`, `q ≠ 0`, `0 ≤ ρ ≤ 1` satisfying
`ρ ^ 2 ≤ (1 - p) / (1 - q)`, and any bounded strictly positive `AEStronglyMeasurable` function
`f : (Fin d → ℝ) → ℝ` (`0 < c ≤ f ≤ C` a.e.),
`‖f‖_p ≤ ‖S_ρ f‖_q`. -/
public theorem borell_reverse_hypercontractivity_repaired {d : ℕ} {p q ρ c C : ℝ}
    (hqp : q < p) (hp1 : p ≤ 1) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hcond : ρ ^ 2 ≤ (1 - p) / (1 - q))
    (hc : 0 < c) (hcC : c ≤ C) {f : (Fin d → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f (stdGaussianPi d))
    (hf_bd : ∀ᵐ x ∂(stdGaussianPi d), c ≤ f x ∧ f x ≤ C) :
    gaussianLpNorm p f ≤ gaussianLpNorm q (gaussianNoiseOp ρ f) := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hq1 : q < 1 := lt_of_lt_of_le hqp hp1
  set r : ℝ := (q - 1)⁻¹
  set s : ℝ := p - 1
  have hr_neg_form : r = -((1 - q)⁻¹) := by
    simp only [r]
    rw [← inv_neg]
    congr 1
    ring
  have hrs_eq : r * s = (1 - p) / (1 - q) := by
    simp only [r, s]
    have hq_ne : q - 1 ≠ 0 := by linarith
    have h1q_ne : 1 - q ≠ 0 := by linarith
    field_simp [hq_ne, h1q_ne]
    ring
  have hρ_rs : ρ ≤ √(r * s) := by
    rw [hrs_eq]
    have h1 := Real.sqrt_le_sqrt hcond
    rwa [Real.sqrt_sq hρ0] at h1
  have hrs_regime :
      ((-1 < r ∧ r ≤ 0) ∧ (-1 < s ∧ s ≤ 0)) ∨
      (r < -1 ∧ (-1 < s ∧ s ≤ 0) ∧ r * s ≤ 1) ∨
      ((-1 < r ∧ r ≤ 0) ∧ s < -1 ∧ r * s ≤ 1) := by
    have hrs_le1 : r * s ≤ 1 := by
      rw [hrs_eq, div_le_one (by linarith : 0 < 1 - q)]
      linarith
    rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
    · right; right
      have hs : s < -1 := by linarith
      have hr_neg : r < 0 := inv_lt_zero.mpr (by linarith)
      have hr_gt : -1 < r := by
        have h2 : (1 - q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      exact ⟨⟨hr_gt, hr_neg.le⟩, hs, hrs_le1⟩
    · have hs : -1 < s ∧ s ≤ 0 := ⟨by linarith, by linarith⟩
      rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
      · left
        have hr_neg : r < 0 := inv_lt_zero.mpr (by linarith)
        have hr_gt : -1 < r := by
          have h2 : (1 - q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          linarith
        exact ⟨⟨hr_gt, hr_neg.le⟩, hs⟩
      · right; left
        have h3 : 1 < (1 - q)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
        exact ⟨by linarith, hs, hrs_le1⟩
  have hSf_ae :
      ∀ᵐ z ∂(stdGaussianPi d), c ≤ gaussianNoiseOp ρ f z ∧ gaussianNoiseOp ρ f z ≤ C := by
    have hmp := measurePreserving_gaussianNoise (ι := Fin d) hρ_abs
    have hprod_ae : ∀ᵐ p ∂((stdGaussianPi d).prod (stdGaussianPi d)),
        c ≤ f (fun i ↦ ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i) ∧
          f (fun i ↦ ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i) ≤ C :=
      hmp.quasiMeasurePreserving.ae hf_bd
    have hcurry := Measure.ae_ae_of_ae_prod hprod_ae
    have hmeas_comp :
        AEStronglyMeasurable
          (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ f (fun i ↦ ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i))
          ((stdGaussianPi d).prod (stdGaussianPi d)) :=
      hf_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have hmeas_fiber : ∀ᵐ z ∂(stdGaussianPi d),
        AEStronglyMeasurable (fun g : Fin d → ℝ ↦ f (fun i ↦ ρ * z i + √(1 - ρ ^ 2) * g i))
          (stdGaussianPi d) :=
      hmeas_comp.prodMk_left
    filter_upwards [hcurry, hmeas_fiber] with z hz hz_m
    have hint_z : Integrable (fun g : Fin d → ℝ ↦ f (fun i ↦ ρ * z i + √(1 - ρ ^ 2) * g i))
        (stdGaussianPi d) :=
      Integrable.of_bound hz_m C (hz.mono fun g ⟨h1, h2⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans h1)]; exact h2)
    rw [gaussianNoiseOp]
    constructor
    · have h1 := integral_mono_ae (integrable_const c) hint_z (hz.mono fun g h ↦ h.1)
      simpa only [integral_const, probReal_univ, one_smul] using h1
    · have h2 := integral_mono_ae hint_z (integrable_const C) (hz.mono fun g h ↦ h.2)
      simpa only [integral_const, probReal_univ, one_smul] using h2
  let g : (Fin d → ℝ) → ℝ := fun z ↦ (gaussianNoiseOp ρ f z) ^ (q - 1)
  have hg_meas : AEStronglyMeasurable g (stdGaussianPi d) :=
    ((hf_meas.gaussianNoiseOp hρ_abs).aemeasurable.pow_const (q - 1)).aestronglyMeasurable
  have hg_bd : ∀ᵐ z ∂(stdGaussianPi d), C ^ (q - 1) ≤ g z ∧ g z ≤ c ^ (q - 1) := by
    filter_upwards [hSf_ae] with z ⟨h1, h2⟩
    exact ⟨Real.rpow_le_rpow_of_nonpos (hc.trans_le h1) h2 (by linarith),
      Real.rpow_le_rpow_of_nonpos hc h1 (by linarith)⟩
  set c' : ℝ := min c (C ^ (q - 1))
  set C' : ℝ := max C (c ^ (q - 1))
  have hc' : 0 < c' := lt_min hc (Real.rpow_pos_of_pos hC _)
  have hc'C' : c' ≤ C' := (min_le_left _ _).trans (hcC.trans (le_max_left _ _))
  have htwo := borell_two_fn_measurable hρ0 hρ1 hρ_rs hrs_regime hc' hc'C' hg_meas hf_meas
    (hg_bd.mono fun z ⟨h1, h2⟩ ↦ ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩)
    (hf_bd.mono fun x ⟨h1, h2⟩ ↦ ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩)
  have hf_L2 : MemLp f 2 (stdGaussianPi d) :=
    MemLp.of_bound hf_meas C (hf_bd.mono fun x ⟨h1, h2⟩ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans h1)]; exact h2)
  have hg_L2 : MemLp g 2 (stdGaussianPi d) :=
    MemLp.of_bound hg_meas (c ^ (q - 1)) (hg_bd.mono fun z ⟨h1, h2⟩ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((Real.rpow_pos_of_pos hC _).le.trans h1)]; exact h2)
  rw [← integral_mul_gaussianNoiseOp hρ_abs hg_L2 hf_L2] at htwo
  set I : ℝ := ∫ z, |gaussianNoiseOp ρ f z| ^ q ∂(stdGaussianPi d)
  have hI_pos : 0 < I := by
    have hmin_pos : 0 < min (c ^ q) (C ^ q) :=
      lt_min (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hC _)
    have hle : (∫ _z, min (c ^ q) (C ^ q) ∂(stdGaussianPi d)) ≤ I := by
      refine integral_mono_ae (integrable_const _) ?_ ?_
      · refine Integrable.of_bound
          ((continuous_abs.comp_aestronglyMeasurable
            (hf_meas.gaussianNoiseOp hρ_abs)).aemeasurable.pow_const q).aestronglyMeasurable
          (max (c ^ q) (C ^ q)) ?_
        filter_upwards [hSf_ae] with z ⟨h1, h2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_pos (hc.trans_le h1)]
        rcases le_or_gt 0 q with hq | hq
        · exact (Real.rpow_le_rpow (hc.le.trans h1) h2 hq).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hc h1 hq.le).trans (le_max_left _ _)
      · filter_upwards [hSf_ae] with z ⟨h1, h2⟩
        rw [abs_of_pos (hc.trans_le h1)]
        rcases le_or_gt 0 q with hq | hq
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc.le h1 hq)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hc.trans_le h1) h2 hq.le)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact hmin_pos.trans_le hle
  have hRHS_eq : (∫ z, g z * gaussianNoiseOp ρ f z ∂(stdGaussianPi d)) = I := by
    refine integral_congr_ae ?_
    filter_upwards [hSf_ae] with z ⟨h1, _⟩
    have hz_pos : 0 < gaussianNoiseOp ρ f z := hc.trans_le h1
    simp only [g]
    rw [abs_of_pos hz_pos]
    conv_lhs => rhs; rw [← Real.rpow_one (gaussianNoiseOp ρ f z)]
    rw [← Real.rpow_add hz_pos, sub_add_cancel]
  have h1pr : 1 + r = q / (q - 1) := by
    simp only [r]
    have hq_ne : q - 1 ≠ 0 := by linarith
    field_simp [hq_ne]
    ring
  have h1ps : 1 + s = p := by simp only [s]; ring
  have hgp_eq : gaussianLpNorm (1 + r) g = I ^ ((q - 1) / q) := by
    rw [gaussianLpNorm, h1pr, inv_div]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hSf_ae] with z ⟨h1, _⟩
    have hz_pos : 0 < gaussianNoiseOp ρ f z := hc.trans_le h1
    simp only [g]
    rw [abs_of_pos (Real.rpow_pos_of_pos hz_pos _), abs_of_pos hz_pos,
      ← Real.rpow_mul hz_pos.le, mul_div_cancel₀ q (by linarith : q - 1 ≠ 0)]
  rw [hRHS_eq, hgp_eq, h1ps] at htwo
  have hI_split : I = I ^ ((q - 1) / q) * I ^ q⁻¹ := by
    rw [← Real.rpow_add hI_pos]
    have hexp : (q - 1) / q + q⁻¹ = 1 := by field_simp [hq0]; ring
    rw [hexp, Real.rpow_one]
  conv_rhs at htwo => rw [hI_split]
  exact le_of_mul_le_mul_left htwo (Real.rpow_pos_of_pos hI_pos _)

/-! ### Theorem 11: Sherman's Gaussian Isoperimetry (`main.tex:498–526`) -/

/-- Pointwise evaluation of the Ornstein–Uhlenbeck operator on an indicator function:
`S_ρ (1_A)(u) = Pr_{u'}[ρ u + √(1 - ρ²) u' ∈ A]` (`main.tex:508`). -/
public theorem gaussianNoiseOp_indicator_eq_measureReal {d : ℕ} (ρ : ℝ) {A : Set (Fin d → ℝ)}
    (hA : MeasurableSet A) (u : Fin d → ℝ) :
    gaussianNoiseOp ρ (A.indicator 1) u =
      (stdGaussianPi d).real {u' : Fin d → ℝ | (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * u' i) ∈ A} := by
  rw [gaussianNoiseOp]
  have hset : MeasurableSet {u' : Fin d → ℝ | (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * u' i) ∈ A} := by
    have hcont : Continuous (fun u' : Fin d → ℝ ↦ fun i ↦ ρ * u i + √(1 - ρ ^ 2) * u' i) :=
      continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))
    exact hA.preimage hcont.measurable
  have hpt : (fun g : Fin d → ℝ ↦ A.indicator (1 : (Fin d → ℝ) → ℝ)
      (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * g i)) =
      ({u' : Fin d → ℝ | (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * u' i) ∈ A}).indicator 1 := by
    ext g
    by_cases hg : (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * g i) ∈ A
    · simp [Set.indicator_of_mem, hg]
    · simp [Set.indicator_of_notMem, hg]
  rw [hpt, integral_indicator_one hset]

/-- **Theorem 11 (Sherman's Gaussian isoperimetry, multiplicative form, `main.tex:498–526`)**:
for any `0 ≤ ρ ≤ 1`, any measurable set `A ⊆ ℝ^d`, and any `τ > 0`,
`γ_d(A) * Pr_u[Pr_{u'}[ρ u + √(1 - ρ²) u' ∈ A] ≤ τ] ≤ τ^(1 - ρ)`. -/
public theorem sherman_gaussian_isoperimetry_mul {d : ℕ} {ρ τ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hτ : 0 < τ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    (stdGaussianPi d).real A *
        (stdGaussianPi d).real
          {u : Fin d → ℝ |
            (stdGaussianPi d).real
              {u' : Fin d → ℝ | (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * u' i) ∈ A} ≤ τ} ≤
      τ ^ (1 - ρ) := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  have hset_eq :
      {u : Fin d → ℝ |
          (stdGaussianPi d).real
            {u' : Fin d → ℝ | (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * u' i) ∈ A} ≤ τ} =
        {u : Fin d → ℝ | gaussianNoiseOp ρ (A.indicator 1) u ≤ τ} := by
    ext u
    simp only [Set.mem_ofPred_eq, gaussianNoiseOp_indicator_eq_measureReal ρ hA u]
  rw [hset_eq]
  set μA : ℝ := (stdGaussianPi d).real A
  have hμA_nn : 0 ≤ μA := measureReal_nonneg
  have hμA_le1 : μA ≤ 1 := probReal_le_one' A
  set E : Set (Fin d → ℝ) := {u | gaussianNoiseOp ρ (A.indicator 1) u ≤ τ}
  have hE_le1 : (stdGaussianPi d).real E ≤ 1 := probReal_le_one' E
  by_cases htriv : μA ≤ τ ^ (1 - ρ)
  · calc μA * (stdGaussianPi d).real E ≤ μA * 1 := mul_le_mul_of_nonneg_left hE_le1 hμA_nn
      _ = μA := mul_one _
      _ ≤ τ ^ (1 - ρ) := htriv
  · have hμA_gt : τ ^ (1 - ρ) < μA := lt_of_not_ge htriv
    have hμA_pos : 0 < μA := (Real.rpow_pos_of_pos hτ _).trans hμA_gt
    rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
    · rw [sub_zero, Real.rpow_one] at hμA_gt
      have hE_empty : E = ∅ := by
        ext u
        simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          gaussianNoiseOp_zero, integral_indicator_one hA]
        exact hμA_gt
      rw [hE_empty, measureReal_empty, mul_zero]
      exact Real.rpow_nonneg hτ.le _
    rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt1
    · rw [sub_self, Real.rpow_zero] at hμA_gt
      linarith
    set p : ℝ := 1 - ρ
    set q : ℝ := 1 - 1 / ρ
    have hp0 : 0 < p := by linarith
    have hp1 : p ≤ 1 := by linarith
    have hq_neg : q < 0 := by
      simp only [q]
      have h1 : 1 < 1 / ρ := (one_lt_div hρ_pos).mpr hρ_lt1
      linarith
    have hqp : q < p := hq_neg.trans hp0
    have hcond : ρ ^ 2 ≤ (1 - p) / (1 - q) := by
      have heq : (1 - p) / (1 - q) = ρ ^ 2 := by
        simp only [p, q]
        field_simp [hρ_pos.ne']
        ring
      rw [heq]
    have hε_bound (ε : ℝ) (hε : 0 < ε) :
        (stdGaussianPi d).real E * (τ + ε) ^ q ≤
          (μA * (1 + ε) ^ p + (1 - μA) * ε ^ p) ^ (q / p) := by
      let fε : (Fin d → ℝ) → ℝ := fun x ↦ A.indicator 1 x + ε
      have hfε_meas : AEStronglyMeasurable fε (stdGaussianPi d) :=
        ((measurable_const.indicator hA).add measurable_const).aestronglyMeasurable
      have hfε_bd : ∀ᵐ x ∂(stdGaussianPi d), ε ≤ fε x ∧ fε x ≤ 1 + ε := ae_of_all _ fun x ↦ by
        simp only [fε]
        by_cases hx : x ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
      have hborell := borell_reverse_hypercontractivity_repaired hqp hp1 hp0.ne' hq_neg.ne
        hρ_pos.le hρ_lt1.le hcond hε (by linarith) hfε_meas hfε_bd
      have h1A_int : Integrable (A.indicator (1 : (Fin d → ℝ) → ℝ)) (stdGaussianPi d) :=
        (integrable_const 1).indicator hA
      have hSfε_ae : gaussianNoiseOp ρ fε =ᵐ[stdGaussianPi d]
          fun u ↦ gaussianNoiseOp ρ (A.indicator 1) u + ε := by
        have hadd := gaussianNoiseOp_add (ι := Fin d) hρ_abs h1A_int (integrable_const ε)
        filter_upwards [hadd] with u hu
        simpa only [fε, gaussianNoiseOp_const] using hu
      have hInt_fε :
          (∫ x, |fε x| ^ p ∂(stdGaussianPi d)) = μA * (1 + ε) ^ p + (1 - μA) * ε ^ p := by
        have hpt (x : Fin d → ℝ) :
            |fε x| ^ p = A.indicator (fun _ ↦ (1 + ε) ^ p) x + Aᶜ.indicator (fun _ ↦ ε ^ p) x := by
          simp only [fε]
          by_cases hx : x ∈ A
          · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx,
              abs_of_pos (by linarith : 0 < 1 + ε)]
          · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, abs_of_pos hε]
        simp_rw [hpt]
        rw [integral_add ((integrable_const _).indicator hA)
            ((integrable_const _).indicator hA.compl),
          integral_indicator_const _ hA, integral_indicator_const _ hA.compl,
          smul_eq_mul, smul_eq_mul, measureReal_compl hA, probReal_univ]
      have hInt_fε_pos : 0 < μA * (1 + ε) ^ p + (1 - μA) * ε ^ p := by positivity
      have hS1A_nn (u : Fin d → ℝ) : 0 ≤ gaussianNoiseOp ρ (A.indicator 1) u := by
        rw [gaussianNoiseOp_indicator_eq_measureReal ρ hA u]
        exact measureReal_nonneg
      have hInt_Sfε_eq :
          (∫ u, |gaussianNoiseOp ρ fε u| ^ q ∂(stdGaussianPi d)) =
            ∫ u, (gaussianNoiseOp ρ (A.indicator 1) u + ε) ^ q ∂(stdGaussianPi d) := by
        refine integral_congr_ae ?_
        filter_upwards [hSfε_ae] with u hu
        rw [hu, abs_of_pos (by linarith [hS1A_nn u])]
      have hcomb : Continuous
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ ρ * q.1 i + √(1 - ρ ^ 2) * q.2 i) :=
        continuous_pi fun i ↦
          (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
            (continuous_const.mul ((continuous_apply i).comp continuous_snd))
      have hF_meas : StronglyMeasurable
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
            A.indicator (1 : (Fin d → ℝ) → ℝ) (fun i ↦ ρ * q.1 i + √(1 - ρ ^ 2) * q.2 i)) :=
        ((measurable_const.indicator hA).comp hcomb.measurable).stronglyMeasurable
      have hS1A_m : Measurable (gaussianNoiseOp ρ (A.indicator 1)) :=
        (hF_meas.integral_prod_right (ν := stdGaussianPi d)).measurable
      have hint_rhs :
          Integrable (fun u ↦ (gaussianNoiseOp ρ (A.indicator 1) u + ε) ^ q) (stdGaussianPi d) :=
        Integrable.of_bound
          ((hS1A_m.add measurable_const).pow_const q).aestronglyMeasurable
          (ε ^ q) (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hS1A_nn u]) _)]
            exact Real.rpow_le_rpow_of_nonpos hε (by linarith [hS1A_nn u]) hq_neg.le)
      have hInt_Sfε_pos :
          0 < ∫ u, (gaussianNoiseOp ρ (A.indicator 1) u + ε) ^ q ∂(stdGaussianPi d) := by
        have hle : (∫ _u, (1 + ε) ^ q ∂(stdGaussianPi d)) ≤
            ∫ u, (gaussianNoiseOp ρ (A.indicator 1) u + ε) ^ q ∂(stdGaussianPi d) := by
          refine integral_mono (integrable_const _) hint_rhs fun u ↦ ?_
          have hle1 : gaussianNoiseOp ρ (A.indicator 1) u ≤ 1 := by
            rw [gaussianNoiseOp_indicator_eq_measureReal ρ hA u]; exact probReal_le_one' _
          exact Real.rpow_le_rpow_of_nonpos (by linarith [hS1A_nn u]) (by linarith) hq_neg.le
        simp only [integral_const, probReal_univ, one_smul] at hle
        exact (Real.rpow_pos_of_pos (by linarith) _).trans_le hle
      rw [gaussianLpNorm, gaussianLpNorm, hInt_fε, hInt_Sfε_eq] at hborell
      have hpow_flip := Real.rpow_le_rpow_of_nonpos
        (Real.rpow_pos_of_pos hInt_fε_pos _) hborell hq_neg.le
      rw [← Real.rpow_mul hInt_fε_pos.le, ← Real.rpow_mul hInt_Sfε_pos.le,
        inv_mul_cancel₀ hq_neg.ne, Real.rpow_one, inv_mul_eq_div] at hpow_flip
      have hE_meas : MeasurableSet E := measurableSet_le hS1A_m measurable_const
      have hmarkov :
          (stdGaussianPi d).real E * (τ + ε) ^ q ≤
            ∫ u, (gaussianNoiseOp ρ (A.indicator 1) u + ε) ^ q ∂(stdGaussianPi d) := by
        calc (stdGaussianPi d).real E * (τ + ε) ^ q
            = ∫ u, E.indicator (fun _ ↦ (τ + ε) ^ q) u ∂(stdGaussianPi d) := by
              rw [integral_indicator_const _ hE_meas, smul_eq_mul]
          _ ≤ ∫ u, (gaussianNoiseOp ρ (A.indicator 1) u + ε) ^ q ∂(stdGaussianPi d) := by
              refine integral_mono ((integrable_const _).indicator hE_meas) hint_rhs fun u ↦ ?_
              by_cases hu : u ∈ E
              · rw [Set.indicator_of_mem hu]
                have hu_le : gaussianNoiseOp ρ (A.indicator 1) u ≤ τ := hu
                exact Real.rpow_le_rpow_of_nonpos (by linarith [hS1A_nn u])
                  (by linarith) hq_neg.le
              · rw [Set.indicator_of_notMem hu]
                exact Real.rpow_nonneg (by linarith [hS1A_nn u]) _
      exact hmarkov.trans hpow_flip
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlim_L :
        Tendsto (fun n : ℕ ↦ (stdGaussianPi d).real E * (τ + (((n + 1 : ℕ) : ℝ))⁻¹) ^ q)
          atTop (𝓝 ((stdGaussianPi d).real E * τ ^ q)) := by
      have h1 : Tendsto (fun n : ℕ ↦ τ + (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 τ) := by
        simpa using tendsto_const_nhds.add hinv
      exact tendsto_const_nhds.mul (h1.rpow_const (Or.inl hτ.ne'))
    have hlim_R :
        Tendsto (fun n : ℕ ↦
            (μA * (1 + (((n + 1 : ℕ) : ℝ))⁻¹) ^ p +
              (1 - μA) * ((((n + 1 : ℕ) : ℝ))⁻¹) ^ p) ^ (q / p))
          atTop (𝓝 (μA ^ (q / p))) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 + (((n + 1 : ℕ) : ℝ))⁻¹) ^ p) atTop (𝓝 1) := by
        have hadd : Tendsto (fun n : ℕ ↦ 1 + (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hinv
        simpa using hadd.rpow_const (Or.inl one_ne_zero)
      have h2 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ))⁻¹) ^ p) atTop (𝓝 0) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 :=
          (Real.continuous_rpow_const hp0.le).continuousAt
        have ht := hcont.tendsto.comp hinv
        rw [Real.zero_rpow hp0.ne'] at ht
        exact ht
      have hbase : Tendsto (fun n : ℕ ↦
          μA * (1 + (((n + 1 : ℕ) : ℝ))⁻¹) ^ p +
            (1 - μA) * ((((n + 1 : ℕ) : ℝ))⁻¹) ^ p) atTop (𝓝 μA) := by
        simpa using (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
      exact hbase.rpow_const (Or.inl hμA_pos.ne')
    have hlim_ineq : (stdGaussianPi d).real E * τ ^ q ≤ μA ^ (q / p) :=
      le_of_tendsto_of_tendsto hlim_L hlim_R
        (Eventually.of_forall fun n ↦ hε_bound _ (by positivity))
    have hE_le : (stdGaussianPi d).real E ≤ (τ ^ (1 - ρ) / μA) ^ (1 / ρ) := by
      have hq_div_p : q / p = -(1 / ρ) := by
        simp only [p, q]
        field_simp [hρ_pos.ne', hp0.ne']
        ring
      have hq_eq : -q = (1 - ρ) * (1 / ρ) := by
        simp only [q]
        field_simp [hρ_pos.ne']
        ring
      rw [← le_div_iff₀ (Real.rpow_pos_of_pos hτ q)] at hlim_ineq
      refine hlim_ineq.trans (le_of_eq ?_)
      rw [hq_div_p, div_eq_mul_inv, ← Real.rpow_neg hτ.le, hq_eq,
        Real.rpow_neg hμA_pos.le, Real.div_rpow (Real.rpow_nonneg hτ.le _) hμA_pos.le,
        Real.rpow_mul hτ.le, mul_comm, ← div_eq_mul_inv]
    have hratio_le1 : τ ^ (1 - ρ) / μA ≤ 1 := (div_le_one hμA_pos).mpr hμA_gt.le
    have hpow_le : (τ ^ (1 - ρ) / μA) ^ (1 / ρ) ≤ τ ^ (1 - ρ) / μA := by
      conv_rhs => rw [← Real.rpow_one (τ ^ (1 - ρ) / μA)]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos (Real.rpow_pos_of_pos hτ _) hμA_pos)
        hratio_le1 ((one_le_div hρ_pos).mpr hρ_lt1.le)
    have hfinal := hE_le.trans hpow_le
    rw [le_div_iff₀ hμA_pos, mul_comm] at hfinal
    exact hfinal

/-- **Theorem 11 (Sherman's Gaussian isoperimetry, `main.tex:498–504`)**:
for any `0 ≤ ρ ≤ 1`, any measurable set `A ⊆ ℝ^d` with `γ_d(A) > 0`, and any `τ > 0`,
`Pr_u[Pr_{u'}[ρ u + √(1 - ρ²) u' ∈ A] ≤ τ] ≤ τ^(1 - ρ) / γ_d(A)`. -/
public theorem sherman_gaussian_isoperimetry {d : ℕ} {ρ τ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hτ : 0 < τ) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A)
    (hApos : 0 < (stdGaussianPi d).real A) :
    (stdGaussianPi d).real
        {u : Fin d → ℝ |
          (stdGaussianPi d).real
            {u' : Fin d → ℝ | (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * u' i) ∈ A} ≤ τ} ≤
      τ ^ (1 - ρ) / (stdGaussianPi d).real A := by
  rw [le_div_iff₀ hApos, mul_comm]
  exact sherman_gaussian_isoperimetry_mul hρ0 hρ1 hτ hA

end Papers.arxiv_1101_2913
