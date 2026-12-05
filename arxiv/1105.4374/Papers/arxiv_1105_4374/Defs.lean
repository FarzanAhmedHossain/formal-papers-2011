/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marijan Marković, "A Sharp inequality for holomorphic
functions on the polydisc", arXiv:1105.4374v1,
https://arxiv.org/abs/1105.4374v1. Original paper copyright (c) 2011 the
author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1105_4374.RadialBoundary
public import Papers.arxiv_1105_4374.WeightedBergman

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Polydisc Hardy and Weighted Bergman Spaces, Boundary Values, and Szegő Kernels

Formalizes the Section 1.1 function-space foundations from Marković's
`arXiv:1105.4374v1`:

1. **Polydisc geometry, distinguished boundary, and Euclidean $\mathbb{C}^n$**:
   `torusPoint`, `polydiscTorus`, torus Fubini and
   translation-invariance lemmas, and the Euclidean inner-product/norm bridge on
   `EuclideanSpace ℂ (Fin n)`.
2. **Polydisc Hardy space $H^p(\mathbf{U}^n)$ (`PolydiscHardy p n`)**:
   equivalence of the diagonal radial-dilation supremum with the poly-radial norm,
   Minkowski triangle inequality, and diamond-free `NormedAddCommGroup` /
   `NormedSpace ℂ` / `NormedSpace ℝ` instances for `1 ≤ p`.
3. **Rudin's radial boundary value theorem for all $p > 0$ and $n \in \mathbb{N}$**:
   multidimensional diagonal radial maximal inequality (`diagRadialMaximalE`),
   a.e. existence of radial boundary values `radialBoundaryValue` via polynomial
   density (`1 ≤ p`), 1D Riesz $H^p \to H^{2p}$ square-root factorization (`p > 0`),
   and diagonal-slice Fubini, together with $L^p(\mathbf{T}^n, m_n)$ convergence,
   `∫ θ, ‖radialBoundaryValue f θ‖ ^ p = ‖f‖ ^ p`, `tendsto_radDil`, and `radialBoundaryLp`.
4. **Hilbert space structure on $H^2(\mathbf{U}^n)$**:
   `InnerProductSpace ℂ (PolydiscHardy 2 n)` and Taylor-coefficient Parseval identity.
5. **Normalized weighted Bergman spaces $A^p_{\mathbf{q}}(\mathbf{U}^n)$**:
   normalized probability measures `normWeightedDiskMeasure q` and
   `polydiscBergmanMeasure q`, spaces `PolydiscWeightedBergman p q n` for all
   `p > 0`, `q > -1`, `n : ℕ`, explicit monomial Beta/Gamma norms, and the contractive
   inclusion $H^p(\mathbf{U}^n) \hookrightarrow A^p_{\mathbf{q}}(\mathbf{U}^n)$.
6. **Szegő reproducing kernel and powers**:
   `polydiscSzegoKernel`, `polydiscSzegoPower`, bundled Hardy elements
   `polydiscSzegoKernelVec` / `polydiscSzegoPowerVec`, exact norms, and the
   $H^2(\mathbf{U}^n)$ reproducing property `⟪polydiscSzegoKernelVec n hζ, f⟫_ℂ = f ζ`.

## Main declarations

* `torusPoint`, `polydiscTorus`,
  `norm_rpow_eq_iSup_diag`,
  `satisfiesPolydiscHardyBound_iff_diag`,
  `norm_add_le_of_one_le`,
  `instNormedAddCommGroupPolydiscHardy`.
* `diagRadialMaximalE`,
  `lintegral_diagRadialMaximalE_rpow_le`,
  `radialBoundaryValue`, `ae_hasRadialLimit`,
  `tendsto_integral_norm_sub_radialBoundaryValue_rpow`,
  `integral_norm_radialBoundaryValue_rpow_eq_norm_rpow`,
  `radialBoundaryLp`.
* `instInnerProductSpacePolydiscHardyTwo`,
  `hasSum_inner_taylorCoeffCLM`,
  `hasSum_norm_sq_taylorCoeffCLM`.
* `normWeightedDiskMeasure`, `polydiscBergmanMeasure`,
  `PolydiscWeightedBergman`, `toWeightedBergman`,
  `toWeightedBergmanCLM`.
* `polydiscSzegoKernel`, `polydiscSzegoPower`,
  `polydiscSzegoKernelVec`, `polydiscSzegoPowerVec`,
  `inner_polydiscSzegoKernelVec_eq`.

## Source correspondence

* `main.tex` (Section 1.1, `Notations`, Eq. (1.1),
  Eq. (1.2)): all declarations in this module.

## Implementation notes

* Mathlib's `InnerProductSpace ℂ` convention on `EuclideanSpace ℂ (Fin n)` is
  conjugate-linear in the first slot and linear in the second slot, so
  $\langle z, \zeta \rangle = \sum_j z_j \overline{\zeta_j}$ corresponds to
  `⟪ζ, z⟫_ℂ` (`inner_euclideanSpace_eq`).
* In dimension $n \ge 3$, the principal complex power
  $(\prod_{j=1}^n (1 - z_j \overline{\zeta_j})^{-1})^{2/p}$ can cross the branch cut on
  $(-\infty, 0]$; `polydiscSzegoPower` uses the genuine holomorphic branch
  $\prod_{j=1}^n (1 - z_j \overline{\zeta_j})^{-2/p}$, which agrees on $n = 1, 2$ and
  satisfies the same modulus and integer-power identities for all $n$.

## Formalization notes

None.
-/


@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

/-! ### Section 4: Hilbert Space Structure on $H^2(\mathbf{U}^n)$ and Parseval -/

section HilbertHardyTwo

instance instFactZeroLtTwoReal : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
instance instFactOneLeTwoReal : Fact ((1 : ℝ) ≤ 2) := ⟨one_le_two⟩

/-- Complex inner product on `PolydiscHardy 2 n` defined via boundary integration against
`polydiscTorusMeasure n`. -/
instance instInnerPolydiscHardyTwo (n : ℕ) : Inner ℂ (PolydiscHardy 2 n) where
  inner f g :=
    ∫ θ, starRingEnd ℂ (radialBoundaryValue f θ) * radialBoundaryValue g θ
      ∂polydiscTorusMeasure n

/-- Integral formula for the inner product on `PolydiscHardy 2 n`. -/
theorem inner_eq_integral_radialBoundaryValue {n : ℕ} (f g : PolydiscHardy 2 n) :
    ⟪f, g⟫_ℂ =
      ∫ θ, starRingEnd ℂ (radialBoundaryValue f θ) * radialBoundaryValue g θ
        ∂polydiscTorusMeasure n :=
  rfl

private lemma integrable_conj_mul_radialBoundaryValue {n : ℕ} (f g : PolydiscHardy 2 n) :
    Integrable (fun θ ↦ starRingEnd ℂ (radialBoundaryValue f θ) * radialBoundaryValue g θ)
      (polydiscTorusMeasure n) := by
  have hf := integrable_norm_rpow_radialBoundaryValue f
  have hg := integrable_norm_rpow_radialBoundaryValue g
  refine ((hf.add hg).div_const 2).mono
    ((Complex.continuous_conj.comp_aestronglyMeasurable
      (aestronglyMeasurable_radialBoundaryValue f)).mul
      (aestronglyMeasurable_radialBoundaryValue g)) (Eventually.of_forall fun θ ↦ ?_)
  rw [norm_mul, Complex.norm_conj, Pi.add_apply,
    Real.norm_of_nonneg (div_nonneg (add_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) 2)
      (Real.rpow_nonneg (_root_.norm_nonneg _) 2)) zero_le_two)]
  have hsq : 0 ≤ (‖radialBoundaryValue f θ‖ - ‖radialBoundaryValue g θ‖) ^ 2 := sq_nonneg _
  simpa [Real.rpow_two] using (show ‖radialBoundaryValue f θ‖ * ‖radialBoundaryValue g θ‖ ≤
    (‖radialBoundaryValue f θ‖ ^ 2 + ‖radialBoundaryValue g θ‖ ^ 2) / 2 by linarith)

/-- Diamond-free Hilbert-space (`InnerProductSpace ℂ`) structure on `PolydiscHardy 2 n`. -/
instance instInnerProductSpacePolydiscHardyTwo (n : ℕ) :
    InnerProductSpace ℂ (PolydiscHardy 2 n) :=
  { toNormedSpace := instNormedSpaceComplexPolydiscHardy 2 n
    norm_sq_eq_re_inner := fun f ↦ by
      rw [inner_eq_integral_radialBoundaryValue]
      have heq : (fun θ ↦ starRingEnd ℂ (radialBoundaryValue f θ) * radialBoundaryValue f θ) =
          fun θ ↦ ((‖radialBoundaryValue f θ‖ ^ 2 : ℝ) : ℂ) := funext fun θ ↦ by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [heq, integral_complex_ofReal]
      change ‖f‖ ^ 2 = RCLike.re (↑(∫ θ, ‖radialBoundaryValue f θ‖ ^ 2 ∂polydiscTorusMeasure n) : ℂ)
      rw [RCLike.re_eq_complex_re, Complex.ofReal_re]
      simpa [Real.rpow_two] using (integral_norm_radialBoundaryValue_rpow_eq_norm_rpow f).symm
    conj_inner_symm := fun f g ↦ by
      rw [inner_eq_integral_radialBoundaryValue, inner_eq_integral_radialBoundaryValue,
        ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      simp [mul_comm]
    add_left := fun f₁ f₂ g ↦ by
      simp only [inner_eq_integral_radialBoundaryValue]
      rw [← integral_add (integrable_conj_mul_radialBoundaryValue f₁ g)
        (integrable_conj_mul_radialBoundaryValue f₂ g)]
      refine integral_congr_ae ?_
      filter_upwards [radialBoundaryValue_add_ae f₁ f₂] with θ hadd
      rw [hadd, map_add, add_mul]
    smul_left := fun f g c ↦ by
      simp only [inner_eq_integral_radialBoundaryValue]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [radialBoundaryValue_smul_ae c f] with θ hsmul
      rw [hsmul, map_mul, mul_assoc] }

/-- Orthonormality of the monomial family `PolydiscHardy.monomial 2 n` in `PolydiscHardy 2 n`. -/
theorem orthonormal_monomial_two (n : ℕ) :
    Orthonormal ℂ (PolydiscHardy.monomial 2 n) := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [inner_eq_integral_radialBoundaryValue]
  simpa [radialBoundaryValue_monomial] using orthogonality_torusPoint_pow n α β

private lemma summable_taylorCoeff_mul_rpow {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (f : PolydiscHardy p n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun α : Fin n → ℕ ↦ ‖PolydiscHardy.taylorCoeffCLM p n α f‖ * r ^ ∑ j : Fin n, α j := by
  let ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hsub : (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) ρ) ⊆ unitPolydisc n :=
    fun z hz ↦ mem_unitPolydisc_iff.mpr fun j ↦
      (by simpa [Metric.mem_closedBall] using hz j trivial : ‖z j‖ ≤ ρ).trans_lt hρ1
  set M : ℝ := (((1 + ρ) / (1 - ρ)) ^ n) ^ p⁻¹ * ‖f‖
  have hcauchy := fun α : Fin n → ℕ ↦
    Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc n)
      f.differentiableOn (c := (0 : Fin n → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub
      (fun ζ hζ ↦ PolydiscHardy.norm_eval_le_of_le f hρ0.le hρ1 fun j ↦ by
        simpa [Metric.mem_sphere] using (hζ j trivial).le) α
  have hgeom : Summable fun α : Fin n → ℕ ↦ M * ∏ j : Fin n, (r / ρ) ^ α j := by
    refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ ?_).summable.mul_left M
    rw [Real.norm_of_nonneg (div_nonneg hr0 hρ0.le), div_lt_one hρ0]; dsimp [ρ]; linarith
  refine hgeom.of_nonneg_of_le (fun _ ↦ mul_nonneg (_root_.norm_nonneg _) (pow_nonneg hr0 _))
    fun α ↦ ?_
  calc ‖PolydiscHardy.taylorCoeffCLM p n α f‖ * r ^ ∑ j : Fin n, α j
      ≤ (M * ∏ j : Fin n, ρ⁻¹ ^ α j) * r ^ ∑ j : Fin n, α j :=
        mul_le_mul_of_nonneg_right
          (by simpa [PolydiscHardy.taylorCoeffCLM_apply, one_div] using hcauchy α)
          (pow_nonneg hr0 _)
    _ = M * ∏ j : Fin n, (r / ρ) ^ α j := by
        rw [mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_pow, mul_comm]

private lemma hasSum_radDil_monomial {n : ℕ} (f : PolydiscHardy 2 n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun α : Fin n → ℕ ↦
        (PolydiscHardy.taylorCoeffCLM 2 n α f * (r : ℂ) ^ ∑ j : Fin n, α j) •
          PolydiscHardy.monomial 2 n α)
      (PolydiscHardy.radDil hr0 hr1 f) := by
  have hsumm : Summable fun α : Fin n → ℕ ↦
      (PolydiscHardy.taylorCoeffCLM 2 n α f * (r : ℂ) ^ ∑ j : Fin n, α j) •
        PolydiscHardy.monomial 2 n α :=
    (summable_taylorCoeff_mul_rpow f hr0 hr1).of_norm_bounded fun α ↦ by
      rw [norm_smul, PolydiscHardy.norm_monomial, mul_one, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr0]
  have h_eq : ∑' α : Fin n → ℕ,
      (PolydiscHardy.taylorCoeffCLM 2 n α f * (r : ℂ) ^ ∑ j : Fin n, α j) •
        PolydiscHardy.monomial 2 n α = PolydiscHardy.radDil hr0 hr1 f := by
    refine PolydiscHardy.ext_of_taylorCoeffCLM_eq fun β ↦ ?_
    have hc := (hsumm.hasSum.map (PolydiscHardy.taylorCoeffCLM 2 n β)
      (PolydiscHardy.taylorCoeffCLM 2 n β).continuous).tsum_eq
    simp only [Function.comp_apply, map_smul, smul_eq_mul, PolydiscHardy.taylorCoeffCLM_monomial,
      mul_ite, mul_one, mul_zero, @eq_comm _ β] at hc
    rw [← hc, tsum_ite_eq, PolydiscHardy.taylorCoeffCLM_dilate hr0 hr1, mul_comm]
  exact h_eq ▸ hsumm.hasSum

private lemma inner_radDil_eq_tsum {n : ℕ} (f g : PolydiscHardy 2 n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ⟪PolydiscHardy.radDil hr0 hr1 f, PolydiscHardy.radDil hr0 hr1 g⟫_ℂ =
      ∑' α : Fin n → ℕ,
        starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
          PolydiscHardy.taylorCoeffCLM 2 n α g * ((r ^ (2 * ∑ j : Fin n, α j) : ℝ) : ℂ) := by
  have hcoord : ∀ α : Fin n → ℕ,
      ⟪PolydiscHardy.monomial 2 n α, PolydiscHardy.radDil hr0 hr1 g⟫_ℂ =
        PolydiscHardy.taylorCoeffCLM 2 n α g * (r : ℂ) ^ ∑ j : Fin n, α j := fun α ↦ by
    have hts := ((hasSum_radDil_monomial g hr0 hr1).map
      (innerSL ℂ (PolydiscHardy.monomial 2 n α))
      (innerSL ℂ (PolydiscHardy.monomial 2 n α)).continuous).tsum_eq
    simp only [Function.comp_apply, innerSL_apply_apply] at hts
    rw [← hts]
    have h_ortho : ∀ β, ⟪PolydiscHardy.monomial 2 n α, PolydiscHardy.monomial 2 n β⟫_ℂ =
        if β = α then 1 else 0 := fun β ↦
      (orthonormal_iff_ite.mp (orthonormal_monomial_two n) α β).trans (by simp [eq_comm])
    simp_rw [inner_smul_right, h_ortho, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  have hconj := (((hasSum_radDil_monomial f hr0 hr1).map
      (innerSL ℂ (PolydiscHardy.radDil hr0 hr1 g))
      (innerSL ℂ (PolydiscHardy.radDil hr0 hr1 g)).continuous).map
    Complex.conjCLE Complex.conjCLE.continuous).tsum_eq
  simp only [Function.comp_apply, Complex.conjCLE_apply, innerSL_apply_apply] at hconj
  rw [inner_conj_symm] at hconj
  rw [← hconj]
  refine tsum_congr fun α ↦ ?_
  rw [inner_smul_right, map_mul, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm, hcoord α]
  push_cast; rw [two_mul, pow_add]; ring

/-- **Parseval's identity in $H^2(\mathbf{U}^n)$**:
$\|f\|_{H^2(\mathbf{U}^n)}^2 = \sum_{\alpha \in \mathbb{N}^n} |c_\alpha|^2$. -/
theorem hasSum_norm_sq_taylorCoeffCLM {n : ℕ} (f : PolydiscHardy 2 n) :
    HasSum (fun α : Fin n → ℕ ↦ ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2) (‖f‖ ^ 2) := by
  have hrad_re : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      HasSum (fun α : Fin n → ℕ ↦
        ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 * r ^ (2 * ∑ j : Fin n, α j))
        (polydiscRadialMean 2 f (fun _ ↦ r)) := fun {r} hr0 hr1 ↦ by
    have hmean_eq : (polydiscRadialMean 2 f (fun _ ↦ r) : ℂ) =
        ⟪PolydiscHardy.radDil hr0 hr1 f, PolydiscHardy.radDil hr0 hr1 f⟫_ℂ := by
      have hsq : ‖PolydiscHardy.radDil hr0 hr1 f‖ ^ 2 = polydiscRadialMean 2 f (fun _ ↦ r) := by
        simpa [Real.rpow_two] using PolydiscHardy.norm_dilate_rpow hr0 hr1 f
      symm; rw [inner_self_eq_norm_sq_to_K, ← hsq]; push_cast; rfl
    have hsm_real : Summable (fun α : Fin n → ℕ ↦
        ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 * r ^ (2 * ∑ j : Fin n, α j)) := by
      have hsub : (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) ((1 + r) / 2)) ⊆
          unitPolydisc n := fun z hz ↦ mem_unitPolydisc_iff.mpr fun j ↦ by
        have := (by simpa [Metric.mem_closedBall] using hz j trivial : ‖z j‖ ≤ (1 + r) / 2)
        linarith
      let ρ := (1 + r) / 2
      have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
      have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
      set M : ℝ := (((1 + ρ) / (1 - ρ)) ^ n) ^ (2 : ℝ)⁻¹ * ‖f‖
      have hcauchy := fun α : Fin n → ℕ ↦
        Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc n) f.differentiableOn
          (c := (0 : Fin n → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub
          (fun ζ hζ ↦ PolydiscHardy.norm_eval_le_of_le f hρ0.le hρ1 fun j ↦ by
            simpa [Metric.mem_sphere] using (hζ j trivial).le) α
      refine ((TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin n ↦ (r / ρ) ^ 2)
        fun _ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq_lt_one_iff_abs_lt_one,
            abs_of_nonneg (div_nonneg hr0 hρ0.le), div_lt_one hρ0]
          dsimp [ρ]; linarith).summable.mul_left
        (M ^ 2)).of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)) fun α ↦ ?_
      have hle1 : ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ * r ^ ∑ j : Fin n, α j ≤
          M * ∏ j : Fin n, (r / ρ) ^ α j := by
        calc ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ * r ^ ∑ j : Fin n, α j
            ≤ (M * ∏ j : Fin n, ρ⁻¹ ^ α j) * r ^ ∑ j : Fin n, α j :=
              mul_le_mul_of_nonneg_right
                (by simpa [PolydiscHardy.taylorCoeffCLM_apply, one_div] using hcauchy α)
                (pow_nonneg hr0 _)
          _ = M * ∏ j : Fin n, (r / ρ) ^ α j := by
              rw [mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
              congr 1
              exact Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_pow, mul_comm]
      have hnn1 : 0 ≤ ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ * r ^ ∑ j : Fin n, α j := by positivity
      have hnn2 : 0 ≤ M * ∏ j : Fin n, (r / ρ) ^ α j :=
        mul_nonneg (by positivity)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (div_nonneg hr0 hρ0.le) _)
      have hsq1 : (‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ * r ^ ∑ j : Fin n, α j) ^ 2 ≤
          (M * ∏ j : Fin n, (r / ρ) ^ α j) ^ 2 := by nlinarith
      calc ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 * r ^ (2 * ∑ j : Fin n, α j)
          = (‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ * r ^ ∑ j : Fin n, α j) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm _ 2]
        _ ≤ (M * ∏ j : Fin n, (r / ρ) ^ α j) ^ 2 := hsq1
        _ = M ^ 2 * ∏ j : Fin n, ((r / ρ) ^ 2) ^ α j := by
            rw [mul_pow, ← Finset.prod_pow]; congr 1
            exact Finset.prod_congr rfl fun j _ ↦ pow_right_comm _ _ _
    have htsum : (polydiscRadialMean 2 f (fun _ ↦ r) : ℂ) =
        ((∑' α : Fin n → ℕ,
          ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 * r ^ (2 * ∑ j : Fin n, α j) : ℝ) : ℂ) := by
      rw [hmean_eq, inner_radDil_eq_tsum f f hr0 hr1, Complex.ofReal_tsum]
      refine tsum_congr fun α ↦ ?_
      rw [Complex.conj_mul']; norm_cast
    rw [Complex.ofReal_inj.mp htsum]; exact hsm_real.hasSum
  have hfin_le : ∀ F : Finset (Fin n → ℕ),
      ∑ α ∈ F, ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 ≤ ‖f‖ ^ 2 := fun F ↦ by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      have hc : Continuous fun r : ℝ ↦
          ∑ α ∈ F, ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 * r ^ (2 * ∑ j : Fin n, α j) := by
        fun_prop
      simpa only [one_pow, mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    calc ∑ α ∈ F, ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 * r ^ (2 * ∑ j : Fin n, α j)
        ≤ polydiscRadialMean 2 f (fun _ ↦ r) := by
          rw [← (hrad_re hr0.le hr1).tsum_eq]
          exact (hrad_re hr0.le hr1).summable.sum_le_tsum F fun _ _ ↦
            mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _)
      _ ≤ ‖f‖ ^ 2 := by
          simpa [Real.rpow_two] using polydiscRadialMean_diag_le_norm_rpow f hr0.le hr1
  have hsum : Summable (fun α : Fin n → ℕ ↦ ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  have hle2 : ‖f‖ ^ 2 ≤ ∑' α : Fin n → ℕ, ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 := by
    have hlim := PolydiscHardy.tendsto_polydiscRadialMean_diag f
    rw [Real.rpow_two] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    rw [← (hrad_re hr0.le hr1).tsum_eq]
    exact (hrad_re hr0.le hr1).summable.tsum_le_tsum (fun α ↦
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le)) hsum
  rw [← le_antisymm (hsum.tsum_le_of_sum_le hfin_le) hle2]
  exact hsum.hasSum

/-- **Inner-product Parseval identity in $H^2(\mathbf{U}^n)$**:
$\langle f, g\rangle_{H^2} = \sum_{\alpha \in \mathbb{N}^n} \overline{c_\alpha(f)} c_\alpha(g)$. -/
theorem hasSum_inner_taylorCoeffCLM {n : ℕ} (f g : PolydiscHardy 2 n) :
    HasSum (fun α : Fin n → ℕ ↦
        starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
          PolydiscHardy.taylorCoeffCLM 2 n α g)
      ⟪f, g⟫_ℂ := by
  have hsum_norm : Summable (fun α : Fin n → ℕ ↦
      ‖starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
        PolydiscHardy.taylorCoeffCLM 2 n α g‖) :=
    (((hasSum_norm_sq_taylorCoeffCLM f).summable.add
      (hasSum_norm_sq_taylorCoeffCLM g).summable).div_const 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun α ↦ by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ -
          ‖PolydiscHardy.taylorCoeffCLM 2 n α g‖)]
  let F : ℝ → (Fin n → ℕ) → ℂ := fun r α ↦
    if _hr : r ∈ Set.Ico (0 : ℝ) 1 then
      starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
        PolydiscHardy.taylorCoeffCLM 2 n α g * ((r ^ (2 * ∑ j : Fin n, α j) : ℝ) : ℂ)
    else starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
      PolydiscHardy.taylorCoeffCLM 2 n α g
  have hF_lim : Tendsto (fun r ↦ ∑' α : Fin n → ℕ, F r α) (𝓝[<] (1 : ℝ))
      (𝓝 (∑' α : Fin n → ℕ,
        starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
          PolydiscHardy.taylorCoeffCLM 2 n α g)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_norm (fun α ↦ ?_) ?_
    · have hc : Continuous fun r : ℝ ↦
          starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
            PolydiscHardy.taylorCoeffCLM 2 n α g * ((r ^ (2 * ∑ j : Fin n, α j) : ℝ) : ℂ) := by
        fun_prop
      have hpt : Tendsto (fun r : ℝ ↦
          starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
            PolydiscHardy.taylorCoeffCLM 2 n α g * ((r ^ (2 * ∑ j : Fin n, α j) : ℝ) : ℂ))
          (𝓝[<] (1 : ℝ))
          (𝓝 (starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
            PolydiscHardy.taylorCoeffCLM 2 n α g)) := by
        simpa only [one_pow, Complex.ofReal_one, mul_one] using
          (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      refine hpt.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      dsimp only [F]; rw [dite_eq_left_of_eq_true (eq_true hr)]
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      intro α
      have hF : F r α = starRingEnd ℂ (PolydiscHardy.taylorCoeffCLM 2 n α f) *
          PolydiscHardy.taylorCoeffCLM 2 n α g * ((r ^ (2 * ∑ j : Fin n, α j) : ℝ) : ℂ) := by
        dsimp only [F]; rw [dite_eq_left_of_eq_true (eq_true hr)]
      rw [hF]
      simp only [norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hr.1 _)]
      exact mul_le_of_le_one_right (mul_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _))
        (pow_le_one₀ hr.1 hr.2.le)
  have hlim_rad : Tendsto (fun r : ℝ ↦
      if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        ⟪PolydiscHardy.radDil hr.1 hr.2 f, PolydiscHardy.radDil hr.1 hr.2 g⟫_ℂ
      else ⟪f, g⟫_ℂ) (𝓝[<] (1 : ℝ)) (𝓝 ⟪f, g⟫_ℂ) :=
    ((tendsto_radDil f).inner (tendsto_radDil g)).congr fun r ↦ by
      by_cases hr : r ∈ Set.Ico (0 : ℝ) 1 <;> simp [hr]
  have heq_f : (fun r : ℝ ↦
      if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        ⟪PolydiscHardy.radDil hr.1 hr.2 f, PolydiscHardy.radDil hr.1 hr.2 g⟫_ℂ
      else ⟪f, g⟫_ℂ) =ᶠ[𝓝[<] (1 : ℝ)] fun r ↦ ∑' α : Fin n → ℕ, F r α := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [hr, ↓reduceDIte, F]
    exact inner_radDil_eq_tsum f g hr.1 hr.2
  rw [tendsto_nhds_unique (hlim_rad.congr' heq_f) hF_lim]
  exact hsum_norm.of_norm.hasSum

/-- Multivariate Taylor expansion of `f : PolydiscHardy p n` on `unitPolydisc n`. -/
theorem hasSum_taylorCoeffCLM_mul_pow {p : ℝ} [Fact (0 < p)] {n : ℕ} (f : PolydiscHardy p n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    HasSum (fun α : Fin n → ℕ ↦ (∏ j : Fin n, z j ^ α j) * PolydiscHardy.taylorCoeffCLM p n α f)
      (f z) := by
  have hzi := mem_unitPolydisc_iff.mp hz
  obtain ⟨R, hR0, hR1, hzR⟩ : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ i : Fin n, ‖z i‖ < R := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1 / 2, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let t₀ : ℝ := Finset.univ.sup' hne (fun i ↦ ‖z i‖)
      have ht₀0 : 0 ≤ t₀ := (_root_.norm_nonneg (z ⟨0, hn⟩)).trans
        (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ ⟨0, hn⟩))
      have ht₀1 : t₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hzi i
      exact ⟨(t₀ + 1) / 2, by linarith, by linarith, fun i ↦
        (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ i)).trans_lt (by linarith)⟩
  have hsub : (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) R) ⊆ unitPolydisc n :=
    fun w hw ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hw i trivial : ‖w i‖ ≤ R).trans_lt hR1
  have hz_ball : z ∈ Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R := fun i _ ↦ by
    simpa [Metric.mem_ball] using hzR i
  exact (Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc n)
    f.differentiableOn (c := (0 : Fin n → ℂ)) (fun _ ↦ hR0) hsub hz_ball).congr_fun fun α ↦ by
      simp [PolydiscHardy.taylorCoeffCLM_apply]

end HilbertHardyTwo


/-! ### Section 6: Szegő Kernel, Powers, and Reproducing Property in $H^2(\mathbf{U}^n)$ -/

section SzegoKernel

/-- The Szegő reproducing kernel of the unit polydisc $\mathbf{U}^n$:
$K(z, \zeta) = \prod_{j=1}^n (1 - z_j \overline{\zeta_j})^{-1}$. -/
def polydiscSzegoKernel (n : ℕ) (z ζ : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, (1 - z j * starRingEnd ℂ (ζ j))⁻¹

theorem polydiscSzegoKernel_def (n : ℕ) (z ζ : Fin n → ℂ) :
    polydiscSzegoKernel n z ζ = ∏ j : Fin n, (1 - z j * starRingEnd ℂ (ζ j))⁻¹ := rfl

/-- Holomorphic branch of the Szegő kernel power $(z, \zeta) \mapsto
\prod_{j=1}^n (1 - z_j \overline{\zeta_j})^{-2/p}$ (`p > 0`). -/
def polydiscSzegoPower (p : ℝ) (n : ℕ) (z ζ : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, (1 - z j * starRingEnd ℂ (ζ j)) ^ (-(2 / p : ℂ))

theorem polydiscSzegoPower_def (p : ℝ) (n : ℕ) (z ζ : Fin n → ℂ) :
    polydiscSzegoPower p n z ζ =
      ∏ j : Fin n, (1 - z j * starRingEnd ℂ (ζ j)) ^ (-(2 / p : ℂ)) := rfl

theorem polydiscSzegoPower_two (n : ℕ) (z ζ : Fin n → ℂ) :
    polydiscSzegoPower 2 n z ζ = polydiscSzegoKernel n z ζ := by
  simp [polydiscSzegoPower, polydiscSzegoKernel, Complex.cpow_neg_one]

theorem polydiscSzegoPower_two_div_nat (n : ℕ) {m : ℕ} (hm : m ≠ 0) (z ζ : Fin n → ℂ) :
    polydiscSzegoPower (2 / (m : ℝ)) n z ζ = (polydiscSzegoKernel n z ζ) ^ m := by
  simp only [polydiscSzegoPower, polydiscSzegoKernel]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show -(2 / ((2 / (m : ℝ) : ℝ) : ℂ)) = -((m : ℕ) : ℂ) by push_cast; field_simp,
    Complex.cpow_neg, Complex.cpow_natCast, inv_pow]

/-- The Szegő kernel function `z ↦ polydiscSzegoKernel n z ζ` bundled as an element of
`PolydiscHardy 2 n` for `ζ ∈ unitPolydisc n`. -/
def polydiscSzegoKernelVec (n : ℕ) {ζ : Fin n → ℂ} (_hζ : ζ ∈ unitPolydisc n) : PolydiscHardy 2 n :=
  ∑' α : Fin n → ℕ, (∏ j : Fin n, starRingEnd ℂ (ζ j) ^ α j) • PolydiscHardy.monomial 2 n α

private lemma summable_polydiscSzegoKernelVec {n : ℕ} {ζ : Fin n → ℂ} (hζ : ζ ∈ unitPolydisc n) :
    Summable fun α : Fin n → ℕ ↦
      (∏ j : Fin n, starRingEnd ℂ (ζ j) ^ α j) • PolydiscHardy.monomial 2 n α := by
  refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one (fun j ↦ ?_)).summable.of_norm_bounded
    fun α ↦ by
      rw [norm_smul, PolydiscHardy.norm_monomial, mul_one, norm_prod]
      exact le_of_eq (Finset.prod_congr rfl fun j _ ↦ by
        rw [norm_pow, Complex.norm_conj])
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact mem_unitPolydisc_iff.mp hζ j

@[simp, grind =]
theorem polydiscSzegoKernelVec_apply_of_mem (n : ℕ) {ζ : Fin n → ℂ} (hζ : ζ ∈ unitPolydisc n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    polydiscSzegoKernelVec n hζ z = polydiscSzegoKernel n z ζ := by
  have hev := ((summable_polydiscSzegoKernelVec hζ).hasSum.map (PolydiscHardy.evalCLM 2 n z)
    (PolydiscHardy.evalCLM 2 n z).continuous).tsum_eq
  simp only [Function.comp_apply, PolydiscHardy.evalCLM_apply] at hev
  change _ = polydiscSzegoKernelVec n hζ z at hev
  rw [← hev]
  have hgeom : HasSum (fun α : Fin n → ℕ ↦ ∏ j : Fin n, (z j * starRingEnd ℂ (ζ j)) ^ α j)
      (polydiscSzegoKernel n z ζ) :=
    TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [_root_.norm_nonneg (z j), _root_.norm_nonneg (ζ j),
        mem_unitPolydisc_iff.mp hz j, mem_unitPolydisc_iff.mp hζ j]
  refine (hgeom.congr_fun fun α ↦ ?_).tsum_eq
  simp only [PolydiscHardy.smul_apply, PolydiscHardy.monomial_apply_of_mem _ hz,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ by rw [mul_pow, mul_comm]

/-- Taylor coefficients of `polydiscSzegoKernelVec n hζ` via `PolydiscHardy.taylorCoeffCLM`. -/
theorem taylorCoeffCLM_polydiscSzegoKernelVec (n : ℕ) {ζ : Fin n → ℂ} (hζ : ζ ∈ unitPolydisc n)
    (α : Fin n → ℕ) :
    PolydiscHardy.taylorCoeffCLM 2 n α (polydiscSzegoKernelVec n hζ) =
      ∏ j : Fin n, starRingEnd ℂ (ζ j) ^ α j := by
  have hev := ((summable_polydiscSzegoKernelVec hζ).hasSum.map
    (PolydiscHardy.taylorCoeffCLM 2 n α)
    (PolydiscHardy.taylorCoeffCLM 2 n α).continuous).tsum_eq
  simp only [Function.comp_apply, map_smul, smul_eq_mul, PolydiscHardy.taylorCoeffCLM_monomial,
    mul_ite, mul_one, mul_zero, @eq_comm _ α] at hev
  change _ = PolydiscHardy.taylorCoeffCLM 2 n α (polydiscSzegoKernelVec n hζ) at hev
  rw [← hev, tsum_ite_eq]

@[simp, grind =]
theorem holomorphicTaylorCoeff_polydiscSzegoKernelVec (n : ℕ) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ unitPolydisc n) (α : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (polydiscSzegoKernelVec n hζ) 0 α =
      ∏ j : Fin n, starRingEnd ℂ (ζ j) ^ α j := by
  simpa only [PolydiscHardy.taylorCoeffCLM_apply] using
    taylorCoeffCLM_polydiscSzegoKernelVec n hζ α

/-- **Reproducing property in $H^2(\mathbf{U}^n)$**:
`⟪polydiscSzegoKernelVec n hζ, f⟫_ℂ = f ζ` for every `f : PolydiscHardy 2 n` and
`ζ ∈ unitPolydisc n`. -/
theorem inner_polydiscSzegoKernelVec_eq {n : ℕ} {ζ : Fin n → ℂ} (hζ : ζ ∈ unitPolydisc n)
    (f : PolydiscHardy 2 n) :
    ⟪polydiscSzegoKernelVec n hζ, f⟫_ℂ = f ζ := by
  have h1 := hasSum_inner_taylorCoeffCLM (polydiscSzegoKernelVec n hζ) f
  have h2 : HasSum (fun α : Fin n → ℕ ↦
        (∏ j : Fin n, ζ j ^ α j) * PolydiscHardy.taylorCoeffCLM 2 n α f)
      ⟪polydiscSzegoKernelVec n hζ, f⟫_ℂ :=
    h1.congr_fun fun α ↦ by
      simp only [taylorCoeffCLM_polydiscSzegoKernelVec n hζ α, map_prod, map_pow,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact h2.unique (hasSum_taylorCoeffCLM_mul_pow f hζ)

/-- Exact squared $H^2$-norm of `polydiscSzegoKernelVec n hζ`:
`‖polydiscSzegoKernelVec n hζ‖ ^ 2 = ∏ j, (1 - ‖ζ j‖ ^ 2)⁻¹`. -/
theorem norm_sq_polydiscSzegoKernelVec {n : ℕ} {ζ : Fin n → ℂ} (hζ : ζ ∈ unitPolydisc n) :
    ‖polydiscSzegoKernelVec n hζ‖ ^ 2 = ∏ j : Fin n, (1 - ‖ζ j‖ ^ 2)⁻¹ := by
  have hre : (⟪polydiscSzegoKernelVec n hζ, polydiscSzegoKernelVec n hζ⟫_ℂ).re =
      ‖polydiscSzegoKernelVec n hζ‖ ^ 2 := by
    simpa [RCLike.re_eq_complex_re] using
      (norm_sq_eq_re_inner (𝕜 := ℂ) (polydiscSzegoKernelVec n hζ)).symm
  have heq : polydiscSzegoKernel n ζ ζ = ((∏ j : Fin n, (1 - ‖ζ j‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    simp only [polydiscSzegoKernel, Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_conj']
  rw [← hre, inner_polydiscSzegoKernelVec_eq hζ, polydiscSzegoKernelVec_apply_of_mem n hζ hζ, heq,
    Complex.ofReal_re]

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- The Szegő power function `z ↦ polydiscSzegoPower p n z ζ` bundled as an element of
`PolydiscHardy p n` for `p > 0` and `ζ ∈ unitPolydisc n`. -/
def polydiscSzegoPowerVec (p : ℝ) [Fact (0 < p)] (n : ℕ) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ unitPolydisc n) : PolydiscHardy p n :=
  let f : (Fin n → ℂ) → ℂ := fun z ↦ polydiscSzegoPower p n z ζ
  have hre_pos : ∀ z ∈ unitPolydisc n, ∀ j : Fin n,
      0 < (1 - z j * starRingEnd ℂ (ζ j)).re := fun z hz j ↦ by
    have hmul : ‖z j * starRingEnd ℂ (ζ j)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [_root_.norm_nonneg (z j), _root_.norm_nonneg (ζ j),
        mem_unitPolydisc_iff.mp hz j, mem_unitPolydisc_iff.mp hζ j]
    have hre_lt : (z j * starRingEnd ℂ (ζ j)).re < 1 :=
      (Complex.re_le_norm _).trans_lt hmul
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hdiff : DifferentiableOn ℂ f (unitPolydisc n) := by
    have hprod : ∀ s : Finset (Fin n),
        DifferentiableOn ℂ
          (fun z ↦ ∏ j ∈ s, (1 - z j * starRingEnd ℂ (ζ j)) ^ (-(2 / p : ℂ)))
          (unitPolydisc n) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [differentiableOn_const]
      | insert a s ha ih =>
        have ha_sub : DifferentiableOn ℂ
            (fun z : Fin n → ℂ ↦ 1 - z a * starRingEnd ℂ (ζ a)) (unitPolydisc n) :=
          (differentiableOn_const (1 : ℂ)).sub
            ((differentiable_apply a).differentiableOn.mul (differentiableOn_const _))
        have ha_diff : DifferentiableOn ℂ
            (fun z : Fin n → ℂ ↦ (1 - z a * starRingEnd ℂ (ζ a)) ^ (-(2 / p : ℂ)))
            (unitPolydisc n) := fun z hz ↦
          ((ha_sub z hz).cpow (differentiableWithinAt_const _)
            (Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos z hz a))))
        have hmul : (fun z : Fin n → ℂ ↦
              ∏ j ∈ insert a s, (1 - z j * starRingEnd ℂ (ζ j)) ^ (-(2 / p : ℂ))) =
            fun z ↦ (1 - z a * starRingEnd ℂ (ζ a)) ^ (-(2 / p : ℂ)) *
              ∏ j ∈ s, (1 - z j * starRingEnd ℂ (ζ j)) ^ (-(2 / p : ℂ)) :=
          funext fun z ↦ Finset.prod_insert ha
        rw [hmul]
        exact fun z hz ↦ (ha_diff z hz).mul (ih z hz)
    exact hprod Finset.univ
  PolydiscHardy.mkOfDifferentiableOn f hdiff (by
    have hp : 0 < p := Fact.out
    rw [satisfiesPolydiscHardyBound_iff_diag hp n hdiff]
    refine ⟨∏ j : Fin n, (1 - ‖ζ j‖ ^ 2)⁻¹, fun r hr ↦ ?_⟩
    have hnorm_eq : ∀ z ∈ unitPolydisc n,
        ‖f z‖ ^ p = ‖polydiscSzegoKernel n z ζ‖ ^ 2 := fun z hz ↦ by
      simp only [f, polydiscSzegoPower, polydiscSzegoKernel, norm_prod]
      rw [real_finset_prod_rpow _ _ _ fun j _ ↦ norm_nonneg _, sq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show -(2 / (p : ℂ)) = ((-(2 / p) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _),
        show -(2 / p) * p = -2 by field_simp,
        Real.rpow_neg (norm_nonneg _), Real.rpow_two, norm_inv, sq, mul_inv_rev]
    have hmean_eq : polydiscRadialMean p f (fun _ ↦ r) =
        polydiscRadialMean 2 (polydiscSzegoKernelVec n hζ) (fun _ ↦ r) := by
      simp only [polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      have hm := polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ
      dsimp only
      rw [hnorm_eq _ hm, polydiscSzegoKernelVec_apply_of_mem n hζ hm, Real.rpow_two]
    rw [hmean_eq, ← norm_sq_polydiscSzegoKernelVec hζ]
    simpa [Real.rpow_two] using polydiscRadialMean_diag_le_norm_rpow
      (polydiscSzegoKernelVec n hζ) hr.1 hr.2)

@[simp, grind =]
theorem polydiscSzegoPowerVec_apply_of_mem (p : ℝ) [Fact (0 < p)] (n : ℕ) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ unitPolydisc n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    polydiscSzegoPowerVec p n hζ z = polydiscSzegoPower p n z ζ := by
  dsimp [polydiscSzegoPowerVec]
  exact PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz

theorem norm_rpow_polydiscSzegoPowerVec (p : ℝ) [Fact (0 < p)] (n : ℕ) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ unitPolydisc n) :
    ‖polydiscSzegoPowerVec p n hζ‖ ^ p = ∏ j : Fin n, (1 - ‖ζ j‖ ^ 2)⁻¹ := by
  have hp : 0 < p := Fact.out
  have hmean_eq : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      polydiscRadialMean p (polydiscSzegoPowerVec p n hζ) (fun _ ↦ r) =
        polydiscRadialMean 2 (polydiscSzegoKernelVec n hζ) (fun _ ↦ r) := fun r hr ↦ by
    simp only [polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hm := polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ
    dsimp only
    rw [polydiscSzegoPowerVec_apply_of_mem p n hζ hm,
      polydiscSzegoKernelVec_apply_of_mem n hζ hm, Real.rpow_two]
    simp only [polydiscSzegoPower, polydiscSzegoKernel, norm_prod]
    rw [real_finset_prod_rpow _ _ _ fun j _ ↦ norm_nonneg _, sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show -(2 / (p : ℂ)) = ((-(2 / p) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _),
      show -(2 / p) * p = -2 by field_simp,
      Real.rpow_neg (norm_nonneg _), Real.rpow_two, norm_inv, sq, mul_inv_rev]
  have hlim1 := PolydiscHardy.tendsto_polydiscRadialMean_diag (polydiscSzegoPowerVec p n hζ)
  have hlim2 := PolydiscHardy.tendsto_polydiscRadialMean_diag (polydiscSzegoKernelVec n hζ)
  have hcongr : (fun r : ℝ ↦ polydiscRadialMean p (polydiscSzegoPowerVec p n hζ) (fun _ ↦ r)) =ᶠ[
      𝓝[<] (1 : ℝ)] fun r : ℝ ↦
      polydiscRadialMean 2 (polydiscSzegoKernelVec n hζ) (fun _ ↦ r) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact hmean_eq r hr
  rw [← norm_sq_polydiscSzegoKernelVec hζ]
  simpa [Real.rpow_two] using tendsto_nhds_unique (hlim1.congr' hcongr) hlim2

end SzegoKernel

/-! ### Section 7: Non-Vacuity Sanity Checks -/

section SanityChecks

example (n : ℕ) :
    (radialBoundaryLp 2 n (PolydiscHardy.monomial 2 n 0) :
      (Fin n → AddCircle (1 : ℝ)) → ℂ) =ᵐ[polydiscTorusMeasure n] fun _ ↦ 1 :=
  (radialBoundaryLp_ae_eq _).trans (Eventually.of_forall fun θ ↦ by
    simp [radialBoundaryValue_monomial])

example {ζ : Fin 2 → ℂ} (hζ : ζ ∈ unitPolydisc 2) (f : PolydiscHardy 2 2) :
    ⟪polydiscSzegoKernelVec 2 hζ, f⟫_ℂ = f ζ :=
  inner_polydiscSzegoKernelVec_eq hζ f

end SanityChecks

end Papers.arxiv_1105_4374

