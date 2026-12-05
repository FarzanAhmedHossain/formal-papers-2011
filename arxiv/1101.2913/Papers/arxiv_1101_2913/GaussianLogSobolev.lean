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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1101_2913.GrossHypercontractivity
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolevSharpness

/-!
# Gross's Gaussian Log-Sobolev Inequality

This module formalizes Section 4.1 (Theorem 9, `main.tex:434–475`) of Punyashloka Biswal,
*"Hypercontractivity and its applications"* (`arXiv:1101.2913`).

## Source discrepancy and repair (`main.tex:436, 446–449`)

With the Gaussian Dirichlet form `𝔻(F, G) = (1 / 2) ∫ F'(x) G'(x) dγ(x)` (`main.tex:436`), the
literal statement of Theorem 9 (`main.tex:446–449`) asserts `α = 1`, i.e.
`Ent_γ(F²) ≤ (1 / 2) ∫ (F')² dγ`. That constant is false by a factor of `4`: for
`F(x) = exp(x / 2)`, `Ent_γ(F²) = (1 / 2) exp(1 / 2)` while `𝔻(F, F) = (1 / 8) exp(1 / 2)`.
The sharp constant for `α * Ent_γ(F²) ≤ 𝔻(F, F)` is `α = 1 / 4`, equivalently
`Ent_γ(F²) ≤ 2 ∫ (F')² dγ`, which is `(gaussianReal 0 1).LogSobolevInequality 1`.

## Main results

* `gaussianDirichlet`: the Gaussian Dirichlet form `𝔻(f, g) = (1 / 2) ∫ f'(x) g'(x) dγ(x)`.
* `gaussian_logSobolev_alpha_one_false`: refutation of literal `α = 1` (and of every `α > 1 / 4`)
  via `f(x) = exp(x / 2)`.
* `gaussian_logSobolev_compactSupport`: CLT derivation of `Ent_γ(f²) ≤ 2 ∫ (f')² dγ` for smooth
  compactly supported `f : ℝ → ℝ` from the discrete-cube log-Sobolev inequality
  (`cube_logSobolev_inequality`), following `main.tex:451–475`.
* `gaussian_logSobolev_repaired`: full repaired **Theorem 9**,
  `(gaussianReal 0 1).LogSobolevInequality 1`, extended to all admissible smooth test functions via
  smooth compactly supported cutoffs.
-/

public section

namespace Papers.arxiv_1101_2913

open MeasureTheory ProbabilityTheory Filter Finset Cslib Cslib.BitString
open scoped BigOperators ContDiff ENNReal Topology

/-! ### Gaussian Dirichlet Form and Disproof of Literal `α = 1` (`main.tex:436, 446–449`) -/

/-- Gaussian Dirichlet form on `(ℝ, γ)` (`main.tex:436`):
`𝔻(f, g) = (1 / 2) ∫ f'(x) g'(x) dγ(x)`. -/
@[expose] noncomputable def gaussianDirichlet (f g : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : ℝ, deriv f x * deriv g x ∂(gaussianReal 0 1)

/-- **Disproof of the literal `α = 1` constant in Theorem 9 (`main.tex:446–449`)**:
with `𝔻(f, f) = (1 / 2) ∫ (f')² dγ`, the test function `f(x) = exp(x / 2)` is smooth and
admissible (`f' ∈ L²(γ)`, `f², f² log(f²) ∈ L¹(γ)`) and satisfies
`𝔻(f, f) = (1 / 4) * Ent_γ(f²) < α * Ent_γ(f²)` for every `α > 1 / 4` (in particular `α = 1`). -/
public theorem gaussian_logSobolev_alpha_one_false {α : ℝ} (hα : 1 / 4 < α) :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧
      MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (gaussianReal 0 1) ∧
      Integrable (fun x ↦ f x ^ 2) (gaussianReal 0 1) ∧
      Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) (gaussianReal 0 1) ∧
      gaussianDirichlet f f < α * (gaussianReal 0 1).entropy (fun x ↦ f x ^ 2) := by
  have hnot : ¬ (gaussianReal 0 1).LogSobolevInequality (1 / (4 * α)) :=
    TauCeti.Probability.not_logSobolevInequality_gaussianReal (by
      rw [div_lt_one (by linarith)]
      linarith)
  rw [Measure.LogSobolevInequality_def] at hnot
  push Not at hnot
  obtain ⟨f, hf, hdf, hf2, hf2log, hlt⟩ := hnot
  refine ⟨f, hf, hdf, hf2, hf2log, ?_⟩
  have hdir :
      gaussianDirichlet f f =
        (1 / 2 : ℝ) * ∫ x : ℝ, ‖fderiv ℝ f x‖ ^ 2 ∂(gaussianReal 0 1) := by
    rw [gaussianDirichlet]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs, sq]
  rw [hdir]
  have hαne : α ≠ 0 := by linarith
  have hcoeff : 2 * (1 / (4 * α)) = 1 / (2 * α) := by field_simp [hαne]; ring
  rw [hcoeff] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (by linarith : 0 < α)
  have hcancel : α * (1 / (2 * α) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(gaussianReal 0 1)) =
      (1 / 2 : ℝ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(gaussianReal 0 1) := by
    field_simp [hαne]
  linarith

/-! ### 1D Rademacher Central Limit Theorem via Lévy Continuity -/

section RademacherCLT

/-- Standardized Rademacher sum `S_m(x) = (∑_{i : Fin (m + 1)} signVal (x i)) / √(m + 1)`. -/
private noncomputable def rademacherSum (m : ℕ) (x : Fin (m + 1) → Bool) : ℝ :=
  (∑ i : Fin (m + 1), signVal (x i)) / √((m + 1 : ℕ) : ℝ)

/-- Law of `rademacherSum m` on `ℝ` as a finite uniform average of Dirac masses. -/
private noncomputable def rademacherSumLaw (m : ℕ) : Measure ℝ :=
  ((2 : ℝ≥0∞) ^ (m + 1))⁻¹ • Measure.sum (fun x : Fin (m + 1) → Bool ↦
    Measure.dirac (rademacherSum m x))

private instance isProbabilityMeasure_rademacherSumLaw (m : ℕ) :
    IsProbabilityMeasure (rademacherSumLaw m) where
  measure_univ := by
    simp only [rademacherSumLaw, smul_apply, Measure.sum_apply _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hne : ((2 : ℝ≥0∞) ^ (m + 1)) ≠ 0 := by positivity
    have htop : ((2 : ℝ≥0∞) ^ (m + 1)) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    exact ENNReal.inv_mul_cancel hne htop

private theorem integral_rademacherSumLaw_real (m : ℕ) (φ : ℝ → ℝ) :
    ∫ y, φ y ∂(rademacherSumLaw m) = 𝔼 x : Fin (m + 1) → Bool, φ (rademacherSum m x) := by
  have hint : Integrable φ
      (Measure.sum (fun x : Fin (m + 1) → Bool ↦ Measure.dirac (rademacherSum m x))) :=
    integrable_sum_measure (fun x ↦ integrable_dirac (by simp)) (hasSum_fintype _).summable
  rw [rademacherSumLaw, integral_smul_measure, integral_sum_measure hint, tsum_fintype]
  simp only [integral_dirac, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul]
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_inv_mul]

private theorem integral_rademacherSumLaw_complex (m : ℕ) (φ : ℝ → ℂ) :
    ∫ y, φ y ∂(rademacherSumLaw m) = 𝔼 x : Fin (m + 1) → Bool, φ (rademacherSum m x) := by
  have hint : Integrable φ
      (Measure.sum (fun x : Fin (m + 1) → Bool ↦ Measure.dirac (rademacherSum m x))) :=
    integrable_sum_measure (fun x ↦ integrable_dirac (by simp)) (hasSum_fintype _).summable
  rw [rademacherSumLaw, integral_smul_measure, integral_sum_measure hint, tsum_fintype]
  simp only [integral_dirac, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Complex.real_smul]
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_inv_mul]
  push_cast
  rfl

private theorem expect_exp_sum_signVal (k : ℕ) (a : ℝ) :
    (𝔼 x : Fin k → Bool, Complex.exp (↑(a * ∑ i : Fin k, signVal (x i)) * Complex.I)) =
      ((Real.cos a : ℝ) : ℂ) ^ k := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, pow_zero]
    exact Finset.expect_const Finset.univ_nonempty (1 : ℂ)
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool))
    have hre := Fintype.expect_equiv e.symm
      (fun x : Fin (n + 1) → Bool ↦
        Complex.exp (↑(a * ∑ i : Fin (n + 1), signVal (x i)) * Complex.I))
      (fun p : Bool × (Fin n → Bool) ↦
        Complex.exp (↑(a * signVal p.1) * Complex.I) *
          Complex.exp (↑(a * ∑ i : Fin n, signVal (p.2 i)) * Complex.I))
      (fun x ↦ by
        rw [← Complex.exp_add]
        congr 1
        have hsum : ∑ i : Fin (n + 1), signVal (x i) =
            signVal ((e.symm x).1) + ∑ i : Fin n, signVal ((e.symm x).2 i) := by
          rw [Fin.sum_univ_succ]
          rfl
        rw [hsum, mul_add]
        push_cast
        ring)
    rw [hre]
    have hprod :
        (𝔼 p : Bool × (Fin n → Bool),
            Complex.exp (↑(a * signVal p.1) * Complex.I) *
              Complex.exp (↑(a * ∑ i : Fin n, signVal (p.2 i)) * Complex.I)) =
          (𝔼 b : Bool, Complex.exp (↑(a * signVal b) * Complex.I)) *
            𝔼 y : Fin n → Bool, Complex.exp (↑(a * ∑ i : Fin n, signVal (y i)) * Complex.I) := by
      simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod,
        Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, Nat.cast_mul]
      ring
    rw [hprod, ih, pow_succ']
    congr 1
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_bool,
      Fintype.sum_bool, signVal, Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true]
    rw [mul_neg_one, mul_one, Complex.ofReal_neg, Complex.ofReal_cos, Complex.cos, neg_mul,
      add_comm]

private theorem charFun_rademacherSumLaw (m : ℕ) (t : ℝ) :
    charFun (rademacherSumLaw m) t =
      ((Real.cos (t / √((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (m + 1) := by
  rw [charFun_apply_real, integral_rademacherSumLaw_complex]
  have hrew : (fun x : Fin (m + 1) → Bool ↦
      Complex.exp ((t : ℂ) * (rademacherSum m x : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp (↑((t / √((m + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (m + 1), signVal (x i)) * Complex.I) := by
    funext x
    rw [← Complex.ofReal_mul]
    congr 2
    simp only [rademacherSum, div_mul_eq_mul_div, mul_div_assoc]
  rw [hrew]
  exact expect_exp_sum_signVal (m + 1) (t / √((m + 1 : ℕ) : ℝ))

private theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y by
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (by linarith)
      simpa [Real.cos_neg] using this
  intro y hy
  have hsin : ∀ z : ℝ, 0 ≤ z → Real.sin z ≤ z := fun z hz ↦ by
    have hanti : AntitoneOn (fun u ↦ Real.sin u - u) (Set.Icc 0 z) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 z) ?_ ?_ ?_
      · exact (Real.continuous_sin.sub continuous_id).continuousOn
      · exact (Real.differentiable_sin.sub differentiable_id).differentiableOn
      · intro u _
        have hd : HasDerivAt (fun v ↦ Real.sin v - v) (Real.cos u - 1) u :=
          (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
        rw [hd.deriv]
        linarith [Real.cos_le_one u]
    have hle := hanti ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
    simp only [Real.sin_zero, sub_zero] at hle
    linarith
  have hmono : MonotoneOn (fun u ↦ Real.cos u - (1 - u ^ 2 / 2)) (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
    · intro u hu
      have hd : HasDerivAt (fun v ↦ Real.cos v - (1 - v ^ 2 / 2)) (-Real.sin u + u) u := by
        have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 2) (-u) u := by
          have hp := (hasDerivAt_pow 2 u).div_const 2
          convert hp.const_sub 1 using 1
          ring
        convert (Real.hasDerivAt_cos u).sub h1 using 1
        ring
      rw [hd.deriv]
      linarith [hsin u (interior_subset hu).1]
  have hle := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  simp only [Real.cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at hle
  linarith

private theorem cos_le_one_sub_sq_div_two_add_pow_four (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 by
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · have h4 : (-x) ^ 4 = x ^ 4 := by ring
      have := hnonneg (-x) (by linarith)
      simpa [Real.cos_neg, h4] using this
  intro y hy
  have hstep1 : ∀ z : ℝ, 0 ≤ z → z - z ^ 3 / 6 ≤ Real.sin z := fun z hz ↦ by
    have hmono : MonotoneOn (fun u ↦ Real.sin u - (u - u ^ 3 / 6)) (Set.Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) ?_ ?_ ?_
      · exact (Real.continuous_sin.sub (by fun_prop)).continuousOn
      · exact (Real.differentiable_sin.sub (by fun_prop)).differentiableOn
      · intro u _
        have hd : HasDerivAt (fun v ↦ Real.sin v - (v - v ^ 3 / 6))
            (Real.cos u - (1 - u ^ 2 / 2)) u := by
          have hp := (hasDerivAt_pow 3 u).div_const 6
          convert (Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).sub hp) using 1
          norm_num
          ring
        rw [hd.deriv]
        linarith [one_sub_sq_div_two_le_cos u]
    have hle := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
    simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at hle
    linarith
  have hanti : AntitoneOn (fun u ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24)) (Set.Icc 0 y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 y) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
    · intro u hu
      have hd : HasDerivAt (fun v ↦ Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24))
          (-Real.sin u + u - u ^ 3 / 6) u := by
        have h2 := (hasDerivAt_pow 2 u).div_const 2
        have h4 := (hasDerivAt_pow 4 u).div_const 24
        convert (Real.hasDerivAt_cos u).sub ((h2.const_sub 1).add h4) using 1
        ring
      rw [hd.deriv]
      linarith [hstep1 u (interior_subset hu).1]
  have hle := hanti ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  simp only [Real.cos_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 4 ≠ 0), zero_div,
    sub_zero, add_zero, sub_self] at hle
  linarith

private theorem tendsto_cos_div_sqrt_pow (t : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.cos (t / √((m + 1 : ℕ) : ℝ)) ^ (m + 1)) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)))) := by
  have hlog_lim :
      Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.log (Real.cos (t / √((m + 1 : ℕ) : ℝ))))
        atTop (𝓝 (-(t ^ 2 / 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun m : ℕ ↦ -(t ^ 2 / 2) - t ^ 4 / (2 * ((m + 1 : ℕ) : ℝ)))
      (h := fun m : ℕ ↦ -(t ^ 2 / 2) + t ^ 4 / (24 * ((m + 1 : ℕ) : ℝ))) ?_ ?_ ?_ ?_
    · have h1 : Tendsto (fun m : ℕ ↦ t ^ 4 / (2 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop two_pos)
      simpa using tendsto_const_nhds.sub h1
    · have h1 : Tendsto (fun m : ℕ ↦ t ^ 4 / (24 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
            (by norm_num))
      simpa using tendsto_const_nhds.add h1
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 * t ^ 2)
      filter_upwards [eventually_ge_atTop N] with m hm
      set n : ℝ := ((m + 1 : ℕ) : ℝ)
      have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hn_big : 2 * t ^ 2 < n := by
        have h1 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have h2 : n = (m : ℝ) + 1 := by simp [n]
        linarith
      set u : ℝ := t / √n
      have hu2 : u ^ 2 = t ^ 2 / n := by
        simp only [u, div_pow, Real.sq_sqrt hn_pos.le]
      set v : ℝ := 1 - Real.cos u
      have hv_le : v ≤ u ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos u]
      have hv_nonneg : 0 ≤ v := sub_nonneg.mpr (Real.cos_le_one u)
      have hv_half : v ≤ 1 / 2 := by
        have h1 : u ^ 2 / 2 ≤ 1 / 4 := by
          rw [hu2, div_div, div_le_iff₀ (by positivity)]
          linarith
        linarith
      have h1mv_pos : 0 < 1 - v := by linarith
      have hlog_ge : -v - 2 * v ^ 2 ≤ Real.log (1 - v) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mv_pos)
        rw [Real.log_inv] at h1
        have h2 : (1 - v)⁻¹ - 1 = v / (1 - v) := by
          field_simp [h1mv_pos.ne']
          ring
        have h3 : v / (1 - v) ≤ v + 2 * v ^ 2 := by
          rw [div_le_iff₀ h1mv_pos]
          nlinarith
        linarith
      have hcos_eq : Real.cos u = 1 - v := by simp [v]
      rw [hcos_eq]
      have hv2_le : v ^ 2 ≤ (t ^ 2 / (2 * n)) ^ 2 := by
        have h1 : v ≤ t ^ 2 / (2 * n) := by
          rw [hu2] at hv_le
          linarith [show t ^ 2 / n / 2 = t ^ 2 / (2 * n) by ring]
        exact pow_le_pow_left₀ hv_nonneg h1 2
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hn_pos.le
      have hnv : n * v ≤ t ^ 2 / 2 := by
        have h1 : v ≤ t ^ 2 / (2 * n) := by
          rw [hu2] at hv_le
          linarith [show t ^ 2 / n / 2 = t ^ 2 / (2 * n) by ring]
        calc n * v ≤ n * (t ^ 2 / (2 * n)) := mul_le_mul_of_nonneg_left h1 hn_pos.le
          _ = t ^ 2 / 2 := by field_simp [hn_pos.ne']
      have hnv2 : 2 * n * v ^ 2 ≤ t ^ 4 / (2 * n) := by
        calc 2 * n * v ^ 2 ≤ 2 * n * (t ^ 2 / (2 * n)) ^ 2 :=
              mul_le_mul_of_nonneg_left hv2_le (by positivity)
          _ = t ^ 4 / (2 * n) := by field_simp [hn_pos.ne']
      nlinarith
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 * t ^ 2)
      filter_upwards [eventually_ge_atTop N] with m hm
      set n : ℝ := ((m + 1 : ℕ) : ℝ)
      have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hn_big : 2 * t ^ 2 < n := by
        have h1 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have h2 : n = (m : ℝ) + 1 := by simp [n]
        linarith
      set u : ℝ := t / √n
      have hu2 : u ^ 2 = t ^ 2 / n := by
        simp only [u, div_pow, Real.sq_sqrt hn_pos.le]
      have hu4 : u ^ 4 = t ^ 4 / n ^ 2 := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = (t ^ 2 / n) ^ 2 := by rw [hu2]
          _ = t ^ 4 / n ^ 2 := by ring
      have hcos_pos : 0 < Real.cos u := by
        have h1 := one_sub_sq_div_two_le_cos u
        have h2 : u ^ 2 / 2 < 1 / 2 := by
          rw [hu2, div_div, div_lt_iff₀ (by positivity)]
          linarith
        linarith
      have hlog_le : Real.log (Real.cos u) ≤ Real.cos u - 1 :=
        Real.log_le_sub_one_of_pos hcos_pos
      have hcos_ub := cos_le_one_sub_sq_div_two_add_pow_four u
      have h1 : Real.log (Real.cos u) ≤ -(t ^ 2 / (2 * n)) + t ^ 4 / (24 * n ^ 2) := by
        have : -(u ^ 2 / 2) + u ^ 4 / 24 = -(t ^ 2 / (2 * n)) + t ^ 4 / (24 * n ^ 2) := by
          rw [hu2, hu4]; ring
        linarith
      calc n * Real.log (Real.cos u)
          ≤ n * (-(t ^ 2 / (2 * n)) + t ^ 4 / (24 * n ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = -(t ^ 2 / 2) + t ^ 4 / (24 * n) := by
            field_simp [hn_pos.ne']
  have hexp_lim := (Real.continuous_exp.tendsto _).comp hlog_lim
  refine hexp_lim.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * t ^ 2)
  filter_upwards [eventually_ge_atTop N] with m hm
  set n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hn_big : 2 * t ^ 2 < n := by
    have h1 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have h2 : n = (m : ℝ) + 1 := by simp [n]
    linarith
  have hcos_pos : 0 < Real.cos (t / √n) := by
    have h1 := one_sub_sq_div_two_le_cos (t / √n)
    have hu2 : (t / √n) ^ 2 = t ^ 2 / n := by rw [div_pow, Real.sq_sqrt hn_pos.le]
    have h2 : (t / √n) ^ 2 / 2 < 1 / 2 := by
      rw [hu2, div_div, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  simp only [Function.comp_apply]
  rw [← Real.log_pow, Real.exp_log (pow_pos hcos_pos _)]

/-- 1D Rademacher CLT: the law of `(∑_{i : Fin (m + 1)} signVal (x i)) / √(m + 1)` converges
weakly to `gaussianReal 0 1`, so expectations of bounded continuous functions converge. -/
private theorem tendsto_expect_rademacherSum_of_bddCont {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbdd : ∃ C, ∀ x, |φ x| ≤ C) :
    Tendsto (fun m : ℕ ↦ 𝔼 x : Fin (m + 1) → Bool, φ (rademacherSum m x)) atTop
      (𝓝 (∫ y : ℝ, φ y ∂(gaussianReal 0 1))) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun m ↦ ⟨rademacherSumLaw m, inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hweak : Tendsto μs atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t ↦ ?_
    simp only [μs, μ₀, ProbabilityMeasure.coe_mk, charFun_rademacherSumLaw, charFun_gaussianReal]
    have hG : Complex.exp (↑t * ↑(0 : ℝ) * Complex.I - ↑((1 : NNReal) : ℝ) * ↑t ^ 2 / 2) =
        ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hG]
    have hrew : (fun m : ℕ ↦ ((Real.cos (t / √((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (m + 1)) =
        fun m : ℕ ↦ (((Real.cos (t / √((m + 1 : ℕ) : ℝ)) ^ (m + 1) : ℝ)) : ℂ) := by
      ext m
      exact (Complex.ofReal_pow _ _).symm
    rw [hrew]
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_cos_div_sqrt_pow t)
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (abs_nonneg (φ 0)).trans (hC 0)
  let Φ : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨φ, hφ⟩ (2 * C) fun x y ↦ by
      rw [Real.dist_eq]
      calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC x) (hC y)
        _ = 2 * C := by ring
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) Φ
  refine hlim.congr fun m ↦ ?_
  exact integral_rademacherSumLaw_real m φ

end RademacherCLT

/-! ### Theorem 9 (Compactly Supported Case via CLT, `main.tex:451–475`) -/

section GaussianLSICompact

private theorem flip_rademacherSum (m : ℕ) (x : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    rademacherSum m (Function.update x i (!x i)) =
      rademacherSum m x - 2 * signVal (x i) / √((m + 1 : ℕ) : ℝ) := by
  simp only [rademacherSum]
  have hsum :
      (∑ j : Fin (m + 1), signVal (Function.update x i (!x i) j)) =
        (∑ j : Fin (m + 1), signVal (x j)) - 2 * signVal (x i) := by
    have hdiff :
        (∑ j : Fin (m + 1), signVal (Function.update x i (!x i) j)) -
            ∑ j : Fin (m + 1), signVal (x j) =
          -(2 * signVal (x i)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp only [Function.update_self]
        cases x i <;> norm_num [signVal]
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    linarith
  rw [hsum, sub_div]

private theorem sq_sub_le_deriv_sq_add_err {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {M₁ M₂ : ℝ} (hM₁ : ∀ x, |deriv f x| ≤ M₁) (hM₂ : ∀ x, |deriv (deriv f) x| ≤ M₂)
    (a h : ℝ) :
    (f a - f (a + h)) ^ 2 ≤
      (deriv f a ^ 2 + 2 * M₁ * M₂ * |h| + M₂ ^ 2 * h ^ 2) * h ^ 2 := by
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hdiff1 : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp hf).1
    have hdiff2 : Differentiable ℝ (deriv f) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1
    have hbound : |f (a + h) - f a| ≤ (|deriv f a| + M₂ * |h|) * |h| := by
      have hmvt : ∃ c ∈ Set.uIcc a (a + h), f (a + h) - f a = deriv f c * h := by
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f (by linarith : a + h < a)
            hdiff1.continuous.continuousOn hdiff1.differentiableOn
          refine ⟨c, Set.Icc_subset_uIcc' ⟨hc.1.le, hc.2.le⟩, ?_⟩
          have hsub : a - (a + h) = -h := by ring
          rw [hsub, eq_div_iff (neg_ne_zero.mpr hh)] at hslope
          linarith
        · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f (by linarith : a < a + h)
            hdiff1.continuous.continuousOn hdiff1.differentiableOn
          refine ⟨c, Set.Icc_subset_uIcc ⟨hc.1.le, hc.2.le⟩, ?_⟩
          have hsub : (a + h) - a = h := by ring
          rw [hsub, eq_div_iff hh] at hslope
          linarith
      obtain ⟨c, hc, heq⟩ := hmvt
      have hlip : |deriv f c - deriv f a| ≤ M₂ * |c - a| := by
        have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (s := Set.univ)
          (fun x _ ↦ hdiff2 x) (fun x _ ↦ by simpa [Real.norm_eq_abs] using hM₂ x) convex_univ
          (Set.mem_univ a) (Set.mem_univ c)
        simpa [Real.norm_eq_abs] using h
      have hca : |c - a| ≤ |h| := by
        rcases le_or_gt 0 h with hh0 | hh0
        · rw [Set.uIcc_of_le (by linarith)] at hc
          rw [abs_of_nonneg (by linarith [hc.1]), abs_of_nonneg hh0]
          linarith [hc.2]
        · rw [Set.uIcc_of_ge (by linarith)] at hc
          rw [abs_of_nonpos (by linarith [hc.2]), abs_of_neg hh0]
          linarith [hc.1]
      have hdc : |deriv f c| ≤ |deriv f a| + M₂ * |h| := by
        have htri : |deriv f c| - |deriv f a| ≤ |deriv f c - deriv f a| :=
          abs_sub_abs_le_abs_sub _ _
        have hmul : M₂ * |c - a| ≤ M₂ * |h| := mul_le_mul_of_nonneg_left hca hM₂0
        linarith
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right hdc (abs_nonneg h)
    have hsq : (f a - f (a + h)) ^ 2 ≤ ((|deriv f a| + M₂ * |h|) * |h|) ^ 2 := by
      rw [← sq_abs (f a - f (a + h)), abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have hmid :
        ((|deriv f a| + M₂ * |h|) * |h|) ^ 2 ≤
          (deriv f a ^ 2 + 2 * M₁ * M₂ * |h| + M₂ ^ 2 * h ^ 2) * h ^ 2 := by
      have hexp : ((|deriv f a| + M₂ * |h|) * |h|) ^ 2 =
          (deriv f a ^ 2 + 2 * |deriv f a| * M₂ * |h| + M₂ ^ 2 * h ^ 2) * h ^ 2 := by
        rw [mul_pow, add_sq, sq_abs, mul_pow, sq_abs]
        ring
      rw [hexp]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
      have h1 : |deriv f a| ≤ M₁ := hM₁ a
      have h2 : 0 ≤ 2 * M₂ * |h| := by positivity
      nlinarith
    exact hsq.trans hmid

/-- **Theorem 9 (Gaussian log-Sobolev inequality for smooth compactly supported functions,
CLT proof following `main.tex:451–475`)**:
for any `f : ℝ → ℝ` with `ContDiff ℝ ∞ f` and `HasCompactSupport f`,
`Ent_γ(f²) ≤ 2 ∫ (f')² dγ`. -/
public theorem gaussian_logSobolev_compactSupport {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    (gaussianReal 0 1).entropy (fun x ↦ f x ^ 2) ≤
      2 * ∫ x : ℝ, deriv f x ^ 2 ∂(gaussianReal 0 1) := by
  have hcont_f : Continuous f := hf.continuous
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hcont_f' : Continuous (deriv f) := hf'.continuous
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf').2
  have hcont_f'' : Continuous (deriv (deriv f)) := hf''.continuous
  have hc' : HasCompactSupport (deriv f) := hc.deriv
  have hc'' : HasCompactSupport (deriv (deriv f)) := hc'.deriv
  obtain ⟨M₀, hM₀⟩ := hc.exists_bound_of_continuous hcont_f
  obtain ⟨M₁, hM₁⟩ := hc'.exists_bound_of_continuous hcont_f'
  obtain ⟨M₂, hM₂⟩ := hc''.exists_bound_of_continuous hcont_f''
  have hM₁' : ∀ x, |deriv f x| ≤ M₁ := fun x ↦ by simpa [Real.norm_eq_abs] using hM₁ x
  have hM₂' : ∀ x, |deriv (deriv f) x| ≤ M₂ := fun x ↦ by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁' 0)
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂' 0)
  -- For every `m`, apply `cube_logSobolev_inequality (m + 1)` to `x ↦ f (rademacherSum m x)`
  have hfinite (m : ℕ) :
      cubeEnt (fun x : Fin (m + 1) → Bool ↦ f (rademacherSum m x) ^ 2) ≤
        2 * (𝔼 x : Fin (m + 1) → Bool, deriv f (rademacherSum m x) ^ 2) +
          8 * M₁ * M₂ / √((m + 1 : ℕ) : ℝ) + 8 * M₂ ^ 2 / ((m + 1 : ℕ) : ℝ) := by
    set n : ℝ := ((m + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hlsi := cube_logSobolev_inequality (m + 1) (Nat.succ_pos m)
      (fun x : Fin (m + 1) → Bool ↦ f (rademacherSum m x))
    have hmul := mul_le_mul_of_nonneg_left hlsi hn_pos.le
    have hcancel : n * (1 / n * cubeEnt (fun x ↦ f (rademacherSum m x) ^ 2)) =
        cubeEnt (fun x ↦ f (rademacherSum m x) ^ 2) := by
      field_simp [hn_pos.ne']
    rw [hcancel] at hmul
    refine hmul.trans ?_
    rw [cubeDirichlet_eq_expect_flip, mul_expect]
    have hinner (i : Fin (m + 1)) :
        n * (𝔼 x : Fin (m + 1) → Bool,
            (f (rademacherSum m x) - f (rademacherSum m (Function.update x i (!x i)))) *
              (f (rademacherSum m x) - f (rademacherSum m (Function.update x i (!x i)))) / 2) ≤
          2 * (𝔼 x : Fin (m + 1) → Bool, deriv f (rademacherSum m x) ^ 2) +
            8 * M₁ * M₂ / √n + 8 * M₂ ^ 2 / n := by
      rw [mul_expect]
      have hpt (x : Fin (m + 1) → Bool) :
          n * ((f (rademacherSum m x) - f (rademacherSum m (Function.update x i (!x i)))) *
              (f (rademacherSum m x) - f (rademacherSum m (Function.update x i (!x i)))) / 2) ≤
            2 * deriv f (rademacherSum m x) ^ 2 + 8 * M₁ * M₂ / √n + 8 * M₂ ^ 2 / n := by
        set h : ℝ := -(2 * signVal (x i) / √n)
        have hstep : rademacherSum m (Function.update x i (!x i)) = rademacherSum m x + h := by
          rw [flip_rademacherSum, sub_eq_add_neg]
        have habs_h : |h| = 2 / √n := by
          simp only [h, abs_neg, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
            abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
          cases x i <;> norm_num [signVal]
        have hsq_h : h ^ 2 = 4 / n := by
          rw [← sq_abs h, habs_h, div_pow, Real.sq_sqrt hn_pos.le]
          norm_num
        have hbd := sq_sub_le_deriv_sq_add_err hf hM₁' hM₂' (rademacherSum m x) h
        rw [hstep, ← sq]
        have hmul_bd := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ n / 2)
        have hL :
            n * ((f (rademacherSum m x) - f (rademacherSum m x + h)) ^ 2 / 2) =
              (n / 2) * (f (rademacherSum m x) - f (rademacherSum m x + h)) ^ 2 := by ring
        rw [hL]
        refine hmul_bd.trans (le_of_eq ?_)
        rw [habs_h, hsq_h]
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        ring
      calc (𝔼 x : Fin (m + 1) → Bool,
              n * ((f (rademacherSum m x) - f (rademacherSum m (Function.update x i (!x i)))) *
                (f (rademacherSum m x) - f (rademacherSum m (Function.update x i (!x i)))) / 2))
          ≤ 𝔼 x : Fin (m + 1) → Bool,
              (2 * deriv f (rademacherSum m x) ^ 2 + 8 * M₁ * M₂ / √n + 8 * M₂ ^ 2 / n) :=
            Finset.expect_le_expect fun x _ ↦ hpt x
        _ = 2 * (𝔼 x : Fin (m + 1) → Bool, deriv f (rademacherSum m x) ^ 2) +
              8 * M₁ * M₂ / √n + 8 * M₂ ^ 2 / n := by
            simp only [Finset.expect_add_distrib, ← mul_expect,
              Finset.expect_const Finset.univ_nonempty]
    calc (𝔼 i : Fin (m + 1),
            n * (𝔼 x : Fin (m + 1) → Bool,
              (f (rademacherSum m x) - f (rademacherSum m (Function.update x i (!x i)))) *
                (f (rademacherSum m x) - f (rademacherSum m (Function.update x i (!x i)))) / 2))
        ≤ 𝔼 _i : Fin (m + 1),
            (2 * (𝔼 x : Fin (m + 1) → Bool, deriv f (rademacherSum m x) ^ 2) +
              8 * M₁ * M₂ / √n + 8 * M₂ ^ 2 / n) :=
          Finset.expect_le_expect fun i _ ↦ hinner i
      _ = 2 * (𝔼 x : Fin (m + 1) → Bool, deriv f (rademacherSum m x) ^ 2) +
            8 * M₁ * M₂ / √n + 8 * M₂ ^ 2 / n :=
          Finset.expect_const Finset.univ_nonempty _
  -- Pass to the limit `m → ∞` using `tendsto_expect_rademacherSum_of_bddCont`
  have hlim_f2 :
      Tendsto (fun m : ℕ ↦ 𝔼 x : Fin (m + 1) → Bool, f (rademacherSum m x) ^ 2) atTop
        (𝓝 (∫ y : ℝ, f y ^ 2 ∂(gaussianReal 0 1))) := by
    refine tendsto_expect_rademacherSum_of_bddCont (hcont_f.pow 2) ⟨M₀ ^ 2, fun x ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hM₀ x) 2
  have hcont_f2log : Continuous (fun y : ℝ ↦ f y ^ 2 * Real.log (f y ^ 2)) :=
    Real.continuous_mul_log.comp (hcont_f.pow 2)
  have hc_f2log : HasCompactSupport (fun y : ℝ ↦ f y ^ 2 * Real.log (f y ^ 2)) := by
    refine HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_
    intro y hy
    apply subset_tsupport f
    intro hfy
    apply hy
    simp [hfy]
  have hlim_f2log :
      Tendsto (fun m : ℕ ↦ 𝔼 x : Fin (m + 1) → Bool,
          f (rademacherSum m x) ^ 2 * Real.log (f (rademacherSum m x) ^ 2)) atTop
        (𝓝 (∫ y : ℝ, f y ^ 2 * Real.log (f y ^ 2) ∂(gaussianReal 0 1))) := by
    obtain ⟨C, hC⟩ := hc_f2log.exists_bound_of_continuous hcont_f2log
    exact tendsto_expect_rademacherSum_of_bddCont hcont_f2log
      ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩
  have hlim_ent :
      Tendsto (fun m : ℕ ↦ cubeEnt (fun x : Fin (m + 1) → Bool ↦ f (rademacherSum m x) ^ 2)) atTop
        (𝓝 ((gaussianReal 0 1).entropy (fun y ↦ f y ^ 2))) := by
    rw [Measure.entropy_def]
    exact hlim_f2log.sub ((Real.continuous_mul_log.tendsto _).comp hlim_f2)
  have hlim_df2 :
      Tendsto (fun m : ℕ ↦ 𝔼 x : Fin (m + 1) → Bool, deriv f (rademacherSum m x) ^ 2) atTop
        (𝓝 (∫ y : ℝ, deriv f y ^ 2 ∂(gaussianReal 0 1))) := by
    refine tendsto_expect_rademacherSum_of_bddCont (hcont_f'.pow 2) ⟨M₁ ^ 2, fun x ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM₁' x) 2
  have hlim_rhs :
      Tendsto (fun m : ℕ ↦
          2 * (𝔼 x : Fin (m + 1) → Bool, deriv f (rademacherSum m x) ^ 2) +
            8 * M₁ * M₂ / √((m + 1 : ℕ) : ℝ) + 8 * M₂ ^ 2 / ((m + 1 : ℕ) : ℝ)) atTop
        (𝓝 (2 * ∫ y : ℝ, deriv f y ^ 2 ∂(gaussianReal 0 1))) := by
    have herr1 : Tendsto (fun m : ℕ ↦ 8 * M₁ * M₂ / √((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have herr2 : Tendsto (fun m : ℕ ↦ 8 * M₂ ^ 2 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ((hlim_df2.const_mul 2).add herr1).add herr2
  exact le_of_tendsto_of_tendsto' hlim_ent hlim_rhs hfinite

end GaussianLSICompact

/-! ### Full Theorem 9: Extension to All Admissible Smooth Test Functions -/

section GaussianLSIFull

/-- Elementary domination inequality for `u log u`: for all `0 ≤ u ≤ v`,
`|u * log u| ≤ 1 + |v * log v|`. -/
private theorem abs_mul_log_le_one_add_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |u * Real.log u| ≤ 1 + |v * Real.log v| := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp only [zero_mul, abs_zero]
    positivity
  · rcases le_or_gt u 1 with hu1 | hu1
    · have hlog_le : Real.log u ≤ 0 := Real.log_nonpos hu hu1
      have hprod_le : u * Real.log u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu hlog_le
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hupos)
      rw [Real.log_inv] at hinv
      have hlow : -1 ≤ u * Real.log u := by
        have hmul := mul_le_mul_of_nonneg_left hinv hu
        rw [mul_sub, mul_inv_cancel₀ hupos.ne', mul_one] at hmul
        linarith
      rw [abs_of_nonpos hprod_le]
      linarith [abs_nonneg (v * Real.log v)]
    · have hv1 : 1 < v := lt_of_lt_of_le hu1 huv
      have hlog_pos : 0 < Real.log u := Real.log_pos hu1
      have hlog_le : Real.log u ≤ Real.log v := Real.log_le_log hupos huv
      have hprod_pos : 0 ≤ u * Real.log u := mul_nonneg hu hlog_pos.le
      have hv_pos : 0 ≤ v * Real.log v := mul_nonneg (by linarith) (Real.log_pos hv1).le
      rw [abs_of_nonneg hprod_pos]
      have hmono : u * Real.log u ≤ v * Real.log v :=
        mul_le_mul huv hlog_le hlog_pos.le (by linarith)
      linarith [le_abs_self (v * Real.log v)]

/-- **Theorem 9 (Gross's Gaussian Log-Sobolev Inequality, repaired sharp constant `α = 1 / 4`,
i.e. `LogSobolevInequality 1`, `main.tex:446–449`)**:
for every smooth `f : ℝ → ℝ` with `‖fderiv ℝ f ·‖ ∈ L²(γ)` and `f², f² log(f²) ∈ L¹(γ)`,
`Ent_γ(f²) ≤ 2 ∫ ‖fderiv ℝ f x‖² dγ = 4 * gaussianDirichlet f f`. -/
public theorem gaussian_logSobolev_repaired :
    (gaussianReal 0 1).LogSobolevInequality 1 := by
  rw [Measure.LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  set γ : Measure ℝ := gaussianReal 0 1
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : ℕ → ℝ → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * f x
  have hχ_bdd (i : ℕ) : ∃ B, ∀ x : ℝ, ‖iteratedFDeriv ℝ i χ x‖ ≤ B :=
    (χ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv i)
  choose B hB using hχ_bdd
  have hscaled (n i : ℕ) (x : ℝ) :
      ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ χ (((n : ℝ) + 1)⁻¹ • y)) x‖ ≤ B i := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [iteratedFDeriv_comp_const_smul _ (χ.contDiff.of_le (mod_cast le_top)),
      norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hn.le]
    have hpow : (((n : ℝ) + 1)⁻¹) ^ i ≤ 1 :=
      pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    simpa only [one_mul] using mul_le_mul hpow (hB i _) (norm_nonneg _) zero_le_one
  have hfL2 : MemLp f 2 γ :=
    (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr hf2
  have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i f) 2 γ := by
    intro i hi
    interval_cases i
    · exact hfL2.congr_norm
        (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (.of_forall fun x ↦ norm_iteratedFDeriv_zero.symm)
    · exact hdf.congr_norm
        (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (.of_forall fun x ↦ by simp only [norm_norm, norm_iteratedFDeriv_one])
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    (χ.contDiff.comp (contDiff_const_smul _)).mul hf
  have hg_compact (n : ℕ) : HasCompactSupport (g n) :=
    (χ.hasCompactSupport.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right
  have hg_L2_deriv (n : ℕ) : MemLp (iteratedFDeriv ℝ 1 (g n)) 2 γ :=
    TauCeti.memLp_iteratedFDeriv_smul_of_bounded (F := ℝ)
      ((χ.contDiff.comp (contDiff_const_smul _)).of_le (mod_cast le_top))
      (fun j _ x ↦ hscaled n j x) (hf.of_le (by simp)) (fun j hj ↦ hmem j hj)
  have hlim_deriv :
      Tendsto (fun n : ℕ ↦ eLpNorm (iteratedFDeriv ℝ 1 (g n) - iteratedFDeriv ℝ 1 f) 2 γ)
        atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_iteratedFDeriv_cutoff_sub (F := ℝ) ENNReal.ofNat_ne_top
      (r := fun n : ℕ ↦ (n : ℝ) + 1)
      (tendsto_atTop_mono (fun n : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop)
      (χ.contDiff.of_le (mod_cast le_top)) χ.eventuallyEq_one
      (fun j _ x ↦ hB j x) (hf.of_le (by simp)) (fun j hj ↦ hmem j hj)
  have henergy :
      Tendsto (fun n : ℕ ↦ ∫ x : ℝ, ‖fderiv ℝ (g n) x‖ ^ 2 ∂γ) atTop
        (𝓝 (∫ x : ℝ, ‖fderiv ℝ f x‖ ^ 2 ∂γ)) := by
    have h := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl) hg_L2_deriv hlim_deriv
    simpa only [norm_iteratedFDeriv_one] using h
  -- Pointwise convergence `g n x → f x` and `0 ≤ g n x ^ 2 ≤ f x ^ 2`
  have hpt_lim (x : ℝ) : Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 (f x)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_mono (fun n : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop)
      simpa only [zero_smul] using hinv.smul_const x
    have hχ1 : Tendsto (fun n : ℕ ↦ χ (((n : ℝ) + 1)⁻¹ • x)) atTop (𝓝 1) := by
      have hev : ∀ᶠ n : ℕ in atTop, χ (((n : ℝ) + 1)⁻¹ • x) = 1 :=
        h0.eventually χ.eventuallyEq_one
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    simpa only [one_mul] using hχ1.mul_const (f x)
  have hsq_le (n : ℕ) (x : ℝ) : g n x ^ 2 ≤ f x ^ 2 := by
    simp only [g, mul_pow]
    have hχ0 : 0 ≤ χ (((n : ℝ) + 1)⁻¹ • x) := χ.nonneg
    have hχ1 : χ (((n : ℝ) + 1)⁻¹ • x) ≤ 1 := χ.le_one
    have hsq1 : χ (((n : ℝ) + 1)⁻¹ • x) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  have hlim_f2 :
      Tendsto (fun n : ℕ ↦ ∫ x : ℝ, g n x ^ 2 ∂γ) atTop (𝓝 (∫ x : ℝ, f x ^ 2 ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2) ?_ hf2 ?_ ?_
    · exact fun n ↦ ((hg_smooth n).continuous.pow 2).aestronglyMeasurable
    · exact fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq_le n x
    · exact ae_of_all _ fun x ↦ (hpt_lim x).pow 2
  have hlim_f2log :
      Tendsto (fun n : ℕ ↦ ∫ x : ℝ, g n x ^ 2 * Real.log (g n x ^ 2) ∂γ) atTop
        (𝓝 (∫ x : ℝ, f x ^ 2 * Real.log (f x ^ 2) ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 1 + |f x ^ 2 * Real.log (f x ^ 2)|) ?_ ((integrable_const 1).add hf2log.abs) ?_ ?_
    · exact fun n ↦
        (Real.continuous_mul_log.comp ((hg_smooth n).continuous.pow 2)).aestronglyMeasurable
    · exact fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_log_le_one_add_of_le (sq_nonneg _) (hsq_le n x)
    · exact ae_of_all _ fun x ↦ (Real.continuous_mul_log.tendsto _).comp ((hpt_lim x).pow 2)
  have hlim_ent :
      Tendsto (fun n : ℕ ↦ γ.entropy (fun x ↦ g n x ^ 2)) atTop
        (𝓝 (γ.entropy (fun x ↦ f x ^ 2))) := by
    simp only [Measure.entropy_def]
    exact hlim_f2log.sub ((Real.continuous_mul_log.tendsto _).comp hlim_f2)
  have hstep (n : ℕ) :
      γ.entropy (fun x ↦ g n x ^ 2) ≤ 2 * 1 * ∫ x : ℝ, ‖fderiv ℝ (g n) x‖ ^ 2 ∂γ := by
    have h := gaussian_logSobolev_compactSupport (hg_smooth n) (hg_compact n)
    have hnorm :
        (∫ x : ℝ, deriv (g n) x ^ 2 ∂γ) = ∫ x : ℝ, ‖fderiv ℝ (g n) x‖ ^ 2 ∂γ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs]
    linarith
  exact le_of_tendsto_of_tendsto' hlim_ent (henergy.const_mul (2 * 1)) hstep

/-- **Theorem 9 (Dirichlet-form statement with repaired sharp constant `α = 1 / 4`)**:
`(1 / 4) * Ent_γ(f²) ≤ gaussianDirichlet f f` for every admissible smooth `f : ℝ → ℝ`. -/
public theorem gaussian_logSobolev_dirichlet {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (gaussianReal 0 1))
    (hf2 : Integrable (fun x ↦ f x ^ 2) (gaussianReal 0 1))
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) (gaussianReal 0 1)) :
    (1 / 4 : ℝ) * (gaussianReal 0 1).entropy (fun x ↦ f x ^ 2) ≤ gaussianDirichlet f f := by
  have h := gaussian_logSobolev_repaired.apply f hf hdf hf2 hf2log
  have hdir :
      gaussianDirichlet f f =
        (1 / 2 : ℝ) * ∫ x : ℝ, ‖fderiv ℝ f x‖ ^ 2 ∂(gaussianReal 0 1) := by
    rw [gaussianDirichlet]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs, sq]
  linarith

end GaussianLSIFull

end Papers.arxiv_1101_2913
