/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v3, https://arxiv.org/abs/1105.4374v3. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_1105_4374.RadialBoundary
public import Papers.arxiv_1105_4374.RonkinVitali

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyWavelet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Unit-Circle Poisson & Herglotz Integrals, Fatou's Theorem, and Least Harmonic Majorants

Potential-theoretic foundation on `Metric.ball (0 : ℂ) 1` for Section 2 of Marković's
`arXiv:1105.4374v3`: unit-circle Poisson and Herglotz integrals (`diskPoissonIntegral`,
`diskHerglotzIntegral`), Fatou's radial limit theorem (`ae_tendsto_diskPoissonIntegral_radial`),
weak-`L¹` maximal Poisson bounds for finite Borel measures
(`mul_measure_lt_iSup_lintegral_poissonKernel_le`), subharmonic disc majorants
(`subharmonicDiscMajorant`), and least harmonic majorants (`subharmonicLeastHarmonicMajorant`)
with their radial boundary limits (`ae_exists_tendsto_radial_subharmonicLeastHarmonicMajorant`).

## Source correspondence

* `main.tex` lines 574–624 (Section 2, Lemma 2.1).

## Formalization notes

None for the results in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_1105_4374

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar norm_circleChar continuous_circleChar)
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### Section 1: Unit-Circle Measure, Poisson & Herglotz Integrals, and Fatou's Theorem -/

section PoissonHerglotzFatou

private instance instFactPosOneReal : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hC x (mem_univ x))

private lemma mul_circleChar_mem_ball {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hrR

private lemma continuous_mul_circleChar (r : ℝ) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦ (r : ℂ) * circleChar θ :=
  Continuous.mul continuous_const continuous_circleChar

/-- `PolydiscHardyCore.circleChar` agrees with `AddCircle.toCircle` coerced to `ℂ`. -/
theorem circleChar_eq_toCircle (θ : AddCircle (1 : ℝ)) :
    circleChar θ = (AddCircle.toCircle θ : ℂ) := by
  rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_smul]

/-- Every `PolydiscHardyCore.circleChar θ` lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem circleChar_mem_sphere (θ : AddCircle (1 : ℝ)) :
    circleChar θ ∈ sphere (0 : ℂ) 1 := by simp

/-- Centered circle averages agree with Haar integrals over
`PolydiscHardyCore.unitCircleMeasure`. -/
theorem circleAverage_eq_integral_unitCircleMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) (r : ℝ) :
    Real.circleAverage g 0 r =
      ∫ θ : AddCircle (1 : ℝ), g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure := by
  rw [PolydiscHardyCore.unitCircleMeasure_def,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) g 0 r]
  simp_rw [circleChar_eq_toCircle, add_zero]

/-- Pointwise bridge between `poissonKernel` on `sphere 0 1` and
`PolydiscHardyCore.poissonKernel`. -/
theorem poissonKernel_mul_circleChar_eq (r : ℝ) (θ ψ : AddCircle (1 : ℝ)) :
    poissonKernel 0 ((r : ℂ) * circleChar θ) (circleChar ψ) =
      PolydiscHardyCore.poissonKernel r (θ - ψ) := by
  rw [poissonKernel_def, PolydiscHardyCore.poissonKernel_def]
  simp only [sub_zero, norm_circleChar, one_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_one, sq_abs]; congr 1
  have hsub : circleChar ψ - (r : ℂ) * circleChar θ =
      circleChar ψ * ((1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (circleChar ψ) (r : ℂ), mul_assoc,
      ← PolydiscHardyCore.circleChar_add, add_sub_cancel]
  rw [hsub, norm_mul, norm_circleChar, one_mul]

/-- The Poisson integral on the open unit disc with respect to
`PolydiscHardyCore.unitCircleMeasure`. -/
def diskPoissonIntegral (g : AddCircle (1 : ℝ) → ℝ) (z : ℂ) : ℝ :=
  ∫ θ, poissonKernel 0 z (circleChar θ) * g θ ∂unitCircleMeasure

theorem diskPoissonIntegral_def (g : AddCircle (1 : ℝ) → ℝ) : diskPoissonIntegral g =
    fun z ↦ ∫ θ, poissonKernel 0 z (circleChar θ) * g θ ∂unitCircleMeasure := by
  unfold diskPoissonIntegral; rfl

@[simp, grind =] theorem diskPoissonIntegral_apply (g : AddCircle (1 : ℝ) → ℝ) (z : ℂ) :
    diskPoissonIntegral g z =
      ∫ θ, poissonKernel 0 z (circleChar θ) * g θ ∂unitCircleMeasure := by
  unfold diskPoissonIntegral; rfl

/-- The complex Herglotz–Riesz integral on the open unit disc with respect to
`PolydiscHardyCore.unitCircleMeasure`. -/
def diskHerglotzIntegral (g : AddCircle (1 : ℝ) → ℝ) (z : ℂ) : ℂ :=
  ∫ θ, ((circleChar θ + z) / (circleChar θ - z)) * (g θ : ℂ) ∂unitCircleMeasure

theorem diskHerglotzIntegral_def (g : AddCircle (1 : ℝ) → ℝ) : diskHerglotzIntegral g =
    fun z ↦ ∫ θ, ((circleChar θ + z) / (circleChar θ - z)) * (g θ : ℂ) ∂unitCircleMeasure := by
  unfold diskHerglotzIntegral; rfl

@[simp, grind =] theorem diskHerglotzIntegral_apply (g : AddCircle (1 : ℝ) → ℝ) (z : ℂ) :
    diskHerglotzIntegral g z =
      ∫ θ, ((circleChar θ + z) / (circleChar θ - z)) * (g θ : ℂ) ∂unitCircleMeasure := by
  unfold diskHerglotzIntegral; rfl

private lemma circleChar_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (θ : AddCircle (1 : ℝ)) : circleChar θ - z ≠ 0 := fun h ↦ by
  have h1 := mem_ball_zero_iff.mp hz
  rw [← sub_eq_zero.mp h, norm_circleChar] at h1; exact lt_irrefl 1 h1

/-- Non-negativity of `poissonKernel 0 z (circleChar θ)` for `z ∈ closedBall 0 1`. -/
theorem poissonKernel_circleChar_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (θ : AddCircle (1 : ℝ)) :
    0 ≤ poissonKernel 0 z (circleChar θ) :=
  TauCeti.poissonKernel_nonneg (c := 0) (w := z) (z := circleChar θ) (by simpa using hz)

/-- Upper Harnack bound for `poissonKernel 0 z (circleChar θ)` when `z ∈ ball 0 1`. -/
theorem poissonKernel_circleChar_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (θ : AddCircle (1 : ℝ)) :
    poissonKernel 0 z (circleChar θ) ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simpa [herglotzRieszKernel_def] using re_herglotzRieszKernel_le (circleChar_mem_sphere θ) hz

/-- Lower Harnack bound for `poissonKernel 0 z (circleChar θ)` when `z ∈ ball 0 1`. -/
theorem le_poissonKernel_circleChar {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (θ : AddCircle (1 : ℝ)) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ poissonKernel 0 z (circleChar θ) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simpa [herglotzRieszKernel_def] using le_re_herglotzRieszKernel (circleChar_mem_sphere θ) hz

/-- Continuity of `θ ↦ poissonKernel 0 z (circleChar θ)` away from `sphere 0 1`. -/
theorem continuous_poissonKernel_circleChar {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦ poissonKernel 0 z (circleChar θ) :=
  (TauCeti.continuousOn_poissonKernel (s := sphere (0 : ℂ) 1) hz).comp_continuous
    continuous_circleChar circleChar_mem_sphere

/-- Normalization `∫ θ, P(z, e^{2πiθ}) dm₁(θ) = 1` for `z ∈ ball (0 : ℂ) 1`. -/
theorem integral_poissonKernel_circleChar_eq_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ θ, poissonKernel 0 z (circleChar θ) ∂unitCircleMeasure = 1 := by
  have hc := TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) (by simpa using hz)
  rw [circleAverage_eq_integral_unitCircleMeasure] at hc; simpa using hc

/-- Integrability of `θ ↦ P(z, e^{2πiθ}) * g θ` when `g` is integrable and `z ∈ ball 0 1`. -/
theorem integrable_poissonKernel_mul_of_integrable {g : AddCircle (1 : ℝ) → ℝ}
    (hg : Integrable g unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun θ ↦ poissonKernel 0 z (circleChar θ) * g θ) unitCircleMeasure := by
  have hcont := continuous_poissonKernel_circleChar fun hs ↦
    (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs)
  refine (hg.norm.const_mul ((1 + ‖z‖) / (1 - ‖z‖))).mono'
    (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hz).le θ)]
  exact mul_le_mul_of_nonneg_right (poissonKernel_circleChar_le hz θ) (abs_nonneg _)

/-- At the origin, `diskPoissonIntegral g 0` equals the Haar mean of `g`. -/
theorem diskPoissonIntegral_zero_right (g : AddCircle (1 : ℝ) → ℝ) :
    diskPoissonIntegral g 0 = ∫ θ, g θ ∂unitCircleMeasure :=
  integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [poissonKernel_def])

/-- `diskPoissonIntegral` reproduces constants on `ball (0 : ℂ) 1`. -/
theorem diskPoissonIntegral_const {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (c : ℝ) :
    diskPoissonIntegral (fun _ ↦ c) z = c := by
  rw [diskPoissonIntegral_apply, integral_mul_const,
    integral_poissonKernel_circleChar_eq_one hz, one_mul]

/-- Monotonicity of `diskPoissonIntegral` on `ball (0 : ℂ) 1` under a.e. dominance. -/
theorem diskPoissonIntegral_mono_ae {g₁ g₂ : AddCircle (1 : ℝ) → ℝ}
    (hg₁ : Integrable g₁ unitCircleMeasure) (hg₂ : Integrable g₂ unitCircleMeasure)
    (hle : g₁ ≤ᵐ[unitCircleMeasure] g₂) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskPoissonIntegral g₁ z ≤ diskPoissonIntegral g₂ z :=
  integral_mono_ae (integrable_poissonKernel_mul_of_integrable hg₁ hz)
    (integrable_poissonKernel_mul_of_integrable hg₂ hz) (hle.mono fun θ hθ ↦
      mul_le_mul_of_nonneg_left hθ (poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hz).le θ))

/-- Additivity of `diskPoissonIntegral` on `ball (0 : ℂ) 1`. -/
theorem diskPoissonIntegral_add {g₁ g₂ : AddCircle (1 : ℝ) → ℝ}
    (hg₁ : Integrable g₁ unitCircleMeasure) (hg₂ : Integrable g₂ unitCircleMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskPoissonIntegral (fun θ ↦ g₁ θ + g₂ θ) z =
      diskPoissonIntegral g₁ z + diskPoissonIntegral g₂ z := by
  simp only [diskPoissonIntegral_apply, mul_add]
  exact integral_add (integrable_poissonKernel_mul_of_integrable hg₁ hz)
    (integrable_poissonKernel_mul_of_integrable hg₂ hz)

/-- Subtraction linearity of `diskPoissonIntegral` on `ball (0 : ℂ) 1`. -/
theorem diskPoissonIntegral_sub {g₁ g₂ : AddCircle (1 : ℝ) → ℝ}
    (hg₁ : Integrable g₁ unitCircleMeasure) (hg₂ : Integrable g₂ unitCircleMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskPoissonIntegral (fun θ ↦ g₁ θ - g₂ θ) z =
      diskPoissonIntegral g₁ z - diskPoissonIntegral g₂ z := by
  simp only [diskPoissonIntegral_apply, mul_sub]
  exact integral_sub (integrable_poissonKernel_mul_of_integrable hg₁ hz)
    (integrable_poissonKernel_mul_of_integrable hg₂ hz)

private lemma planarPoissonIntegral_eq_diskPoissonIntegral (G : ℂ → ℝ) {r : ℝ} (hr : 0 < r)
    (z : ℂ) : TauCeti.planarPoissonIntegral G 0 r z =
      diskPoissonIntegral (fun θ ↦ G ((r : ℂ) * circleChar θ)) (z / r) := by
  rw [TauCeti.planarPoissonIntegral_def, circleAverage_eq_integral_unitCircleMeasure,
    diskPoissonIntegral_apply]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpk := TauCeti.poissonKernel_inv_mul_sub
    (c := 0) (a := z) (z := (r : ℂ) * circleChar θ) hr_ne
  simp only [sub_zero, inv_mul_cancel_left₀ hr_ne, smul_eq_mul, Pi.mul_apply] at hpk ⊢
  rw [div_eq_inv_mul, hpk]

private lemma integrable_herglotzIntegrand {g : AddCircle (1 : ℝ) → ℝ}
    (hg : Integrable g unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : Integrable
      (fun θ ↦ ((circleChar θ + z) / (circleChar θ - z)) * (g θ : ℂ)) unitCircleMeasure := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz'
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦ (circleChar θ + z) / (circleChar θ - z) :=
    (continuous_circleChar.add continuous_const).div (continuous_circleChar.sub continuous_const)
      (circleChar_sub_ne_zero hz)
  refine (hg.norm.const_mul (2 / (1 - ‖z‖))).mono'
    (hcont.aestronglyMeasurable.mul (Complex.ofRealCLM.integrable_comp hg).aestronglyMeasurable)
    (Eventually.of_forall fun θ ↦ ?_)
  rw [norm_mul, norm_div, Complex.norm_real]
  have hnum : ‖circleChar θ + z‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_circleChar]; linarith)
  have hden : 1 - ‖z‖ ≤ ‖circleChar θ - z‖ := by
    have := norm_sub_norm_le (circleChar θ) z; rwa [norm_circleChar] at this
  exact mul_le_mul (div_le_div₀ (by norm_num) hnum h1z hden) le_rfl (norm_nonneg _)
    (div_nonneg (by norm_num) h1z.le)

/-- Holomorphicity of `diskHerglotzIntegral g` on `Metric.ball (0 : ℂ) 1` for integrable `g`. -/
theorem differentiableOn_diskHerglotzIntegral {g : AddCircle (1 : ℝ) → ℝ}
    (hg : Integrable g unitCircleMeasure) :
    DifferentiableOn ℂ (diskHerglotzIntegral g) (ball (0 : ℂ) 1) := by
  rw [diskHerglotzIntegral_def]; intro w₀ hw₀
  set ε : ℝ := (1 - ‖w₀‖) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith [mem_ball_zero_iff.mp hw₀]
  have hball : ball w₀ ε ⊆ ball (0 : ℂ) 1 := fun w hw ↦ mem_ball_zero_iff.mpr
    (by linarith [hε_def, norm_sub_norm_le w w₀, mem_ball_iff_norm.mp hw])
  have hdist : ∀ w ∈ ball w₀ ε, ∀ θ : AddCircle (1 : ℝ), ε ≤ ‖circleChar θ - w‖ :=
    fun w hw θ ↦ by
      have h2 := norm_sub_norm_le (circleChar θ) w; rw [norm_circleChar] at h2
      linarith [hε_def, mem_ball_iff_norm.mp hw, norm_sub_norm_le w w₀]
  have hgc : Integrable (fun θ ↦ (g θ : ℂ)) unitCircleMeasure :=
    Complex.ofRealCLM.integrable_comp hg
  have hF'_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      2 * circleChar θ / (circleChar θ - w₀) ^ 2 :=
    (continuous_const.mul continuous_circleChar).div
      ((continuous_circleChar.sub continuous_const).pow 2)
      fun θ ↦ pow_ne_zero 2 (circleChar_sub_ne_zero hw₀ θ)
  have hderiv : ∀ θ : AddCircle (1 : ℝ), ∀ w ∈ ball w₀ ε,
      HasDerivAt (fun w ↦ ((circleChar θ + w) / (circleChar θ - w)) * (g θ : ℂ))
        ((2 * circleChar θ / (circleChar θ - w) ^ 2) * (g θ : ℂ)) w := fun θ w hw ↦
    ((((hasDerivAt_id' w).const_add _).div ((hasDerivAt_id' w).const_sub _)
      (circleChar_sub_ne_zero (hball hw) θ)).mul_const (g θ : ℂ)).congr_deriv (by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun θ ↦ (2 / ε ^ 2) * ‖g θ‖)
    (ball_mem_nhds w₀ hε) ?_ (integrable_herglotzIntegrand hg hw₀)
    (hF'_cont.aestronglyMeasurable.mul hgc.aestronglyMeasurable) ?_
    (hg.norm.const_mul (2 / ε ^ 2)) (ae_of_all _ hderiv)).2.differentiableAt.differentiableWithinAt
  · filter_upwards [ball_mem_nhds w₀ hε] with w hw
    exact (integrable_herglotzIntegrand hg (hball hw)).aestronglyMeasurable
  · refine ae_of_all _ fun θ w hw ↦ ?_
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_circleChar,
      Complex.norm_ofNat, mul_one, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hε)
      (pow_le_pow_left₀ hε.le (hdist w hw θ) 2)) (norm_nonneg _)

/-- On `ball (0 : ℂ) 1`, the real part of `diskHerglotzIntegral g` equals `diskPoissonIntegral g`
whenever `g` is integrable. -/
theorem re_diskHerglotzIntegral_eq_diskPoissonIntegral {g : AddCircle (1 : ℝ) → ℝ}
    (hg : Integrable g unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (diskHerglotzIntegral g z).re = diskPoissonIntegral g z := by
  rw [diskHerglotzIntegral_apply, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_herglotzIntegrand hg hz),
    diskPoissonIntegral_apply]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel_def]

/-- Harmonicity of `diskPoissonIntegral g` on `Metric.ball (0 : ℂ) 1` for integrable `g`. -/
theorem harmonicOnNhd_diskPoissonIntegral {g : AddCircle (1 : ℝ) → ℝ}
    (hg : Integrable g unitCircleMeasure) :
    HarmonicOnNhd (diskPoissonIntegral g) (ball (0 : ℂ) 1) := by
  have han := (differentiableOn_diskHerglotzIntegral hg).analyticOnNhd isOpen_ball
  intro z hz
  refine (harmonicAt_congr_nhds ?_).mpr (han z hz).harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact (re_diskHerglotzIntegral_eq_diskPoissonIntegral hg hw).symm

private def circleArgOne (z : ℂ) : AddCircle (1 : ℝ) :=
  AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero
    (Complex.arg z : AddCircle (2 * Real.pi))

private lemma continuousAt_circleArgOne {z : ℂ} (hz : z ≠ 0) : ContinuousAt circleArgOne z :=
  (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne'
    one_ne_zero).continuous.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz)

private lemma measurable_circleArgOne : Measurable circleArgOne :=
  (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne'
    one_ne_zero).continuous.measurable.comp
    (QuotientAddGroup.continuous_mk.measurable.comp Complex.measurable_arg)

private lemma circleChar_circleArgOne {z : ℂ} (hz : z ≠ 0) :
    circleChar (circleArgOne z) = z / ‖z‖ := by
  rw [circleChar_eq_toCircle, circleArgOne, AddCircle.homeomorphAddCircle_apply_mk,
    AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hmul : 2 * Real.pi / (1 : ℝ) * (Complex.arg z * ((2 * Real.pi)⁻¹ * 1)) = Complex.arg z := by
    field_simp [Real.two_pi_pos.ne']
  rw [hmul]; have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  exact mul_left_cancel₀ hn (by rw [mul_div_cancel₀ _ hn, Complex.norm_mul_exp_arg_mul_I])

private lemma circleArgOne_circleChar (θ : AddCircle (1 : ℝ)) :
    circleArgOne (circleChar θ) = θ := by
  have hne : circleChar θ ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_circleChar])
  apply AddCircle.injective_toCircle one_ne_zero; apply Subtype.ext
  rw [← circleChar_eq_toCircle, ← circleChar_eq_toCircle, circleChar_circleArgOne hne,
    norm_circleChar, Complex.ofReal_one, div_one]

/-- Continuous boundary functions are recovered radially by `diskPoissonIntegral` everywhere. -/
theorem tendsto_diskPoissonIntegral_radial_of_continuous {φ : AddCircle (1 : ℝ) → ℝ}
    (hφ : Continuous φ) (θ : AddCircle (1 : ℝ)) :
    Tendsto (fun r : ℝ ↦ diskPoissonIntegral φ ((r : ℂ) * circleChar θ))
      (𝓝[<] (1 : ℝ)) (𝓝 (φ θ)) := by
  let G : ℂ → ℝ := fun z ↦ φ (circleArgOne z)
  have hG_cont : ContinuousOn G (sphere (0 : ℂ) |(1 : ℝ)|) := fun z hz ↦
    (hφ.continuousAt.comp
      (continuousAt_circleArgOne (by rintro rfl; simp at hz))).continuousWithinAt
  have hG_eq : TauCeti.planarPoissonIntegral G 0 1 = diskPoissonIntegral φ := funext fun z ↦ by
    rw [planarPoissonIntegral_eq_diskPoissonIntegral G zero_lt_one z, Complex.ofReal_one, div_one]
    dsimp only [G]; simp_rw [one_mul, circleArgOne_circleChar]
  have ht := TauCeti.tendsto_planarPoissonIntegral hG_cont
    (by rw [abs_one]; exact circleChar_mem_sphere θ)
  rw [hG_eq, show G (circleChar θ) = φ θ by dsimp [G]; rw [circleArgOne_circleChar]] at ht
  refine ht.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hc : Continuous fun r : ℝ ↦ (r : ℂ) * circleChar θ :=
      Complex.continuous_ofReal.mul continuous_const
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [abs_one]; exact mul_circleChar_mem_ball hr.1.le hr.2 θ

private lemma ofReal_abs_diskPoissonIntegral_le_maximal {g : AddCircle (1 : ℝ) → ℝ}
    (hg : Integrable g unitCircleMeasure) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) :
    ENNReal.ofReal |diskPoissonIntegral g ((r : ℂ) * circleChar θ)| ≤
      16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ := by
  have hint := integrable_poissonKernel_mul_of_integrable hg (mul_circleChar_mem_ball hr0 hr1 θ)
  calc ENNReal.ofReal |diskPoissonIntegral g ((r : ℂ) * circleChar θ)|
      ≤ ∫⁻ ψ, ENNReal.ofReal |poissonKernel 0 ((r : ℂ) * circleChar θ) (circleChar ψ) * g ψ|
          ∂unitCircleMeasure := (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans_eq
          (ofReal_integral_eq_lintegral_ofReal hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
    _ = ∫⁻ ψ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - ψ)) * ‖g ψ‖ₑ
          ∂unitCircleMeasure := lintegral_congr fun ψ ↦ by
        rw [poissonKernel_mul_circleChar_eq, abs_mul,
          abs_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 _),
          ENNReal.ofReal_mul (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 _),
          Real.eNorm_eq_ofReal_abs]
    _ ≤ 16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure g θ :=
        (PolydiscHardyMaximal.lintegral_poissonKernel_mul_le_sixteen_mul_uncenteredMaximal
          (fun ψ ↦ ‖g ψ‖ₑ) hr0 hr1 θ).trans_eq (by rw [TauCeti.uncenteredMaximalFunction_enorm])

/-- **Fatou's Radial Limit Theorem** for `diskPoissonIntegral`: for every integrable function
`g` on `AddCircle (1 : ℝ)`, `diskPoissonIntegral g (r e^{2πiθ}) → g θ` as `r → 1⁻` for almost
every `θ`. -/
theorem ae_tendsto_diskPoissonIntegral_radial {g : AddCircle (1 : ℝ) → ℝ}
    (hg : Integrable g unitCircleMeasure) : ∀ᵐ θ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ diskPoissonIntegral g ((r : ℂ) * circleChar θ))
        (𝓝[<] (1 : ℝ)) (𝓝 (g θ)) := by
  let err : AddCircle (1 : ℝ) → ℝ≥0∞ := fun θ ↦ limsup
    (fun r : ℝ ↦ ENNReal.ofReal |diskPoissonIntegral g ((r : ℂ) * circleChar θ) - g θ|)
    (𝓝[<] (1 : ℝ))
  have herr_le : ∀ φ : BoundedContinuousFunction (AddCircle (1 : ℝ)) ℝ, ∀ θ,
      err θ ≤ 16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure (fun ψ ↦ g ψ - φ ψ) θ +
        ‖g θ - φ θ‖ₑ := fun φ θ ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ limsup_le_of_le (by isBoundedDefault) ?_
    have hφ_int : Integrable (φ : AddCircle (1 : ℝ) → ℝ) unitCircleMeasure :=
      integrable_of_continuous_compact φ.continuous
    have hev_φ := (Metric.tendsto_nhds.mp
      (tendsto_diskPoissonIntegral_radial_of_continuous φ.continuous θ) η
      (NNReal.coe_pos.mpr hη)).mono fun r hr ↦ by rwa [Real.dist_eq] at hr
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_φ] with r hr hφr
    have hsplit : diskPoissonIntegral g ((r : ℂ) * circleChar θ) - g θ =
        diskPoissonIntegral (fun ψ ↦ g ψ - φ ψ) ((r : ℂ) * circleChar θ) +
          (diskPoissonIntegral φ ((r : ℂ) * circleChar θ) - φ θ) + (φ θ - g θ) := by
      rw [diskPoissonIntegral_sub hg hφ_int (mul_circleChar_mem_ball hr.1.le hr.2 θ)]; ring
    have htri : |diskPoissonIntegral g ((r : ℂ) * circleChar θ) - g θ| ≤
        |diskPoissonIntegral (fun ψ ↦ g ψ - φ ψ) ((r : ℂ) * circleChar θ)| +
          |φ θ - g θ| + (η : ℝ) := by
      rw [hsplit]; refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [neg_abs_le (diskPoissonIntegral (fun ψ ↦ g ψ - φ ψ)
          ((r : ℂ) * circleChar θ)), neg_abs_le (φ θ - g θ), (abs_lt.mp hφr).1]
      · linarith [le_abs_self (diskPoissonIntegral (fun ψ ↦ g ψ - φ ψ)
          ((r : ℂ) * circleChar θ)), le_abs_self (φ θ - g θ), (abs_lt.mp hφr).2]
    refine (ENNReal.ofReal_le_ofReal htri).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg η),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ENNReal.ofReal_coe_nnreal]
    gcongr
    · exact ofReal_abs_diskPoissonIntegral_le_maximal (hg.sub hφ_int) hr.1.le hr.2 θ
    · rw [abs_sub_comm, ← Real.eNorm_eq_ofReal_abs]
  have hmeas_zero : ∀ k : ℕ,
      unitCircleMeasure {θ | ENNReal.ofReal (((k : ℝ) + 1)⁻¹) < err θ} = 0 := fun k ↦ by
    set c : ℝ := ((k : ℝ) + 1)⁻¹; have hc : 0 < c := inv_pos.mpr (by positivity)
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    have hreg : unitCircleMeasure.WeaklyRegular := by
      rw [PolydiscHardyMaximal.unitCircleMeasure_eq_volume]; infer_instance
    let δ : ℝ≥0∞ := ENNReal.ofReal ((ε : ℝ) * c / 4096)
    obtain ⟨φ, hφ_le, hφ_int⟩ := hg.exists_boundedContinuous_lintegral_sub_le
      (ENNReal.ofReal_pos.mpr (by positivity) : 0 < δ).ne'
    have hsub : {θ | ENNReal.ofReal c < err θ} ⊆ {θ | ENNReal.ofReal (c / 32) <
          TauCeti.uncenteredMaximalFunction unitCircleMeasure (fun ψ ↦ g ψ - φ ψ) θ} ∪
        {θ | ENNReal.ofReal (c / 2) ≤ ‖g θ - φ θ‖ₑ} := fun θ hθ ↦ by
      by_contra hnot; simp only [mem_union, mem_ofPred, not_or, not_lt, not_le] at hnot
      have h1 : 16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
          (fun ψ ↦ g ψ - φ ψ) θ ≤ ENNReal.ofReal (c / 2) :=
        (mul_le_mul_of_nonneg_left hnot.1 zero_le).trans_eq
          (by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf)
      exact ((mem_ofPred.mp hθ).trans_le (herr_le φ θ)).not_ge ((add_le_add h1 hnot.2.le).trans_eq
        (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]))
    have hm1 := PolydiscHardyMaximal.isDoublingMeasureWith_unitCircleMeasure
      |>.measure_lt_uncenteredMaximalFunction_le (fun ψ ↦ g ψ - φ ψ)
        (t := ENNReal.ofReal (c / 32)) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hm2 := meas_ge_le_lintegral_div ((hg.sub hφ_int).aestronglyMeasurable.eNorm)
      (ENNReal.ofReal_pos.mpr (by positivity) : 0 < ENNReal.ofReal (c / 2)).ne'
      ENNReal.ofReal_ne_top
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add (hm1.trans (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left hφ_le zero_le)
        _)) (hm2.trans (ENNReal.div_le_div_right hφ_le _))).trans ?_)
    have h64 : ((2 : ℝ≥0) : ℝ≥0∞) ^ 6 * δ = ENNReal.ofReal (64 * ((ε : ℝ) * c / 4096)) := by
      dsimp [δ]; rw [ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
    rw [zero_add, h64]
    change ENNReal.ofReal (64 * ((ε : ℝ) * c / 4096)) / ENNReal.ofReal (c / 32) +
      ENNReal.ofReal ((ε : ℝ) * c / 4096) / ENNReal.ofReal (c / 2) ≤ (ε : ℝ≥0∞)
    rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by field_simp [hc.ne']; linarith [NNReal.coe_nonneg ε])
  have hae_zero : ∀ᵐ θ ∂unitCircleMeasure, err θ = 0 := by
    have hunion : {θ | err θ ≠ 0} = ⋃ k : ℕ, {θ | ENNReal.ofReal (((k : ℝ) + 1)⁻¹) < err θ} := by
      ext θ; simp only [mem_ofPred, mem_iUnion]; refine ⟨fun hne ↦ ?_, ?_⟩
      · by_cases htop : err θ = ⊤; · exact ⟨0, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
        have hpos := ENNReal.toReal_pos hne htop; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        refine ⟨k, ?_⟩; rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by simpa [one_div] using hk)
      · rintro ⟨k, hk⟩ h0; rw [h0] at hk; exact not_lt_zero hk
    rwa [ae_iff, hunion, measure_iUnion_null_iff]
  filter_upwards [hae_zero] with θ hθ
  have ht0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal
      |diskPoissonIntegral g ((r : ℂ) * circleChar θ) - g θ|) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le (by simp) (by rw [← hθ])
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [ht0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with r hr
  rwa [Real.dist_eq, ← ENNReal.ofReal_lt_ofReal_iff hε]

private lemma harmonicOnNhd_poissonKernel_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    HarmonicOnNhd (fun z ↦ poissonKernel 0 z ζ) (ball (0 : ℂ) 1) := by
  have han : AnalyticOnNhd ℂ (fun z ↦ (ζ + z) / (ζ - z)) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const ζ |>.add differentiableOn_id).div
      (differentiableOn_const ζ |>.sub differentiableOn_id) fun z hz h0 ↦ by
        dsimp only [Pi.sub_apply, id_eq] at h0; have := mem_ball_zero_iff.mp hz
        rw [← sub_eq_zero.mp h0, hζ] at this; exact lt_irrefl 1 this).analyticOnNhd isOpen_ball
  intro z hz
  exact (harmonicAt_congr_nhds (Eventually.of_forall fun w ↦ by
    simp [poissonKernel_eq_re_herglotzRieszKernel, herglotzRieszKernel_def])).mpr
    (han z hz).harmonicAt_re

private lemma integral_poissonKernel_mul_poissonKernel {r s : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) (θ ψ : AddCircle (1 : ℝ)) :
    ∫ φ, PolydiscHardyCore.poissonKernel r (θ - φ) *
        PolydiscHardyCore.poissonKernel s (φ - ψ) ∂unitCircleMeasure =
      PolydiscHardyCore.poissonKernel (r * s) (θ - ψ) := by
  let u : ℂ → ℝ := fun z ↦ poissonKernel 0 z (circleChar ψ)
  have hu : HarmonicOnNhd u (closedBall (0 : ℂ) s) :=
    (harmonicOnNhd_poissonKernel_left (norm_circleChar ψ)).mono (closedBall_subset_ball hs.2)
  let w : ℂ := ((r * s : ℝ) : ℂ) * circleChar θ
  have hw : w ∈ ball (0 : ℂ) s :=
    mul_circleChar_mem_ball (mul_pos hr.1 hs.1).le (mul_lt_of_lt_one_left hs.1 hr.2) θ
  have hbridge := planarPoissonIntegral_eq_diskPoissonIntegral u hs.1 w
  rw [TauCeti.planarPoissonIntegral_def, hu.circleAverage_poissonKernel_smul hw] at hbridge
  have hdiv : w / (s : ℂ) = (r : ℂ) * circleChar θ := by
    dsimp [w]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs.1.ne']
  rw [hdiv, diskPoissonIntegral_apply] at hbridge
  rw [← poissonKernel_mul_circleChar_eq (r * s) θ ψ]; change _ = u w; rw [hbridge]
  exact integral_congr_ae (Eventually.of_forall fun φ ↦ by
    dsimp [u]; rw [poissonKernel_mul_circleChar_eq r θ φ, poissonKernel_mul_circleChar_eq s φ ψ])

private lemma measurable_poissonKernel_sub {α : Type*} [MeasurableSpace α] (r : ℝ)
    {f₁ f₂ : α → AddCircle (1 : ℝ)} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun x ↦ PolydiscHardyCore.poissonKernel r (f₁ x - f₂ x) := by
  have heq : (fun x ↦ PolydiscHardyCore.poissonKernel r (f₁ x - f₂ x)) = fun x ↦
      (1 - r ^ 2) / ‖circleChar (f₂ x) - (r : ℂ) * circleChar (f₁ x)‖ ^ 2 := funext fun x ↦ by
    rw [← poissonKernel_mul_circleChar_eq, poissonKernel_def]; simp [norm_circleChar, sq_abs]
  rw [heq]; have hm := continuous_circleChar.measurable
  exact measurable_const.div
    ((((hm.comp hf₂).sub (measurable_const.mul (hm.comp hf₁))).norm).pow_const 2)

/-- Weak-`L¹` maximal inequality for the radial Poisson integral of a finite Borel measure on
`AddCircle (1 : ℝ)`. -/
theorem mul_measure_lt_iSup_lintegral_poissonKernel_le
    (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν] (t : ℝ≥0∞) :
    t * unitCircleMeasure {θ | t < ⨆ r ∈ Ioo (0 : ℝ) 1,
        ∫⁻ ψ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - ψ)) ∂ν} ≤ 1024 * ν univ := by
  let F : ℝ → AddCircle (1 : ℝ) → ℝ≥0∞ := fun r θ ↦
    ∫⁻ ψ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - ψ)) ∂ν
  have hF_eq : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → ∀ θ,
      F r θ = ENNReal.ofReal (∫ ψ, PolydiscHardyCore.poissonKernel r (θ - ψ) ∂ν) :=
    fun {r} hr θ ↦ by
      have hc : Continuous fun ψ : AddCircle (1 : ℝ) ↦ PolydiscHardyCore.poissonKernel r (θ - ψ) :=
        (PolydiscHardyCore.continuous_poissonKernel hr.1.le hr.2).comp
          (continuous_const.sub continuous_id)
      exact (ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_compact hc)
        (Eventually.of_forall fun _ ↦ PolydiscHardyCore.poissonKernel_nonneg hr.1.le hr.2 _)).symm
  have hbound_s : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      t * unitCircleMeasure {θ | t < ⨆ r ∈ Ioo (0 : ℝ) s, F r θ} ≤ 1024 * ν univ := fun {s} hs ↦ by
    let gs : AddCircle (1 : ℝ) → ℝ := fun φ ↦ ∫ ψ, PolydiscHardyCore.poissonKernel s (φ - ψ) ∂ν
    have hgs_nn : ∀ φ, 0 ≤ gs φ := fun φ ↦
      integral_nonneg fun _ ↦ PolydiscHardyCore.poissonKernel_nonneg hs.1.le hs.2 _
    have hgs_lint : ∫⁻ φ, ‖gs φ‖ₑ ∂unitCircleMeasure = ν univ := by
      have heq : ∀ φ, ‖gs φ‖ₑ = F s φ := fun φ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgs_nn φ), ← hF_eq hs φ]
      simp_rw [heq]; dsimp only [F]
      have hm_swap : Measurable (Function.uncurry fun φ ψ : AddCircle (1 : ℝ) ↦
          ENNReal.ofReal (PolydiscHardyCore.poissonKernel s (φ - ψ))) :=
        (measurable_poissonKernel_sub s measurable_fst measurable_snd).ennreal_ofReal
      rw [lintegral_lintegral_swap hm_swap.aemeasurable]
      have h1 : ∀ ψ, ∫⁻ φ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel s (φ - ψ))
          ∂unitCircleMeasure = 1 := fun ψ ↦ by
        have hz := mul_circleChar_mem_ball hs.1.le hs.2 ψ
        have hpt : ∀ φ, PolydiscHardyCore.poissonKernel s (φ - ψ) =
            poissonKernel 0 ((s : ℂ) * circleChar ψ) (circleChar φ) := fun φ ↦ by
          rw [poissonKernel_mul_circleChar_eq, ← neg_sub φ ψ, PolydiscHardyCore.poissonKernel_neg]
        simp_rw [hpt]
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_compact
          (continuous_poissonKernel_circleChar fun h ↦
            (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp h)))
          (Eventually.of_forall fun φ ↦
            poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hz).le φ),
          integral_poissonKernel_circleChar_eq_one hz, ENNReal.ofReal_one]
      simp_rw [h1, lintegral_one]
    have hdom : ∀ θ, (⨆ r ∈ Ioo (0 : ℝ) s, F r θ) ≤
        16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure gs θ := fun θ ↦
      iSup₂_le fun r hr ↦ by
        let q : ℝ := r / s
        have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr.1 hs.1, (div_lt_one hs.1).mpr hr.2⟩
        have hsemi_lint : ∀ ψ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - ψ)) =
            ∫⁻ φ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel q (θ - φ)) *
              ENNReal.ofReal (PolydiscHardyCore.poissonKernel s (φ - ψ))
              ∂unitCircleMeasure := fun ψ ↦ by
          have hc_prod : Continuous fun φ : AddCircle (1 : ℝ) ↦
              PolydiscHardyCore.poissonKernel q (θ - φ) *
                PolydiscHardyCore.poissonKernel s (φ - ψ) :=
            ((PolydiscHardyCore.continuous_poissonKernel hq.1.le hq.2).comp
              (continuous_const.sub continuous_id)).mul
              ((PolydiscHardyCore.continuous_poissonKernel hs.1.le hs.2).comp
                (continuous_id.sub continuous_const))
          rw [← div_mul_cancel₀ r hs.1.ne', ← integral_poissonKernel_mul_poissonKernel hq hs θ ψ,
            ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_compact hc_prod)
              (Eventually.of_forall fun _ ↦ mul_nonneg
                (PolydiscHardyCore.poissonKernel_nonneg hq.1.le hq.2 _)
                (PolydiscHardyCore.poissonKernel_nonneg hs.1.le hs.2 _))]
          exact lintegral_congr fun _ ↦
            ENNReal.ofReal_mul (PolydiscHardyCore.poissonKernel_nonneg hq.1.le hq.2 _)
        have hF_tonelli : F r θ = ∫⁻ φ,
            ENNReal.ofReal (PolydiscHardyCore.poissonKernel q (θ - φ)) * ‖gs φ‖ₑ
              ∂unitCircleMeasure := by
          dsimp only [F]; simp_rw [hsemi_lint]
          have hm_swap2 : Measurable (Function.uncurry fun ψ φ : AddCircle (1 : ℝ) ↦
              ENNReal.ofReal (PolydiscHardyCore.poissonKernel q (θ - φ)) *
                ENNReal.ofReal (PolydiscHardyCore.poissonKernel s (φ - ψ))) :=
            (measurable_poissonKernel_sub q measurable_const measurable_snd).ennreal_ofReal.mul
              (measurable_poissonKernel_sub s measurable_snd measurable_fst).ennreal_ofReal
          rw [lintegral_lintegral_swap hm_swap2.aemeasurable]; refine lintegral_congr fun φ ↦ ?_
          have hm_s : Measurable fun ψ : AddCircle (1 : ℝ) ↦
              ENNReal.ofReal (PolydiscHardyCore.poissonKernel s (φ - ψ)) :=
            (measurable_poissonKernel_sub s measurable_const measurable_id).ennreal_ofReal
          rw [lintegral_const_mul _ hm_s, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgs_nn φ),
            ← hF_eq hs φ]
        rw [hF_tonelli]
        exact (PolydiscHardyMaximal.lintegral_poissonKernel_mul_le_sixteen_mul_uncenteredMaximal
          (fun φ ↦ ‖gs φ‖ₑ) hq.1.le hq.2 θ).trans_eq
          (by rw [TauCeti.uncenteredMaximalFunction_enorm])
    have hsub : {θ | t < ⨆ r ∈ Ioo (0 : ℝ) s, F r θ} ⊆
        {θ | t / 16 < TauCeti.uncenteredMaximalFunction unitCircleMeasure gs θ} := fun θ hθ ↦
      (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
        (by simpa [mul_comm] using (mem_ofPred.mp hθ).trans_le (hdom θ))
    have hm := PolydiscHardyMaximal.isDoublingMeasureWith_unitCircleMeasure
      |>.mul_measure_lt_uncenteredMaximalFunction_le gs (t / 16)
    rw [hgs_lint] at hm
    calc t * unitCircleMeasure {θ | t < ⨆ r ∈ Ioo (0 : ℝ) s, F r θ}
        ≤ 16 * ((t / 16) * unitCircleMeasure
            {θ | t / 16 < TauCeti.uncenteredMaximalFunction unitCircleMeasure gs θ}) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
          exact mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ 16 * (((2 : ℝ≥0) : ℝ≥0∞) ^ 6 * ν univ) := mul_le_mul_of_nonneg_left hm zero_le
      _ = 1024 * ν univ := by rw [← mul_assoc]; congr 1; norm_num
  let sm : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have hsm : ∀ m, sm m ∈ Ioo (0 : ℝ) 1 := fun m ↦ by
    have h2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨by linarith [inv_lt_one_of_one_lt₀ h2], by linarith [inv_pos.mpr (zero_lt_one.trans h2)]⟩
  let Em : ℕ → Set (AddCircle (1 : ℝ)) := fun m ↦ {θ | t < ⨆ r ∈ Ioo (0 : ℝ) (sm m), F r θ}
  have hEm_mono : Monotone Em := fun a b hab θ hθ ↦ (mem_ofPred.mp hθ).trans_le
    (biSup_mono (Ioo_subset_Ioo_right (by dsimp [sm]; gcongr)))
  have hunion : {θ | t < ⨆ r ∈ Ioo (0 : ℝ) 1, F r θ} = ⋃ m : ℕ, Em m := by
    ext θ; simp only [Em, mem_ofPred, mem_iUnion, lt_biSup_iff]
    refine ⟨fun ⟨r, hr, htr⟩ ↦ ?_, fun ⟨m, r, hr, htr⟩ ↦ ⟨r, ⟨hr.1, hr.2.trans (hsm m).2⟩, htr⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hr.2); refine ⟨m, r, ⟨hr.1, ?_⟩, htr⟩
    have : ((m : ℝ) + 2)⁻¹ < ((m : ℝ) + 1)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
    dsimp [sm]; linarith [show ((m : ℝ) + 1)⁻¹ < 1 - r by simpa [one_div] using hm]
  rw [hunion, hEm_mono.measure_iUnion, ENNReal.mul_iSup]; exact iSup_le fun m ↦ hbound_s (hsm m)

end PoissonHerglotzFatou

/-! ### Section 2: Subharmonic Disc Majorants and Least Harmonic Majorants -/

section SubharmonicMajorant

/-- A subharmonic function on `ball (0 : ℂ) 1` not identically `⊥` cannot vanish to `⊥` on any
concentric subdisc `ball (0 : ℂ) r` (`0 < r`). -/
theorem exists_mem_ball_ne_bot_of_isSubharmonicERealOn {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥)
    {r : ℝ} (hr : 0 < r) : ∃ z₁ ∈ ball (0 : ℂ) r, v z₁ ≠ ⊥ := by
  by_contra! hbot; obtain ⟨z₀, hz₀, hvz₀⟩ := hne
  let U : Set ℂ := {x | x ∈ ball (0 : ℂ) 1 ∧ ∃ δ > 0, ∀ w ∈ ball x δ, v w = ⊥}
  let V : Set ℂ := {x | x ∈ ball (0 : ℂ) 1 ∧ x ∉ U}
  have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun x ⟨hx, δ, hδ, hx_bot⟩ ↦
    ⟨min (1 - ‖x‖) (δ / 2), lt_min (sub_pos.mpr (mem_ball_zero_iff.mp hx)) (half_pos hδ),
      fun y hy ↦ ⟨mem_ball_zero_iff.mpr (by
        linarith [(mem_ball_iff_norm.mp hy).trans_le (min_le_left _ _), norm_sub_norm_le y x]),
        δ / 2, half_pos hδ, fun w hw ↦ hx_bot w (mem_ball.mpr (by
          linarith [(mem_ball.mp hy).trans_le (min_le_right _ _), mem_ball.mp hw,
            dist_triangle w y x]))⟩⟩
  have hV_open : IsOpen V := Metric.isOpen_iff.mpr fun x ⟨hx, hxU⟩ ↦ by
    set ρ : ℝ := (1 - ‖x‖) / 2 with hρ_def
    have hρ : 0 < ρ := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx))
    have hcb : closedBall x ρ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ mem_ball_zero_iff.mpr
      (by linarith [mem_closedBall_iff_norm.mp hw, norm_sub_norm_le w x, hρ_def])
    obtain ⟨M, hM⟩ := exists_real_upper_bound_of_usc (isCompact_closedBall x ρ)
      (fun w hw ↦ hv.lt_top (hcb hw)) (hv.upperSemicontinuousOn.mono hcb)
    refine ⟨ρ / 4, by positivity, fun y hy ↦ ⟨hcb (ball_subset_closedBall
      (ball_subset_ball (by linarith) hy)), fun ⟨_, δ, hδ, hy_bot⟩ ↦ ?_⟩⟩
    have hex_ne : ∃ x' ∈ ball x (ρ / 4), v x' ≠ ⊥ := by
      by_contra! hall; exact hxU ⟨hx, ρ / 4, by positivity, hall⟩
    obtain ⟨x', hx', hvx'⟩ := hex_ne
    have hcb' : closedBall x' (3 * ρ / 4) ⊆ closedBall x ρ := fun w hw ↦ mem_closedBall.mpr
      (by linarith [mem_closedBall.mp hw, mem_ball.mp hx', dist_triangle w x' x])
    have hsub_y : ball y (min δ (ρ / 4)) ⊆ ball x' (3 * ρ / 4) := fun w hw ↦ mem_ball.mpr (by
      have h1 := (mem_ball.mp hw).trans_le (min_le_right _ _)
      have h3 := mem_ball.mp hx'; rw [dist_comm] at h3
      linarith [mem_ball.mp hy, dist_triangle w y x, dist_triangle w x x'])
    have hlint_top : ∫⁻ w in ball x' (3 * ρ / 4), ((M : EReal) - v w).toENNReal = ⊤ := by
      refine top_unique (((ENNReal.top_mul (measure_ball_pos volume y
        (lt_min hδ (by positivity))).ne').symm.trans (setLIntegral_const _ _).symm).trans
        (setLIntegral_congr_fun measurableSet_ball fun w hw ↦ by
          rw [hy_bot w (ball_subset_ball (min_le_left _ _) hw),
            EReal.sub_bot (EReal.coe_ne_bot M), EReal.toENNReal_top]) |>.trans_le
        (lintegral_mono_set hsub_y))
    have hdef := hv.deficit_lintegral_le (hcb (ball_subset_closedBall
      (ball_subset_ball (by linarith) hx'))) (by positivity : 0 < 3 * ρ / 4)
      (hcb'.trans hcb) fun w hw ↦ hM w (hcb' (ball_subset_closedBall hw))
    rw [hlint_top, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne)] at hdef
    lift v x' to ℝ using ⟨(hv.lt_top (hcb (ball_subset_closedBall
      (ball_subset_ball (by linarith) hx')))).ne, hvx'⟩ with vx'
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal] at hdef
    exact ENNReal.ofReal_ne_top (top_unique hdef)
  have h0U : (0 : ℂ) ∈ ball (0 : ℂ) 1 ∩ U := ⟨mem_ball_self zero_lt_one,
    mem_ball_self zero_lt_one, min r 1, lt_min hr zero_lt_one,
    fun w hw ↦ hbot w (ball_subset_ball (min_le_left _ _) hw)⟩
  have hz₀V : z₀ ∈ ball (0 : ℂ) 1 ∩ V :=
    ⟨hz₀, hz₀, fun ⟨_, δ, hδ, hz_bot⟩ ↦ hvz₀ (hz_bot z₀ (mem_ball_self hδ))⟩
  obtain ⟨w, _, ⟨hwU, hwV⟩⟩ := (convex_ball (0 : ℂ) 1).isPreconnected U V hU_open hV_open
    (fun w hw ↦ by by_cases h : w ∈ U; exacts [Or.inl h, Or.inr ⟨hw, h⟩]) ⟨0, h0U⟩ ⟨z₀, hz₀V⟩
  exact hwV.2 hwU

/-- Poisson harmonic majorant of `v` on the concentric subdisc `ball (0 : ℂ) r`. -/
def subharmonicDiscMajorant (v : ℂ → EReal) (r : ℝ) (z : ℂ) : ℝ :=
  diskPoissonIntegral (fun θ ↦ (v ((r : ℂ) * circleChar θ)).toReal) (z / r)

theorem subharmonicDiscMajorant_def (v : ℂ → EReal) (r : ℝ) :
    subharmonicDiscMajorant v r =
      fun z ↦ diskPoissonIntegral (fun θ ↦ (v ((r : ℂ) * circleChar θ)).toReal) (z / r) := by
  unfold subharmonicDiscMajorant; rfl

@[simp, grind =] theorem subharmonicDiscMajorant_apply (v : ℂ → EReal) (r : ℝ) (z : ℂ) :
    subharmonicDiscMajorant v r z =
      diskPoissonIntegral (fun θ ↦ (v ((r : ℂ) * circleChar θ)).toReal) (z / r) := by
  unfold subharmonicDiscMajorant; rfl

private lemma baire_upper_approx_ball {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    ∃ (M : ℝ) (g : ℕ → ℂ → ℝ), 0 ≤ M ∧ (∀ k, Continuous (g k)) ∧
      (∀ w ∈ closedBall (0 : ℂ) R, v w ≤ (M : EReal)) ∧
      (∀ k, ∀ w ∈ closedBall (0 : ℂ) R, v w ≤ (g k w : EReal) ∧ g k w ≤ M) ∧
      (∀ k w, g (k + 1) w ≤ g k w) ∧ ∀ w ∈ ball (0 : ℂ) R, (⨅ k : ℕ, (g k w : EReal)) = v w := by
  let K : Set ℂ := closedBall (0 : ℂ) R
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR.2
  have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self hR.1.le⟩
  obtain ⟨M₀, hM₀⟩ := exists_real_upper_bound_of_usc (isCompact_closedBall 0 R)
    (fun w hw ↦ hv.lt_top (hK_sub hw)) (hv.upperSemicontinuousOn.mono hK_sub)
  let M : ℝ := max M₀ 0
  have hM_ge : ∀ w ∈ K, v w ≤ (M : EReal) := fun w hw ↦
    (hM₀ w hw).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  have hneg_lt_top : ∀ k : ℕ, -(k : EReal) < ⊤ := fun k ↦ by
    rw [← EReal.coe_natCast, ← EReal.coe_neg]; exact EReal.coe_lt_top _
  have hneg_nonpos : ∀ k : ℕ, -(k : EReal) ≤ 0 := fun k ↦ by
    rw [← EReal.coe_natCast, ← EReal.coe_neg]
    exact EReal.coe_nonpos.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
  let cl : ℕ → ℂ → ℝ := fun k ζ ↦ (max (v ζ) (-(k : EReal))).toReal
  have hcl_bot : ∀ k : ℕ, ∀ ζ, max (v ζ) (-(k : EReal)) ≠ ⊥ := fun k ζ ↦
    (lt_of_lt_of_le (EReal.bot_lt_coe (-(k : ℝ)))
      (by rw [EReal.coe_neg, EReal.coe_natCast]; exact le_max_right _ _)).ne'
  have hcl_top : ∀ k : ℕ, ∀ ζ ∈ K, max (v ζ) (-(k : EReal)) ≠ ⊤ := fun k ζ hζ ↦
    (max_lt ((hM_ge ζ hζ).trans_lt (EReal.coe_lt_top M)) (hneg_lt_top k)).ne
  have hcl_le : ∀ k, ∀ ζ ∈ K, cl k ζ ≤ M := fun k ζ hζ ↦
    EReal.toReal_le_toReal (max_le (hM_ge ζ hζ)
      ((hneg_nonpos k).trans (EReal.coe_nonneg.mpr (le_max_right _ _))))
      (hcl_bot k ζ) (EReal.coe_ne_top M)
  have hcl_ge : ∀ k, ∀ ζ ∈ K, v ζ ≤ (cl k ζ : EReal) := fun k ζ hζ ↦
    (le_max_left (v ζ) _).trans_eq (EReal.coe_toReal (hcl_top k ζ hζ) (hcl_bot k ζ)).symm
  have hcl_anti : ∀ k, ∀ ζ ∈ K, cl (k + 1) ζ ≤ cl k ζ := fun k ζ hζ ↦
    EReal.toReal_le_toReal (max_le_max le_rfl (by
      rw [← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]; push_cast; linarith)) (hcl_bot (k + 1) ζ) (hcl_top k ζ hζ)
  let g : ℕ → ℂ → ℝ := fun k w ↦ min M (sSup ((fun ζ ↦ cl k ζ - (k : ℝ) * dist w ζ) '' K))
  have hbdd : ∀ k w, BddAbove ((fun ζ ↦ cl k ζ - (k : ℝ) * dist w ζ) '' K) := fun k w ↦
    ⟨M, fun _ ⟨ζ, hζ, h⟩ ↦ h ▸ (sub_le_self _ (by positivity)).trans (hcl_le k ζ hζ)⟩
  have hcont : ∀ k, Continuous (g k) := fun k ↦ by
    have hlip : ∀ w₁ w₂ : ℂ, sSup ((fun ζ ↦ cl k ζ - (k : ℝ) * dist w₁ ζ) '' K) -
        sSup ((fun ζ ↦ cl k ζ - (k : ℝ) * dist w₂ ζ) '' K) ≤ (k : ℝ) * dist w₁ w₂ :=
      fun w₁ w₂ ↦ sub_le_iff_le_add.mpr <| csSup_le (hK_ne.image _) fun _ ⟨ζ, hζ, h⟩ ↦ by
        have htri : (k : ℝ) * dist w₂ ζ ≤ (k : ℝ) * dist w₁ ζ + (k : ℝ) * dist w₁ w₂ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left
            (by rw [add_comm, dist_comm w₁ w₂]; exact dist_triangle w₂ w₁ ζ) (Nat.cast_nonneg k)
        linarith [h, le_csSup (hbdd k w₂) (mem_image_of_mem _ hζ)]
    refine continuous_const.min (LipschitzWith.continuous (K := k) fun w₁ w₂ ↦ ?_)
    rw [edist_dist, Real.dist_eq]; have h2 := hlip w₂ w₁; rw [dist_comm] at h2
    exact (ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, hlip w₁ w₂⟩)).trans_eq
      (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, edist_dist]; rfl)
  have hge_on_K : ∀ k, ∀ w ∈ K, v w ≤ (g k w : EReal) := fun k w hw ↦
    le_min (hM_ge w hw) ((hcl_ge k w hw).trans
      (EReal.coe_le_coe_iff.mpr (by simpa using le_csSup (hbdd k w) (mem_image_of_mem _ hw))))
  refine ⟨M, g, le_max_right _ _, hcont, hM_ge, fun k w hw ↦ ⟨hge_on_K k w hw, min_le_left _ _⟩,
    fun k w ↦ min_le_min le_rfl (csSup_le (hK_ne.image _) fun _ ⟨ζ, hζ, h⟩ ↦ ?_), fun w hw ↦ ?_⟩
  · have := hcl_anti k ζ hζ
    exact h ▸ (by push_cast; nlinarith [dist_nonneg (x := w) (y := ζ)] :
      cl (k + 1) ζ - ((k + 1 : ℕ) : ℝ) * dist w ζ ≤ cl k ζ - (k : ℝ) * dist w ζ).trans
      (le_csSup (hbdd k w) (mem_image_of_mem _ hζ))
  · refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun c hc ↦ ?_)
      (le_iInf fun k ↦ hge_on_K k w (ball_subset_closedBall hw))
    have hw_nhds : ∀ᶠ ζ in 𝓝 w, v ζ < (c : EReal) := by
      have hu := hv.upperSemicontinuousOn w (hK_sub (ball_subset_closedBall hw)) (c : EReal) hc
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds (hK_sub (ball_subset_closedBall hw)))] at hu
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hw_nhds
    let N : ℕ := Nat.ceil (max (-c) ((M - c) / δ)) + 1
    have h1 : -c ≤ (N : ℝ) :=
      (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    have h2 : M - c ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp
      ((le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
    refine (iInf_le _ N).trans (EReal.coe_le_coe_iff.mpr ((min_le_right _ _).trans
      (csSup_le (hK_ne.image _) fun _ ⟨ζ, hζ, h⟩ ↦ ?_)))
    rw [← h]; by_cases hd : dist ζ w < δ
    · have hclN : cl N ζ ≤ c := EReal.toReal_le_toReal (max_le (hδ_lt hd).le
        (by rw [← EReal.coe_natCast, ← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith))
        (hcl_bot N ζ) (EReal.coe_ne_top c)
      linarith [mul_nonneg (Nat.cast_nonneg N) (dist_nonneg (x := w) (y := ζ))]
    · have hm1 : (N : ℝ) * δ ≤ (N : ℝ) * dist w ζ :=
        mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact not_lt.mp hd) (Nat.cast_nonneg N)
      linarith [hcl_le N ζ hζ]

private lemma subharmonic_radial_integrable_and_le_majorant {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∀ᵐ θ ∂unitCircleMeasure, v ((r : ℂ) * circleChar θ) ≠ ⊥) ∧
    Integrable (fun θ ↦ (v ((r : ℂ) * circleChar θ)).toReal) unitCircleMeasure ∧
    ∀ z ∈ ball (0 : ℂ) r, v z ≤ (subharmonicDiscMajorant v r z : EReal) := by
  let R : ℝ := (r + 1) / 2
  have hR : R ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [R]; linarith [hr.1], by dsimp [R]; linarith [hr.2]⟩
  have hrR : r < R := by dsimp [R]; linarith [hr.2]
  obtain ⟨M, g, hM0, hg_cont, hM_ge, hg_bounds, hg_anti, hg_inf⟩ := baire_upper_approx_ball hv hR
  have hdom_k : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      v z ≤ (diskPoissonIntegral (fun θ ↦ g k ((r : ℂ) * circleChar θ)) (z / r) : EReal) :=
    fun k z hz ↦ by
      classical
      let Hk : ℂ → ℝ := fun w ↦
        if w ∈ ball (0 : ℂ) r then TauCeti.planarPoissonIntegral (g k) 0 r w else g k w
      have hci : CircleIntegrable (g k) 0 r := (hg_cont k).continuousOn.circleIntegrable'
      have hHk_harm : HarmonicOnNhd Hk (ball (0 : ℂ) r) := fun w hw ↦
        (harmonicAt_congr_nhds (by
          filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
          exact ite_eq_left_iff.mpr fun h ↦ (h hζ).elim)).mpr
          (TauCeti.harmonicOnNhd_planarPoissonIntegral hci w fun hs ↦
            (mem_ball_zero_iff.mp hw).ne (abs_of_pos hr.1 ▸ mem_sphere_zero_iff_norm.mp hs))
      have hHk_cont : ContinuousOn Hk (closedBall (0 : ℂ) r) := fun w hw ↦ by
        rw [← ball_union_sphere] at hw ⊢; rcases hw with hwb | hws
        · exact (hHk_harm w hwb).1.continuousAt.continuousWithinAt
        · have hnot : ∀ {ζ : ℂ}, ζ ∈ sphere (0 : ℂ) r → ζ ∉ ball (0 : ℂ) r := fun hs hb ↦
            (mem_ball_zero_iff.mp hb).ne (mem_sphere_zero_iff_norm.mp hs)
          refine continuousWithinAt_union.mpr
            ⟨?_, ((hg_cont k).continuousAt.continuousWithinAt).congr
              (fun ζ hζ ↦ ite_eq_right_iff.mpr fun h ↦ (hnot hζ h).elim)
              (ite_eq_right_iff.mpr fun h ↦ (hnot hws h).elim)⟩
          have ht := TauCeti.tendsto_planarPoissonIntegral
            ((hg_cont k).continuousOn : ContinuousOn (g k) (sphere 0 |r|))
            (by rwa [abs_of_pos hr.1])
          rw [abs_of_pos hr.1] at ht
          rw [ContinuousWithinAt, show Hk w = g k w from
            ite_eq_right_iff.mpr fun h ↦ (hnot hws h).elim]
          exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with ζ hζ
                              exact (ite_eq_left_iff.mpr fun h ↦ (h hζ).elim).symm)
      have hle := ((isSubharmonicERealOn_iff_harmonic_dominance isOpen_ball).mp hv).2.2
        0 (mem_ball_self zero_lt_one) r hr.1 (closedBall_subset_ball hr.2) Hk hHk_cont hHk_harm
        (fun w hw ↦ by
          simp only [Hk, show w ∉ ball (0 : ℂ) r from fun hb ↦
            (mem_ball_zero_iff.mp hb).ne (mem_sphere_zero_iff_norm.mp hw), ↓reduceIte]
          exact (hg_bounds k w (closedBall_subset_closedBall hrR.le
            (sphere_subset_closedBall hw))).1) z hz
      simpa only [Hk, hz, ↓reduceIte,
        planarPoissonIntegral_eq_diskPoissonIntegral _ hr.1 z] using hle
  obtain ⟨z₁, hz₁, hvz₁⟩ := exists_mem_ball_ne_bot_of_isSubharmonicERealOn hv hne hr.1
  lift v z₁ to ℝ using ⟨(hv.lt_top (ball_subset_ball hr.2.le hz₁)).ne, hvz₁⟩ with vz₁ hvz₁_eq
  have hz₁_div : z₁ / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact (div_lt_one hr.1).mpr (mem_ball_zero_iff.mp hz₁)
  have hc_pos : 0 < (1 - ‖z₁ / (r : ℂ)‖) / (1 + ‖z₁ / (r : ℂ)‖) :=
    div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz₁_div)) (by positivity)
  have hθ_ball : ∀ θ, (r : ℂ) * circleChar θ ∈ ball 0 R := mul_circleChar_mem_ball hr.1.le hrR
  let fk : ℕ → AddCircle (1 : ℝ) → ℝ≥0∞ := fun k θ ↦
    ((M : EReal) - (g k ((r : ℂ) * circleChar θ) : EReal)).toENNReal
  have hfk_eq : ∀ k θ, fk k θ = ENNReal.ofReal (M - g k ((r : ℂ) * circleChar θ)) := fun k θ ↦ by
    dsimp [fk]; rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
  have hfk_meas : ∀ k, Measurable (fk k) := fun k ↦ by
    rw [show fk k = fun θ ↦ ENNReal.ofReal (M - g k ((r : ℂ) * circleChar θ))
      from funext (hfk_eq k)]
    exact (measurable_const.sub
      ((hg_cont k).comp (continuous_mul_circleChar r)).measurable).ennreal_ofReal
  have hfk_mono : Monotone fk := monotone_nat_of_le_succ fun k θ ↦
    EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr (hg_anti k _)))
  have hfk_sup : ∀ θ, (⨆ k : ℕ, fk k θ) =
      ((M : EReal) - v ((r : ℂ) * circleChar θ)).toENNReal := fun θ ↦ by
    refine le_antisymm (iSup_le fun k ↦ EReal.toENNReal_le_toENNReal
      (EReal.sub_le_sub le_rfl (hg_bounds k _ (ball_subset_closedBall (hθ_ball θ))).1)) ?_
    by_contra hnot; have hlt := lt_of_not_ge hnot
    have htop : (⨆ k : ℕ, fk k θ) ≠ ⊤ := (hlt.trans_le le_top).ne
    set c : ℝ := (⨆ k : ℕ, fk k θ).toReal
    have hge_v : ((M - c : ℝ) : EReal) ≤ v ((r : ℂ) * circleChar θ) := by
      rw [← hg_inf _ (hθ_ball θ)]; refine le_iInf fun k ↦ EReal.coe_le_coe_iff.mpr ?_
      have hk_le : ENNReal.ofReal (M - g k ((r : ℂ) * circleChar θ)) ≤ ENNReal.ofReal c := by
        rw [← hfk_eq, ENNReal.ofReal_toReal htop]; exact le_iSup (fun n ↦ fk n θ) k
      linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hk_le]
    exact hlt.not_ge <| (EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hge_v)).trans_eq
      (by rw [← EReal.coe_sub, sub_sub_cancel,
        EReal.real_coe_toENNReal, ENNReal.ofReal_toReal htop])
  have hgk_int : ∀ k, Integrable (fun θ ↦ g k ((r : ℂ) * circleChar θ)) unitCircleMeasure :=
    fun k ↦ integrable_of_continuous_compact ((hg_cont k).comp (continuous_mul_circleChar r))
  have hdg_int : ∀ k, Integrable (fun θ ↦ M - g k ((r : ℂ) * circleChar θ)) unitCircleMeasure :=
    fun k ↦ (integrable_const M).sub (hgk_int k)
  have hfk_lint_le : ∀ k, ∫⁻ θ, fk k θ ∂unitCircleMeasure ≤
      ENNReal.ofReal ((M - vz₁) / ((1 - ‖z₁ / (r : ℂ)‖) / (1 + ‖z₁ / (r : ℂ)‖))) := fun k ↦ by
    have hsub_nn : ∀ θ, 0 ≤ M - g k ((r : ℂ) * circleChar θ) := fun θ ↦
      sub_nonneg.mpr (hg_bounds k _ (ball_subset_closedBall (hθ_ball θ))).2
    have hle_z₁ := EReal.coe_le_coe_iff.mp (hvz₁_eq ▸ hdom_k k z₁ hz₁)
    have hint_diff : ((1 - ‖z₁ / (r : ℂ)‖) / (1 + ‖z₁ / (r : ℂ)‖)) *
        ∫ θ, (M - g k ((r : ℂ) * circleChar θ)) ∂unitCircleMeasure ≤ M - vz₁ := by
      rw [← integral_const_mul]
      refine (integral_mono ((hdg_int k).const_mul _)
        (integrable_poissonKernel_mul_of_integrable (hdg_int k) hz₁_div) fun θ ↦
          mul_le_mul_of_nonneg_right (le_poissonKernel_circleChar hz₁_div θ) (hsub_nn θ)).trans ?_
      rw [← diskPoissonIntegral_apply, diskPoissonIntegral_sub (integrable_const M) (hgk_int k)
        hz₁_div, diskPoissonIntegral_const hz₁_div M]; linarith
    simp_rw [hfk_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hdg_int k) (Eventually.of_forall hsub_nn)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hc_pos).mpr hint_diff)
  have hdef_lt_top :
      ∫⁻ θ, ((M : EReal) - v ((r : ℂ) * circleChar θ)).toENNReal ∂unitCircleMeasure < ⊤ := by
    simp_rw [← hfk_sup]; rw [lintegral_iSup hfk_meas hfk_mono]
    exact (iSup_le hfk_lint_le).trans_lt ENNReal.ofReal_lt_top
  have hdef_meas : Measurable fun θ ↦ ((M : EReal) - v ((r : ℂ) * circleChar θ)).toENNReal := by
    simp_rw [← hfk_sup]; exact Measurable.iSup hfk_meas
  have hae_fin : ∀ᵐ θ ∂unitCircleMeasure,
      ((M : EReal) - v ((r : ℂ) * circleChar θ)).toENNReal ≠ ⊤ :=
    (ae_lt_top hdef_meas hdef_lt_top.ne).mono fun _ h ↦ h.ne
  have hae_ne_bot : ∀ᵐ θ ∂unitCircleMeasure, v ((r : ℂ) * circleChar θ) ≠ ⊥ :=
    hae_fin.mono fun θ hθ hbot ↦ by
      rw [hbot, EReal.sub_bot (EReal.coe_ne_bot M), EReal.toENNReal_top] at hθ; exact hθ rfl
  have hv_le_M : ∀ θ, v ((r : ℂ) * circleChar θ) ≤ (M : EReal) :=
    fun θ ↦ hM_ge _ (ball_subset_closedBall (hθ_ball θ))
  have hdiff_int : Integrable (fun θ ↦ M - (v ((r : ℂ) * circleChar θ)).toReal)
      unitCircleMeasure := by
    refine Integrable.congr ⟨hdef_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
      (hae_ne_bot.mono fun θ hbot ↦ ?_)
    · refine (lintegral_mono_ae (hae_fin.mono fun θ hfin ↦ ?_)).trans_lt hdef_lt_top
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    · dsimp only; have htop := (hv.lt_top (ball_subset_ball hR.2.le (hθ_ball θ))).ne
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, EReal.real_coe_toENNReal,
        ENNReal.toReal_ofReal (sub_nonneg.mpr
          (EReal.coe_le_coe_iff.mp (by rw [EReal.coe_toReal htop hbot]; exact hv_le_M θ))),
        EReal.toReal_coe]
  have hv_int : Integrable (fun θ ↦ (v ((r : ℂ) * circleChar θ)).toReal) unitCircleMeasure :=
    ((integrable_const M).sub hdiff_int).congr (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
  refine ⟨hae_ne_bot, hv_int, fun z hz ↦ ?_⟩
  rcases eq_or_ne (v z) ⊥ with hvz_bot | hvz_bot; · rw [hvz_bot]; exact bot_le
  lift v z to ℝ using ⟨(hv.lt_top (ball_subset_ball hr.2.le hz)).ne, hvz_bot⟩ with vz hvz_eq
  refine EReal.coe_le_coe_iff.mpr ?_
  have hz_div : z / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact (div_lt_one hr.1).mpr (mem_ball_zero_iff.mp hz)
  let pk : AddCircle (1 : ℝ) → ℝ := fun θ ↦ poissonKernel 0 (z / r) (circleChar θ)
  have hpk_nn : ∀ θ, 0 ≤ pk θ := poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hz_div).le
  have hpk_meas : Measurable pk := (continuous_poissonKernel_circleChar fun hs ↦
    (mem_ball_zero_iff.mp hz_div).ne (mem_sphere_zero_iff_norm.mp hs)).measurable
  have hlhs_eq : ENNReal.ofReal (M - subharmonicDiscMajorant v r z) =
      ⨆ k : ℕ, ∫⁻ θ, ENNReal.ofReal (pk θ) * fk k θ ∂unitCircleMeasure := by
    rw [← lintegral_iSup (f := fun k θ ↦ ENNReal.ofReal (pk θ) * fk k θ)
      (fun k ↦ hpk_meas.ennreal_ofReal.mul (hfk_meas k))
      (fun a b hab θ ↦ mul_le_mul_of_nonneg_left (hfk_mono hab θ) zero_le)]
    simp_rw [← ENNReal.mul_iSup, hfk_sup]
    have hcongr : (fun θ ↦ ENNReal.ofReal (pk θ) *
          ((M : EReal) - v ((r : ℂ) * circleChar θ)).toENNReal) =ᵐ[unitCircleMeasure]
        fun θ ↦ ENNReal.ofReal (pk θ * (M - (v ((r : ℂ) * circleChar θ)).toReal)) :=
      hae_ne_bot.mono fun θ hbot ↦ by
        dsimp only; have htop := (hv.lt_top (ball_subset_ball hR.2.le (hθ_ball θ))).ne
        rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, EReal.real_coe_toENNReal,
          ENNReal.ofReal_mul (hpk_nn θ), EReal.toReal_coe]
    rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_poissonKernel_mul_of_integrable hdiff_int hz_div)
      (Eventually.of_forall fun θ ↦ mul_nonneg (hpk_nn θ) (by
        by_cases hb : v ((r : ℂ) * circleChar θ) = ⊥; · simp [hb, hM0]
        exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp
          (by rw [EReal.coe_toReal (hv.lt_top (ball_subset_ball hR.2.le (hθ_ball θ))).ne hb]
              exact hv_le_M θ)))),
      ← diskPoissonIntegral_apply, diskPoissonIntegral_sub (integrable_const M) hv_int hz_div,
      diskPoissonIntegral_const hz_div M, subharmonicDiscMajorant_apply]
  have hfin_ineq :
      ENNReal.ofReal (M - subharmonicDiscMajorant v r z) ≤ ENNReal.ofReal (M - vz) := by
    rw [hlhs_eq]; refine iSup_le fun k ↦ ?_
    simp_rw [show ∀ θ, ENNReal.ofReal (pk θ) * fk k θ =
        ENNReal.ofReal (pk θ * (M - g k ((r : ℂ) * circleChar θ))) from
      fun θ ↦ by rw [hfk_eq, ENNReal.ofReal_mul (hpk_nn θ)]]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_poissonKernel_mul_of_integrable (hdg_int k) hz_div)
      (Eventually.of_forall fun θ ↦ mul_nonneg (hpk_nn θ)
        (sub_nonneg.mpr (hg_bounds k _ (ball_subset_closedBall (hθ_ball θ))).2)),
      ← diskPoissonIntegral_apply, diskPoissonIntegral_sub (integrable_const M) (hgk_int k) hz_div,
      diskPoissonIntegral_const hz_div M]
    exact ENNReal.ofReal_le_ofReal (by linarith [EReal.coe_le_coe_iff.mp (hvz_eq ▸ hdom_k k z hz)])
  have hM_vz : vz ≤ M := EReal.coe_le_coe_iff.mp
    (hvz_eq ▸ hM_ge z (ball_subset_closedBall (ball_subset_ball hrR.le hz)))
  linarith [(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hM_vz)).mp hfin_ineq]

/-- Radial slice finiteness `v (r e^{2πiθ}) ≠ ⊥` a.e. for `r ∈ (0, 1)`. -/
theorem ae_ne_bot_radial_of_isSubharmonicERealOn {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ θ ∂unitCircleMeasure, v ((r : ℂ) * circleChar θ) ≠ ⊥ :=
  (subharmonic_radial_integrable_and_le_majorant hv hne hr).1

/-- Circle integrability of `θ ↦ (v (r e^{2πiθ})).toReal` for `r ∈ (0, 1)`. -/
theorem integrable_toReal_radial_of_isSubharmonicERealOn {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun θ ↦ (v ((r : ℂ) * circleChar θ)).toReal) unitCircleMeasure :=
  (subharmonic_radial_integrable_and_le_majorant hv hne hr).2.1

/-- Subharmonic Poisson majorization `v z ≤ subharmonicDiscMajorant v r z` on `ball (0 : ℂ) r`. -/
theorem le_subharmonicDiscMajorant_of_mem_ball {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    v z ≤ (subharmonicDiscMajorant v r z : EReal) :=
  (subharmonic_radial_integrable_and_le_majorant hv hne hr).2.2 z hz

/-- Harmonicity of `subharmonicDiscMajorant v r` on `ball (0 : ℂ) r`. -/
theorem harmonicOnNhd_subharmonicDiscMajorant {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : HarmonicOnNhd (subharmonicDiscMajorant v r) (ball 0 r) := by
  rw [← TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff 0 hr.1]
  have heq : (fun y : ℂ ↦ subharmonicDiscMajorant v r (0 + r • y)) =
      diskPoissonIntegral (fun θ ↦ (v ((r : ℂ) * circleChar θ)).toReal) := by
    ext y; rw [subharmonicDiscMajorant_apply, zero_add, Complex.real_smul,
      mul_div_cancel_left₀ y (Complex.ofReal_ne_zero.mpr hr.1.ne')]
  rw [heq]; exact harmonicOnNhd_diskPoissonIntegral
    (integrable_toReal_radial_of_isSubharmonicERealOn hv hne hr)

/-- Monotonicity of `r ↦ subharmonicDiscMajorant v r z` for `‖z‖ < r₁ ≤ r₂ < 1`. -/
theorem subharmonicDiscMajorant_mono {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r₁) :
    subharmonicDiscMajorant v r₁ z ≤ subharmonicDiscMajorant v r₂ z := by
  rcases hr₁₂.eq_or_lt with rfl | hlt; · exact le_rfl
  have hH₂_harm : HarmonicOnNhd (subharmonicDiscMajorant v r₂) (closedBall (0 : ℂ) r₁) :=
    (harmonicOnNhd_subharmonicDiscMajorant hv hne ⟨hr₁.trans hlt, hr₂⟩).mono
      (closedBall_subset_ball hlt)
  have hrep := planarPoissonIntegral_eq_diskPoissonIntegral (subharmonicDiscMajorant v r₂) hr₁ z
  rw [TauCeti.planarPoissonIntegral_def, hH₂_harm.circleAverage_poissonKernel_smul hz] at hrep
  rw [subharmonicDiscMajorant_apply, hrep]
  have hz_div : z / (r₁ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
    exact (div_lt_one hr₁).mpr (mem_ball_zero_iff.mp hz)
  have hH₂_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      subharmonicDiscMajorant v r₂ ((r₁ : ℂ) * circleChar θ) :=
    continuousOn_univ.mp <| hH₂_harm.continuousOn.comp
      (continuous_mul_circleChar r₁).continuousOn fun θ _ ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le,
          norm_circleChar, mul_one]
  refine diskPoissonIntegral_mono_ae
    (integrable_toReal_radial_of_isSubharmonicERealOn hv hne ⟨hr₁, hlt.trans hr₂⟩)
    (integrable_of_continuous_compact hH₂_cont)
    ((ae_ne_bot_radial_of_isSubharmonicERealOn hv hne ⟨hr₁, hlt.trans hr₂⟩).mono fun θ hbot ↦ ?_)
    hz_div
  have hθ₂ := mul_circleChar_mem_ball hr₁.le hlt θ
  have hle := le_subharmonicDiscMajorant_of_mem_ball hv hne ⟨hr₁.trans hlt, hr₂⟩ hθ₂
  rw [← EReal.coe_toReal (hv.lt_top (ball_subset_ball hr₂.le hθ₂)).ne hbot] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- Least harmonic majorant `h(z) = sup_{‖z‖ < r < 1} H_r[v](z)` on `ball (0 : ℂ) 1`. -/
def subharmonicLeastHarmonicMajorant (v : ℂ → EReal) (z : ℂ) : ℝ :=
  ⨆ r : Ioo ‖z‖ (1 : ℝ), subharmonicDiscMajorant v r.1 z

theorem subharmonicLeastHarmonicMajorant_def (v : ℂ → EReal) :
    subharmonicLeastHarmonicMajorant v =
      fun z ↦ ⨆ r : Ioo ‖z‖ (1 : ℝ), subharmonicDiscMajorant v r.1 z := by
  unfold subharmonicLeastHarmonicMajorant; rfl

@[simp, grind =] theorem subharmonicLeastHarmonicMajorant_apply (v : ℂ → EReal) (z : ℂ) :
    subharmonicLeastHarmonicMajorant v z =
      ⨆ r : Ioo ‖z‖ (1 : ℝ), subharmonicDiscMajorant v r.1 z := by
  unfold subharmonicLeastHarmonicMajorant; rfl

private lemma bddAbove_subharmonicDiscMajorant {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥) {C : ℝ}
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0
      ∂unitCircleMeasure ≤ C) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    BddAbove (range fun r : Ioo ‖z‖ (1 : ℝ) ↦ subharmonicDiscMajorant v r.1 z) := by
  let r₀ : ℝ := (‖z‖ + 1) / 2
  have hr₀_mem : r₀ ∈ Ioo ‖z‖ (1 : ℝ) := ⟨by dsimp [r₀]; linarith [mem_ball_zero_iff.mp hz],
    by dsimp [r₀]; linarith [mem_ball_zero_iff.mp hz]⟩
  refine ⟨max (subharmonicDiscMajorant v r₀ z) (((2 : ℝ) / (r₀ - ‖z‖)) * max C 0), ?_⟩
  rintro _ ⟨⟨r, hr⟩, rfl⟩; have hr_pos : 0 < r := (norm_nonneg z).trans_lt hr.1
  rcases le_or_gt r r₀ with hle | hgt
  · exact (subharmonicDiscMajorant_mono hv hne hr_pos hle hr₀_mem.2
      (mem_ball_zero_iff.mpr hr.1)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hz_div : z / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (div_lt_one hr_pos).mpr hr.1
    have hv_int := integrable_toReal_radial_of_isSubharmonicERealOn hv hne ⟨hr_pos, hr.2⟩
    have hv_pos_int := hv_int.sup (integrable_const 0)
    have hpk_le : ∀ θ, poissonKernel 0 (z / r) (circleChar θ) ≤ 2 / (r₀ - ‖z‖) := fun θ ↦ by
      have h1 := poissonKernel_circleChar_le hz_div θ
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show (1 + ‖z‖ / r) / (1 - ‖z‖ / r) = (r + ‖z‖) / (r - ‖z‖) by field_simp [hr_pos.ne']] at h1
      exact h1.trans (div_le_div₀ (by positivity) (by linarith [hr.1, hr.2])
        (sub_pos.mpr hr₀_mem.1) (by linarith))
    refine (diskPoissonIntegral_mono_ae hv_int hv_pos_int
      (Eventually.of_forall fun _ ↦ le_max_left _ _) hz_div).trans ?_
    refine (integral_mono (integrable_poissonKernel_mul_of_integrable hv_pos_int hz_div)
      (hv_pos_int.const_mul _) fun θ ↦
        mul_le_mul_of_nonneg_right (hpk_le θ) (le_max_right _ _)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hbdd r ⟨hr_pos, hr.2⟩).trans (le_max_left _ _))
      (div_nonneg zero_le_two (sub_pos.mpr hr₀_mem.1).le)

/-- `subharmonicLeastHarmonicMajorant v` dominates `v` everywhere on `ball (0 : ℂ) 1`. -/
theorem le_subharmonicLeastHarmonicMajorant {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥) {C : ℝ}
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0
      ∂unitCircleMeasure ≤ C) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    v z ≤ (subharmonicLeastHarmonicMajorant v z : EReal) := by
  let r₀ : ℝ := (‖z‖ + 1) / 2
  have hr₀ : r₀ ∈ Ioo ‖z‖ (1 : ℝ) := ⟨by dsimp [r₀]; linarith [mem_ball_zero_iff.mp hz],
    by dsimp [r₀]; linarith [mem_ball_zero_iff.mp hz]⟩
  exact (le_subharmonicDiscMajorant_of_mem_ball hv hne ⟨(norm_nonneg z).trans_lt hr₀.1, hr₀.2⟩
    (mem_ball_zero_iff.mpr hr₀.1)).trans (EReal.coe_le_coe_iff.mpr
      (le_ciSup (bddAbove_subharmonicDiscMajorant hv hne hbdd hz) ⟨r₀, hr₀⟩))

/-- As `r → 1⁻`, `subharmonicDiscMajorant v r z` increases to
`subharmonicLeastHarmonicMajorant v z`. -/
theorem tendsto_subharmonicDiscMajorant {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥) {C : ℝ}
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0
      ∂unitCircleMeasure ≤ C) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ subharmonicDiscMajorant v r z) (𝓝[<] (1 : ℝ))
      (𝓝 (subharmonicLeastHarmonicMajorant v z)) := by
  have hb := bddAbove_subharmonicDiscMajorant hv hne hbdd hz
  have hne_Ioo : Nonempty (Ioo ‖z‖ (1 : ℝ)) := ⟨⟨(‖z‖ + 1) / 2,
    by linarith [mem_ball_zero_iff.mp hz], by linarith [mem_ball_zero_iff.mp hz]⟩⟩
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨⟨r₁, hr₁⟩, hr₁_gt⟩ := exists_lt_of_lt_ciSup hc
    filter_upwards [Ioo_mem_nhdsLT hr₁.2] with r hr
    exact hr₁_gt.trans_le (subharmonicDiscMajorant_mono hv hne
      ((norm_nonneg z).trans_lt hr₁.1) hr.1.le hr.2 (mem_ball_zero_iff.mpr hr₁.1))
  · filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)] with r hr
    exact (le_ciSup hb ⟨r, hr⟩).trans_lt hc

/-- Harmonicity of `subharmonicLeastHarmonicMajorant v` on `ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_subharmonicLeastHarmonicMajorant {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥) {C : ℝ}
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0
      ∂unitCircleMeasure ≤ C) :
    HarmonicOnNhd (subharmonicLeastHarmonicMajorant v) (ball (0 : ℂ) 1) := by
  intro z₀ hz₀; set ρ : ℝ := (‖z₀‖ + 1) / 2
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [ρ]; linarith [norm_nonneg z₀], by dsimp [ρ]; linarith [mem_ball_zero_iff.mp hz₀]⟩
  have hz₀_ρ : z₀ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr
    (by dsimp [ρ]; linarith [mem_ball_zero_iff.mp hz₀])
  let rk : ℕ → ℝ := fun k ↦ 1 - (1 - ρ) / ((k : ℝ) + 2)
  have hrk : ∀ k, rk k ∈ Ioo ρ 1 := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by dsimp [rk]; linarith [div_lt_self (sub_pos.mpr hρ.2) hk],
      by dsimp [rk]; linarith [div_pos (sub_pos.mpr hρ.2) (zero_lt_one.trans hk)]⟩
  have hrk_mono : Monotone rk := fun a b hab ↦ sub_le_sub_left
    (div_le_div_of_nonneg_left (sub_pos.mpr hρ.2).le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hab 2)) 1
  have hrk_tend : Tendsto rk atTop (𝓝[<] (1 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [rk, div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).const_mul (1 - ρ)),
    Eventually.of_forall fun k ↦ (hrk k).2⟩
  let h := subharmonicLeastHarmonicMajorant v
  let φk : ℕ → AddCircle (1 : ℝ) → ℝ := fun k θ ↦
    subharmonicDiscMajorant v (rk k) ((ρ : ℂ) * circleChar θ) -
      subharmonicDiscMajorant v (rk 0) ((ρ : ℂ) * circleChar θ)
  have hθ_ρ : ∀ θ, (ρ : ℂ) * circleChar θ ∈ closedBall (0 : ℂ) ρ := fun θ ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
      norm_circleChar, mul_one]
  have hRk_harm : ∀ k, HarmonicOnNhd (subharmonicDiscMajorant v (rk k)) (closedBall (0 : ℂ) ρ) :=
    fun k ↦ (harmonicOnNhd_subharmonicDiscMajorant hv hne
      ⟨hρ.1.trans (hrk k).1, (hrk k).2⟩).mono (closedBall_subset_ball (hrk k).1)
  have hRk_cont : ∀ k, Continuous fun θ : AddCircle (1 : ℝ) ↦
      subharmonicDiscMajorant v (rk k) ((ρ : ℂ) * circleChar θ) := fun k ↦
    continuousOn_univ.mp <| (hRk_harm k).continuousOn.comp
      (continuous_mul_circleChar ρ).continuousOn fun θ _ ↦ hθ_ρ θ
  have hφk_cont : ∀ k, Continuous (φk k) := fun k ↦ (hRk_cont k).sub (hRk_cont 0)
  have hφk_mono : ∀ θ, Monotone fun k ↦ φk k θ := fun θ a b hab ↦ sub_le_sub_right
    (subharmonicDiscMajorant_mono hv hne (hρ.1.trans (hrk a).1) (hrk_mono hab) (hrk b).2
      (mul_circleChar_mem_ball hρ.1.le (hrk a).1 θ)) _
  have hφk_nn : ∀ k θ, 0 ≤ φk k θ := fun k θ ↦ by simpa [φk] using hφk_mono θ (Nat.zero_le k)
  let φ_lim : AddCircle (1 : ℝ) → ℝ := fun θ ↦ h ((ρ : ℂ) * circleChar θ) -
    subharmonicDiscMajorant v (rk 0) ((ρ : ℂ) * circleChar θ)
  have hφk_tend : ∀ θ, Tendsto (fun k ↦ φk k θ) atTop (𝓝 (φ_lim θ)) := fun θ ↦
    ((tendsto_subharmonicDiscMajorant hv hne hbdd
      (closedBall_subset_ball hρ.2 (hθ_ρ θ))).comp hrk_tend).sub_const _
  have hφ_meas : Measurable φ_lim := measurable_of_tendsto_metrizable
    (fun k ↦ (hφk_cont k).measurable) (tendsto_pi_nhds.mpr hφk_tend)
  have hφ_lint_lt : ∫⁻ θ, ENNReal.ofReal (φ_lim θ) ∂unitCircleMeasure < ⊤ := by
    rw [← lintegral_tendsto_of_tendsto_of_monotone
      (fun k ↦ (ENNReal.measurable_ofReal.comp (hφk_cont k).measurable).aemeasurable)
      (Eventually.of_forall fun θ a b hab ↦ ENNReal.ofReal_le_ofReal (hφk_mono θ hab))
      (Eventually.of_forall fun θ ↦ ENNReal.continuous_ofReal.tendsto _ |>.comp (hφk_tend θ))
      |> tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab ↦
        lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (hφk_mono θ hab))]
    refine (iSup_le fun k ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := h 0 - subharmonicDiscMajorant v (rk 0) 0))
    have hm_k := (show HarmonicOnNhd (subharmonicDiscMajorant v (rk k)) (closedBall (0 : ℂ) |ρ|) by
      rw [abs_of_pos hρ.1]; exact hRk_harm k).circleAverage_eq
    have hm_0 := (show HarmonicOnNhd (subharmonicDiscMajorant v (rk 0)) (closedBall (0 : ℂ) |ρ|) by
      rw [abs_of_pos hρ.1]; exact hRk_harm 0).circleAverage_eq
    rw [circleAverage_eq_integral_unitCircleMeasure] at hm_k hm_0
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_compact (hφk_cont k))
      (Eventually.of_forall (hφk_nn k)),
      integral_sub (integrable_of_continuous_compact (hRk_cont k))
        (integrable_of_continuous_compact (hRk_cont 0)), hm_k, hm_0]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (le_ciSup
      (bddAbove_subharmonicDiscMajorant hv hne hbdd (mem_ball_self zero_lt_one))
      ⟨rk k, by rw [norm_zero]; exact ⟨hρ.1.trans (hrk k).1, (hrk k).2⟩⟩) _)
  have hφ_nn : ∀ θ, 0 ≤ φ_lim θ := fun θ ↦
    ge_of_tendsto (hφk_tend θ) (Eventually.of_forall fun k ↦ hφk_nn k θ)
  have hφ_int : Integrable φ_lim unitCircleMeasure := ⟨hφ_meas.aestronglyMeasurable,
    (lintegral_congr fun θ ↦ by rw [Real.eNorm_of_nonneg (hφ_nn θ)]).trans_lt hφ_lint_lt⟩
  have hh_int : Integrable (fun θ ↦ h ((ρ : ℂ) * circleChar θ)) unitCircleMeasure :=
    (hφ_int.add (integrable_of_continuous_compact (hRk_cont 0))).congr
      (Eventually.of_forall fun θ ↦ sub_add_cancel _ _)
  have hh_eq_on_ball : ∀ w ∈ ball (0 : ℂ) ρ,
      h w = diskPoissonIntegral (fun θ ↦ h ((ρ : ℂ) * circleChar θ)) (w / ρ) := fun w hw ↦ by
    have hw_div : w / (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      exact (div_lt_one hρ.1).mpr (mem_ball_zero_iff.mp hw)
    have hpk_nn : ∀ θ, 0 ≤ poissonKernel 0 (w / ρ) (circleChar θ) :=
      poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hw_div).le
    have hrep_k : ∀ k, subharmonicDiscMajorant v (rk k) w = diskPoissonIntegral
        (fun θ ↦ subharmonicDiscMajorant v (rk k) ((ρ : ℂ) * circleChar θ)) (w / ρ) := fun k ↦ by
      have hb :=
        planarPoissonIntegral_eq_diskPoissonIntegral (subharmonicDiscMajorant v (rk k)) hρ.1 w
      rwa [TauCeti.planarPoissonIntegral_def,
        (hRk_harm k).circleAverage_poissonKernel_smul hw] at hb
    have ht_lhs : Tendsto (fun k ↦ diskPoissonIntegral (φk k) (w / ρ)) atTop
        (𝓝 (h w - subharmonicDiscMajorant v (rk 0) w)) := by
      refine (((tendsto_subharmonicDiscMajorant hv hne hbdd (ball_subset_ball hρ.2.le hw)).comp
        hrk_tend).sub_const _).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; rw [hrep_k k, hrep_k 0, ← diskPoissonIntegral_sub
        (integrable_of_continuous_compact (hRk_cont k))
        (integrable_of_continuous_compact (hRk_cont 0)) hw_div]
    have ht_rhs : Tendsto (fun k ↦ diskPoissonIntegral (φk k) (w / ρ)) atTop
        (𝓝 (diskPoissonIntegral φ_lim (w / ρ))) := by
      simp only [diskPoissonIntegral_apply]
      exact tendsto_integral_of_dominated_convergence
        (fun θ ↦ poissonKernel 0 (w / ρ) (circleChar θ) * φ_lim θ)
        (fun k ↦ (integrable_poissonKernel_mul_of_integrable
          (integrable_of_continuous_compact (hφk_cont k)) hw_div).aestronglyMeasurable)
        (integrable_poissonKernel_mul_of_integrable hφ_int hw_div)
        (fun k ↦ Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hpk_nn θ) (hφk_nn k θ))]
          exact mul_le_mul_of_nonneg_left
            (ge_of_tendsto (hφk_tend θ) (eventually_atTop.mpr ⟨k, fun m hkm ↦ hφk_mono θ hkm⟩))
            (hpk_nn θ)) (Eventually.of_forall fun θ ↦ (hφk_tend θ).const_mul _)
    have heq_lim := tendsto_nhds_unique ht_lhs ht_rhs
    have hsplit : diskPoissonIntegral φ_lim (w / ρ) =
        diskPoissonIntegral (fun θ ↦ h ((ρ : ℂ) * circleChar θ)) (w / ρ) -
          subharmonicDiscMajorant v (rk 0) w := by
      rw [hrep_k 0, ← diskPoissonIntegral_sub hh_int
        (integrable_of_continuous_compact (hRk_cont 0)) hw_div]
    linarith
  have hharm_ball : HarmonicOnNhd
      (fun w ↦ diskPoissonIntegral (fun θ ↦ h ((ρ : ℂ) * circleChar θ)) (w / ρ)) (ball 0 ρ) := by
    rw [← TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff 0 hρ.1]
    have heq : (fun y : ℂ ↦ diskPoissonIntegral (fun θ ↦ h ((ρ : ℂ) * circleChar θ))
        ((0 + ρ • y) / ρ)) = diskPoissonIntegral (fun θ ↦ h ((ρ : ℂ) * circleChar θ)) := by
      ext y; rw [zero_add, Complex.real_smul,
        mul_div_cancel_left₀ y (Complex.ofReal_ne_zero.mpr hρ.1.ne')]
    rw [heq]; exact harmonicOnNhd_diskPoissonIntegral hh_int
  exact (harmonicAt_congr_nhds (by filter_upwards [isOpen_ball.mem_nhds hz₀_ρ] with w hw
                                   exact hh_eq_on_ball w hw)).mpr (hharm_ball z₀ hz₀_ρ)

/-- Every non-negative harmonic function on `ball (0 : ℂ) 1` admits a finite radial limit almost
everywhere on `AddCircle (1 : ℝ)`. -/
theorem ae_exists_tendsto_radial_of_harmonicOnNhd_nonneg {h₀ : ℂ → ℝ}
    (hh₀ : HarmonicOnNhd h₀ (ball (0 : ℂ) 1)) (hnn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ h₀ z) :
    ∀ᵐ θ ∂unitCircleMeasure,
      ∃ L : ℝ, Tendsto (fun r : ℝ ↦ h₀ ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  obtain ⟨F, hF_an, hF_re⟩ := hh₀.exists_analyticOnNhd_ball_re_eq
  have hexp_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ Complex.exp (-F z)) :=
    Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨Complex.differentiable_exp.comp_differentiableOn hF_an.differentiableOn.neg, 1, zero_le_one,
        fun z hz ↦ by rw [Complex.norm_exp, Complex.neg_re, show (F z).re = h₀ z from hF_re hz]
                      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnn z hz))⟩
  let E := Complex.toHInftyBanachAlg hexp_bh
  have hfatou : ∀ᵐ θ ∂unitCircleMeasure, ∃ w : ℂ, Complex.HasRadialBoundaryLimitAt E θ w := by
    rw [PolydiscHardyMaximal.unitCircleMeasure_eq_volume]
    exact Complex.fatouRadialLimitProperty_iff.mp Complex.fatouRadialLimitProperty E
  let rn : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hrn : ∀ n, rn n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [rn]; linarith [inv_lt_one_of_one_lt₀ h2],
      by dsimp [rn]; linarith [inv_pos.mpr (zero_lt_one.trans h2)]⟩
  have hrn_tend : Tendsto rn atTop (𝓝[<] (1 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [rn] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
    Eventually.of_forall fun n ↦ (hrn n).2⟩
  have hc_rn : ∀ n, Continuous fun θ : AddCircle (1 : ℝ) ↦ h₀ ((rn n : ℂ) * circleChar θ) :=
    fun n ↦ continuousOn_univ.mp <| hh₀.continuousOn.comp
      (continuous_mul_circleChar (rn n)).continuousOn fun θ _ ↦
        mul_circleChar_mem_ball (hrn n).1.le (hrn n).2 θ
  have hm_rn : ∀ n, Measurable fun θ ↦ ENNReal.ofReal (h₀ ((rn n : ℂ) * circleChar θ)) :=
    fun n ↦ ENNReal.measurable_ofReal.comp (hc_rn n).measurable
  have hliminf_lt : ∫⁻ θ, liminf (fun n ↦ ENNReal.ofReal (h₀ ((rn n : ℂ) * circleChar θ))) atTop
      ∂unitCircleMeasure < ⊤ := by
    refine (lintegral_liminf_le hm_rn).trans_lt ?_
    have hmean_rn : ∀ n, ∫⁻ θ, ENNReal.ofReal (h₀ ((rn n : ℂ) * circleChar θ)) ∂unitCircleMeasure =
        ENNReal.ofReal (h₀ 0) := fun n ↦ by
      have hm := (show HarmonicOnNhd h₀ (closedBall (0 : ℂ) |rn n|) by
        rw [abs_of_pos (hrn n).1]
        exact hh₀.mono (closedBall_subset_ball (hrn n).2)).circleAverage_eq
      rw [circleAverage_eq_integral_unitCircleMeasure] at hm
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_compact (hc_rn n))
        (Eventually.of_forall fun θ ↦ hnn _ (mul_circleChar_mem_ball (hrn n).1.le (hrn n).2 θ)), hm]
    simp_rw [hmean_rn, liminf_const]; exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ θ ∂unitCircleMeasure,
      liminf (fun n ↦ ENNReal.ofReal (h₀ ((rn n : ℂ) * circleChar θ))) atTop ≠ ⊤ :=
    (ae_lt_top (Measurable.liminf hm_rn) hliminf_lt.ne).mono fun _ h ↦ h.ne
  filter_upwards [hfatou, hae_fin] with θ ⟨w, hw⟩ hfin
  have ht_exp : Tendsto (fun r : ℝ ↦ Real.exp (-h₀ ((r : ℂ) * circleChar θ)))
      (𝓝[<] (1 : ℝ)) (𝓝 ‖w‖) := (Complex.hasRadialBoundaryLimitAt_iff.mp hw).norm.congr' <| by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem := mul_circleChar_mem_ball hr.1.le hr.2 θ
    rw [← circleChar_eq_toCircle, Complex.bcfZeroExtend_of_mem _ hmem,
      Complex.coe_toHInftyBanachAlg_apply, Complex.norm_exp, Complex.neg_re,
      show (F ((r : ℂ) * circleChar θ)).re = h₀ _ from hF_re hmem]
  have hw_ne : ‖w‖ ≠ 0 := fun hw0 ↦ by
    set M : ℝ := (liminf (fun n ↦ ENNReal.ofReal (h₀ ((rn n : ℂ) * circleChar θ))) atTop).toReal + 1
    have hev : ∀ᶠ n in atTop,
        ENNReal.ofReal M ≤ ENNReal.ofReal (h₀ ((rn n : ℂ) * circleChar θ)) := by
      filter_upwards [(ht_exp.comp hrn_tend).eventually
        (gt_mem_nhds (by rw [hw0]; exact Real.exp_pos (-M)))] with n hn
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_lt_exp.mp hn])
    have hle_liminf := le_liminf_of_le (by isBoundedDefault) hev
    rw [← ENNReal.ofReal_toReal hfin] at hle_liminf
    linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_liminf]
  refine ⟨-Real.log ‖w‖, (((Real.continuousAt_log hw_ne).neg.tendsto).comp ht_exp).congr fun r ↦ ?_⟩
  change -Real.log (Real.exp (-h₀ ((r : ℂ) * circleChar θ))) = _; rw [Real.log_exp, neg_neg]

/-- Under bounded positive radial means, `subharmonicLeastHarmonicMajorant v` admits a finite
radial boundary limit almost everywhere on `AddCircle (1 : ℝ)`. -/
theorem ae_exists_tendsto_radial_subharmonicLeastHarmonicMajorant {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥) {C : ℝ}
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0
      ∂unitCircleMeasure ≤ C) :
    ∀ᵐ θ ∂unitCircleMeasure, ∃ L : ℝ, Tendsto
      (fun r : ℝ ↦ subharmonicLeastHarmonicMajorant v ((r : ℂ) * circleChar θ))
      (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  let vp : ℂ → EReal := fun z ↦ max (v z) 0
  have hvp : IsSubharmonicERealOn vp (ball (0 : ℂ) 1) := hv.max (isSubharmonicERealOn_coe_const 0 _)
  have hvp_ne : ∃ z₀ ∈ ball (0 : ℂ) 1, vp z₀ ≠ ⊥ :=
    ⟨0, mem_ball_self zero_lt_one, ne_of_gt ((EReal.bot_lt_coe 0).trans_le (by simp [vp]))⟩
  have hvp_eq : ∀ z ∈ ball (0 : ℂ) 1, (vp z).toReal = max (v z).toReal 0 := fun z hz ↦ by
    rcases eq_or_ne (v z) ⊥ with hb | hb; · simp [vp, hb]
    lift v z to ℝ using ⟨(hv.lt_top hz).ne, hb⟩ with vz hvz
    dsimp only [vp]; rw [← hvz, EReal.toReal_coe]
    rcases le_total vz 0 with h0 | h0
    · rw [max_eq_right (EReal.coe_nonpos.mpr h0), EReal.toReal_zero, max_eq_right h0]
    · rw [max_eq_left (EReal.coe_nonneg.mpr h0), EReal.toReal_coe, max_eq_left h0]
  have hvp_bdd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ, max ((vp ((r : ℂ) * circleChar θ)).toReal) 0 ∂unitCircleMeasure ≤ C := fun r hr ↦ by
    have heq : (fun θ ↦ max ((vp ((r : ℂ) * circleChar θ)).toReal) 0) =
        fun θ ↦ max ((v ((r : ℂ) * circleChar θ)).toReal) 0 := funext fun θ ↦ by
      rw [hvp_eq _ (mul_circleChar_mem_ball hr.1.le hr.2 θ), max_eq_left (le_max_right _ _)]
    rw [heq]; exact hbdd r hr
  let h₁ := subharmonicLeastHarmonicMajorant vp
  let h := subharmonicLeastHarmonicMajorant v
  have hh₁_harm := harmonicOnNhd_subharmonicLeastHarmonicMajorant hvp hvp_ne hvp_bdd
  have hh_harm := harmonicOnNhd_subharmonicLeastHarmonicMajorant hv hne hbdd
  have hh₁_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ h₁ z := fun z hz ↦ EReal.coe_nonneg.mp
    ((le_max_right (v z) 0).trans (le_subharmonicLeastHarmonicMajorant hvp hvp_ne hvp_bdd hz))
  have hh_le_h₁ : ∀ z ∈ ball (0 : ℂ) 1, h z ≤ h₁ z := fun z hz ↦ by
    have hne_Ioo : Nonempty (Ioo ‖z‖ (1 : ℝ)) := ⟨⟨(‖z‖ + 1) / 2,
      by linarith [mem_ball_zero_iff.mp hz], by linarith [mem_ball_zero_iff.mp hz]⟩⟩
    refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
    have hr_pos : 0 < r := (norm_nonneg z).trans_lt hr.1
    have hz_div : z / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (div_lt_one hr_pos).mpr hr.1
    refine (diskPoissonIntegral_mono_ae
      (integrable_toReal_radial_of_isSubharmonicERealOn hv hne ⟨hr_pos, hr.2⟩)
      (integrable_toReal_radial_of_isSubharmonicERealOn hvp hvp_ne ⟨hr_pos, hr.2⟩)
      (Eventually.of_forall fun θ ↦ ?_) hz_div).trans
      (le_ciSup (bddAbove_subharmonicDiscMajorant hvp hvp_ne hvp_bdd hz) ⟨r, hr⟩)
    dsimp only; rw [hvp_eq _ (mul_circleChar_mem_ball hr_pos.le hr.2 θ)]; exact le_max_left _ _
  filter_upwards [ae_exists_tendsto_radial_of_harmonicOnNhd_nonneg hh₁_harm hh₁_nn,
    ae_exists_tendsto_radial_of_harmonicOnNhd_nonneg (fun z hz ↦ (hh₁_harm z hz).sub (hh_harm z hz))
      (fun z hz ↦ sub_nonneg.mpr (hh_le_h₁ z hz))] with θ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  exact ⟨L₁ - L₂, (hL₁.sub hL₂).congr fun _ ↦ by simp only [Pi.sub_apply]; ring⟩

end SubharmonicMajorant
end Papers.arxiv_1105_4374
end
