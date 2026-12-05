/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v1, https://arxiv.org/abs/1105.4374v1. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1105_4374.DomainHardy
public import Papers.arxiv_1105_4374.LittlewoodGreen
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Planar Harmonic-Majorant Hardy Spaces on Simply Connected Domains

Formalizes the harmonic-majorant Hardy class `H^p(\Omega)` (`MemDomainHarmonicHardy`,
`domainHarmonicHardyNorm`), its conformal invariance via Riemann maps
(`memDomainHarmonicHardy_iff_satisfiesPolydiscHardyBound`,
`domainHarmonicHardyNorm_eq_polydiscHardy_norm`), the 1D Poisson majorization of `PolydiscHardy`,
and supporting holomorphic power-root and boundary-limit lemmas needed for the comparison with
Smirnov spaces `E^p(\Omega)` in `DomainSmirnov`.

## Main declarations

* `harmonicOnNhd_comp_holomorphic`, `memDomainHarmonicHardy_iff_satisfiesPolydiscHardyBound`,
  `MemDomainHarmonicHardy`, `memDomainHarmonicHardy_def`, `memDomainHarmonicHardy_iff`.
* `domainHarmonicHardyNorm`, `domainHarmonicHardyNorm_def`,
  `domainHarmonicHardyNorm_eq_polydiscHardy_norm`.
* `exists_holomorphic_rpow_deriv_on_ball`, `tendsto_norm_rpow_of_sub_rpow_tendsto_zero`,
  `hasRadialLimit_of_continuousOn_closedBall`.

## Source correspondence

* `main.tex` (Remark 2.6, lines 771–788).

## Formalization notes

None for the results in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

section PlanarHarmonicHardy

private instance instFactPosOneRealPlanar : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Conformal pullback preserves harmonicity on open planar domains. -/
theorem harmonicOnNhd_comp_holomorphic {U : ℂ → ℝ} {Ω s : Set ℂ} {ψ : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hs : IsOpen s) (hU : InnerProductSpace.HarmonicOnNhd U Ω)
    (hψ : DifferentiableOn ℂ ψ s) (hmaps : Set.MapsTo ψ s Ω) :
    InnerProductSpace.HarmonicOnNhd (U ∘ ψ) s := fun w hw ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ (ψ w) (hmaps hw)
  obtain ⟨G, hGa, hGeq⟩ := (hU.mono hball).exists_analyticOnNhd_ball_re_eq
  have hψa : AnalyticAt ℂ ψ w := (hψ.analyticOnNhd hs) w hw
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr
    ((hGa (ψ w) (mem_ball_self hδ)).comp hψa).harmonicAt_re
  filter_upwards [hψa.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))]
    with ζ hζ using (hGeq hζ).symm

private lemma polydiscRadialMean_one_eq_circleAverage {p : ℝ} (g : ℂ → ℂ) (r : ℝ) :
    polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ g (z 0)) (fun _ ↦ r) =
      Real.circleAverage (fun w ↦ ‖g w‖ ^ p) 0 r := by
  rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one,
    PolydiscHardyCore.unitCircleMeasure_def,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun w ↦ ‖g w‖ ^ p) 0 r]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [polydiscRadialPoint_apply, add_zero, ← PolydiscHardyCore.circleChar_def,
    circleChar_eq_toCircle]

private lemma measurePreserving_funUnique_torus_one :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
  rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
  exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)

private lemma funUnique_symm_eq (θ : AddCircle (1 : ℝ)) :
    (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ))).symm θ = fun _ ↦ θ := by
  ext i; fin_cases i; rfl

private lemma ae_lt_top_and_integrable_diagRadialMaximalE {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (g : PolydiscHardy p n) :
    (∀ᵐ θ ∂polydiscTorusMeasure n, diagRadialMaximalE g θ < ⊤) ∧
      Integrable (fun θ ↦ (diagRadialMaximalE g θ).toReal ^ p) (polydiscTorusMeasure n) := by
  have hp : 0 < p := Fact.out
  have htop : ∫⁻ θ, diagRadialMaximalE g θ ^ p ∂polydiscTorusMeasure n ≠ ⊤ :=
    ((lintegral_diagRadialMaximalE_rpow_le g).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne
  have hae : ∀ᵐ θ ∂polydiscTorusMeasure n, diagRadialMaximalE g θ < ⊤ :=
    (ae_lt_top ((measurable_diagRadialMaximalE g).pow_const p) htop).mono fun θ hθ ↦ by
      by_contra! heq; rw [top_le_iff.mp heq, ENNReal.top_rpow_of_pos hp] at hθ; exact lt_irrefl ⊤ hθ
  refine ⟨hae, ((measurable_diagRadialMaximalE g).ennreal_toReal.pow_const p).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
    Real.rpow_nonneg ENNReal.toReal_nonneg p)]
  exact (lintegral_mono_ae (hae.mono fun θ hθ ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hθ.ne])).trans_lt (lt_top_iff_ne_top.mpr htop)

private lemma norm_rpow_le_poisson_boundary_of_polydiscHardy {p : ℝ} [Fact (0 < p)]
    (g : PolydiscHardy p 1) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖g (fun _ ↦ w)‖ ^ p ≤
      diskPoissonIntegral (fun θ ↦ ‖radialBoundaryValue g (fun _ ↦ θ)‖ ^ p) w := by
  have hp : 0 < p := Fact.out
  have hmp := measurePreserving_funUnique_torus_one
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  obtain ⟨rvec, hrvec, θvec, hpt⟩ := exists_polydiscRadialPoint_eq (d := 1)
    (z := fun _ ↦ w) (mem_unitPolydisc_iff.mpr fun _ ↦ hw1)
  let r := rvec 0; let φ := θvec 0
  have hr0 : 0 ≤ r := (hrvec 0).1; have hr1 : r < 1 := (hrvec 0).2
  have hw_eq : w = (r : ℂ) * PolydiscHardyCore.circleChar φ := by
    have h0 := congrFun hpt 0
    rw [polydiscRadialPoint_apply, ← PolydiscHardyCore.circleChar_def] at h0
    exact h0.symm
  obtain ⟨hae_fin, hM_int₀⟩ := ae_lt_top_and_integrable_diagRadialMaximalE g
  let Mmax₀ : (Fin 1 → AddCircle (1 : ℝ)) → ℝ := fun v ↦ (diagRadialMaximalE g v).toReal ^ p
  let Mmax : AddCircle (1 : ℝ) → ℝ := fun ψ ↦ (diagRadialMaximalE g (fun _ ↦ ψ)).toReal ^ p
  have hM_int : Integrable Mmax PolydiscHardyCore.unitCircleMeasure :=
    (hmp.symm.integrable_comp_of_integrable (g := Mmax₀) hM_int₀).congr
      (Eventually.of_forall fun ψ ↦ by dsimp [Mmax, Mmax₀]; rw [funUnique_symm_eq])
  have hpk_nn : ∀ θ : AddCircle (1 : ℝ), 0 ≤ poissonKernel 0 w (PolydiscHardyCore.circleChar θ) :=
    poissonKernel_circleChar_nonneg hw1.le
  have hpk_le : ∀ θ : AddCircle (1 : ℝ),
      poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ≤ (1 + ‖w‖) / (1 - ‖w‖) :=
    poissonKernel_circleChar_le hw
  have hpk_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) :=
    continuous_poissonKernel_circleChar fun h ↦ hw1.ne (mem_sphere_zero_iff_norm.mp h)
  have hstep : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ‖g (fun _ ↦ (s : ℂ) * w)‖ ^ p ≤ ∫ ψ, poissonKernel 0 w (PolydiscHardyCore.circleChar ψ) *
        ‖g (polydiscRadialPoint (fun _ ↦ s) (fun _ ↦ ψ))‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure := fun s ⟨hs0, hs1⟩ ↦ by
    let Fs : ℂ → ℂ := fun ζ ↦ g (fun _ ↦ (s : ℂ) * ζ)
    have hFs_diff : DifferentiableOn ℂ Fs (Metric.ball (0 : ℂ) s⁻¹) :=
      g.differentiableOn.comp (differentiable_pi.mpr fun _ ↦
        differentiable_id.const_mul (s : ℂ)).differentiableOn fun ζ hζ ↦
        mem_unitPolydisc_iff.mpr fun _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hζ) hs0).trans_eq
            (mul_inv_cancel₀ hs0.ne')
    have hmaj := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn
      ((one_lt_inv₀ hs0).mpr hs1) hFs_diff hp hr0 hr1 φ
    rw [hw_eq]
    refine hmaj.trans_eq (integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_))
    dsimp only; rw [poissonKernel_mul_circleChar_eq]
    have harg : (fun _ : Fin 1 ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ) =
        polydiscRadialPoint (fun _ ↦ s) (fun _ ↦ ψ) := by
      ext _; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
    dsimp only [Fs]; rw [harg]
  let Cw : ℝ := (1 + ‖w‖) / (1 - ‖w‖)
  have hCw_nn : 0 ≤ Cw := div_nonneg (by positivity) (by linarith)
  have hlim_lhs : Tendsto (fun s : ℝ ↦ ‖g (fun _ ↦ (s : ℂ) * w)‖ ^ p)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖g (fun _ ↦ w)‖ ^ p)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ ‖g (fun _ ↦ (s : ℂ) * w)‖ ^ p) 1 :=
      (((g.continuousOn.continuousAt ((isOpen_unitPolydisc 1).mem_nhds
        (mem_unitPolydisc_iff.mpr fun _ ↦ by simpa using hw1))).comp
        (continuous_pi fun _ ↦ Complex.continuous_ofReal.mul continuous_const).continuousAt).norm
        ).rpow_const (Or.inr hp.le)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun s : ℝ ↦ ∫ ψ, poissonKernel 0 w (PolydiscHardyCore.circleChar ψ) *
        ‖g (polydiscRadialPoint (fun _ ↦ s) (fun _ ↦ ψ))‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure)
      (𝓝[<] (1 : ℝ))
      (𝓝 (diskPoissonIntegral (fun θ ↦ ‖radialBoundaryValue g (fun _ ↦ θ)‖ ^ p) w)) := by
    rw [diskPoissonIntegral_apply]
    refine tendsto_integral_filter_of_dominated_convergence (fun ψ ↦ Cw * Mmax ψ) ?_ ?_
      (hM_int.const_mul Cw) ?_
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
      exact (hpk_cont.mul (((g.continuousOn.comp_continuous
        ((continuous_polydiscRadialPoint _).comp (continuous_pi fun _ ↦ continuous_id))
        fun _ ↦ polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) _).norm).rpow_const
        fun _ ↦ Or.inr hp.le)).aestronglyMeasurable
    · have hae1 : ∀ᵐ ψ ∂PolydiscHardyCore.unitCircleMeasure,
          diagRadialMaximalE g (fun _ ↦ ψ) < ⊤ :=
        (hmp.symm.quasiMeasurePreserving.ae hae_fin).mono fun ψ hψ ↦ by
          change diagRadialMaximalE g ((MeasurableEquiv.funUnique _ _).symm ψ) < ⊤ at hψ
          rwa [funUnique_symm_eq] at hψ
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
      filter_upwards [hae1] with ψ hlt
      rw [Real.norm_of_nonneg (mul_nonneg (hpk_nn ψ) (Real.rpow_nonneg (norm_nonneg _) p))]
      have hle_m : ‖g (polydiscRadialPoint (fun _ ↦ s) (fun _ ↦ ψ))‖ ≤ Mmax ψ ^ (1 / p) := by
        have h0 := enorm_apply_diag_le_diagRadialMaximalE g hs.1 hs.2 (fun _ ↦ ψ)
        rw [← ofReal_norm] at h0
        have h1 := (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h0
        dsimp only [Mmax]
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
      have hrp : ‖g (polydiscRadialPoint (fun _ ↦ s) (fun _ ↦ ψ))‖ ^ p ≤ Mmax ψ := by
        calc ‖g (polydiscRadialPoint (fun _ ↦ s) (fun _ ↦ ψ))‖ ^ p
            ≤ (Mmax ψ ^ (1 / p)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hle_m hp.le
          _ = Mmax ψ := by
            rw [← Real.rpow_mul (Real.rpow_nonneg ENNReal.toReal_nonneg p),
              one_div_mul_cancel hp.ne', Real.rpow_one]
      exact mul_le_mul (hpk_le ψ) hrp (Real.rpow_nonneg (norm_nonneg _) p) hCw_nn
    · have hae2 : ∀ᵐ ψ ∂PolydiscHardyCore.unitCircleMeasure,
          HasRadialLimit g (fun _ ↦ ψ) (radialBoundaryValue g (fun _ ↦ ψ)) :=
        (hmp.symm.quasiMeasurePreserving.ae (ae_hasRadialLimit g)).mono fun ψ hψ ↦ by
          change HasRadialLimit g ((MeasurableEquiv.funUnique _ _).symm ψ)
            (radialBoundaryValue g ((MeasurableEquiv.funUnique _ _).symm ψ)) at hψ
          rwa [funUnique_symm_eq] at hψ
      filter_upwards [hae2] with ψ hψ
      exact (((Real.continuous_rpow_const hp.le).tendsto _).comp hψ.norm).const_mul _
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs; exact hstep s hs)

private lemma exists_harmonic_poisson_majorant {p : ℝ} [Fact (0 < p)] (g : PolydiscHardy p 1) :
    ∃ V : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd V (Metric.ball (0 : ℂ) 1) ∧
      V 0 = ‖g‖ ^ p ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g (fun _ ↦ w)‖ ^ p ≤ V w) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, V w ≤ ((1 + ‖w‖) / (1 - ‖w‖)) * ‖g‖ ^ p := by
  have hp : 0 < p := Fact.out
  have hmp := measurePreserving_funUnique_torus_one
  let b₀ : (Fin 1 → AddCircle (1 : ℝ)) → ℝ := fun v ↦ ‖radialBoundaryValue g v‖ ^ p
  let b : AddCircle (1 : ℝ) → ℝ := fun θ ↦ ‖radialBoundaryValue g (fun _ ↦ θ)‖ ^ p
  have hb_int : Integrable b PolydiscHardyCore.unitCircleMeasure :=
    (hmp.symm.integrable_comp_of_integrable (g := b₀)
      (integrable_norm_rpow_radialBoundaryValue g)).congr
      (Eventually.of_forall fun θ ↦ by dsimp [b, b₀]; rw [funUnique_symm_eq])
  have hb_mean : ∫ θ, b θ ∂PolydiscHardyCore.unitCircleMeasure = ‖g‖ ^ p := by
    rw [← integral_polydiscTorusMeasure_one (fun θ ↦ ‖radialBoundaryValue g θ‖ ^ p)]
    exact integral_norm_radialBoundaryValue_rpow_eq_norm_rpow g
  refine ⟨diskPoissonIntegral b, harmonicOnNhd_diskPoissonIntegral hb_int,
    (diskPoissonIntegral_zero_right b).trans hb_mean,
    fun w hw ↦ norm_rpow_le_poisson_boundary_of_polydiscHardy g w hw, fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpk_le := poissonKernel_circleChar_le hw
  rw [diskPoissonIntegral_apply, ← hb_mean, ← integral_const_mul]
  exact integral_mono (integrable_poissonKernel_mul_of_integrable hb_int hw)
    (hb_int.const_mul _) fun θ ↦
    mul_le_mul_of_nonneg_right (hpk_le θ) (Real.rpow_nonneg (norm_nonneg _) p)

/-- Planar harmonic-majorant Hardy class $H^p(\Omega)$ (`main.tex` lines 771–773, Duren §10.1). -/
def MemDomainHarmonicHardy (p : ℝ) (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧
    ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U Ω ∧ ∀ z ∈ Ω, ‖f z‖ ^ p ≤ U z

theorem memDomainHarmonicHardy_def (p : ℝ) (Ω : Set ℂ) (f : ℂ → ℂ) :
    MemDomainHarmonicHardy p Ω f ↔ DifferentiableOn ℂ f Ω ∧
      ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U Ω ∧ ∀ z ∈ Ω, ‖f z‖ ^ p ≤ U z := by rfl

@[simp, grind =]
theorem memDomainHarmonicHardy_iff {p : ℝ} {Ω : Set ℂ} {f : ℂ → ℂ} :
    MemDomainHarmonicHardy p Ω f ↔ DifferentiableOn ℂ f Ω ∧
      ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U Ω ∧ ∀ z ∈ Ω, ‖f z‖ ^ p ≤ U z := by rfl

/-- Conformal invariance of `MemDomainHarmonicHardy`: under any conformal bijection
$\psi : \mathbf{U} \to \Omega$, $f \in H^p(\Omega)$ iff $f \circ \psi \in H^p(\mathbf{U})$. -/
theorem memDomainHarmonicHardy_iff_satisfiesPolydiscHardyBound {p : ℝ} (hp : 0 < p)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {f ψ : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hψd : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψb : Set.BijOn ψ (Metric.ball (0 : ℂ) 1) Ω) :
    MemDomainHarmonicHardy p Ω f ↔
      SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0))) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  have hcomp_d : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ (z 0))) (unitPolydisc 1) :=
    hf.comp (hψd.comp (differentiable_apply 0).differentiableOn
      fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
      fun z hz ↦ hψb.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  constructor
  · rintro ⟨_, U, hUh, hUle⟩
    rw [satisfiesPolydiscHardyBound_iff_diag hp 1 hcomp_d]
    have hVh := harmonicOnNhd_comp_holomorphic hΩ isOpen_ball hUh hψd hψb.mapsTo
    refine ⟨U (ψ 0), fun r hr ↦ ?_⟩
    rw [polydiscRadialMean_one_eq_circleAverage (fun w ↦ f (ψ w)) r]
    have hsub_cl : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
      rw [abs_of_nonneg hr.1]; exact closedBall_subset_ball hr.2
    have hV_cl := hVh.mono hsub_cl
    calc Real.circleAverage (fun w ↦ ‖f (ψ w)‖ ^ p) 0 r
        ≤ Real.circleAverage (U ∘ ψ) 0 r := Real.circleAverage_mono
            ((((hf.comp hψd hψb.mapsTo).continuousOn.mono
              (sphere_subset_closedBall.trans hsub_cl)).norm).rpow_const
              fun _ _ ↦ Or.inr hp.le).circleIntegrable'
            (hV_cl.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
            fun w hw ↦ hUle _ (hψb.mapsTo (hsub_cl (sphere_subset_closedBall hw)))
      _ = U (ψ 0) := hV_cl.circleAverage_eq
  · intro hb
    let g : PolydiscHardy p 1 := PolydiscHardy.mkOfDifferentiableOn _ hcomp_d hb
    obtain ⟨V, hVh, -, hVle, -⟩ := exists_harmonic_poisson_majorant g
    let φ : ℂ → ℂ := Function.invFunOn ψ (Metric.ball (0 : ℂ) 1)
    have hφd : DifferentiableOn ℂ φ Ω := by
      have h := DifferentiableOn.invFunOn hψd isOpen_ball hψb.injOn; rwa [hψb.image_eq] at h
    have hφb : Set.BijOn φ Ω (Metric.ball (0 : ℂ) 1) :=
      hψb.symm ⟨hψb.surjOn.rightInvOn_invFunOn, hψb.injOn.leftInvOn_invFunOn⟩
    refine ⟨hf, V ∘ φ, harmonicOnNhd_comp_holomorphic isOpen_ball hΩ hVh hφd hφb.mapsTo,
      fun z hz ↦ ?_⟩
    have hw : φ z ∈ Metric.ball (0 : ℂ) 1 := hφb.mapsTo hz
    have hg_eq : g (fun _ ↦ φ z) = f z := by
      dsimp only [g]
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
        (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw),
        hψb.surjOn.rightInvOn_invFunOn hz]
    simpa only [Function.comp_apply, hg_eq] using hVle (φ z) hw

/-- Least-harmonic-majorant norm $\|f\|_{H^p(\Omega), z_0} = \inf \{ U(z_0)^{1/p} \}$. -/
def domainHarmonicHardyNorm (p : ℝ) (Ω : Set ℂ) (z₀ : ℂ) (f : ℂ → ℂ) : ℝ :=
  (sInf {t : ℝ | ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U Ω ∧
    (∀ z ∈ Ω, ‖f z‖ ^ p ≤ U z) ∧ U z₀ = t}) ^ (1 / p)

theorem domainHarmonicHardyNorm_def (p : ℝ) (Ω : Set ℂ) (z₀ : ℂ) (f : ℂ → ℂ) :
    domainHarmonicHardyNorm p Ω z₀ f =
      (sInf {t : ℝ | ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U Ω ∧
        (∀ z ∈ Ω, ‖f z‖ ^ p ≤ U z) ∧ U z₀ = t}) ^ (1 / p) := by rfl

/-- Exact conformal formula for `domainHarmonicHardyNorm` at `z₀ = ψ 0`. -/
theorem domainHarmonicHardyNorm_eq_polydiscHardy_norm {p : ℝ} [Fact (0 < p)]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {f ψ : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hψd : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψb : Set.BijOn ψ (Metric.ball (0 : ℂ) 1) Ω)
    (hcomp_d : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ (z 0))) (unitPolydisc 1))
    (hb : SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0)))) :
    domainHarmonicHardyNorm p Ω (ψ 0) f =
      ‖PolydiscHardy.mkOfDifferentiableOn _ hcomp_d hb‖ := by
  have hp : 0 < p := Fact.out
  let g : PolydiscHardy p 1 := PolydiscHardy.mkOfDifferentiableOn _ hcomp_d hb
  let S : Set ℝ := {t : ℝ | ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U Ω ∧
    (∀ z ∈ Ω, ‖f z‖ ^ p ≤ U z) ∧ U (ψ 0) = t}
  obtain ⟨V, hVh, hV0, hVle, -⟩ := exists_harmonic_poisson_majorant g
  let φ : ℂ → ℂ := Function.invFunOn ψ (Metric.ball (0 : ℂ) 1)
  have hφd : DifferentiableOn ℂ φ Ω := by
    have h := DifferentiableOn.invFunOn hψd isOpen_ball hψb.injOn; rwa [hψb.image_eq] at h
  have hφb : Set.BijOn φ Ω (Metric.ball (0 : ℂ) 1) :=
    hψb.symm ⟨hψb.surjOn.rightInvOn_invFunOn, hψb.injOn.leftInvOn_invFunOn⟩
  have hmem : ‖g‖ ^ p ∈ S := by
    refine ⟨V ∘ φ, harmonicOnNhd_comp_holomorphic isOpen_ball hΩ hVh hφd hφb.mapsTo,
      fun z hz ↦ ?_, ?_⟩
    · have hw : φ z ∈ Metric.ball (0 : ℂ) 1 := hφb.mapsTo hz
      have hg_eq : g (fun _ ↦ φ z) = f z := by
        dsimp only [g]
        rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
          (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw),
          hψb.surjOn.rightInvOn_invFunOn hz]
      simpa only [Function.comp_apply, hg_eq] using hVle (φ z) hw
    · simp only [Function.comp_apply, φ]
      rw [hψb.injOn.leftInvOn_invFunOn (mem_ball_self zero_lt_one), hV0]
  have hlb : ∀ t ∈ S, ‖g‖ ^ p ≤ t := by
    rintro _ ⟨U, hUh, hUle, rfl⟩
    rw [norm_rpow_eq_iSup_diag g]
    have hVh' := harmonicOnNhd_comp_holomorphic hΩ isOpen_ball hUh hψd hψb.mapsTo
    refine ciSup_le fun r ↦ ?_
    have hr := r.2
    have hmean : polydiscRadialMean p g (fun _ ↦ r.1) =
        Real.circleAverage (fun w ↦ ‖f (ψ w)‖ ^ p) 0 r.1 := by
      rw [← polydiscRadialMean_one_eq_circleAverage (fun w ↦ f (ψ w)) r.1,
        polydiscRadialMean_def, polydiscRadialMean_def]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only [g]; rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)])
    rw [hmean]
    have hsub_cl : Metric.closedBall (0 : ℂ) |r.1| ⊆ Metric.ball (0 : ℂ) 1 := by
      rw [abs_of_nonneg hr.1]; exact closedBall_subset_ball hr.2
    have hV_cl := hVh'.mono hsub_cl
    calc Real.circleAverage (fun w ↦ ‖f (ψ w)‖ ^ p) 0 r.1
        ≤ Real.circleAverage (U ∘ ψ) 0 r.1 := Real.circleAverage_mono
            ((((hf.comp hψd hψb.mapsTo).continuousOn.mono
              (sphere_subset_closedBall.trans hsub_cl)).norm).rpow_const
              fun _ _ ↦ Or.inr hp.le).circleIntegrable'
            (hV_cl.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
            fun w hw ↦ hUle _ (hψb.mapsTo (hsub_cl (sphere_subset_closedBall hw)))
      _ = U (ψ 0) := hV_cl.circleAverage_eq
  have hinf : sInf S = ‖g‖ ^ p :=
    le_antisymm (csInf_le ⟨‖g‖ ^ p, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)
  rw [domainHarmonicHardyNorm_def, show _ = sInf S from rfl, hinf,
    ← Real.rpow_mul (PolydiscHardy.norm_nonneg g), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Any conformal bijection $\psi : \mathbf{U} \to \Omega$ admits a zero-free holomorphic branch
`s` on $\mathbf{U}$ satisfying `‖s w‖ ^ p = ‖deriv ψ w‖`. -/
theorem exists_holomorphic_rpow_deriv_on_ball {p : ℝ} (hp : 0 < p) {Ω : Set ℂ}
    {ψ : ℂ → ℂ} (hψd : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψb : Set.BijOn ψ (Metric.ball (0 : ℂ) 1) Ω) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, s w ≠ 0) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖ := by
  have hd_diff : DifferentiableOn ℂ (deriv ψ) (Metric.ball (0 : ℂ) 1) :=
    (hψd.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hd_nz : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv ψ w ≠ 0 := fun w hw ↦ by
    have hcomp := (TauCeti.hasDerivAt_invFunOn hψd isOpen_ball hψb.injOn hw).comp w
      (hψd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hid : HasDerivAt (Function.invFunOn ψ (Metric.ball (0 : ℂ) 1) ∘ ψ) 1 w :=
      (hasDerivAt_id w).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ; exact hψb.injOn.leftInvOn_invFunOn hζ)
    have hmul : (deriv ψ w)⁻¹ * deriv ψ w = 1 := hcomp.unique hid
    intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (TauCeti.isJordanDomain_ball (0 : ℂ) one_pos).isSimplyConnected
    isOpen_ball hd_diff (by rintro ⟨w, hw, h0⟩; exact hd_nz w hw h0)
  refine ⟨fun w ↦ Complex.exp ((1 / p : ℂ) * L w),
    fun w hw ↦ ((hLd w hw).const_mul _).cexp, fun _ _ ↦ Complex.exp_ne_zero _, fun w hw ↦ ?_⟩
  have h1 : ‖Complex.exp (L w)‖ = ‖deriv ψ w‖ := congrArg norm (hLeq hw)
  rw [Complex.norm_exp, show (1 / (p : ℂ)) * L w = (((1 / p : ℝ) : ℂ) * L w) by push_cast; rfl,
    Complex.re_ofReal_mul, ← Real.exp_mul, show 1 / p * (L w).re * p = (L w).re by field_simp,
    ← Complex.norm_exp, h1]

/-- Convergence of `‖u x‖ ^ p` to `‖g‖ ^ p` from `‖g - u x‖ ^ p → 0` for all `p > 0`. -/
theorem tendsto_norm_rpow_of_sub_rpow_tendsto_zero {p : ℝ} [Fact (0 < p)] {n : ℕ}
    {α : Type*} {l : Filter α} {u : α → PolydiscHardy p n} {g : PolydiscHardy p n}
    (hlim : Tendsto (fun x ↦ ‖g - u x‖ ^ p) l (𝓝 0)) :
    Tendsto (fun x ↦ ‖u x‖ ^ p) l (𝓝 (‖g‖ ^ p)) := by
  have hp : 0 < p := Fact.out
  rcases le_total p 1 with hp1 | hp1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hlim
    have h1 : ‖u x‖ ^ p ≤ ‖g - u x‖ ^ p + ‖g‖ ^ p := by
      have h := PolydiscHardy.norm_add_rpow_le hp1 (u x - g) g
      rwa [sub_add_cancel, PolydiscHardy.norm_sub_rev] at h
    have h2 : ‖g‖ ^ p ≤ ‖g - u x‖ ^ p + ‖u x‖ ^ p := by
      simpa [sub_add_cancel] using PolydiscHardy.norm_add_rpow_le hp1 (g - u x) (u x)
    rw [Real.norm_eq_abs]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hnorm0 : Tendsto (fun x ↦ ‖g - u x‖) l (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).tendsto 0).comp hlim
      rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at hc
      refine hc.congr fun x ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    have hnorm : Tendsto (fun x ↦ ‖u x‖) l (𝓝 ‖g‖) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hnorm0
      have h1 : ‖u x‖ ≤ ‖g - u x‖ + ‖g‖ := by
        have h := norm_add_le_of_one_le hp1 (u x - g) g
        rwa [sub_add_cancel, PolydiscHardy.norm_sub_rev] at h
      have h2 : ‖g‖ ≤ ‖g - u x‖ + ‖u x‖ := by
        simpa [sub_add_cancel] using norm_add_le_of_one_le hp1 (g - u x) (u x)
      rw [Real.norm_eq_abs]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact ((Real.continuous_rpow_const hp.le).tendsto ‖g‖).comp hnorm

/-- Boundary evaluation of a `PolydiscHardy` function extending continuously to the closed
polydisc. -/
theorem hasRadialLimit_of_continuousOn_closedBall {p : ℝ} {n : ℕ} (g : PolydiscHardy p n)
    {G : (Fin n → ℂ) → ℂ} (hGc : ContinuousOn G (Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1))
    (hGeq : ∀ z ∈ unitPolydisc n, g z = G z) (θ : Fin n → AddCircle (1 : ℝ)) :
    radialBoundaryValue g θ = G (torusPoint θ) := by
  refine HasRadialLimit.radialBoundaryValue_eq ?_
  have hc : ContinuousOn (fun s : ℝ ↦ G (polydiscRadialPoint (fun _ ↦ s) θ)) (Set.Icc 0 1) :=
    hGc.comp (continuousOn_pi.mpr fun i ↦ by
      simp only [polydiscRadialPoint_apply, ← PolydiscHardyCore.circleChar_def]
      fun_prop) fun s hs i _ ↦ by
        rw [mem_closedBall_zero_iff, polydiscRadialPoint_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.1, ← PolydiscHardyCore.circleChar_def,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hs.2
  have hlim : Tendsto (fun s : ℝ ↦ G (polydiscRadialPoint (fun _ ↦ s) θ)) (𝓝[<] (1 : ℝ))
      (𝓝 (G (torusPoint θ))) :=
    (hc.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
        Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self⟩)
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
  exact (hGeq _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) θ)).symm

end PlanarHarmonicHardy

end Papers.arxiv_1105_4374

end
