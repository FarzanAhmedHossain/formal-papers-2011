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

public import Papers.arxiv_1105_4374.DomainPlanarHardy

import PaperLib.Analysis.Complex.KelloggWarschawski.InteriorBase
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Smirnov Spaces, Bremermann Reproducing Kernels, and Poincaré Metrics (Remark 2.6)

Formalizes the analytical and kernel-theoretic results of Remark 2.6
(`main.tex`, lines 771–798 and 819–823) from Marković's
`arXiv:1105.4374v3`:

1. **Planar Smirnov spaces $E^p(\Omega)$ (`MemDomainSmirnov`, `domainSmirnovNorm`)**:
   conformal invariance and isometric Möbius invariance of `domainSmirnovNorm` across all
   Riemann mappings $\psi : \mathbf{U} \to \Omega$ and derivative-root branches, plus the
   smooth boundary integral formula against `warschawskiBoundaryMeasure`.
2. **Comparison of $H^p(\Omega)$ and $E^p(\Omega)$ (Duren Theorem 10.2 & Warschawski)**:
   coincidence $H^p(\Omega) = E^p(\Omega)$ with two-sided norm equivalence whenever
   $0 < c \le |\psi'| \le C$ on $\mathbf{U}$ (in particular on $C^{1,\alpha}$ Jordan domains),
   together with machine-checked counterexamples for the two overstatements in
   `main.tex:775-781`:
   - on `expPiDomain = exp(π U)`, $H^p(\Omega) = E^p(\Omega)$ holds for all $p > 0$ even
     though no conformal bijection $\varphi : \Omega \to \mathbf{U}$ is bi-Lipschitz
     (`expPiDomain_nonvacuous`, `not_lipschitz_conformal_expPiDomain`);
   - on `Metric.ball (0 : ℂ) 2`, `domainHarmonicHardyNorm p (ball 0 2) z₀ 1 = 1` whereas
     `domainSmirnovNorm p (ball 0 2) 1 = 2 ^ (1 / p) ≠ 1`
     (`domainHarmonicHardyNorm_ne_domainSmirnovNorm_ball_two`).
3. **Bremermann reproducing kernel (`genPolydiscSzegoKernel`, `warschawskiSzegoKernel`) and
   Poincaré metric (`genPolydiscPoincareMetric`)**:
   exact independence from the conformal product map $\Phi$ and square-root branches on open
   connected factor domains (`genPolydiscSzegoKernel_congr`, `genPolydiscPoincareMetric_congr`),
   and the $E^2(\Omega^n)$ reproducing property against `genPolydiscBoundaryMeasure`.

## Source correspondence

* `main.tex` (Remark 2.6, lines 771–798 and 819–823).

## Formalization notes

* `main.tex:775-776` paraphrases Duren's Theorem 10.2 ($0 < c \le |\psi'| \le C$) as
  bi-Lipschitzness of the conformal map onto $\mathbf{U}$; refuted on `expPiDomain`
  (`expPiDomain_nonvacuous`, `not_lipschitz_conformal_expPiDomain`).
* `main.tex:780` writes $\|\cdot\|_{H^p} = \|\cdot\|_{E^p}$ instead of norm equivalence;
  refuted on `Metric.ball (0 : ℂ) 2` (`domainHarmonicHardyNorm_ne_domainSmirnovNorm_ball_two`),
  while `main.tex:783-785` fixes the distinguished-boundary arc-length norm under which
  Theorem 2.7 holds with sharp constant `1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar norm_circleChar continuous_circleChar)
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

/-! ### Section 1: Planar Smirnov Spaces $E^p(\Omega)$ and Isometric Conformal Invariance -/

section PlanarSmirnov

private instance instFactPosOneRealSmirnov : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma polydiscRadialMean_one_congr_norm_rpow {p : ℝ} {g₁ g₂ : (Fin 1 → ℂ) → ℂ}
    (h : ∀ w ∈ ball (0 : ℂ) 1, ‖g₁ (fun _ ↦ w)‖ ^ p = ‖g₂ (fun _ ↦ w)‖ ^ p)
    {r : Fin 1 → ℝ} (hr : ∀ i, r i ∈ Ico (0 : ℝ) 1) :
    polydiscRadialMean p g₁ r = polydiscRadialMean p g₂ r := by
  rw [polydiscRadialMean_def, polydiscRadialMean_def]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hmem := polydiscRadialPoint_mem_unitPolydisc hr θ
  have hw : polydiscRadialPoint r θ 0 ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hmem 0)
  have hfun : ∀ g : (Fin 1 → ℂ) → ℂ,
      g (polydiscRadialPoint r θ) = g (fun _ ↦ polydiscRadialPoint r θ 0) := fun g ↦
    congrArg g (funext fun i ↦ by fin_cases i; rfl)
  rw [hfun g₁, hfun g₂, h _ hw]

private lemma satisfiesPolydiscHardyBound_one_congr_norm_rpow {p : ℝ}
    {g₁ g₂ : (Fin 1 → ℂ) → ℂ}
    (h : ∀ w ∈ ball (0 : ℂ) 1, ‖g₁ (fun _ ↦ w)‖ ^ p = ‖g₂ (fun _ ↦ w)‖ ^ p) :
    SatisfiesPolydiscHardyBound p 1 g₁ ↔ SatisfiesPolydiscHardyBound p 1 g₂ := by
  rw [satisfiesPolydiscHardyBound_iff, satisfiesPolydiscHardyBound_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun r hr ↦ (polydiscRadialMean_one_congr_norm_rpow h hr).symm.trans_le
    (hC r hr)⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun r hr ↦ (polydiscRadialMean_one_congr_norm_rpow h hr).trans_le
    (hC r hr)⟩⟩

private lemma norm_mkOfDifferentiableOn_one_congr_norm_rpow {p : ℝ}
    {g₁ g₂ : (Fin 1 → ℂ) → ℂ}
    (hd₁ : DifferentiableOn ℂ g₁ (unitPolydisc 1))
    (hb₁ : SatisfiesPolydiscHardyBound p 1 g₁)
    (hd₂ : DifferentiableOn ℂ g₂ (unitPolydisc 1))
    (hb₂ : SatisfiesPolydiscHardyBound p 1 g₂)
    (h : ∀ w ∈ ball (0 : ℂ) 1, ‖g₁ (fun _ ↦ w)‖ ^ p = ‖g₂ (fun _ ↦ w)‖ ^ p) :
    ‖PolydiscHardy.mkOfDifferentiableOn g₁ hd₁ hb₁‖ =
      ‖PolydiscHardy.mkOfDifferentiableOn g₂ hd₂ hb₂‖ := by
  rw [PolydiscHardy.norm_def, PolydiscHardy.norm_def]
  congr 1; refine iSup_congr fun r ↦ ?_
  have h1 : ∀ (g : (Fin 1 → ℂ) → ℂ) (hd : DifferentiableOn ℂ g (unitPolydisc 1))
      (hb : SatisfiesPolydiscHardyBound p 1 g),
      polydiscRadialMean p (PolydiscHardy.mkOfDifferentiableOn (p := p) g hd hb) r.1 =
        polydiscRadialMean p g r.1 := fun g hd hb ↦ by
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (p := p) hd hb
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ)])
  rw [h1 g₁ hd₁ hb₁, h1 g₂ hd₂ hb₂, polydiscRadialMean_one_congr_norm_rpow h r.2]

/-- Harnack upper bound for nonnegative harmonic functions on `ball (0 : ℂ) 1`. -/
private lemma harnack_ball_unit {U : ℂ → ℝ} (hUh : InnerProductSpace.HarmonicOnNhd U (ball 0 1))
    (hUnn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ U z) {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    let R : ℝ := (1 + ‖w₀‖) / 2
    U w₀ ≤ ((1 + ‖w₀ / (R : ℂ)‖) / (1 - ‖w₀ / (R : ℂ)‖)) * U 0 := by
  intro R
  have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg w₀]
  have hR_lt1 : R < 1 := by dsimp [R]; linarith
  set w' : ℂ := w₀ / (R : ℂ)
  have hw'_lt : ‖w'‖ < 1 := by
    dsimp [w']; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      div_lt_one hR_pos]
    dsimp [R]; linarith
  have hw'_ball : w' ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw'_lt
  let UR : ℂ → ℝ := fun ζ ↦ U ((R : ℂ) * ζ)
  have hUR_harm : InnerProductSpace.HarmonicOnNhd UR (closedBall (0 : ℂ) 1) :=
    (harmonicOnNhd_comp_holomorphic isOpen_ball isOpen_ball hUh
      (differentiable_id.const_mul (R : ℂ)).differentiableOn fun ζ hζ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hζ) hR_pos).trans_eq
          (mul_inv_cancel₀ hR_pos.ne')).mono
      (closedBall_subset_ball ((one_lt_inv₀ hR_pos).mpr hR_lt1))
  have hUR_w' : UR w' = U w₀ := by
    dsimp [UR, w']; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR_pos.ne')]
  have hpoiss := hUR_harm.circleAverage_poissonKernel_smul hw'_ball
  rw [circleAverage_eq_integral_unitCircleMeasure] at hpoiss
  simp only [smul_eq_mul, Complex.ofReal_one, one_mul] at hpoiss
  have hmean0 : ∫ θ : AddCircle (1 : ℝ), UR (circleChar θ) ∂unitCircleMeasure = U 0 := by
    have hca := circleAverage_eq_integral_unitCircleMeasure UR 1
    simp only [Complex.ofReal_one, one_mul] at hca
    rw [← hca]
    exact (hUR_harm.mono (by simp)).circleAverage_eq.trans (by simp [UR])
  have hUR_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ UR (circleChar θ)) :=
    hUR_harm.continuousOn.comp_continuous continuous_circleChar fun θ ↦ by
      rw [mem_closedBall_zero_iff, norm_circleChar]
  have hpk_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ poissonKernel 0 w' (circleChar θ)) :=
    continuous_poissonKernel_circleChar fun hs ↦ hw'_lt.ne (mem_sphere_zero_iff_norm.mp hs)
  have h1_int : Integrable (fun θ ↦ poissonKernel 0 w' (circleChar θ) * UR (circleChar θ))
      unitCircleMeasure :=
    (hpk_cont.mul hUR_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2_int : Integrable (fun θ ↦ UR (circleChar θ)) unitCircleMeasure :=
    hUR_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hUR_w', ← hpoiss, ← hmean0, ← integral_const_mul]
  refine integral_mono h1_int (h2_int.const_mul _) fun θ ↦ ?_
  dsimp only [UR]
  exact mul_le_mul_of_nonneg_right (poissonKernel_circleChar_le hw'_ball θ)
    (hUnn ((R : ℂ) * circleChar θ) (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, norm_circleChar, mul_one]; exact hR_lt1))

private lemma moebius_props {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) :
    let T : ℂ → ℂ := fun w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))
    DifferentiableOn ℂ T (ball (0 : ℂ) 1) ∧
    ContinuousOn T (closedBall (0 : ℂ) 1) ∧
    BijOn T (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    MapsTo T (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
    ContinuousOn (deriv T) (closedBall (0 : ℂ) 1) ∧
    (∀ w ∈ closedBall (0 : ℂ) 1,
      deriv T w = u * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) ^ 2)) ∧
    (∀ w ∈ closedBall (0 : ℂ) 1,
      (1 - ‖a‖) / (1 + ‖a‖) ≤ ‖deriv T w‖ ∧ ‖deriv T w‖ ≤ (1 + ‖a‖) / (1 - ‖a‖)) := by
  intro T
  let u₀ : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let a₀ : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  have hden : ∀ w ∈ closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ a * w ≠ 0 := fun w hw h0 ↦ by
    have h1 : ‖starRingEnd ℂ a * w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg a, norm_nonneg w, mem_closedBall_zero_iff.mp hw]
  have hder : ∀ w ∈ closedBall (0 : ℂ) 1,
      HasDerivAt T (u * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) ^ 2)) w :=
    fun w hw ↦ (TauCeti.hasDerivAt_unitDiscMoebiusFormula a w (hden w hw)).const_mul u
  have hTc : ContinuousOn T (closedBall (0 : ℂ) 1) :=
    fun w hw ↦ (hder w hw).continuousAt.continuousWithinAt
  have hTb : BijOn T (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.bijOn_ball_of_unitDiscEquiv (TauCeti.unitDiscStandardAutomorphismEquiv u₀ a₀) fun z ↦
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply u₀ a₀ z
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hdT_eq : ∀ w ∈ closedBall (0 : ℂ) 1,
      deriv T w = u * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) ^ 2) :=
    fun w hw ↦ (hder w hw).deriv
  have hdTc : ContinuousOn (deriv T) (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      fun w hw ↦ pow_ne_zero 2 (hden w hw))).congr hdT_eq
  refine ⟨fun w hw ↦ (hder w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt,
    hTc, hTb, by rw [← hcl]; exact hTb.mapsTo.closure_of_continuousOn (hcl ▸ hTc),
    hdTc, hdT_eq, fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have hnum : ‖1 - starRingEnd ℂ a * a‖ = 1 - ‖a‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg a])]
  have hden_lo : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * w‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖starRingEnd ℂ a * w‖ ≤ ‖1 - starRingEnd ℂ a * w‖ :=
      norm_sub_norm_le _ _
    rw [norm_one, norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg a, norm_nonneg w]
  have hden_hi : ‖1 - starRingEnd ℂ a * w‖ ≤ 1 + ‖a‖ := by
    calc ‖1 - starRingEnd ℂ a * w‖ ≤ 1 + ‖starRingEnd ℂ a * w‖ := by
          simpa using norm_sub_le (1 : ℂ) (starRingEnd ℂ a * w)
      _ ≤ 1 + ‖a‖ := by rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a]
  have hpos1 : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  have hpos2 : 0 < 1 + ‖a‖ := by linarith [norm_nonneg a]
  rw [hdT_eq w hw, norm_mul, hu, one_mul, norm_div, hnum, norm_pow]
  have hlo_sq : (1 - ‖a‖) ^ 2 ≤ ‖1 - starRingEnd ℂ a * w‖ ^ 2 :=
    pow_le_pow_left₀ hpos1.le hden_lo 2
  have hhi_sq : ‖1 - starRingEnd ℂ a * w‖ ^ 2 ≤ (1 + ‖a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hden_hi 2
  have hden_sq_pos : 0 < ‖1 - starRingEnd ℂ a * w‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hpos1) hlo_sq
  constructor
  · calc (1 - ‖a‖) / (1 + ‖a‖)
        = (1 - ‖a‖ ^ 2) / (1 + ‖a‖) ^ 2 := by field_simp [hpos2.ne']; ring
      _ ≤ (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * w‖ ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) hden_sq_pos hhi_sq
  · calc (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * w‖ ^ 2
        ≤ (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos hpos1) hlo_sq
      _ = (1 + ‖a‖) / (1 - ‖a‖) := by field_simp [hpos1.ne']; ring

private theorem moebius_pullback_mean_le {p : ℝ} [Fact (0 < p)] {a : ℂ} (ha : ‖a‖ < 1)
    {T σT : ℂ → ℂ} (hTd : DifferentiableOn ℂ T (ball (0 : ℂ) 1))
    (hTb : BijOn T (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hTbd : ∀ w ∈ closedBall (0 : ℂ) 1,
      (1 - ‖a‖) / (1 + ‖a‖) ≤ ‖deriv T w‖ ∧ ‖deriv T w‖ ≤ (1 + ‖a‖) / (1 - ‖a‖))
    (hσTd : DifferentiableOn ℂ σT (ball (0 : ℂ) 1))
    (hσTn : ∀ w ∈ closedBall (0 : ℂ) 1, ‖σT w‖ ^ p = ‖deriv T w‖) :
    ∃ KT : ℝ, 0 ≤ KT ∧ ∀ (h : PolydiscHardy p 1) (r : Fin 1 → ℝ),
      (∀ i, r i ∈ Ico (0 : ℝ) 1) →
      polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ h (fun _ ↦ T (z 0)) * σT (z 0)) r ≤
        KT * ‖h‖ ^ p := by
  have hp : 0 < p := Fact.out
  have hT0 : T 0 ∈ ball (0 : ℂ) 1 := hTb.mapsTo (mem_ball_self zero_lt_one)
  let R₀ : ℝ := (1 + ‖T 0‖) / 2
  let KT : ℝ := ((1 + ‖a‖) / (1 - ‖a‖)) *
    ((1 + ‖T 0 / (R₀ : ℂ)‖) / (1 - ‖T 0 / (R₀ : ℂ)‖))
  have hKT_nn : 0 ≤ KT := by
    have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [norm_nonneg (T 0)]
    have hq_lt : ‖T 0 / (R₀ : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le, div_lt_one hR₀_pos]
      dsimp [R₀]; linarith [mem_ball_zero_iff.mp hT0]
    exact mul_nonneg (div_nonneg (by positivity) (by linarith))
      (div_nonneg (by positivity) (by linarith))
  refine ⟨KT, hKT_nn, fun h r hr ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let f_h : ℂ → ℂ := fun ζ ↦ h (fun _ ↦ ζ)
  have hf_h_diff : DifferentiableOn ℂ f_h (ball (0 : ℂ) 1) :=
    h.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
      fun ζ hζ ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hζ
  have hcomp_id : (fun z : Fin 1 → ℂ ↦ f_h (id (z 0))) = h :=
    funext fun z ↦ by
      by_cases hz : z ∈ unitPolydisc 1
      · exact congrArg h (funext fun i ↦ by fin_cases i; rfl)
      · have hz0 : ¬ ‖z 0‖ < 1 := fun h0 ↦ hz (mem_unitPolydisc_iff.mpr fun i ↦ by
          fin_cases i; exact h0)
        have hnm : (fun _ : Fin 1 ↦ z 0) ∉ unitPolydisc 1 := fun h1 ↦
          hz0 (mem_unitPolydisc_iff.mp h1 0)
        dsimp [f_h]; rw [h.eq_zero_of_notMem hz, h.eq_zero_of_notMem hnm]
  have hb_id : SatisfiesPolydiscHardyBound p 1 (fun z : Fin 1 → ℂ ↦ f_h (id (z 0))) := by
    rw [hcomp_id]; exact h.hardyBound
  have hd_id : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f_h (id (z 0))) (unitPolydisc 1) := by
    rw [hcomp_id]; exact h.differentiableOn
  have hnorm_id := domainHarmonicHardyNorm_eq_polydiscHardy_norm isOpen_ball hf_h_diff
    differentiableOn_id (Set.bijOn_id _) hd_id hb_id
  have hmk_eq : PolydiscHardy.mkOfDifferentiableOn _ hd_id hb_id = h :=
    PolydiscHardy.ext fun z hz ↦ by
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz]
      exact congrFun hcomp_id z
  rw [hmk_eq] at hnorm_id
  let Sh : Set ℝ := {t : ℝ | ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U (ball 0 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ‖f_h z‖ ^ p ≤ U z) ∧ U 0 = t}
  have hSh_ne : Sh.Nonempty := by
    have hm : MemDomainHarmonicHardy p (ball (0 : ℂ) 1) f_h :=
      (memDomainHarmonicHardy_iff_satisfiesPolydiscHardyBound hp isOpen_ball hf_h_diff
        differentiableOn_id (Set.bijOn_id _)).mpr hb_id
    obtain ⟨_, U, hUh, hUle⟩ := memDomainHarmonicHardy_iff.mp hm; exact ⟨U 0, U, hUh, hUle, rfl⟩
  have hSh_nn : ∀ t ∈ Sh, 0 ≤ t := by
    rintro _ ⟨U, -, hUle, rfl⟩
    exact (Real.rpow_nonneg (norm_nonneg _) p).trans (hUle 0 (mem_ball_self zero_lt_one))
  have hinf_eq : sInf Sh = ‖h‖ ^ p := by
    have hinf_nn : 0 ≤ sInf Sh := le_csInf hSh_ne hSh_nn
    have h1 : (sInf Sh) ^ (1 / p) = ‖h‖ := by
      simpa [domainHarmonicHardyNorm_def, Sh] using hnorm_id
    calc sInf Sh = ((sInf Sh) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hinf_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ = ‖h‖ ^ p := by rw [h1]
  let δ : ℝ := ε / (KT + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  obtain ⟨t₀, ⟨U, hUh, hUle, rfl⟩, ht₀_lt⟩ :=
    exists_lt_of_csInf_lt hSh_ne (show sInf Sh < ‖h‖ ^ p + δ by linarith)
  have hUnn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ U z := fun z hz ↦
    (Real.rpow_nonneg (norm_nonneg _) p).trans (hUle z hz)
  let W : ℂ → ℝ := fun w ↦ ((1 + ‖a‖) / (1 - ‖a‖)) * U (T w)
  have hWh : InnerProductSpace.HarmonicOnNhd W (ball (0 : ℂ) 1) := fun w hw ↦
    (harmonicOnNhd_comp_holomorphic isOpen_ball isOpen_ball hUh hTd hTb.mapsTo w hw).const_smul
  have hW_maj : ∀ w ∈ ball (0 : ℂ) 1, ‖h (fun _ ↦ T w) * σT w‖ ^ p ≤ W w := fun w hw ↦ by
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      hσTn w (ball_subset_closedBall hw), mul_comm]
    exact mul_le_mul (hTbd w (ball_subset_closedBall hw)).2 (hUle (T w) (hTb.mapsTo hw))
      (Real.rpow_nonneg (norm_nonneg _) p) (div_nonneg (by positivity) (by linarith))
  have hr0 := hr 0
  have hsub_cl : closedBall (0 : ℂ) |r 0| ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_nonneg hr0.1]; exact closedBall_subset_ball hr0.2
  have hmean_W : polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ h (fun _ ↦ T (z 0)) * σT (z 0)) r ≤
      W 0 := by
    have hr_eq : r = fun _ ↦ r 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hr_eq, polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
    have h1 : ∀ θ : AddCircle (1 : ℝ),
        polydiscRadialPoint (fun _ : Fin 1 ↦ r 0) (fun _ ↦ θ) 0 = (r 0 : ℂ) * circleChar θ :=
      fun θ ↦ by rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
    simp_rw [h1]
    have h_in : ∀ θ : AddCircle (1 : ℝ), (r 0 : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 :=
      fun θ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.1,
          norm_circleChar, mul_one]; exact hr0.2
    have hlhs_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        ‖h (fun _ ↦ T ((r 0 : ℂ) * circleChar θ)) * σT ((r 0 : ℂ) * circleChar θ)‖ ^ p) :=
      ((((hf_h_diff.comp hTd hTb.mapsTo).mul hσTd).continuousOn.comp_continuous
        (continuous_const.mul continuous_circleChar) h_in).norm).rpow_const fun _ ↦ Or.inr hp.le
    have hrhs_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦ W ((r 0 : ℂ) * circleChar θ)) :=
      hWh.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar) h_in
    calc ∫ θ, ‖h (fun _ ↦ T ((r 0 : ℂ) * circleChar θ)) * σT ((r 0 : ℂ) * circleChar θ)‖ ^ p
            ∂unitCircleMeasure
        ≤ ∫ θ, W ((r 0 : ℂ) * circleChar θ) ∂unitCircleMeasure :=
          integral_mono
            (hlhs_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hrhs_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun θ ↦ hW_maj _ (h_in θ)
      _ = Real.circleAverage W 0 (r 0) :=
          (circleAverage_eq_integral_unitCircleMeasure W (r 0)).symm
      _ = W 0 := (hWh.mono hsub_cl).circleAverage_eq
  have hUT0 : U (T 0) ≤ ((1 + ‖T 0 / (R₀ : ℂ)‖) / (1 - ‖T 0 / (R₀ : ℂ)‖)) * U 0 :=
    harnack_ball_unit hUh hUnn hT0
  have hW0 : W 0 ≤ KT * U 0 := by
    dsimp [W, KT]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hUT0 (div_nonneg (by positivity) (by linarith))
  have hle_δ : KT * δ ≤ ε := by
    dsimp [δ]; rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  calc polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ h (fun _ ↦ T (z 0)) * σT (z 0)) r
      ≤ W 0 := hmean_W
    _ ≤ KT * U 0 := hW0
    _ ≤ KT * (‖h‖ ^ p + δ) := mul_le_mul_of_nonneg_left ht₀_lt.le hKT_nn
    _ = KT * ‖h‖ ^ p + KT * δ := mul_add _ _ _
    _ ≤ KT * ‖h‖ ^ p + ε := by linarith

private theorem norm_rpow_eq_integral_circleChar_of_continuousOn {p : ℝ} [Fact (0 < p)]
    (h : PolydiscHardy p 1) {F : ℂ → ℂ} (hFc : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hFeq : ∀ z ∈ unitPolydisc 1, h z = F (z 0)) :
    ‖h‖ ^ p = ∫ θ : AddCircle (1 : ℝ), ‖F (circleChar θ)‖ ^ p ∂unitCircleMeasure := by
  rw [← integral_norm_radialBoundaryValue_rpow_eq_norm_rpow h,
    integral_polydiscTorusMeasure_one]
  have hGc : ContinuousOn (fun z : Fin 1 → ℂ ↦ F (z 0))
      (Set.univ.pi fun _ : Fin 1 ↦ closedBall (0 : ℂ) 1) :=
    hFc.comp (continuous_apply 0).continuousOn fun z hz ↦ mem_univ_pi.mp hz 0
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [hasRadialLimit_of_continuousOn_closedBall h hGc hFeq (fun _ ↦ θ),
    torusPoint_apply]

private theorem measurable_norm_radDil_one {p : ℝ} (g : PolydiscHardy p 1) (s : ℝ) :
    Measurable (fun w : ℂ ↦ ENNReal.ofReal (‖g (fun _ ↦ (s : ℂ) * w)‖ ^ p)) :=
  ENNReal.measurable_ofReal.comp
    ((((measurable_of_isOpen fun V hV ↦ by
      have h1 := (g.continuousOn.isOpen_inter_preimage (isOpen_unitPolydisc 1) hV).measurableSet
      by_cases h0 : (0 : ℂ) ∈ V
      · rw [show g ⁻¹' V = (unitPolydisc 1)ᶜ ∪ (unitPolydisc 1 ∩ g ⁻¹' V) by
          ext x; by_cases hx : x ∈ unitPolydisc 1 <;> simp [hx, g.eq_zero_of_notMem, h0]]
        exact (isOpen_unitPolydisc 1).measurableSet.compl.union h1
      · rw [show g ⁻¹' V = unitPolydisc 1 ∩ g ⁻¹' V by
          ext x; simp only [mem_preimage, mem_inter_iff]
          exact ⟨fun hxV ↦ ⟨by by_contra hx; exact h0 (g.eq_zero_of_notMem hx ▸ hxV), hxV⟩,
            And.right⟩]
        exact h1).comp (continuous_pi fun _ ↦
          continuous_const.mul continuous_id).measurable).norm).pow_const p)

private theorem integral_circleChar_comp_moebius_eq {p : ℝ} (hp : 0 < p)
    {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    {σT : ℂ → ℂ} (hσTc : ContinuousOn σT (closedBall (0 : ℂ) 1))
    (hσTn : ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖σT w‖ ^ p = ‖deriv (fun ζ ↦ u * ((ζ - a) / (1 - starRingEnd ℂ a * ζ))) w‖)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hmF : Measurable (fun w : ℂ ↦ ENNReal.ofReal (‖F w‖ ^ p))) :
    ∫ θ : AddCircle (1 : ℝ),
        ‖F (u * ((circleChar θ - a) / (1 - starRingEnd ℂ a * circleChar θ))) *
          σT (circleChar θ)‖ ^ p ∂unitCircleMeasure =
      ∫ θ : AddCircle (1 : ℝ), ‖F (circleChar θ)‖ ^ p ∂unitCircleMeasure := by
  obtain ⟨-, hTc, -, hTm, -, -, -⟩ := moebius_props hu ha
  have hcc_in : ∀ θ : AddCircle (1 : ℝ), circleChar θ ∈ closedBall (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_closedBall_zero_iff, norm_circleChar]
  have hFPc : ContinuousOn
      (fun w : ℂ ↦ F (u * ((w - a) / (1 - starRingEnd ℂ a * w))) * σT w)
      (closedBall (0 : ℂ) 1) :=
    (hFc.comp hTc hTm).mul hσTc
  have h1_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖F (u * ((circleChar θ - a) / (1 - starRingEnd ℂ a * circleChar θ))) *
        σT (circleChar θ)‖ ^ p) unitCircleMeasure :=
    (((hFPc.comp_continuous continuous_circleChar hcc_in).norm).rpow_const
      fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖F (circleChar θ)‖ ^ p)
      unitCircleMeasure :=
    (((hFc.comp_continuous continuous_circleChar hcc_in).norm).rpow_const
      fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlint := lintegral_unitDiscAutomorphism_circleChar hu ha hmF
  have heq_lint : ∫⁻ θ : AddCircle (1 : ℝ),
      ENNReal.ofReal (‖F (u * ((circleChar θ - a) / (1 - starRingEnd ℂ a * circleChar θ))) *
        σT (circleChar θ)‖ ^ p) ∂unitCircleMeasure =
    ∫⁻ θ : AddCircle (1 : ℝ),
      ENNReal.ofReal (‖F (circleChar θ)‖ ^ p) ∂unitCircleMeasure := by
    refine (lintegral_congr fun θ ↦ ?_).trans hlint
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      hσTn _ (hcc_in θ), mul_comm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hfin := congrArg ENNReal.toReal heq_lint
  rwa [← ofReal_integral_eq_lintegral_ofReal h1_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← ofReal_integral_eq_lintegral_ofReal h2_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)] at hfin

private theorem moebius_pullback_radDil_iso {p : ℝ} [Fact (0 < p)]
    (g : PolydiscHardy p 1) {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    {σT : ℂ → ℂ} (hσTc : ContinuousOn σT (closedBall (0 : ℂ) 1))
    (hσTn : ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖σT w‖ ^ p = ‖deriv (fun ζ ↦ u * ((ζ - a) / (1 - starRingEnd ℂ a * ζ))) w‖)
    {pull : PolydiscHardy p 1 → PolydiscHardy p 1}
    (hpull_apply : ∀ (h : PolydiscHardy p 1) (z : Fin 1 → ℂ), z ∈ unitPolydisc 1 →
      pull h z = h (fun _ ↦ u * ((z 0 - a) / (1 - starRingEnd ℂ a * z 0))) * σT (z 0))
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ‖pull (PolydiscHardy.radDil hs.1 hs.2 g)‖ ^ p =
      ‖PolydiscHardy.radDil hs.1 hs.2 g‖ ^ p := by
  have hp : 0 < p := Fact.out
  obtain ⟨-, hTc, hTb, hTm, -, -, -⟩ := moebius_props hu ha
  obtain ⟨gs, hgs_def⟩ : ∃ gs : PolydiscHardy p 1, gs = PolydiscHardy.radDil hs.1 hs.2 g :=
    ⟨_, rfl⟩
  rw [← hgs_def]
  obtain ⟨F, hF_def⟩ : ∃ F : ℂ → ℂ, F = fun w ↦ g (fun _ ↦ (s : ℂ) * w) := ⟨_, rfl⟩
  have hFc : ContinuousOn F (closedBall (0 : ℂ) 1) := by
    rw [hF_def]
    exact g.continuousOn.comp (continuous_pi fun _ ↦
      continuous_const.mul continuous_id).continuousOn fun w hw ↦
        mem_unitPolydisc_iff.mpr fun _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact (mul_le_of_le_one_right hs.1 (mem_closedBall_zero_iff.mp hw)).trans_lt hs.2
  have hGs_eq : ∀ z ∈ unitPolydisc 1, gs z = F (z 0) := fun z hz ↦ by
    rw [hgs_def, hF_def, PolydiscHardy.radDil_apply_of_mem hs.1 hs.2 g hz]
    exact congrArg g (funext fun i ↦ by fin_cases i; rfl)
  have hFPc : ContinuousOn
      (fun w : ℂ ↦ F (u * ((w - a) / (1 - starRingEnd ℂ a * w))) * σT w)
      (closedBall (0 : ℂ) 1) :=
    (hFc.comp hTc hTm).mul hσTc
  have hGP_eq : ∀ z ∈ unitPolydisc 1, pull gs z =
      F (u * ((z 0 - a) / (1 - starRingEnd ℂ a * z 0))) * σT (z 0) := fun z hz ↦ by
    rw [hpull_apply gs z hz,
      hGs_eq _ (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp
        (hTb.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))))]
  rw [norm_rpow_eq_integral_circleChar_of_continuousOn (pull gs) hFPc hGP_eq,
    norm_rpow_eq_integral_circleChar_of_continuousOn gs hFc hGs_eq]
  exact integral_circleChar_comp_moebius_eq hp hu ha hσTc hσTn hFc
    (by rw [hF_def]; exact measurable_norm_radDil_one g s)

/-- Isometric Möbius pullback on `PolydiscHardy p 1`: for any `g : PolydiscHardy p 1`,
disc automorphism `T(w) = u (w - a) / (1 - conj a * w)`, and holomorphic branch `sT` with
`‖sT w‖ ^ p = ‖deriv T w‖`, `z ↦ g (fun _ ↦ T (z 0)) * sT (z 0)` lies in `PolydiscHardy p 1`
with the exact same norm `‖g‖`. -/
theorem norm_polydiscHardy_comp_moebius_eq {p : ℝ} [Fact (0 < p)]
    (g : PolydiscHardy p 1) {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    {sT : ℂ → ℂ} (hsTd : DifferentiableOn ℂ sT (ball (0 : ℂ) 1))
    (hsTn : ∀ w ∈ ball (0 : ℂ) 1, ‖sT w‖ ^ p = ‖deriv (fun ζ ↦ u * ((ζ - a) /
      (1 - starRingEnd ℂ a * ζ))) w‖) :
    ∃ (hd : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦
          g (fun _ ↦ u * ((z 0 - a) / (1 - starRingEnd ℂ a * z 0))) * sT (z 0)) (unitPolydisc 1))
      (hb : SatisfiesPolydiscHardyBound p 1 (fun z : Fin 1 → ℂ ↦
          g (fun _ ↦ u * ((z 0 - a) / (1 - starRingEnd ℂ a * z 0))) * sT (z 0))),
      ‖PolydiscHardy.mkOfDifferentiableOn _ hd hb‖ = ‖g‖ := by
  have hp : 0 < p := Fact.out
  obtain ⟨T, hT_def⟩ : ∃ T : ℂ → ℂ, T = fun w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w)) :=
    ⟨_, rfl⟩
  obtain ⟨hTd, -, hTb, -, hdTc, -, hTbd⟩ := hT_def ▸ moebius_props hu ha
  have hdT_diff : DifferentiableOn ℂ (deriv T) (ball (0 : ℂ) 1) :=
    (hTd.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hdT_nz : ∀ w ∈ closedBall (0 : ℂ) 1, deriv T w ≠ 0 := fun w hw ↦
    norm_pos_iff.mp (lt_of_lt_of_le (div_pos (sub_pos.mpr ha) (by linarith [norm_nonneg a]))
      (hTbd w hw).1)
  obtain ⟨LT, hLTc, hLTd, hLTe⟩ := Complex.exists_log_closedBall hdTc hdT_diff hdT_nz
  obtain ⟨σT, hσTc, hσTd, hσTn⟩ : ∃ σT : ℂ → ℂ, ContinuousOn σT (closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ σT (ball (0 : ℂ) 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, ‖σT w‖ ^ p = ‖deriv T w‖) := by
    refine ⟨fun w ↦ Complex.exp ((1 / p : ℂ) * LT w),
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hLTc),
      fun w hw ↦ ((hLTd w hw).const_mul _).cexp, fun w hw ↦ ?_⟩
    have h1 : ‖Complex.exp (LT w)‖ = ‖deriv T w‖ := congrArg norm (hLTe w hw)
    rw [Complex.norm_exp,
      show (1 / (p : ℂ)) * LT w = (((1 / p : ℝ) : ℂ) * LT w) by push_cast; rfl,
      Complex.re_ofReal_mul, ← Real.exp_mul, show 1 / p * (LT w).re * p = (LT w).re by field_simp,
      ← Complex.norm_exp, h1]
  have hpulld : ∀ h : PolydiscHardy p 1,
      DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ h (fun _ ↦ T (z 0)) * σT (z 0)) (unitPolydisc 1) :=
    fun h ↦ (h.differentiableOn.comp
      (differentiableOn_pi.mpr fun _ ↦ hTd.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
      fun z hz ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp
        (hTb.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)))).mul
      (hσTd.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  obtain ⟨KT, _, hmean_le⟩ := moebius_pullback_mean_le ha hTd hTb hTbd hσTd hσTn
  have hpulld_b : ∀ h : PolydiscHardy p 1, SatisfiesPolydiscHardyBound p 1
      (fun z : Fin 1 → ℂ ↦ h (fun _ ↦ T (z 0)) * σT (z 0)) := fun h ↦ by
    rw [satisfiesPolydiscHardyBound_iff]; exact ⟨KT * ‖h‖ ^ p, hmean_le h⟩
  obtain ⟨pull, hpull_apply⟩ : ∃ pull : PolydiscHardy p 1 → PolydiscHardy p 1,
      ∀ (h : PolydiscHardy p 1) (z : Fin 1 → ℂ), z ∈ unitPolydisc 1 →
        pull h z = h (fun _ ↦ T (z 0)) * σT (z 0) :=
    ⟨fun h ↦ PolydiscHardy.mkOfDifferentiableOn _ (hpulld h) (hpulld_b h),
      fun h _ hz ↦ PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hpulld h) (hpulld_b h) hz⟩
  have _ : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  have hpull_norm_le : ∀ h : PolydiscHardy p 1, ‖pull h‖ ^ p ≤ KT * ‖h‖ ^ p := fun h ↦ by
    rw [PolydiscHardy.norm_rpow_eq_iSup (pull h)]
    refine ciSup_le fun r ↦ ?_
    have hcongr : polydiscRadialMean p (pull h) r.1 =
        polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ h (fun _ ↦ T (z 0)) * σT (z 0)) r.1 := by
      rw [polydiscRadialMean_def, polydiscRadialMean_def]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only; rw [hpull_apply h _ (polydiscRadialPoint_mem_unitPolydisc r.2 θ)])
    rw [hcongr]; exact hmean_le h r.1 r.2
  have hpull_sub : ∀ h₁ h₂ : PolydiscHardy p 1, pull h₁ - pull h₂ = pull (h₁ - h₂) :=
    fun h₁ h₂ ↦ PolydiscHardy.ext fun z hz ↦ by
      rw [PolydiscHardy.sub_apply, hpull_apply h₁ z hz, hpull_apply h₂ z hz,
        hpull_apply (h₁ - h₂) z hz, PolydiscHardy.sub_apply]
      ring
  have hrad_iso : ∀ (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1),
      ‖pull (PolydiscHardy.radDil hs.1 hs.2 g)‖ ^ p =
        ‖PolydiscHardy.radDil hs.1 hs.2 g‖ ^ p :=
    fun _ hs ↦ moebius_pullback_radDil_iso g hu ha hσTc
      (by rw [← hT_def]; exact hσTn) (fun h z hz ↦ by rw [hpull_apply h z hz, hT_def]) hs
  obtain ⟨u_g, hu_g_of_mem⟩ : ∃ u_g : ℝ → PolydiscHardy p 1,
      ∀ (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1), u_g s = PolydiscHardy.radDil hs.1 hs.2 g :=
    ⟨fun s ↦ if hs : s ∈ Ico (0 : ℝ) 1 then PolydiscHardy.radDil hs.1 hs.2 g else g,
      fun _ hs ↦ by simp [hs]⟩
  have hsub_lim : Tendsto (fun s : ℝ ↦ ‖g - u_g s‖ ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine (tendsto_integral_norm_sub_radialBoundaryValue_rpow g).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
    rw [hu_g_of_mem s hs,
      ← integral_norm_radialBoundaryValue_rpow_eq_norm_rpow (g - PolydiscHardy.radDil hs.1 hs.2 g)]
    refine integral_congr_ae ?_
    filter_upwards [ae_hasRadialLimit g] with θ htg
    have htd' : HasRadialLimit (PolydiscHardy.radDil hs.1 hs.2 g) θ
        (g (polydiscRadialPoint (fun _ ↦ s) θ)) := by
      have hcont_at : Tendsto (fun t : ℝ ↦ g (polydiscRadialPoint (fun _ ↦ s * t) θ))
          (𝓝[<] (1 : ℝ)) (𝓝 (g (polydiscRadialPoint (fun _ ↦ s) θ))) := by
        refine ((g.continuousOn.continuousAt ((isOpen_unitPolydisc 1).mem_nhds
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) θ))).tendsto.comp
          (tendsto_pi_nhds.mpr fun i ↦ ?_)).congr' (Eventually.of_forall fun _ ↦ rfl)
        have hc : Continuous fun t : ℝ ↦
            ((s : ℂ) * (t : ℂ)) * (AddCircle.toCircle (θ i) : ℂ) := by fun_prop
        simpa [polydiscRadialPoint_apply, Complex.ofReal_mul] using
          (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      refine hcont_at.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      rw [PolydiscHardy.radDil_apply_of_mem hs.1 hs.2 g
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) θ)]
      congr 1; ext i
      rw [polydiscRadialPoint_apply, polydiscRadialPoint_apply, Complex.ofReal_mul, mul_assoc]
    have hsub : HasRadialLimit (⇑(g - PolydiscHardy.radDil hs.1 hs.2 g)) θ
        (radialBoundaryValue g θ - g (polydiscRadialPoint (fun _ ↦ s) θ)) :=
      (htg.sub htd').congr' (Eventually.of_forall fun r ↦
        (PolydiscHardy.sub_apply g (PolydiscHardy.radDil hs.1 hs.2 g) _).symm)
    rw [hsub.radialBoundaryValue_eq, norm_sub_rev]
  have hpull_sub_lim : Tendsto (fun s : ℝ ↦ ‖pull g - pull (u_g s)‖ ^ p)
      (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    squeeze_zero (fun _ ↦ Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p)
      (fun s ↦ by rw [hpull_sub]; exact hpull_norm_le (g - u_g s))
      (show Tendsto (fun s : ℝ ↦ KT * ‖g - u_g s‖ ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) by
        simpa only [mul_zero] using hsub_lim.const_mul KT)
  have hlim1 := tendsto_norm_rpow_of_sub_rpow_tendsto_zero hpull_sub_lim
  have hlim2 := tendsto_norm_rpow_of_sub_rpow_tendsto_zero hsub_lim
  have heq_rpow : ‖pull g‖ ^ p = ‖g‖ ^ p :=
    tendsto_nhds_unique hlim1 (hlim2.congr' <| by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
      rw [hu_g_of_mem s hs, hrad_iso s hs])
  have hnorm_pull : ‖pull g‖ = ‖g‖ := by
    calc ‖pull g‖ = (‖pull g‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp.ne',
            Real.rpow_one]
      _ = (‖g‖ ^ p) ^ (1 / p) := by rw [heq_rpow]
      _ = ‖g‖ := by
          rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp.ne',
            Real.rpow_one]
  -- Transfer from `σT` to the arbitrary holomorphic branch `sT`:
  subst hT_def
  have hd_sT : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦
      g (fun _ ↦ u * ((z 0 - a) / (1 - starRingEnd ℂ a * z 0))) * sT (z 0)) (unitPolydisc 1) :=
    (g.differentiableOn.comp
      (differentiableOn_pi.mpr fun _ ↦ hTd.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
      fun z hz ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp
        (hTb.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)))).mul
      (hsTd.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  have hmod_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ‖g (fun _ ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))) * sT w‖ ^ p =
        ‖g (fun _ ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))) * σT w‖ ^ p := fun w hw ↦ by
    rw [norm_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hsTn w hw, hσTn w (ball_subset_closedBall hw)]
  have hb_sT : SatisfiesPolydiscHardyBound p 1
      (fun z : Fin 1 → ℂ ↦ g (fun _ ↦ u * ((z 0 - a) / (1 - starRingEnd ℂ a * z 0))) * sT (z 0)) :=
    (satisfiesPolydiscHardyBound_one_congr_norm_rpow hmod_eq).mpr (hpulld_b g)
  refine ⟨hd_sT, hb_sT, ?_⟩
  have hpull_g_eq : PolydiscHardy.mkOfDifferentiableOn _ (hpulld g) (hpulld_b g) = pull g :=
    PolydiscHardy.ext fun z hz ↦ by
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hpulld g) (hpulld_b g) hz,
        hpull_apply g z hz]
  rw [norm_mkOfDifferentiableOn_one_congr_norm_rpow hd_sT hb_sT (hpulld g) (hpulld_b g) hmod_eq,
    hpull_g_eq, hnorm_pull]

/-- Planar Smirnov class $E^p(\Omega)$ (`main.tex` lines 773–774, Duren §10.1 / Theorem 10.1):
holomorphic functions $f$ on $\Omega$ whose weighted conformal pullback
$w \mapsto f(\psi(w)) (\psi'(w))^{1/p}$ belongs to $H^p(\mathbf{U})$. -/
def MemDomainSmirnov (p : ℝ) (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧
    ∃ ψ s : ℂ → ℂ, DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ BijOn ψ (ball (0 : ℂ) 1) Ω ∧
      DifferentiableOn ℂ s (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖) ∧
      SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0)) * s (z 0))

theorem memDomainSmirnov_def (p : ℝ) (Ω : Set ℂ) (f : ℂ → ℂ) :
    MemDomainSmirnov p Ω f ↔ DifferentiableOn ℂ f Ω ∧
      ∃ ψ s : ℂ → ℂ, DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ BijOn ψ (ball (0 : ℂ) 1) Ω ∧
        DifferentiableOn ℂ s (ball (0 : ℂ) 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖) ∧
        SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0)) * s (z 0)) := by rfl

@[simp, grind =]
theorem memDomainSmirnov_iff {p : ℝ} {Ω : Set ℂ} {f : ℂ → ℂ} :
    MemDomainSmirnov p Ω f ↔ DifferentiableOn ℂ f Ω ∧
      ∃ ψ s : ℂ → ℂ, DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ BijOn ψ (ball (0 : ℂ) 1) Ω ∧
        DifferentiableOn ℂ s (ball (0 : ℂ) 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖) ∧
        SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0)) * s (z 0)) := by rfl

/-- Conformal invariance and isometric norm equality of Smirnov pullbacks across any two
conformal bijections $\psi_1, \psi_2 : \mathbf{U} \to \Omega$ (`0 < p`). -/
theorem smirnov_pullback_congr {p : ℝ} (hp : 0 < p) {Ω : Set ℂ} (_hΩ : IsOpen Ω)
    {f ψ₁ s₁ ψ₂ s₂ : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hψ₁d : DifferentiableOn ℂ ψ₁ (ball (0 : ℂ) 1)) (hψ₁b : BijOn ψ₁ (ball (0 : ℂ) 1) Ω)
    (hs₁d : DifferentiableOn ℂ s₁ (ball (0 : ℂ) 1))
    (hs₁n : ∀ w ∈ ball (0 : ℂ) 1, ‖s₁ w‖ ^ p = ‖deriv ψ₁ w‖)
    (hb₁ : SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ₁ (z 0)) * s₁ (z 0)))
    (hψ₂d : DifferentiableOn ℂ ψ₂ (ball (0 : ℂ) 1)) (hψ₂b : BijOn ψ₂ (ball (0 : ℂ) 1) Ω)
    (hs₂d : DifferentiableOn ℂ s₂ (ball (0 : ℂ) 1))
    (hs₂n : ∀ w ∈ ball (0 : ℂ) 1, ‖s₂ w‖ ^ p = ‖deriv ψ₂ w‖) :
    ∃ (hd₁ : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ₁ (z 0)) * s₁ (z 0)) (unitPolydisc 1))
      (hd₂ : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ₂ (z 0)) * s₂ (z 0)) (unitPolydisc 1))
      (hb₂ : SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ₂ (z 0)) * s₂ (z 0))),
      ‖PolydiscHardy.mkOfDifferentiableOn _ hd₂ hb₂‖ =
        ‖PolydiscHardy.mkOfDifferentiableOn _ hd₁ hb₁‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  have hd₁ : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ₁ (z 0)) * s₁ (z 0)) (unitPolydisc 1) :=
    (hf.comp (hψ₁d.comp (differentiable_apply 0).differentiableOn
      fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
      fun z hz ↦ hψ₁b.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))).mul
      (hs₁d.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  have hd₂ : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ₂ (z 0)) * s₂ (z 0)) (unitPolydisc 1) :=
    (hf.comp (hψ₂d.comp (differentiable_apply 0).differentiableOn
      fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
      fun z hz ↦ hψ₂b.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))).mul
      (hs₂d.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  let φ₁ : ℂ → ℂ := Function.invFunOn ψ₁ (ball (0 : ℂ) 1)
  let φ₂ : ℂ → ℂ := Function.invFunOn ψ₂ (ball (0 : ℂ) 1)
  have hφ₁d : DifferentiableOn ℂ φ₁ Ω := by
    have h := DifferentiableOn.invFunOn hψ₁d isOpen_ball hψ₁b.injOn; rwa [hψ₁b.image_eq] at h
  have hφ₂d : DifferentiableOn ℂ φ₂ Ω := by
    have h := DifferentiableOn.invFunOn hψ₂d isOpen_ball hψ₂b.injOn; rwa [hψ₂b.image_eq] at h
  have hφ₁b : BijOn φ₁ Ω (ball (0 : ℂ) 1) :=
    hψ₁b.symm ⟨hψ₁b.surjOn.rightInvOn_invFunOn, hψ₁b.injOn.leftInvOn_invFunOn⟩
  have hφ₂b : BijOn φ₂ Ω (ball (0 : ℂ) 1) :=
    hψ₂b.symm ⟨hψ₂b.surjOn.rightInvOn_invFunOn, hψ₂b.injOn.leftInvOn_invFunOn⟩
  obtain ⟨u₀, a₀, -, hTeq⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    (hφ₁d.comp hψ₂d hψ₂b.mapsTo) (hφ₂d.comp hψ₁d hψ₁b.mapsTo)
    (hφ₁b.mapsTo.comp hψ₂b.mapsTo) (hφ₂b.mapsTo.comp hψ₁b.mapsTo)
    (fun w hw ↦ by
      simp only [Function.comp_apply, φ₁, φ₂]
      rw [hψ₁b.surjOn.rightInvOn_invFunOn (hψ₂b.mapsTo hw),
        hψ₂b.injOn.leftInvOn_invFunOn hw])
    (fun w hw ↦ by
      simp only [Function.comp_apply, φ₁, φ₂]
      rw [hψ₂b.surjOn.rightInvOn_invFunOn (hψ₁b.mapsTo hw),
        hψ₁b.injOn.leftInvOn_invFunOn hw])
  let u : ℂ := u₀; let a : ℂ := a₀
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  have ha : ‖a‖ < 1 := a₀.norm_lt_one
  let T : ℂ → ℂ := fun w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))
  have hT_on : ∀ w ∈ ball (0 : ℂ) 1, φ₁ (ψ₂ w) = T w := fun w hw ↦ by
    have h := hTeq (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h; exact h
  have hψ₂_eq : ∀ w ∈ ball (0 : ℂ) 1, ψ₂ w = ψ₁ (T w) := fun w hw ↦ by
    rw [← hT_on w hw, hψ₁b.surjOn.rightInvOn_invFunOn (hψ₂b.mapsTo hw)]
  obtain ⟨hTd, -, hTb, -, -, -, _⟩ := moebius_props hu ha
  obtain ⟨sT, hsTd, -, hsTn⟩ := exists_holomorphic_rpow_deriv_on_ball hp hTd hTb
  let g₁ : PolydiscHardy p 1 := PolydiscHardy.mkOfDifferentiableOn _ hd₁ hb₁
  obtain ⟨hd_m, hb_m, hnorm_m⟩ := norm_polydiscHardy_comp_moebius_eq g₁ hu ha hsTd hsTn
  have hmod_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ‖f (ψ₂ w) * s₂ w‖ ^ p = ‖g₁ (fun _ ↦ T w) * sT w‖ ^ p := fun w hw ↦ by
    have hTw : T w ∈ ball (0 : ℂ) 1 := hTb.mapsTo hw
    have hg₁_val : g₁ (fun _ ↦ T w) = f (ψ₁ (T w)) * s₁ (T w) :=
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
        (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hTw)
    have hder_ψ₂ : deriv ψ₂ w = deriv ψ₁ (T w) * deriv T w := by
      have hc := ((hψ₁d.differentiableAt (isOpen_ball.mem_nhds hTw)).hasDerivAt.comp w
        (hTd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ; exact hψ₂_eq ζ hζ)
      exact hc.deriv
    rw [hg₁_val, hψ₂_eq w hw, norm_mul, norm_mul, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.mul_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      hs₂n w hw, hs₁n (T w) hTw, hsTn w hw, hder_ψ₂, norm_mul, mul_assoc]
  have hb₂ : SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ₂ (z 0)) * s₂ (z 0)) :=
    (satisfiesPolydiscHardyBound_one_congr_norm_rpow hmod_eq).mpr hb_m
  refine ⟨hd₁, hd₂, hb₂, ?_⟩
  rw [norm_mkOfDifferentiableOn_one_congr_norm_rpow hd₂ hb₂ hd_m hb_m hmod_eq, hnorm_m]

/-- Characterization of `MemDomainSmirnov p Ω f` via any single conformal bijection
$\psi : \mathbf{U} \to \Omega$ and derivative root `s`. -/
theorem memDomainSmirnov_iff_satisfiesPolydiscHardyBound {p : ℝ} (hp : 0 < p)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {f ψ s : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hψd : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψb : BijOn ψ (ball (0 : ℂ) 1) Ω)
    (hsd : DifferentiableOn ℂ s (ball (0 : ℂ) 1))
    (hsn : ∀ w ∈ ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖) :
    MemDomainSmirnov p Ω f ↔
      SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0)) * s (z 0)) := by
  refine ⟨fun ⟨_, ψ₁, s₁, hψ₁d, hψ₁b, hs₁d, hs₁n, hb₁⟩ ↦ ?_,
    fun hb ↦ ⟨hf, ψ, s, hψd, hψb, hsd, hsn, hb⟩⟩
  obtain ⟨_, _, hb₂, _⟩ := smirnov_pullback_congr hp hΩ hf hψ₁d hψ₁b hs₁d hs₁n hb₁ hψd hψb hsd hsn
  exact hb₂

/-- Conformal-invariant Smirnov norm $\|f\|_{E^p(\Omega)}$ (`main.tex` lines 780–785, Duren §10.1),
defined via `sInf` over all conformal bijections $\psi : \mathbf{U} \to \Omega$. -/
def domainSmirnovNorm (p : ℝ) (Ω : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  (sInf {t : ℝ | ∃ (ψ s : ℂ → ℂ)
    (hd : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ (z 0)) * s (z 0)) (unitPolydisc 1))
    (hb : SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0)) * s (z 0))),
    DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ BijOn ψ (ball (0 : ℂ) 1) Ω ∧
    DifferentiableOn ℂ s (ball (0 : ℂ) 1) ∧
    (∀ w ∈ ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖) ∧
    ‖PolydiscHardy.mkOfDifferentiableOn _ hd hb‖ ^ p = t}) ^ (1 / p)

theorem domainSmirnovNorm_def (p : ℝ) (Ω : Set ℂ) (f : ℂ → ℂ) :
    domainSmirnovNorm p Ω f =
      (sInf {t : ℝ | ∃ (ψ s : ℂ → ℂ)
        (hd : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ (z 0)) * s (z 0)) (unitPolydisc 1))
        (hb : SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0)) * s (z 0))),
        DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ BijOn ψ (ball (0 : ℂ) 1) Ω ∧
        DifferentiableOn ℂ s (ball (0 : ℂ) 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖) ∧
        ‖PolydiscHardy.mkOfDifferentiableOn _ hd hb‖ ^ p = t}) ^ (1 / p) := by rfl

/-- For every conformal bijection $\psi : \mathbf{U} \to \Omega$ and holomorphic `1/p`-power `s`
of $\psi'$, `domainSmirnovNorm p Ω f` equals the $H^p(\mathbf{U})$ norm of `(f ∘ ψ) * s`
(completely independent of $\psi$ and the basepoint $\psi(0)$). -/
theorem domainSmirnovNorm_eq_polydiscHardy_norm {p : ℝ} [Fact (0 < p)]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {f ψ s : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hψd : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψb : BijOn ψ (ball (0 : ℂ) 1) Ω)
    (hsd : DifferentiableOn ℂ s (ball (0 : ℂ) 1))
    (hsn : ∀ w ∈ ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖)
    (hd : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ (z 0)) * s (z 0)) (unitPolydisc 1))
    (hb : SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ (z 0)) * s (z 0))) :
    domainSmirnovNorm p Ω f = ‖PolydiscHardy.mkOfDifferentiableOn _ hd hb‖ := by
  have hp : 0 < p := Fact.out
  let g := PolydiscHardy.mkOfDifferentiableOn _ hd hb
  let S : Set ℝ := {t : ℝ | ∃ (ψ' s' : ℂ → ℂ)
    (hd' : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ' (z 0)) * s' (z 0)) (unitPolydisc 1))
    (hb' : SatisfiesPolydiscHardyBound p 1 (fun z ↦ f (ψ' (z 0)) * s' (z 0))),
    DifferentiableOn ℂ ψ' (ball (0 : ℂ) 1) ∧ BijOn ψ' (ball (0 : ℂ) 1) Ω ∧
    DifferentiableOn ℂ s' (ball (0 : ℂ) 1) ∧
    (∀ w ∈ ball (0 : ℂ) 1, ‖s' w‖ ^ p = ‖deriv ψ' w‖) ∧
    ‖PolydiscHardy.mkOfDifferentiableOn _ hd' hb'‖ ^ p = t}
  have hmem : ‖g‖ ^ p ∈ S := ⟨ψ, s, hd, hb, hψd, hψb, hsd, hsn, rfl⟩
  have hall : ∀ t ∈ S, t = ‖g‖ ^ p := by
    rintro _ ⟨ψ', s', hd', hb', hψ'd, hψ'b, hs'd, hs'n, rfl⟩
    obtain ⟨hd₀, hd₁, hb₁, hnorm⟩ :=
      smirnov_pullback_congr hp hΩ hf hψd hψb hsd hsn hb hψ'd hψ'b hs'd hs'n
    have heq1 : PolydiscHardy.mkOfDifferentiableOn _ hd' hb' =
        PolydiscHardy.mkOfDifferentiableOn _ hd₁ hb₁ :=
      PolydiscHardy.ext fun z hz ↦ by
        simp only [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz]
    have heq0 : PolydiscHardy.mkOfDifferentiableOn _ hd₀ hb = g :=
      PolydiscHardy.ext fun z hz ↦ by
        simp only [g, PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz]
    rw [heq1, hnorm, heq0]
  have hinf : sInf S = ‖g‖ ^ p :=
    le_antisymm (csInf_le ⟨‖g‖ ^ p, fun t ht ↦ (hall t ht).ge⟩ hmem)
      (le_csInf ⟨_, hmem⟩ fun t ht ↦ (hall t ht).ge)
  rw [domainSmirnovNorm_def, show _ = sInf S from rfl, hinf,
    ← Real.rpow_mul (PolydiscHardy.norm_nonneg g), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Boundary trace of $f$ on $\partial D$ along conformal radii of `M : WarschawskiRiemannMap D`. -/
def warschawskiBoundaryValue {D : Set ℂ} (M : WarschawskiRiemannMap D) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f (M.map ((r : ℂ) * M.invMap z)))

theorem warschawskiBoundaryValue_def {D : Set ℂ} (M : WarschawskiRiemannMap D) (f : ℂ → ℂ)
    (z : ℂ) : warschawskiBoundaryValue M f z =
      limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f (M.map ((r : ℂ) * M.invMap z))) := by rfl

/-- Boundary arc-length integral representation of $\|f\|_{E^p(D)}^p$ on any domain $D$ carrying
a `WarschawskiRiemannMap` (`main.tex` lines 783–787). -/
theorem integral_warschawskiBoundaryMeasure_norm_rpow_eq {p : ℝ} [Fact (0 < p)]
    {D : Set ℂ} (hD : IsOpen D) (M : WarschawskiRiemannMap D) {f : ℂ → ℂ}
    (hf : MemDomainSmirnov p D f) :
    ∫ z, ‖warschawskiBoundaryValue M f z‖ ^ p ∂warschawskiBoundaryMeasure M =
      domainSmirnovNorm p D f ^ p := by
  have hp : 0 < p := Fact.out
  have hsn : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p) w‖ ^ p = ‖deriv M.map w‖ := fun w hw ↦ by
    rw [M.norm_derivRpow_rpow hp (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
  have hb := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp hD hf.1
    M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p)) hsn).mp hf
  have hd : DifferentiableOn ℂ
      (fun z : Fin 1 → ℂ ↦ f (M.map (z 0)) * M.derivRpow (1 / p) (z 0)) (unitPolydisc 1) :=
    (hf.1.comp (M.differentiableOn_map.comp (differentiable_apply 0).differentiableOn
      fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
      fun z hz ↦ M.bijOn_ball.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))).mul
      ((M.differentiableOn_derivRpow (1 / p)).comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  let g : PolydiscHardy p 1 := PolydiscHardy.mkOfDifferentiableOn _ hd hb
  rw [domainSmirnovNorm_eq_polydiscHardy_norm hD hf.1 M.differentiableOn_map M.bijOn_ball
      (M.differentiableOn_derivRpow (1 / p)) hsn hd hb,
    ← integral_norm_radialBoundaryValue_rpow_eq_norm_rpow g,
    integral_polydiscTorusMeasure_one]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  have hae_lim : ∀ᵐ θ ∂unitCircleMeasure,
      HasRadialLimit g (fun _ ↦ θ) (radialBoundaryValue g (fun _ ↦ θ)) :=
    (hmp.symm.quasiMeasurePreserving.ae (ae_hasRadialLimit g)).mono fun θ hθ ↦ by
      change HasRadialLimit g ((MeasurableEquiv.funUnique _ _).symm θ)
        (radialBoundaryValue g ((MeasurableEquiv.funUnique _ _).symm θ)) at hθ
      have hfu : (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ))).symm θ = fun _ ↦ θ := by
        ext i; fin_cases i; rfl
      rwa [hfu] at hθ
  have hae_bdy : ∀ᵐ θ ∂unitCircleMeasure,
      ‖warschawskiBoundaryValue M f (M.map (circleChar θ))‖ ^ p *
        ‖M.derivExt (circleChar θ)‖ = ‖radialBoundaryValue g (fun _ ↦ θ)‖ ^ p := by
    filter_upwards [hae_lim] with θ hθ
    have hcc_cl : circleChar θ ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_circleChar]
    have hs_lim : Tendsto (fun r : ℝ ↦ M.derivRpow (1 / p) ((r : ℂ) * circleChar θ))
        (𝓝[<] (1 : ℝ)) (𝓝 (M.derivRpow (1 / p) (circleChar θ))) := by
      have hc : ContinuousOn (fun r : ℝ ↦ M.derivRpow (1 / p) ((r : ℂ) * circleChar θ))
          (Icc 0 1) :=
        (M.continuousOn_derivRpow (1 / p)).comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn fun r hr ↦ by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_circleChar, mul_one]; exact hr.2
      simpa only [Function.comp_def, id_eq, Complex.ofReal_one, one_mul] using
        (hc.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
            Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self⟩)
    have hf_lim : Tendsto (fun r : ℝ ↦ f (M.map ((r : ℂ) * circleChar θ)))
        (𝓝[<] (1 : ℝ))
        (𝓝 (radialBoundaryValue g (fun _ ↦ θ) / M.derivRpow (1 / p) (circleChar θ))) := by
      refine (hθ.div hs_lim (M.derivRpow_ne_zero (1 / p) _)).congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      dsimp only [Pi.div_apply, g]
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) (fun _ ↦ θ)),
        polydiscRadialPoint_apply, ← PolydiscHardyCore.circleChar_def,
        mul_div_cancel_right₀ _ (M.derivRpow_ne_zero (1 / p) _)]
    have hval : warschawskiBoundaryValue M f (M.map (circleChar θ)) =
        radialBoundaryValue g (fun _ ↦ θ) / M.derivRpow (1 / p) (circleChar θ) := by
      rw [warschawskiBoundaryValue_def, M.leftInvOn_invMap hcc_cl]
      exact hf_lim.limUnder_eq
    rw [hval, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
      M.norm_derivRpow_rpow hp hcc_cl,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (M.derivExt_ne_zero hcc_cl))]
  have hemb : MeasurableEmbedding (fun θ : AddCircle (1 : ℝ) ↦ M.map (circleChar θ)) := by
    have hc : Continuous (fun θ : AddCircle (1 : ℝ) ↦ M.map (circleChar θ)) :=
      M.continuousOn_map.comp_continuous continuous_circleChar fun _ ↦ by
        rw [mem_closedBall_zero_iff, norm_circleChar]
    have hinj : Function.Injective (fun θ : AddCircle (1 : ℝ) ↦ M.map (circleChar θ)) :=
      fun θ₁ θ₂ h ↦ AddCircle.injective_toCircle one_ne_zero <| Subtype.ext <| by
        rw [← circleChar_eq_toCircle, ← circleChar_eq_toCircle]
        exact M.injOn_closedBall (by rw [mem_closedBall_zero_iff, norm_circleChar])
          (by rw [mem_closedBall_zero_iff, norm_circleChar]) h
    exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc hinj
      fun s hs ↦ (hs.isCompact.image hc).isClosed).measurableEmbedding
  rw [warschawskiBoundaryMeasure_def, hemb.integral_map]
  let wNN : AddCircle (1 : ℝ) → ℝ≥0 := fun θ ↦ ‖M.derivExt (circleChar θ)‖₊
  have hw_meas : Measurable wNN :=
    ((M.continuousOn_derivExt.comp_continuous continuous_circleChar fun _ ↦ by
      rw [mem_closedBall_zero_iff, norm_circleChar]).nnNorm).measurable
  have hcoe : (fun θ : AddCircle (1 : ℝ) ↦ ‖M.derivExt (circleChar θ)‖ₑ) =
      fun θ ↦ (wNN θ : ℝ≥0∞) := rfl
  rw [hcoe, integral_withDensity_eq_integral_smul hw_meas]
  refine integral_congr_ae (hae_bdy.mono fun θ hθ ↦ ?_)
  dsimp only [wNN]; rw [NNReal.smul_def, smul_eq_mul, coe_nnNorm, mul_comm, hθ]

end PlanarSmirnov

/-! ### Section 2: Duren Theorem 10.2, Warschawski Equivalence, and Source Discrepancy
Counterexamples -/

section DurenAndErrata

/-- Sufficiency and two-sided norm equivalence in Duren's Theorem 10.2 (`main.tex:775-781`):
if a conformal bijection $\psi : \mathbf{U} \to \Omega$ satisfies $0 < c \le |\psi'| \le C$ on
$\mathbf{U}$, then $H^p(\Omega) = E^p(\Omega)$ for all $p > 0$, with sharp two-sided norm bounds
$c^{1/p} \|f\|_{H^p(\Omega), \psi(0)} \le \|f\|_{E^p(\Omega)} \le
C^{1/p} \|f\|_{H^p(\Omega), \psi(0)}$. -/
theorem memDomainHarmonicHardy_iff_memDomainSmirnov_of_deriv_bounds {p : ℝ} (hp : 0 < p)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℂ}
    (hψd : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψb : BijOn ψ (ball (0 : ℂ) 1) Ω)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbd : ∀ w ∈ ball (0 : ℂ) 1, c ≤ ‖deriv ψ w‖ ∧ ‖deriv ψ w‖ ≤ C) :
    (∀ f : ℂ → ℂ, MemDomainHarmonicHardy p Ω f ↔ MemDomainSmirnov p Ω f) ∧
    (∀ f : ℂ → ℂ, MemDomainHarmonicHardy p Ω f →
      c ^ (1 / p) * domainHarmonicHardyNorm p Ω (ψ 0) f ≤ domainSmirnovNorm p Ω f ∧
        domainSmirnovNorm p Ω f ≤ C ^ (1 / p) * domainHarmonicHardyNorm p Ω (ψ 0) f) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  obtain ⟨s, hsd, -, hsn⟩ := exists_holomorphic_rpow_deriv_on_ball hp hψd hψb
  have hmean_bounds : ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      ∀ (r : Fin 1 → ℝ), (∀ i, r i ∈ Ico (0 : ℝ) 1) →
      c * polydiscRadialMean p (fun z ↦ f (ψ (z 0))) r ≤
        polydiscRadialMean p (fun z ↦ f (ψ (z 0)) * s (z 0)) r ∧
      polydiscRadialMean p (fun z ↦ f (ψ (z 0)) * s (z 0)) r ≤
        C * polydiscRadialMean p (fun z ↦ f (ψ (z 0))) r := fun f hf r hr ↦ by
    have hf_cont : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖f (ψ (polydiscRadialPoint r θ 0))‖ ^ p) :=
      (((hf.comp hψd hψb.mapsTo).continuousOn.comp_continuous
        ((continuous_apply 0).comp (continuous_polydiscRadialPoint r)) fun θ ↦
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp
            (polydiscRadialPoint_mem_unitPolydisc hr θ) 0)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have hfs_cont : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖f (ψ (polydiscRadialPoint r θ 0)) * s (polydiscRadialPoint r θ 0)‖ ^ p) :=
      ((((hf.comp hψd hψb.mapsTo).mul hsd).continuousOn.comp_continuous
        ((continuous_apply 0).comp (continuous_polydiscRadialPoint r)) fun θ ↦
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp
            (polydiscRadialPoint_mem_unitPolydisc hr θ) 0)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have hf_int : Integrable _ (polydiscTorusMeasure 1) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfs_int : Integrable _ (polydiscTorusMeasure 1) :=
      hfs_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [polydiscRadialMean_def, ← integral_const_mul]
    exact ⟨integral_mono (hf_int.const_mul c) hfs_int fun θ ↦ by
        dsimp only
        have hw : polydiscRadialPoint r θ 0 ∈ ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp
            (polydiscRadialPoint_mem_unitPolydisc hr θ) 0)
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hsn _ hw, mul_comm]
        exact mul_le_mul_of_nonneg_left (hbd _ hw).1 (Real.rpow_nonneg (norm_nonneg (f _)) p),
      integral_mono hfs_int (hf_int.const_mul C) fun θ ↦ by
        dsimp only
        have hw : polydiscRadialPoint r θ 0 ∈ ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp
            (polydiscRadialPoint_mem_unitPolydisc hr θ) 0)
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hsn _ hw, mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd _ hw).2 (Real.rpow_nonneg (norm_nonneg (f _)) p)⟩
  have hiff : ∀ f : ℂ → ℂ, MemDomainHarmonicHardy p Ω f ↔ MemDomainSmirnov p Ω f := fun f ↦ by
    by_cases hf : DifferentiableOn ℂ f Ω
    · rw [memDomainHarmonicHardy_iff_satisfiesPolydiscHardyBound hp hΩ hf hψd hψb,
        memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp hΩ hf hψd hψb hsd hsn,
        satisfiesPolydiscHardyBound_iff, satisfiesPolydiscHardyBound_iff]
      exact ⟨fun ⟨M, hM⟩ ↦ ⟨C * M, fun r hr ↦
          (hmean_bounds f hf r hr).2.trans (mul_le_mul_of_nonneg_left (hM r hr) hC.le)⟩,
        fun ⟨M, hM⟩ ↦ ⟨c⁻¹ * M, fun r hr ↦ by
          have h1 := (hmean_bounds f hf r hr).1.trans (hM r hr)
          rwa [← le_inv_mul_iff₀ hc] at h1⟩⟩
    · exact ⟨fun h ↦ False.elim (hf (memDomainHarmonicHardy_iff.mp h).1),
        fun h ↦ False.elim (hf (memDomainSmirnov_iff.mp h).1)⟩
  refine ⟨hiff, fun f hfH ↦ ?_⟩
  have hf : DifferentiableOn ℂ f Ω := (memDomainHarmonicHardy_iff.mp hfH).1
  have hbH := (memDomainHarmonicHardy_iff_satisfiesPolydiscHardyBound hp hΩ hf hψd hψb).mp hfH
  have hbS := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp hΩ hf hψd hψb hsd hsn).mp
    ((hiff f).mp hfH)
  have hdH : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ (z 0))) (unitPolydisc 1) :=
    hf.comp (hψd.comp (differentiable_apply 0).differentiableOn
      fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
      fun z hz ↦ hψb.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  have hdS : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (ψ (z 0)) * s (z 0)) (unitPolydisc 1) :=
    hdH.mul (hsd.comp (differentiable_apply 0).differentiableOn
      fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  rw [domainHarmonicHardyNorm_eq_polydiscHardy_norm hΩ hf hψd hψb hdH hbH,
    domainSmirnovNorm_eq_polydiscHardy_norm hΩ hf hψd hψb hsd hsn hdS hbS]
  let gH := PolydiscHardy.mkOfDifferentiableOn _ hdH hbH
  let gS := PolydiscHardy.mkOfDifferentiableOn _ hdS hbS
  have h1 : ∀ (g : (Fin 1 → ℂ) → ℂ) (hd : DifferentiableOn ℂ g (unitPolydisc 1))
      (hb : SatisfiesPolydiscHardyBound p 1 g)
      (r : {r : Fin 1 → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1}),
      polydiscRadialMean p (PolydiscHardy.mkOfDifferentiableOn (p := p) g hd hb) r.1 =
        polydiscRadialMean p g r.1 := fun g hd hb r ↦ by
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (p := p) hd hb
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ)])
  have _ : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  have hlo_rpow : c * ‖gH‖ ^ p ≤ ‖gS‖ ^ p := by
    have hsup : ⨆ r : {r : Fin 1 → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1},
        polydiscRadialMean p gH r.1 ≤ c⁻¹ * ‖gS‖ ^ p := ciSup_le fun r ↦ by
      rw [le_inv_mul_iff₀ hc, h1 _ hdH hbH r]
      exact (hmean_bounds f hf r.1 r.2).1.trans
        ((h1 _ hdS hbS r).symm.trans_le (gS.polydiscRadialMean_le_norm_rpow r.2))
    rw [← PolydiscHardy.norm_rpow_eq_iSup gH] at hsup
    rwa [← le_inv_mul_iff₀ hc]
  have hhi_rpow : ‖gS‖ ^ p ≤ C * ‖gH‖ ^ p := by
    rw [PolydiscHardy.norm_rpow_eq_iSup gS]
    refine ciSup_le fun r ↦ ?_
    rw [h1 _ hdS hbS r]
    exact (hmean_bounds f hf r.1 r.2).2.trans (mul_le_mul_of_nonneg_left
      ((h1 _ hdH hbH r).symm.trans_le (gH.polydiscRadialMean_le_norm_rpow r.2)) hC.le)
  constructor
  · calc c ^ (1 / p) * ‖gH‖
        = (c * ‖gH‖ ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg (PolydiscHardy.norm_nonneg gH) p),
            ← Real.rpow_mul (PolydiscHardy.norm_nonneg gH), mul_one_div_cancel hp.ne',
            Real.rpow_one]
      _ ≤ (‖gS‖ ^ p) ^ (1 / p) := Real.rpow_le_rpow
          (mul_nonneg hc.le (Real.rpow_nonneg (PolydiscHardy.norm_nonneg gH) p))
          hlo_rpow (one_div_nonneg.mpr hp.le)
      _ = ‖gS‖ := by
          rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg gS), mul_one_div_cancel hp.ne',
            Real.rpow_one]
  · calc ‖gS‖ = (‖gS‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg gS), mul_one_div_cancel hp.ne',
            Real.rpow_one]
      _ ≤ (C * ‖gH‖ ^ p) ^ (1 / p) := Real.rpow_le_rpow
          (Real.rpow_nonneg (PolydiscHardy.norm_nonneg gS) p) hhi_rpow (one_div_nonneg.mpr hp.le)
      _ = C ^ (1 / p) * ‖gH‖ := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg (PolydiscHardy.norm_nonneg gH) p),
            ← Real.rpow_mul (PolydiscHardy.norm_nonneg gH), mul_one_div_cancel hp.ne',
            Real.rpow_one]

/-- Warschawski corollary (`main.tex:777-778`): on any $C^{1,\alpha}$ Jordan domain $D$
(`0 < α < 1`), $H^p(D)$ and $E^p(D)$ coincide as sets of holomorphic functions with equivalent
norms for every `p > 0`. -/
theorem memDomainHarmonicHardy_iff_memDomainSmirnov_of_ckHolder {p α : ℝ} (hp : 0 < p)
    (hα0 : 0 < α) (hα1 : α < 1) {D : Set ℂ} (hD : Complex.IsCkHolderJordanDomain 1 α D) :
    (∀ f : ℂ → ℂ, MemDomainHarmonicHardy p D f ↔ MemDomainSmirnov p D f) ∧
    ∃ z₀ ∈ D, ∃ c > 0, ∃ C > 0, ∀ f : ℂ → ℂ, MemDomainHarmonicHardy p D f →
      c * domainHarmonicHardyNorm p D z₀ f ≤ domainSmirnovNorm p D f ∧
        domainSmirnovNorm p D f ≤ C * domainHarmonicHardyNorm p D z₀ f := by
  let M := warschawskiRiemannMapOfCkHolder hα0 hα1 hD
  obtain ⟨c, hc, C, hC, hbd_ext⟩ := M.exists_derivExt_bounds
  have hbd : ∀ w ∈ ball (0 : ℂ) 1, c ≤ ‖deriv M.map w‖ ∧ ‖deriv M.map w‖ ≤ C := fun w hw ↦ by
    rw [← M.derivExt_eq_deriv w hw]; exact hbd_ext w (ball_subset_closedBall hw)
  obtain ⟨hiff, hnorm⟩ := memDomainHarmonicHardy_iff_memDomainSmirnov_of_deriv_bounds hp
    hD.isJordanDomain.isOpen M.differentiableOn_map M.bijOn_ball hc hC hbd
  exact ⟨hiff, M.map 0, M.bijOn_ball.mapsTo (mem_ball_self zero_lt_one),
    c ^ (1 / p), Real.rpow_pos_of_pos hc _, C ^ (1 / p), Real.rpow_pos_of_pos hC _, hnorm⟩

/-- Univalent exponential map $\psi(w) = \exp(\pi w)$ on the unit disc (used to test the
converse direction of `main.tex:775-776`). -/
def expPiMap (w : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) * w)

/-- Bounded simply connected planar domain $\Omega = \exp(\pi \mathbf{U})$ whose boundary
touches itself along $(-e^\pi, -e^{-\pi})$ (`main.tex:775-776` counterexample carrier). -/
def expPiDomain : Set ℂ := expPiMap '' ball (0 : ℂ) 1

private lemma expPiMap_mem_slitPlane_and_log {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    expPiMap w ∈ Complex.slitPlane ∧ Complex.log (expPiMap w) = (Real.pi : ℂ) * w := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have him_abs : |w.im| < 1 := (Complex.abs_im_le_norm w).trans_lt hw1
  have him_lo : -Real.pi < ((Real.pi : ℂ) * w).im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    nlinarith [Real.pi_pos, (abs_lt.mp him_abs).1]
  have him_hi : ((Real.pi : ℂ) * w).im < Real.pi := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    nlinarith [Real.pi_pos, (abs_lt.mp him_abs).2]
  have hlog : Complex.log (expPiMap w) = (Real.pi : ℂ) * w :=
    Complex.log_exp him_lo him_hi.le
  refine ⟨?_, hlog⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra! hnot
  have hnz : expPiMap w ≠ 0 := Complex.exp_ne_zero _
  have hre_neg : (expPiMap w).re < 0 := lt_of_le_of_ne hnot.1 fun hr0 ↦
    hnz (Complex.ext hr0 hnot.2)
  have harg : (expPiMap w).arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_neg, hnot.2⟩
  have him_eq : (Complex.log (expPiMap w)).im = Real.pi := by rw [Complex.log_im, harg]
  linarith [hlog ▸ him_eq]

/-- Non-vacuity and Hardy–Smirnov coincidence on `expPiDomain`: `expPiDomain` is a nonempty
proper open planar domain conformally equivalent to `ball (0 : ℂ) 1` via `expPiMap`, and
`MemDomainHarmonicHardy p expPiDomain f ↔ MemDomainSmirnov p expPiDomain f` holds for all
`p > 0` and `f : ℂ → ℂ`. -/
theorem expPiDomain_nonvacuous :
    IsOpen expPiDomain ∧ expPiDomain.Nonempty ∧ expPiDomain ≠ univ ∧
    DifferentiableOn ℂ expPiMap (ball (0 : ℂ) 1) ∧ BijOn expPiMap (ball (0 : ℂ) 1) expPiDomain ∧
    ∀ p > 0, ∀ f : ℂ → ℂ, MemDomainHarmonicHardy p expPiDomain f ↔
      MemDomainSmirnov p expPiDomain f := by
  have hdiff : DifferentiableOn ℂ expPiMap (ball (0 : ℂ) 1) :=
    fun w _ ↦ ((differentiableAt_id.const_mul (Real.pi : ℂ)).cexp).differentiableWithinAt
  have hinj : InjOn expPiMap (ball (0 : ℂ) 1) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have hl₁ := (expPiMap_mem_slitPlane_and_log hw₁).2
    have hl₂ := (expPiMap_mem_slitPlane_and_log hw₂).2
    have hm : (Real.pi : ℂ) * w₁ = (Real.pi : ℂ) * w₂ := by rw [← hl₁, ← hl₂, heq]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hm
  have hbij : BijOn expPiMap (ball (0 : ℂ) 1) expPiDomain :=
    ⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩
  have heq_set : expPiDomain =
      {z : ℂ | z ∈ Complex.slitPlane ∧ Complex.log z / (Real.pi : ℂ) ∈ ball (0 : ℂ) 1} := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hsl, hlog⟩ := expPiMap_mem_slitPlane_and_log hw
      refine ⟨hsl, ?_⟩
      rwa [hlog, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    · rintro ⟨hsl, hw⟩
      refine ⟨Complex.log z / (Real.pi : ℂ), hw, ?_⟩
      dsimp [expPiMap]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        Complex.exp_log (Complex.slitPlane_ne_zero hsl)]
  have hslit_open : IsOpen Complex.slitPlane := by
    have hset : Complex.slitPlane = {z : ℂ | 0 < z.re ∨ z.im ≠ 0} :=
      Set.ext fun _ ↦ Complex.mem_slitPlane_iff
    rw [hset]
    exact (isOpen_lt continuous_const Complex.continuous_re).union
      (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hopen : IsOpen expPiDomain := by
    rw [heq_set, isOpen_iff_mem_nhds]
    rintro z ⟨hsl, hball⟩
    have hc : ContinuousAt (fun ζ : ℂ ↦ Complex.log ζ / (Real.pi : ℂ)) z :=
      (continuousAt_clog hsl).div_const _
    exact Filter.inter_mem (hslit_open.mem_nhds hsl)
      (hc.preimage_mem_nhds (isOpen_ball.mem_nhds hball))
  have hne : expPiDomain.Nonempty := ⟨expPiMap 0, 0, mem_ball_self zero_lt_one, rfl⟩
  have hne_univ : expPiDomain ≠ univ := fun hu ↦ by
    have hm : (-1 : ℂ) ∈ expPiDomain := hu ▸ mem_univ (-1)
    rw [heq_set] at hm
    have hsl := Complex.mem_slitPlane_iff.mp hm.1
    norm_num at hsl
  have hder_bd : ∀ w ∈ ball (0 : ℂ) 1,
      Real.pi * Real.exp (-Real.pi) ≤ ‖deriv expPiMap w‖ ∧
        ‖deriv expPiMap w‖ ≤ Real.pi * Real.exp Real.pi := fun w hw ↦ by
    have hd : HasDerivAt expPiMap ((Real.pi : ℂ) * Complex.exp ((Real.pi : ℂ) * w)) w := by
      have h1 := ((hasDerivAt_id w).const_mul (Real.pi : ℂ)).cexp
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp only [id_eq]; ring)
    rw [hd.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hw1 : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (mem_ball_zero_iff.mp hw).le
    obtain ⟨hlo, hhi⟩ := abs_le.mp hw1
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
        Real.pi_pos.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
        Real.pi_pos.le⟩
  refine ⟨hopen, hne, hne_univ, hdiff, hbij, fun p hp ↦ ?_⟩
  exact (memDomainHarmonicHardy_iff_memDomainSmirnov_of_deriv_bounds hp hopen hdiff hbij
    (by positivity) (by positivity) hder_bd).1

/-- **Counterexample to the "only if bi-Lipschitz" paraphrase (`main.tex:775-776`)**:
although $H^p(\Omega) = E^p(\Omega)$ holds for every $p > 0$ on $\Omega = \mathrm{expPiDomain}$,
no conformal bijection $\varphi : \Omega \to \mathbf{U}$ is Lipschitz on $\Omega$ (hence none is
bi-Lipschitz). -/
theorem not_lipschitz_conformal_expPiDomain {φ : ℂ → ℂ}
    (hφ : IsConformalDiskMap expPiDomain φ) :
    ¬ ∃ L > 0, ∀ z₁ ∈ expPiDomain, ∀ z₂ ∈ expPiDomain, ‖φ z₁ - φ z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  obtain ⟨hopen, -, -, hψd, hψb, -⟩ := expPiDomain_nonvacuous
  let ψinv := Function.invFunOn expPiMap (ball (0 : ℂ) 1)
  have hψinv_d : DifferentiableOn ℂ ψinv expPiDomain := by
    have h := DifferentiableOn.invFunOn hψd isOpen_ball hψb.injOn; rwa [hψb.image_eq] at h
  have hψinv_b : BijOn ψinv expPiDomain (ball (0 : ℂ) 1) :=
    hψb.symm ⟨hψb.surjOn.rightInvOn_invFunOn, hψb.injOn.leftInvOn_invFunOn⟩
  obtain ⟨hφd, hφb⟩ := isConformalDiskMap_iff.mp hφ
  let φinv := Function.invFunOn φ expPiDomain
  have hφinv_d := hφ.differentiableOn_invFunOn hopen
  have hφinv_b := hφ.bijOn_invFunOn
  obtain ⟨u₀, a₀, -, hTeq⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    (hφd.comp hψd hψb.mapsTo) (hψinv_d.comp hφinv_d hφinv_b.mapsTo)
    (hφb.mapsTo.comp hψb.mapsTo) (hψinv_b.mapsTo.comp hφinv_b.mapsTo)
    (fun w hw ↦ by
      simp only [Function.comp_apply, ψinv]
      rw [hφb.injOn.leftInvOn_invFunOn (hψb.mapsTo hw), hψb.injOn.leftInvOn_invFunOn hw])
    (fun w hw ↦ by
      simp only [Function.comp_apply, ψinv]
      rw [hψb.surjOn.rightInvOn_invFunOn (hφinv_b.mapsTo hw),
        hφb.surjOn.rightInvOn_invFunOn hw])
  let u : ℂ := u₀; let a : ℂ := a₀
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  have ha : ‖a‖ < 1 := a₀.norm_lt_one
  have hφψ : ∀ w ∈ ball (0 : ℂ) 1,
      φ (expPiMap w) = u * ((w - a) / (1 - starRingEnd ℂ a * w)) := fun w hw ↦ by
    have h := hTeq (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h; exact h
  rintro ⟨L, hL, hlip⟩
  let r : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hr_mem : ∀ k : ℕ, 1 / 2 ≤ r k ∧ r k < 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by dsimp [r]; linarith [inv_anti₀ two_pos hk],
      by dsimp [r]; linarith [inv_pos.mpr (zero_lt_two.trans_le hk)]⟩
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  let w₁ : ℕ → ℂ := fun k ↦ (r k : ℂ) * Complex.I
  let w₂ : ℕ → ℂ := fun k ↦ -((r k : ℂ) * Complex.I)
  have hw₁_in : ∀ k, w₁ k ∈ ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff]; dsimp [w₁]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(hr_mem k).1])]
    exact (hr_mem k).2
  have hw₂_in : ∀ k, w₂ k ∈ ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff]; dsimp [w₂]; rw [norm_neg]; exact mem_ball_zero_iff.mp (hw₁_in k)
  -- Lower bound `‖φ(ψ(w₁ k)) - φ(ψ(w₂ k))‖ ≥ (1 - ‖a‖ ^ 2) / 4 > 0`:
  have hlo : ∀ k, (1 - ‖a‖ ^ 2) / 4 ≤ ‖φ (expPiMap (w₁ k)) - φ (expPiMap (w₂ k))‖ := fun k ↦ by
    rw [hφψ (w₁ k) (hw₁_in k), hφψ (w₂ k) (hw₂_in k)]
    have hd1 : 1 - starRingEnd ℂ a * w₁ k ≠ 0 := fun h0 ↦ by
      have h1 : ‖starRingEnd ℂ a * w₁ k‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [norm_nonneg a, ha, mem_ball_zero_iff.mp (hw₁_in k)]
    have hd2 : 1 - starRingEnd ℂ a * w₂ k ≠ 0 := fun h0 ↦ by
      have h1 : ‖starRingEnd ℂ a * w₂ k‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [norm_nonneg a, ha, mem_ball_zero_iff.mp (hw₂_in k)]
    have hid : u * ((w₁ k - a) / (1 - starRingEnd ℂ a * w₁ k)) -
        u * ((w₂ k - a) / (1 - starRingEnd ℂ a * w₂ k)) =
        u * ((1 - starRingEnd ℂ a * a) * (w₁ k - w₂ k)) /
          ((1 - starRingEnd ℂ a * w₁ k) * (1 - starRingEnd ℂ a * w₂ k)) := by
      rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hd1 hd2]
      congr 1; ring
    rw [hid, norm_div, norm_mul, hu, one_mul, norm_mul, norm_mul]
    have hnum1 : ‖1 - starRingEnd ℂ a * a‖ = 1 - ‖a‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith [norm_nonneg a, ha])]
    have hw_diff : 1 ≤ ‖w₁ k - w₂ k‖ := by
      dsimp [w₁, w₂]; rw [sub_neg_eq_add, ← two_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(hr_mem k).1])]
      linarith [(hr_mem k).1]
    have hden_ub : ‖1 - starRingEnd ℂ a * w₁ k‖ * ‖1 - starRingEnd ℂ a * w₂ k‖ ≤ 4 := by
      have hb1 : ‖1 - starRingEnd ℂ a * w₁ k‖ ≤ 2 := by
        calc ‖1 - starRingEnd ℂ a * w₁ k‖
            ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ a * w₁ k‖ := norm_sub_le _ _
          _ ≤ 2 := by
              rw [norm_one, norm_mul, Complex.norm_conj]
              nlinarith [norm_nonneg a, ha, mem_ball_zero_iff.mp (hw₁_in k)]
      have hb2 : ‖1 - starRingEnd ℂ a * w₂ k‖ ≤ 2 := by
        calc ‖1 - starRingEnd ℂ a * w₂ k‖
            ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ a * w₂ k‖ := norm_sub_le _ _
          _ ≤ 2 := by
              rw [norm_one, norm_mul, Complex.norm_conj]
              nlinarith [norm_nonneg a, ha, mem_ball_zero_iff.mp (hw₂_in k)]
      nlinarith [norm_nonneg (1 - starRingEnd ℂ a * w₁ k),
        norm_nonneg (1 - starRingEnd ℂ a * w₂ k)]
    rw [hnum1]
    have hden_pos : 0 < ‖1 - starRingEnd ℂ a * w₁ k‖ * ‖1 - starRingEnd ℂ a * w₂ k‖ :=
      mul_pos (norm_pos_iff.mpr hd1) (norm_pos_iff.mpr hd2)
    calc (1 - ‖a‖ ^ 2) / 4
        ≤ ((1 - ‖a‖ ^ 2) * ‖w₁ k - w₂ k‖) / 4 := by
          gcongr; exact le_mul_of_one_le_right (by nlinarith [norm_nonneg a, ha]) hw_diff
      _ ≤ ((1 - ‖a‖ ^ 2) * ‖w₁ k - w₂ k‖) /
            (‖1 - starRingEnd ℂ a * w₁ k‖ * ‖1 - starRingEnd ℂ a * w₂ k‖) :=
          div_le_div_of_nonneg_left (mul_nonneg (by nlinarith [norm_nonneg a, ha]) (norm_nonneg _))
            hden_pos hden_ub
  -- Meanwhile `expPiMap (w₁ k) → -1` and `expPiMap (w₂ k) → -1`, so `‖z₁ k - z₂ k‖ → 0`:
  have hexp_pos : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hexp_neg : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_neg, hexp_pos, inv_neg, inv_one]
  have hz₁_lim : Tendsto (fun k ↦ expPiMap (w₁ k)) atTop (𝓝 (-1)) := by
    have hc : Tendsto (fun k ↦ (Real.pi : ℂ) * ((r k : ℂ) * Complex.I)) atTop
        (𝓝 ((Real.pi : ℂ) * Complex.I)) := by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul tendsto_const_nhds
        |>.const_mul (Real.pi : ℂ)
    simpa [expPiMap, w₁, hexp_pos, Function.comp_def] using
      (Complex.continuous_exp.tendsto _).comp hc
  have hz₂_lim : Tendsto (fun k ↦ expPiMap (w₂ k)) atTop (𝓝 (-1)) := by
    have hc : Tendsto (fun k ↦ (Real.pi : ℂ) * (-((r k : ℂ) * Complex.I))) atTop
        (𝓝 (-((Real.pi : ℂ) * Complex.I))) := by
      have h1 := ((Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul
        (tendsto_const_nhds (x := Complex.I))).neg |>.const_mul (Real.pi : ℂ)
      simpa [mul_neg] using h1
    simpa [expPiMap, w₂, hexp_neg, Function.comp_def] using
      (Complex.continuous_exp.tendsto _).comp hc
  have hdiff_zero : Tendsto (fun k ↦ L * ‖expPiMap (w₁ k) - expPiMap (w₂ k)‖) atTop (𝓝 0) := by
    simpa using ((hz₁_lim.sub hz₂_lim).norm).const_mul L
  have hpos_c : 0 < (1 - ‖a‖ ^ 2) / 4 := div_pos (by nlinarith [norm_nonneg a, ha]) (by norm_num)
  obtain ⟨k, hk⟩ := (hdiff_zero.eventually (Iio_mem_nhds hpos_c)).exists
  have hle_k := (hlo k).trans (hlip _ ⟨w₁ k, hw₁_in k, rfl⟩ _ ⟨w₂ k, hw₂_in k, rfl⟩)
  linarith [mem_Iio.mp hk]

/-- **Counterexample to literal norm equality $\|\cdot\|_{H^p} = \|\cdot\|_{E^p}$**
(`main.tex:780`):
on the smooth disc $\Omega = \mathrm{ball}(0, 2)$, the constant function `1` belongs to both
$H^p(\Omega)$ and $E^p(\Omega)$ for every `p > 0`, yet for every basepoint $z_0 \in \Omega$,
`domainHarmonicHardyNorm p (ball 0 2) z₀ 1 = 1` whereas
`domainSmirnovNorm p (ball 0 2) 1 = 2 ^ (1 / p) ≠ 1`. -/
theorem domainHarmonicHardyNorm_ne_domainSmirnovNorm_ball_two {p : ℝ} (hp : 0 < p)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 2) :
    MemDomainHarmonicHardy p (ball (0 : ℂ) 2) (fun _ ↦ 1) ∧
    MemDomainSmirnov p (ball (0 : ℂ) 2) (fun _ ↦ 1) ∧
    domainHarmonicHardyNorm p (ball (0 : ℂ) 2) z₀ (fun _ ↦ 1) = 1 ∧
    domainSmirnovNorm p (ball (0 : ℂ) 2) (fun _ ↦ 1) = (2 : ℝ) ^ (1 / p) ∧
    domainHarmonicHardyNorm p (ball (0 : ℂ) 2) z₀ (fun _ ↦ 1) ≠
      domainSmirnovNorm p (ball (0 : ℂ) 2) (fun _ ↦ 1) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  let ψ : ℂ → ℂ := fun w ↦ 2 * w
  have hψd : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    (differentiable_id.const_mul 2).differentiableOn
  have hψb : BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 2) := by
    refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ h ↦ mul_left_cancel₀ two_ne_zero h, fun z hz ↦ ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢
      dsimp [ψ]; rw [norm_mul, Complex.norm_ofNat]; linarith
    · refine ⟨z / 2, ?_, by dsimp [ψ]; ring⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hz]
  have hd_ψ : ∀ w, deriv ψ w = 2 := fun w ↦ by
    simp [ψ]
  let s : ℂ → ℂ := fun _ ↦ (((2 : ℝ) ^ (1 / p) : ℝ) : ℂ)
  have hsn : ∀ w ∈ ball (0 : ℂ) 1, ‖s w‖ ^ p = ‖deriv ψ w‖ := fun w _ ↦ by
    dsimp [s]
    rw [hd_ψ w, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul zero_le_two, one_div_mul_cancel hp.ne', Real.rpow_one]
  -- Harmonic majorant norm of `1` at ANY `z₀ ∈ ball 0 2` is `1`:
  have hH_mem : MemDomainHarmonicHardy p (ball (0 : ℂ) 2) (fun _ ↦ 1) :=
    memDomainHarmonicHardy_iff.mpr ⟨differentiableOn_const 1, fun _ ↦ 1,
      InnerProductSpace.harmonicOnNhd_const 1, fun _ _ ↦ by simp⟩
  have hH_norm : domainHarmonicHardyNorm p (ball (0 : ℂ) 2) z₀ (fun _ ↦ 1) = 1 := by
    let S : Set ℝ := {t : ℝ | ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U (ball (0 : ℂ) 2) ∧
      (∀ z ∈ ball (0 : ℂ) 2, ‖(1 : ℂ)‖ ^ p ≤ U z) ∧ U z₀ = t}
    have h1_mem : (1 : ℝ) ∈ S := ⟨fun _ ↦ 1, InnerProductSpace.harmonicOnNhd_const 1,
      fun _ _ ↦ by simp, rfl⟩
    have hlb : ∀ t ∈ S, 1 ≤ t := by
      rintro _ ⟨U, -, hUle, rfl⟩
      simpa using hUle z₀ hz₀
    have hinf : sInf S = 1 :=
      le_antisymm (csInf_le ⟨1, hlb⟩ h1_mem) (le_csInf ⟨1, h1_mem⟩ hlb)
    rw [domainHarmonicHardyNorm_def, show _ = sInf S from rfl, hinf, Real.one_rpow]
  -- Smirnov norm of `1` on `ball 0 2` via `ψ w = 2 w` is `2 ^ (1 / p)`:
  have hdS : DifferentiableOn ℂ
      (fun z : Fin 1 → ℂ ↦ (1 : ℂ) * s (z 0)) (unitPolydisc 1) :=
    (differentiableOn_const (1 : ℂ)).mul (differentiableOn_const _)
  have hbS : SatisfiesPolydiscHardyBound p 1 (fun z : Fin 1 → ℂ ↦ (1 : ℂ) * s (z 0)) := by
    rw [satisfiesPolydiscHardyBound_iff]
    exact ⟨2, fun r _ ↦ by
      rw [polydiscRadialMean_def]
      have hconst : (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
          ‖(1 : ℂ) * s (polydiscRadialPoint r θ 0)‖ ^ p) = fun _ ↦ (2 : ℝ) :=
        funext fun θ ↦ by
          dsimp [s]
          rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
            ← Real.rpow_mul zero_le_two, one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hconst, integral_const, probReal_univ, one_smul]⟩
  have hS_mem : MemDomainSmirnov p (ball (0 : ℂ) 2) (fun _ ↦ 1) :=
    ⟨differentiableOn_const 1, ψ, s, hψd, hψb, differentiableOn_const _, hsn, hbS⟩
  have hS_norm : domainSmirnovNorm p (ball (0 : ℂ) 2) (fun _ ↦ 1) = (2 : ℝ) ^ (1 / p) := by
    have hmk_eq : PolydiscHardy.mkOfDifferentiableOn (fun z ↦ (1 : ℂ) * s (z 0)) hdS hbS =
        (((2 : ℝ) ^ (1 / p) : ℝ) : ℂ) • PolydiscHardy.monomial p 1 0 :=
      PolydiscHardy.ext fun z hz ↦ by
        rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          PolydiscHardy.smul_apply, PolydiscHardy.monomial_apply_of_mem 0 hz]
        simp [s]
    have hnorm_mk : ‖PolydiscHardy.mkOfDifferentiableOn (fun z ↦ (1 : ℂ) * s (z 0)) hdS hbS‖ =
        (2 : ℝ) ^ (1 / p) := by
      rw [hmk_eq, PolydiscHardy.norm_smul, PolydiscHardy.norm_monomial, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    exact (domainSmirnovNorm_eq_polydiscHardy_norm isOpen_ball (differentiableOn_const 1)
      hψd hψb (differentiableOn_const _) hsn hdS hbS).trans hnorm_mk
  refine ⟨hH_mem, hS_mem, hH_norm, hS_norm, ?_⟩
  rw [hH_norm, hS_norm]
  exact (Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hp)).ne

end DurenAndErrata


end Papers.arxiv_1105_4374

end
