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

public import Papers.arxiv_1105_4374.GreenRepresentation

import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Riesz–Green Representation of Non-Positive Subharmonic Functions on the Unit Disk

Constructs the finite weighted Riesz measure on `Metric.ball (0 : ℂ) 1` representing any
non-positive subharmonic function `u₀ : ℂ → EReal` (`u₀ ≠ ⊥` somewhere) whose radial `L¹` means
tend to `0` as `r → 1⁻` (`exists_green_potential_of_subharmonic_nonpos`).
Source: `main.tex` lines 574–624 (Lemma 2.1). Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_1105_4374
open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar norm_circleChar continuous_circleChar)
open scoped ENNReal NNReal Real ComplexConjugate ContDiff

private instance instFactPosOneRealRM : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma mul_circleChar_mem_ball' {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hrR

section RieszGreen

private lemma bounded_subharmonic_ball_and_circle_le {w : ℂ → ℝ} {K : ℝ} (_hK : 0 ≤ K)
    (hw_sub : IsSubharmonicERealOn (fun z ↦ (w z : EReal)) (ball (0 : ℂ) 1))
    (hw_bdd : ∀ z ∈ ball (0 : ℂ) 1, -K ≤ w z ∧ w z ≤ 0) :
    Measurable (ball (0 : ℂ) 1 |>.indicator w) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ r > 0, closedBall z r ⊆ ball (0 : ℂ) 1 →
        w z ≤ ⨍ ζ in ball z r, w ζ ∧ w z ≤ Real.circleAverage w z r) := by
  have hw_usc : UpperSemicontinuousOn w (ball (0 : ℂ) 1) := fun z hz c hc ↦
    (hw_sub.upperSemicontinuousOn z hz (c : EReal) (EReal.coe_lt_coe_iff.mpr hc)).mono
      fun _ h ↦ EReal.coe_lt_coe_iff.mp h
  have hw_ind_meas : Measurable ((ball (0 : ℂ) 1).indicator w) := by
    refine measurable_of_Iio fun c ↦ ?_
    have hopen : IsOpen {z ∈ ball (0 : ℂ) 1 | w z < c} :=
      isOpen_iff_mem_nhds.mpr fun z ⟨hz, hzc⟩ ↦ by
        rcases mem_nhdsWithin.mp (hw_usc z hz c hzc) with ⟨U, hU, hzU, hsub⟩
        exact mem_of_superset (isOpen_ball.inter hU |>.mem_nhds ⟨hz, hzU⟩) fun ζ hζ ↦
          ⟨hζ.1, hsub ⟨hζ.2, hζ.1⟩⟩
    have hpre : (ball (0 : ℂ) 1).indicator w ⁻¹' Iio c =
        {z ∈ ball (0 : ℂ) 1 | w z < c} ∪ (if 0 < c then (ball (0 : ℂ) 1)ᶜ else ∅) := by
      ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;> by_cases hc : 0 < c
      · simp only [mem_preimage, indicator_of_mem hz, mem_Iio, mem_union, mem_ofPred_eq, hz,
          true_and, hc, ↓reduceIte, mem_compl_iff, not_true_eq_false, or_false]
      · simp only [mem_preimage, indicator_of_mem hz, mem_Iio, mem_union, mem_ofPred_eq, hz,
          true_and, hc, ↓reduceIte, mem_empty_iff_false, or_false]
      · simp only [mem_preimage, indicator_of_notMem hz, mem_Iio, mem_union, mem_ofPred_eq, hz,
          false_and, hc, ↓reduceIte, mem_compl_iff, not_false_eq_true, or_true]
      · simp only [mem_preimage, indicator_of_notMem hz, mem_Iio, mem_union, mem_ofPred_eq, hz,
          false_and, hc, ↓reduceIte, mem_empty_iff_false, or_false]
    rw [hpre]; refine hopen.measurableSet.union ?_
    split_ifs <;> [exact measurableSet_ball.compl; exact MeasurableSet.empty]
  refine ⟨hw_ind_meas, fun z hz r hr hcb ↦ ⟨?_, ?_⟩⟩
  · have hw_int : IntegrableOn (fun ζ ↦ -w ζ) (ball z r) volume := by
      refine ((integrableOn_const (C := K) measure_ball_lt_top.ne).mono' ?_ ?_)
      · exact (hw_ind_meas.neg.aestronglyMeasurable.restrict).congr
          (ae_restrict_of_forall_mem measurableSet_ball fun ζ hζ ↦ by
            simp [indicator_of_mem (hcb (ball_subset_closedBall hζ))])
      · exact ae_restrict_of_forall_mem measurableSet_ball fun ζ hζ ↦ by
          have hb := hw_bdd ζ (hcb (ball_subset_closedBall hζ))
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    have hdef := hw_sub.deficit_lintegral_le hz hr hcb (M := 0) fun ζ hζ ↦
      EReal.coe_nonpos.mpr (hw_bdd ζ (hcb (ball_subset_closedBall hζ))).2
    have hcongr : EqOn (fun ζ ↦ (((0 : ℝ) : EReal) - (w ζ : EReal)).toENNReal)
        (fun ζ ↦ ENNReal.ofReal (-w ζ)) (ball z r) := fun ζ _ ↦ by
      dsimp only; rw [← EReal.coe_sub, zero_sub, EReal.real_coe_toENNReal]
    rw [setLIntegral_congr_fun measurableSet_ball hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_restrict_of_forall_mem measurableSet_ball
        fun ζ hζ ↦ neg_nonneg.mpr (hw_bdd ζ (hcb (ball_subset_closedBall hζ))).2),
      ← EReal.coe_sub, zero_sub, EReal.real_coe_toENNReal] at hdef
    have hv_pos := measure_ball_pos volume z hr
    have hv_fin := measure_ball_lt_top (μ := volume) (x := z) (r := r)
    rw [← ENNReal.ofReal_toReal hv_fin.ne,
      ← ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hv_pos.ne' hv_fin.ne),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg)] at hdef
    have hle := (ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr (hw_bdd z hz).2)).mp hdef
    have havg : (volume.real (ball z r))⁻¹ * ∫ ζ in ball z r, (-w ζ) = -(⨍ ζ in ball z r, w ζ) := by
      rw [setAverage_eq, integral_neg, smul_eq_mul, mul_neg, measureReal_def]
    rw [← measureReal_def, havg] at hle; linarith
  · have hpsh := (isSubharmonicERealOn_iff_isPlurisubharmonicOn isOpen_ball).mp hw_sub
    have hD : (fun ζ : ℂ ↦ z + ζ • (r : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨ζ, hζ, rfl⟩; refine hcb (mem_closedBall.mpr ?_)
      rw [dist_eq_norm, add_sub_cancel_left, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_left hr.le (mem_closedBall_zero_iff.mp hζ)
    have hdef := hpsh.deficit_lintegral_le hz hD (M := 0) fun θ _ ↦
      EReal.coe_nonpos.mpr (hw_bdd _ (hD ⟨circleMap 0 1 θ,
        sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ), rfl⟩)).2
    have hγ_meas : Measurable (fun θ : ℝ ↦ w (circleMap z r θ)) := by
      have heq : (fun θ : ℝ ↦ w (circleMap z r θ)) =
          fun θ : ℝ ↦ (ball (0 : ℂ) 1).indicator w (circleMap z r θ) := funext fun θ ↦ by
        have hm : circleMap z r θ ∈ ball (0 : ℂ) 1 :=
          hcb (sphere_subset_closedBall (circleMap_mem_sphere z hr.le θ))
        rw [indicator_of_mem hm]
      rw [heq]; exact hw_ind_meas.comp (continuous_circleMap z r).measurable
    have hγ_int : IntegrableOn (fun θ : ℝ ↦ -w (circleMap z r θ)) (Ioc 0 (2 * Real.pi)) volume :=
      (integrableOn_const (C := K) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        hγ_meas.neg.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ by
          have hb := hw_bdd (circleMap z r θ)
            (hcb (sphere_subset_closedBall (circleMap_mem_sphere z hr.le θ)))
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
    have hcongr : EqOn
        (fun θ : ℝ ↦ (((0 : ℝ) : EReal) - (w (z + circleMap 0 1 θ • (r : ℂ)) : EReal)).toENNReal)
        (fun θ : ℝ ↦ ENNReal.ofReal (-w (circleMap z r θ))) (Ioc 0 (2 * Real.pi)) := fun θ _ ↦ by
      have hc : z + circleMap 0 1 θ • (r : ℂ) = circleMap z r θ := by
        simp [circleMap, smul_eq_mul, mul_comm]
      dsimp only; rw [hc, ← EReal.coe_sub, zero_sub, EReal.real_coe_toENNReal]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hγ_int (ae_restrict_of_forall_mem measurableSet_Ioc
        fun θ _ ↦ neg_nonneg.mpr (hw_bdd _ (hcb (sphere_subset_closedBall
          (circleMap_mem_sphere z hr.le θ)))).2),
      ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      ← EReal.coe_sub, zero_sub, EReal.real_coe_toENNReal] at hdef
    have hle := (ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr (hw_bdd z hz).2)).mp hdef
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hle
    have hca : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), -w (circleMap z r θ)) =
        -Real.circleAverage w z r := by
      rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_neg, mul_neg]
    linarith
private lemma mollified_bounded_subharmonic_props {w : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hw_sub : IsSubharmonicERealOn (fun z ↦ (w z : EReal)) (ball (0 : ℂ) 1))
    (hw_bdd : ∀ z ∈ ball (0 : ℂ) 1, -K ≤ w z ∧ w z ≤ 0) :
    let g := (ball (0 : ℂ) 1).indicator w
    let u : ℕ → ℂ → ℝ := fun m ↦
      radialMollification normalizedRadialBump (((m : ℝ) + 4)⁻¹) g
    (∀ m : ℕ, ContDiff ℝ ∞ (u m)) ∧
      (∀ m : ℕ, ∀ z, -K ≤ u m z ∧ u m z ≤ 0) ∧
      (∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) (1 - ((m : ℝ) + 4)⁻¹),
        w z ≤ u m z ∧ u m z ≤ 0 ∧ 0 ≤ Δ (u m) z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun m ↦ u m z) atTop (𝓝 (w z)) := by
  obtain ⟨hg_meas, hw_avg⟩ := bounded_subharmonic_ball_and_circle_le hK hw_sub hw_bdd
  let g : ℂ → ℝ := (ball (0 : ℂ) 1).indicator w
  have hg_bdd : ∀ ζ, -K ≤ g ζ ∧ g ζ ≤ 0 := fun ζ ↦ by
    by_cases hζ : ζ ∈ ball (0 : ℂ) 1
    · simpa [g, hζ] using hw_bdd ζ hζ
    · simp [g, hζ, hK]
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_ball).mpr <|
      (integrableOn_const (C := K) measure_ball_lt_top.ne).mono'
        (hg_meas.aestronglyMeasurable.restrict.congr
          (ae_restrict_of_forall_mem measurableSet_ball fun ζ hζ ↦ indicator_of_mem hζ w))
        (ae_restrict_of_forall_mem measurableSet_ball fun ζ hζ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonpos (hw_bdd ζ hζ).2]
          linarith [(hw_bdd ζ hζ).1])
  let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 4)⁻¹
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  let u : ℕ → ℂ → ℝ := fun m ↦ radialMollification normalizedRadialBump (δ m) g
  have hu_smooth : ∀ m, ContDiff ℝ ∞ (u m) := fun m ↦
    contDiff_radialMollification (hδ_pos m) (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
      contDiff_normalizedRadialBump hg_int.locallyIntegrable
  have hu_nonpos : ∀ m z, u m z ≤ 0 := fun m z ↦ by
    have h := radialMollification_nonneg (hδ_pos m).le normalizedRadialBump_nonneg
      (fun ζ ↦ neg_nonneg.mpr (hg_bdd ζ).2) z
    have hneg : radialMollification normalizedRadialBump (δ m) (fun ζ ↦ -g ζ) z = -u m z := by
      dsimp [u]; simp only [radialMollification_apply, neg_mul, integral_neg]
    linarith
  have hu_ge_negK : ∀ m z, -K ≤ u m z := fun m z ↦ by
    have h := radialMollification_nonneg (hδ_pos m).le normalizedRadialBump_nonneg
      (fun ζ ↦ by linarith [(hg_bdd ζ).1] : ∀ ζ, 0 ≤ g ζ - (-K)) z
    rw [radialMollification_sub (hδ_pos m) (contDiff_normalizedRadialBump (n := 0)).continuous
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hg_int.locallyIntegrable
      (locallyIntegrable_const _) z,
      radialMollification_const_of_integral_eq_one (hδ_pos m) integral_normalizedRadialBump (-K) z]
      at h
    dsimp [u]; linarith
  have hu_ge : ∀ m, ∀ z ∈ ball (0 : ℂ) (1 - δ m), w z ≤ u m z := fun m z hz ↦ by
    set κ : ℂ → ℝ := rescaledMollifier normalizedRadialBump (δ m)
    have hκ_int : Integrable κ volume :=
      integrable_rescaledMollifier (hδ_pos m) integrable_normalizedRadialBump
    have hκ_mass : ∫ y, κ y = 1 :=
      (integral_rescaledMollifier (hδ_pos m)).trans integral_normalizedRadialBump
    have hκ_rad : ∀ y : ℂ, κ y = κ (‖y‖ : ℂ) := fun y ↦ by
      by_cases hy0 : y = 0; · simp [hy0]
      set v : ℂ := y / ‖y‖
      have hv_norm : ‖v‖ = 1 := by
        dsimp [v]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hy0)]
      let O : ℂ ≃ₗᵢ[ℝ] ℂ :=
        { toFun := fun w ↦ w * v, invFun := fun w ↦ w * star v
          left_inv := fun w ↦ by
            dsimp only; rw [mul_assoc, Complex.star_def, Complex.mul_conj', hv_norm]; simp
          right_inv := fun w ↦ by
            dsimp only; rw [mul_assoc, mul_comm (star v) v, Complex.star_def, Complex.mul_conj',
              hv_norm]; simp
          map_add' := fun x z' ↦ add_mul x z' v
          map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_assoc]
          norm_map' := fun w ↦ by change ‖w * v‖ = ‖w‖; rw [norm_mul, hv_norm, mul_one] }
      have hOy : O (‖y‖ : ℂ) = y := mul_div_cancel₀ y
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy0))
      conv_lhs => rw [← hOy]
      exact rescaledMollifier_comp_linearIsometryEquiv (δ m) O
        (normalizedRadialBump_comp_linearIsometryEquiv O) (‖y‖ : ℂ)
    have hconv1 : u m z = ∫ ζ, g ζ * κ (z - ζ) := by
      dsimp [u]; rw [radialMollification_apply,
        ← integral_sub_left_eq_self (fun ζ ↦ g ζ * κ (z - ζ)) volume z]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [κ]; rw [sub_sub_cancel])
    have hconv2 : w z = ∫ ζ, w z * κ (z - ζ) := by
      rw [integral_const_mul, integral_sub_left_eq_self κ volume z, hκ_mass, mul_one]
    have hf1_int : Integrable (fun ζ ↦ g ζ * κ (z - ζ)) volume := by
      have h := integrable_mul_rescaledMollifier_of_locallyIntegrable (hδ_pos m)
        (contDiff_normalizedRadialBump (n := 0)).continuous
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hg_int.locallyIntegrable z
      have hsub := h.comp_sub_left z
      exact hsub.congr (Eventually.of_forall fun ζ ↦ by dsimp [κ]; rw [sub_sub_cancel])
    have hf2_int : Integrable (fun ζ ↦ w z * κ (z - ζ)) volume :=
      (hκ_int.comp_sub_left z).const_mul (w z)
    rw [hconv1, hconv2, hf1_int.integral_eq_integral_circleMap z,
      hf2_int.integral_eq_integral_circleMap z]
    have hpol : ∀ F : ℂ → ℝ, Integrable (fun ζ ↦ F ζ * κ (z - ζ)) volume →
        Integrable (fun r : ℝ ↦ r * ∫ θ in (-Real.pi)..Real.pi, F (circleMap z r θ) *
          κ (z - circleMap z r θ)) (volume.restrict (Ioi 0)) := fun F hFi ↦ by
      have hp := (hFi.comp_add_left z).comp_complexPolarCoord_symm
      rw [_root_.polarCoord_target, Measure.volume_eq_prod, IntegrableOn,
        ← Measure.prod_restrict] at hp
      refine hp.integral_prod_left.congr (Eventually.of_forall fun r ↦ ?_)
      dsimp only; simp_rw [TauCeti.add_polarCoord_symm_eq_circleMap, smul_eq_mul]
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    refine integral_mono_ae (hpol (fun _ ↦ w z) hf2_int) (hpol g hf1_int) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    simp only [smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
    have hκ_circ : ∀ θ : ℝ, κ (z - circleMap z r θ) = κ (r : ℂ) := fun θ ↦ by
      rw [hκ_rad (z - circleMap z r θ), hκ_rad (r : ℂ)]
      simp [circleMap, abs_of_pos hr_pos]
    simp_rw [hκ_circ, intervalIntegral.integral_mul_const]
    by_cases hrδ : δ m ≤ r
    · have h0 : κ (r : ℂ) = 0 := rescaledMollifier_eq_zero_of_le_norm (hδ_pos m)
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hrδ)
      simp [h0]
    · push Not at hrδ
      have hcb_r : closedBall z r ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦ mem_ball_zero_iff.mpr <| by
        have hd : ‖ζ - z‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hζ
        calc ‖ζ‖ ≤ ‖z‖ + ‖ζ - z‖ := by simpa using norm_add_le z (ζ - z)
          _ < 1 := by linarith [mem_ball_zero_iff.mp hz]
      refine mul_le_mul_of_nonneg_right ?_
        (rescaledMollifier_nonneg (hδ_pos m).le normalizedRadialBump_nonneg _)
      have hg_eq : ∀ θ : ℝ, g (circleMap z r θ) = w (circleMap z r θ) := fun θ ↦
        indicator_of_mem (hcb_r (sphere_subset_closedBall (circleMap_mem_sphere z hr_pos.le θ))) _
      simp_rw [hg_eq, intervalIntegral.integral_const, smul_eq_mul]
      have hper : Function.Periodic (fun θ : ℝ ↦ w (circleMap z r θ)) (2 * Real.pi) :=
        fun θ ↦ by simp [periodic_circleMap z r θ]
      have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
      rw [hshift]
      have hca := (hw_avg z (hcb_r (mem_closedBall_self hr_pos.le)) r hr_pos hcb_r).2
      rw [Real.circleAverage_def, smul_eq_mul] at hca
      have hle := mul_le_mul_of_nonneg_left hca Real.two_pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at hle
      linarith
  have hu_lap : ∀ m, ∀ z ∈ ball (0 : ℂ) (1 - δ m), 0 ≤ Δ (u m) z := fun m z₀ hz₀ ↦ by
    have hsub_m : IsSubharmonicERealOn (fun z ↦ (u m z : EReal)) (ball (0 : ℂ) (1 - δ m)) := by
      refine (isSubharmonicERealOn_coe_iff (hu_smooth m).continuous.continuousOn).mpr
        fun z hz r hr hcb ↦ ?_
      set κ : ℂ → ℝ := rescaledMollifier normalizedRadialBump (δ m)
      have hκ_cont : Continuous κ :=
        (contDiff_rescaledMollifier (δ m) (contDiff_normalizedRadialBump (n := 0))).continuous
      obtain ⟨Mκ, hMκ⟩ := (isCompact_closedBall (0 : ℂ) (δ m)).exists_bound_of_continuousOn
        hκ_cont.continuousOn
      have hprod : Integrable (Function.uncurry fun (ζ : ℂ) (y : ℂ) ↦ g (ζ - y) * κ y)
          ((volume.restrict (ball z r)).prod volume) := by
        let S : Set (ℂ × ℂ) := univ ×ˢ closedBall (0 : ℂ) (δ m)
        have hS_meas : MeasurableSet S := MeasurableSet.univ.prod isClosed_closedBall.measurableSet
        have hS_fin : ((volume.restrict (ball z r)).prod volume) S < ⊤ := by
          rw [Measure.prod_prod, Measure.restrict_apply_univ]
          exact ENNReal.mul_lt_top measure_ball_lt_top measure_closedBall_lt_top
        have hm_fn : Measurable (Function.uncurry fun (ζ : ℂ) (y : ℂ) ↦ g (ζ - y) * κ y) :=
          (hg_meas.comp (continuous_fst.sub continuous_snd).measurable).mul
            ((contDiff_rescaledMollifier (δ m)
              (contDiff_normalizedRadialBump (n := 0))).continuous.comp continuous_snd).measurable
        refine ((integrable_indicator_iff hS_meas).mpr
          (integrableOn_const (C := K * max Mκ 0) hS_fin.ne)).mono' hm_fn.aestronglyMeasurable
          (Eventually.of_forall fun ⟨ζ, y⟩ ↦ ?_)
        by_cases hy : y ∈ closedBall (0 : ℂ) (δ m)
        · have hmemS : (ζ, y) ∈ S := ⟨trivial, hy⟩
          rw [indicator_of_mem hmemS, Function.uncurry_apply_pair, norm_mul]
          have hgb : ‖g (ζ - y)‖ ≤ K := by
            rw [Real.norm_eq_abs, abs_of_nonpos (hg_bdd (ζ - y)).2]
            linarith [(hg_bdd (ζ - y)).1]
          exact mul_le_mul hgb ((hMκ y hy).trans (le_max_left _ _)) (norm_nonneg _) hK
        · have hns : (ζ, y) ∉ S := fun h ↦ hy h.2
          have h0 : κ y = 0 := rescaledMollifier_eq_zero_of_le_norm (hδ_pos m)
            (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
            (not_le.mp (mem_closedBall_zero_iff.not.mp hy)).le
          simp [indicator_of_notMem hns, h0]
      rw [setAverage_eq]
      have hu_eq : ∀ ζ, u m ζ = ∫ y, g (ζ - y) * κ y := fun ζ ↦ by
        dsimp [u, κ]; exact radialMollification_apply _ _ _ ζ
      simp_rw [hu_eq]
      rw [integral_integral_swap hprod, smul_eq_mul, ← integral_const_mul]
      refine integral_mono
        (integrable_mul_rescaledMollifier_of_locallyIntegrable (hδ_pos m)
          (contDiff_normalizedRadialBump (n := 0)).continuous
          (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hg_int.locallyIntegrable z)
        ((hprod.integral_prod_right).const_mul _) fun y ↦ ?_
      dsimp only
      have hsa : (volume.real (ball z r))⁻¹ * ∫ ζ in ball z r, g (ζ - y) =
          ⨍ ζ in ball z r, g (ζ - y) := by rw [setAverage_eq, smul_eq_mul]
      rw [integral_mul_const, ← mul_assoc, hsa]
      by_cases hy : δ m ≤ ‖y‖
      · have h0 : κ y = 0 := rescaledMollifier_eq_zero_of_le_norm (hδ_pos m)
          (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hy
        simp [h0]
      · push Not at hy
        refine mul_le_mul_of_nonneg_right ?_
          (rescaledMollifier_nonneg (hδ_pos m).le normalizedRadialBump_nonneg y)
        have hcb_zy : closedBall (z - y) r ⊆ ball (0 : ℂ) 1 :=
          fun ξ hξ ↦ mem_ball_zero_iff.mpr <| by
          have hz_zy : ξ + y ∈ closedBall z r := by
            rw [mem_closedBall, dist_eq_norm, show ξ + y - z = ξ - (z - y) by abel]
            simpa [dist_eq_norm] using mem_closedBall.mp hξ
          have h1 : ‖ξ + y‖ < 1 - δ m := mem_ball_zero_iff.mp (hcb hz_zy)
          have h2 : ‖ξ‖ ≤ ‖ξ + y‖ + ‖y‖ := by simpa using norm_sub_le (ξ + y) y
          linarith
        have hzy_in : z - y ∈ ball (0 : ℂ) 1 := hcb_zy (mem_closedBall_self hr.le)
        dsimp [g]; rw [indicator_of_mem hzy_in]
        have htrans : (⨍ ζ in ball z r, g (ζ - y)) = ⨍ ξ in ball (z - y) r, w ξ := by
          have hg_congr : EqOn (fun ζ ↦ g (ζ - y)) (fun ζ ↦ w (ζ - y)) (ball z r) := fun ζ hζ ↦
            indicator_of_mem (hcb_zy (by
              rw [mem_closedBall, dist_eq_norm, show ζ - y - (z - y) = ζ - z by abel]
              exact (dist_eq_norm ζ z ▸ mem_ball.mp hζ).le)) _
          rw [setAverage_congr_fun measurableSet_ball (ae_of_all _ hg_congr),
            setAverage_eq, setAverage_eq]
          have hpre : (fun ξ ↦ ξ - y) ⁻¹' ball (z - y) r = ball z r := by
            ext ξ; simp [mem_ball, dist_eq_norm, sub_sub_sub_cancel_right]
          have hmp : MeasurePreserving (fun ξ : ℂ ↦ ξ - y) volume volume :=
            measurePreserving_sub_right volume y
          have hvol : volume (ball z r) = volume (ball (z - y) r) := by
            rw [← hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
          have hint_eq : ∫ ζ in ball z r, w (ζ - y) = ∫ ξ in ball (z - y) r, w ξ := by
            rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
              ← integral_sub_right_eq_self
                (fun ξ ↦ (ball (z - y) r).indicator w ξ) y]
            refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
            have hmem_iff : ζ - y ∈ ball (z - y) r ↔ ζ ∈ ball z r := by
              simp [mem_ball, dist_eq_norm, sub_sub_sub_cancel_right]
            dsimp only
            by_cases hζ : ζ ∈ ball z r
            · rw [indicator_of_mem hζ, indicator_of_mem (hmem_iff.mpr hζ)]
            · rw [indicator_of_notMem hζ, indicator_of_notMem (mt hmem_iff.mp hζ)]
          rw [measureReal_def, measureReal_def, hvol, hint_eq]
        rw [htrans]
        exact (hw_avg (z - y) hzy_in r hr hcb_zy).1
    exact hsub_m.nonneg_laplacian isOpen_ball ((hu_smooth m).of_le (by simp)).contDiffOn z₀ hz₀
  refine ⟨hu_smooth, fun m z ↦ ⟨hu_ge_negK m z, hu_nonpos m z⟩,
    fun m z hz ↦ ⟨hu_ge m z hz, hu_nonpos m z, hu_lap m z hz⟩, fun z hz ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  have hw_usc_z : ∀ᶠ ζ in 𝓝 z, w ζ < w z + ε / 2 := by
    have h := hw_sub.upperSemicontinuousOn z hz ((w z + ε / 2 : ℝ) : EReal)
      (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hz)] at h
    exact h.mono fun ζ hζ ↦ EReal.coe_lt_coe_iff.mp hζ
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.eventually_nhds_iff.mp hw_usc_z
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (lt_min hη_pos h1z)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hδ_lt : δ m < min η (1 - ‖z‖) := by
    have h1 : δ m ≤ ((M : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity)
      (by exact_mod_cast (by omega : M + 1 ≤ m + 4))
    exact h1.trans_lt (by simpa [one_div] using hM)
  have hz_in : z ∈ ball (0 : ℂ) (1 - δ m) := mem_ball_zero_iff.mpr
    (by linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _)])
  have hlow : w z ≤ u m z := hu_ge m z hz_in
  have hhigh : u m z ≤ w z + ε / 2 := by
    have h1 := radialMollification_const_of_integral_eq_one (hδ_pos m)
      integral_normalizedRadialBump (w z + ε / 2) z
    rw [← h1]
    refine radialMollification_mono_on_closedBall (hδ_pos m) normalizedRadialBump_nonneg
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
      (integrable_mul_rescaledMollifier_of_locallyIntegrable (hδ_pos m)
        (contDiff_normalizedRadialBump (n := 0)).continuous
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hg_int.locallyIntegrable z)
      (integrable_mul_rescaledMollifier_of_locallyIntegrable (hδ_pos m)
        (contDiff_normalizedRadialBump (n := 0)).continuous
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
        (locallyIntegrable_const _) z) fun ζ hζ ↦ ?_
    have hdist : dist ζ z < η := (mem_closedBall.mp hζ).trans_lt
      (lt_of_lt_of_le hδ_lt (min_le_left _ _))
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr <| by
      have h2 := (mem_closedBall.mp hζ).trans_lt (lt_of_lt_of_le hδ_lt (min_le_right _ _))
      rw [dist_eq_norm] at h2
      calc ‖ζ‖ ≤ ‖z‖ + ‖ζ - z‖ := by simpa using norm_add_le z (ζ - z)
        _ < 1 := by linarith
    dsimp [g]; rw [indicator_of_mem hζ_ball]; exact (hη_sub hdist).le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith
/-- Riesz–Green representation for bounded negative subharmonic functions `-K ≤ w ≤ 0`. -/
private lemma exists_riesz_measure_of_bounded_subharmonic {w : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hw_sub : IsSubharmonicERealOn (fun z ↦ (w z : EReal)) (ball (0 : ℂ) 1))
    (hw_bdd : ∀ z ∈ ball (0 : ℂ) 1, -K ≤ w z ∧ w z ≤ 0) {z₁ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) :
    ∃ ν : Measure (closedBall (0 : ℂ) 1), IsFiniteMeasure ν ∧
      ν univ ≤ ENNReal.ofReal ((16 * Real.pi / (1 - ((1 + ‖z₁‖) / 2) ^ 2)) * (-w z₁)) ∧
      ∀ z₀ ∈ ball (0 : ℂ) 1, ∀ ρ : ℝ, 0 < ρ → ρ < (1 - ‖z₀‖) / 2 →
        Real.circleAverage (fun z ↦ -w z) z₀ ρ ≥
          ∫ x : closedBall (0 : ℂ) 1, regularizedGreenWeight z₀ ρ x.1 ∂ν ∧
        (Tendsto (fun r : ℝ ↦ ∫ θ, (-w ((r : ℂ) * circleChar θ)) ∂unitCircleMeasure)
          (𝓝[<] (1 : ℝ)) (𝓝 0) →
          Real.circleAverage (fun z ↦ -w z) z₀ ρ =
            ∫ x : closedBall (0 : ℂ) 1, regularizedGreenWeight z₀ ρ x.1 ∂ν) := by
  obtain ⟨hu_smooth, hu_glob, hu_props, hu_tend⟩ :=
    mollified_bounded_subharmonic_props hK hw_sub hw_bdd
  set X := closedBall (0 : ℂ) 1
  let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 4)⁻¹
  let R : ℕ → ℝ := fun m ↦ 1 - 2 * δ m
  have hR_pos : ∀ m, 1 / 2 ≤ R m := fun m ↦ by
    have hle : δ m ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp [R]; linarith
  have hR_lt1 : ∀ m, R m < 1 - δ m := fun m ↦ by
    have hp : 0 < δ m := by dsimp [δ]; positivity
    dsimp [R]; linarith
  have hR_tend1 : Tendsto R atTop (𝓝[<] (1 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [R, δ] using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).const_mul 2),
    Eventually.of_forall fun m ↦ (hR_lt1 m).trans (by
      have hp : 0 < δ m := by dsimp [δ]; positivity
      linarith)⟩
  have hz₁_lt : ‖z₁‖ < (1 + ‖z₁‖) / 2 := by linarith [mem_ball_zero_iff.mp hz₁]
  have hhalf_lt1 : (1 + ‖z₁‖) / 2 < 1 := by linarith [mem_ball_zero_iff.mp hz₁]
  obtain ⟨M₀, hM₀⟩ := ((tendsto_nhdsWithin_iff.mp hR_tend1).1.eventually
    (Ioi_mem_nhds (show (2 * ‖z₁‖) / (1 + ‖z₁‖) < 1 by
      rw [div_lt_one (by linarith [norm_nonneg z₁])]; linarith [mem_ball_zero_iff.mp hz₁])))
    |>.exists_forall_of_atTop
  let u : ℕ → ℂ → ℝ := fun k ↦
    radialMollification normalizedRadialBump (δ (k + M₀)) ((ball (0 : ℂ) 1).indicator w)
  let rseq : ℕ → ℝ := fun k ↦ R (k + M₀)
  let vm : ℕ → ℂ → ℝ := fun k ζ ↦ u k ((rseq k : ℂ) * ζ)
  have hvm_smooth : ∀ k, ContDiff ℝ ∞ (vm k) := fun k ↦
    (hu_smooth (k + M₀)).comp (contDiff_const.mul contDiff_id)
  have hlap_cont : ∀ k, Continuous (Δ (vm k)) := fun k ↦
    ((hvm_smooth k).laplacian (by simp) : ContDiff ℝ 0 (Δ (vm k))).continuous
  have hvm_props : ∀ k, ∀ ζ ∈ ball (0 : ℂ) 1,
      w ((rseq k : ℂ) * ζ) ≤ vm k ζ ∧ vm k ζ ≤ 0 ∧ 0 ≤ Δ (vm k) ζ := fun k ζ hζ ↦ by
    have hr_pos : 0 < rseq k := by linarith [hR_pos (k + M₀)]
    have hζ_in : (rseq k : ℂ) * ζ ∈ ball (0 : ℂ) (1 - δ (k + M₀)) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      calc rseq k * ‖ζ‖ < rseq k * 1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hζ) hr_pos
        _ < 1 - δ (k + M₀) := by rw [mul_one]; exact hR_lt1 (k + M₀)
    obtain ⟨h1, h2, h3⟩ := hu_props (k + M₀) _ hζ_in
    have hlap : Δ (vm k) ζ = rseq k ^ 2 * Δ (u k) ((rseq k : ℂ) * ζ) := by
      have hveq : vm k = fun x : ℂ ↦ u k (AffineMap.homothety (0 : ℂ) (rseq k) x) := by
        ext x; simp [vm, AffineMap.homothety_apply, Complex.real_smul]
      rw [hveq, TauCeti.laplacian_comp_homothety_right]
      simp [AffineMap.homothety_apply, Complex.real_smul, smul_eq_mul]
    exact ⟨h1, h2, hlap ▸ mul_nonneg (sq_nonneg _) h3⟩
  let dens : ℕ → X → ℝ≥0∞ := fun k x ↦
    (ball (0 : ℂ) 1).indicator (fun b ↦ ENNReal.ofReal ((1 - ‖b‖) * Δ (vm k) b)) x.1
  have hdens_meas : ∀ k, Measurable (dens k) := fun k ↦
    ((ENNReal.measurable_ofReal.comp
      ((continuous_const.sub continuous_norm).mul (hlap_cont k)).measurable).indicator
        measurableSet_ball).comp continuous_subtype_val.measurable
  let μ₀ : Measure X := Measure.comap Subtype.val volume
  let σ : ℕ → Measure X := fun k ↦ μ₀.withDensity (dens k)
  set Cmass : ℝ := (16 * Real.pi / (1 - ((1 + ‖z₁‖) / 2) ^ 2)) * (-w z₁)
  have hCmass_nn : 0 ≤ Cmass := mul_nonneg (div_nonneg (by positivity)
    (by nlinarith [norm_nonneg z₁, hhalf_lt1])) (neg_nonneg.mpr (hw_bdd z₁ hz₁).2)
  have hσ_mass : ∀ k, σ k univ ≤ ENNReal.ofReal Cmass := fun k ↦ by
    have hrk_pos : 0 < rseq k := by linarith [hR_pos (k + M₀)]
    set ζ₁ : ℂ := z₁ / (rseq k : ℂ)
    have hζ₁_le : ‖ζ₁‖ ≤ (1 + ‖z₁‖) / 2 := by
      dsimp [ζ₁]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le,
        div_le_iff₀ hrk_pos]
      have hm := hM₀ (k + M₀) (Nat.le_add_left M₀ k)
      have hpos : 0 < 1 + ‖z₁‖ := by linarith [norm_nonneg z₁]
      rw [div_lt_iff₀ hpos] at hm; change 2 * ‖z₁‖ < rseq k * (1 + ‖z₁‖) at hm
      linarith
    have hζ₁_ball : ζ₁ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ₁_le.trans_lt hhalf_lt1)
    have hgreen := smooth_green_representation_unitDisk (hvm_smooth k) hζ₁_ball
    have hpoiss_nonpos : diskPoissonIntegral (fun θ ↦ vm k (circleChar θ)) ζ₁ ≤ 0 := by
      rw [diskPoissonIntegral_apply, ← neg_nonneg, ← integral_neg]
      refine integral_nonneg fun θ ↦ ?_
      have hrk_ball : (rseq k : ℂ) * circleChar θ ∈ ball (0 : ℂ) (1 - δ (k + M₀)) :=
        mul_circleChar_mem_ball' hrk_pos.le (hR_lt1 (k + M₀)) θ
      have hvm_np : vm k (circleChar θ) ≤ 0 := (hu_props (k + M₀) _ hrk_ball).2.1
      rw [← mul_neg]
      exact mul_nonneg (poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hζ₁_ball).le θ)
        (neg_nonneg.mpr hvm_np)
    have hvm_z₁ : vm k ζ₁ = u k z₁ := by
      dsimp [vm, ζ₁]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hrk_pos.ne')]
    have hz₁_in : z₁ ∈ ball (0 : ℂ) (1 - δ (k + M₀)) :=
      mem_ball_zero_iff.mpr <| by
        have hm := hM₀ (k + M₀) (Nat.le_add_left M₀ k)
        change 2 * ‖z₁‖ / (1 + ‖z₁‖) < rseq k at hm
        have h1 : ‖z₁‖ ≤ 2 * ‖z₁‖ / (1 + ‖z₁‖) := by
          rw [le_div_iff₀ (by linarith [norm_nonneg z₁])]
          nlinarith [norm_nonneg z₁, mem_ball_zero_iff.mp hz₁]
        exact (h1.trans_lt hm).trans (hR_lt1 (k + M₀))
    have hu_z₁_ge : w z₁ ≤ u k z₁ := (hu_props (k + M₀) z₁ hz₁_in).1
    have hint_le : ∫ b in ball (0 : ℂ) 1, TauCeti.planarGreenKernel b ζ₁ * Δ (vm k) b ≤ -w z₁ := by
      linarith [hgreen, hpoiss_nonpos, hvm_z₁, hu_z₁_ge]
    set c₁ : ℝ := (1 - ((1 + ‖z₁‖) / 2) ^ 2) / (16 * Real.pi)
    have hc₁_pos : 0 < c₁ := div_pos (by nlinarith [norm_nonneg z₁, hhalf_lt1]) (by positivity)
    have hcomap_eq : σ k univ =
        ∫⁻ b in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖b‖) * Δ (vm k) b) := by
      dsimp [σ, dens]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hemb : MeasurableEmbedding (Subtype.val : X → ℂ) :=
        MeasurableEmbedding.subtype_coe (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).measurableSet
      rw [← hemb.lintegral_map,
        map_comap_subtype_coe (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).measurableSet,
        lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        inter_eq_self_of_subset_left ball_subset_closedBall]
    rw [hcomap_eq]
    have hae_ne : ∀ᵐ b ∂volume.restrict (ball (0 : ℂ) 1), b ≠ ζ₁ := by
      rw [ae_restrict_iff' measurableSet_ball]
      exact (measure_eq_zero_iff_ae_notMem.mp (measure_singleton ζ₁)).mono fun b hb _ ↦ hb
    have hpt_le : ∀ᵐ b ∂volume.restrict (ball (0 : ℂ) 1),
        ENNReal.ofReal (c₁ * ((1 - ‖b‖) * Δ (vm k) b)) ≤
          ENNReal.ofReal (TauCeti.planarGreenKernel b ζ₁ * Δ (vm k) b) := by
      filter_upwards [ae_restrict_mem measurableSet_ball, hae_ne] with b hb hb_ne
      refine ENNReal.ofReal_le_ofReal ?_
      have hgk_ge : c₁ * (1 - ‖b‖) ≤ TauCeti.planarGreenKernel b ζ₁ := by
        calc c₁ * (1 - ‖b‖)
            ≤ ((1 - ‖ζ₁‖ ^ 2) / (16 * Real.pi)) * (1 - ‖b‖) := by
              refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr (mem_ball_zero_iff.mp hb)).le
              dsimp [c₁]; gcongr
          _ ≤ TauCeti.planarGreenKernel b ζ₁ :=
              le_planarGreenKernel_of_mem_ball hb hζ₁_ball hb_ne.symm
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hgk_ge (hvm_props k b hb).2.2
    have hgk_int : IntegrableOn (fun b ↦ TauCeti.planarGreenKernel b ζ₁ * Δ (vm k) b)
        (ball (0 : ℂ) 1) volume := by
      have hK_int : IntegrableOn (fun b ↦ TauCeti.planarNewtonianKernel (ζ₁ - b))
          (ball (0 : ℂ) 1) volume := by
        have h1 := (TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
          (isCompact_closedBall 0 2))
        have h2 : Integrable (fun b ↦ (closedBall (0 : ℂ) 2).indicator
            TauCeti.planarNewtonianKernel (ζ₁ - b)) volume :=
          ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr h1).comp_sub_left ζ₁
        exact h2.integrableOn.congr_fun (fun b hb ↦ indicator_of_mem (by
          rw [mem_closedBall_zero_iff]
          calc ‖ζ₁ - b‖ ≤ ‖ζ₁‖ + ‖b‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith [mem_ball_zero_iff.mp hζ₁_ball, mem_ball_zero_iff.mp hb]) _)
          measurableSet_ball
      have href_int : IntegrableOn
          (fun b ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ b * ζ₁))
          (ball (0 : ℂ) 1) volume :=
        ((ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) fun b hb ↦ by
          have hne : 1 - starRingEnd ℂ b * ζ₁ ≠ 0 := fun h0 ↦ by
            have h1 : ‖starRingEnd ℂ b * ζ₁‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
            rw [norm_mul, Complex.norm_conj] at h1
            nlinarith [norm_nonneg b, norm_nonneg ζ₁,
              mem_closedBall_zero_iff.mp hb, mem_ball_zero_iff.mp hζ₁_ball]
          have hc : ContinuousAt (fun x : ℂ ↦ -(2 * Real.pi)⁻¹ *
              Real.log ‖1 - starRingEnd ℂ x * ζ₁‖) b :=
            continuousAt_const.mul (((continuousAt_const.sub
              ((Complex.continuous_conj.continuousAt).mul continuousAt_const)).norm).log
              (norm_ne_zero_iff.mpr hne))
          exact (hc.congr (Eventually.of_forall fun x ↦
            (TauCeti.planarNewtonianKernel_def _).symm)).continuousWithinAt).mono_set
          ball_subset_closedBall)
      obtain ⟨MΔ, hMΔ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (hlap_cont k).continuousOn
      refine ((hK_int.sub href_int).norm.mul_const (max MΔ 0)).mono' ?_ ?_
      · have hm_gk : Measurable (fun b ↦ TauCeti.planarGreenKernel b ζ₁) := by
          simp_rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def]
          exact (measurable_const.mul (Real.measurable_log.comp
            (continuous_const.sub continuous_id).norm.measurable)).sub
            (measurable_const.mul (Real.measurable_log.comp
              (continuous_const.sub
                ((Complex.continuous_conj).mul continuous_const)).norm.measurable))
        exact (hm_gk.mul (hlap_cont k).measurable)
          |>.aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_ball] with b hb
        rw [norm_mul, TauCeti.planarGreenKernel_def]
        exact mul_le_mul_of_nonneg_left
          ((hMΔ b (ball_subset_closedBall hb)).trans (le_max_left _ _)) (norm_nonneg _)
    have hlint_le : ENNReal.ofReal c₁ *
        ∫⁻ b in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖b‖) * Δ (vm k) b) ≤
        ENNReal.ofReal (-w z₁) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hcongr_c : ∀ᵐ b ∂volume.restrict (ball (0 : ℂ) 1),
          ENNReal.ofReal c₁ * ENNReal.ofReal ((1 - ‖b‖) * Δ (vm k) b) =
            ENNReal.ofReal (c₁ * ((1 - ‖b‖) * Δ (vm k) b)) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with b _
        exact (ENNReal.ofReal_mul hc₁_pos.le).symm
      rw [lintegral_congr_ae hcongr_c]
      refine (lintegral_mono_ae hpt_le).trans ?_
      have hgk_nn_ae : ∀ᵐ b ∂volume.restrict (ball (0 : ℂ) 1),
          0 ≤ TauCeti.planarGreenKernel b ζ₁ * Δ (vm k) b := by
        filter_upwards [ae_restrict_mem measurableSet_ball, hae_ne] with b hb hb_ne
        exact mul_nonneg (TauCeti.planarGreenKernel_pos (mem_ball_zero_iff.mp hb)
          (mem_ball_zero_iff.mp hζ₁_ball) hb_ne.symm).le (hvm_props k b hb).2.2
      rw [← ofReal_integral_eq_lintegral_ofReal hgk_int hgk_nn_ae]
      exact ENNReal.ofReal_le_ofReal hint_le
    by_cases htop_L : (∫⁻ b in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖b‖) * Δ (vm k) b)) = ⊤
    · rw [htop_L, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₁_pos).ne'] at hlint_le
      exact False.elim (ENNReal.ofReal_ne_top (top_le_iff.mp hlint_le))
    · have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₁_pos.le,
        ENNReal.toReal_ofReal (neg_nonneg.mpr (hw_bdd z₁ hz₁).2)] at hreal_le
      have h_eq : -w z₁ = c₁ * Cmass := by
        have h1 : Cmass = c₁⁻¹ * (-w z₁) := by dsimp [Cmass, c₁]; rw [inv_div]
        rw [h1, ← mul_assoc, mul_inv_cancel₀ hc₁_pos.ne', one_mul]
      have hL_le : (∫⁻ b in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖b‖) * Δ (vm k) b)).toReal ≤
          Cmass := (mul_le_mul_iff_of_pos_left hc₁_pos).mp (h_eq ▸ hreal_le)
      rw [← ENNReal.ofReal_toReal htop_L]
      exact ENNReal.ofReal_le_ofReal hL_le
  have htight : IsTightMeasureSet (Set.range σ) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε _ ↦
      ⟨univ, isCompact_univ, fun _ _ ↦ by simp⟩
  obtain ⟨ν, φ, hν_fin, hφ_mono, hν_mass, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit σ Cmass.toNNReal hσ_mass htight
  refine ⟨ν, hν_fin, hν_mass, fun z₀ hz₀ ρ hρ hρ_lt ↦ ?_⟩
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set S_param : Set (ℂ × ℝ) := closedBall z₀ ((1 - ‖z₀‖ - 2 * ρ) / 4) ×ˢ
    Icc ρ (ρ + (1 - ‖z₀‖ - 2 * ρ) / 4)
  have hη₀ : 0 < (1 - ‖z₀‖ - 2 * ρ) / 4 := by linarith
  have hS_sub : S_param ⊆ {q : ℂ × ℝ | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < (1 - ‖q.1‖) / 2} := by
    rintro ⟨z', ρ'⟩ ⟨hz', hρ'⟩
    have hz'_le : ‖z'‖ ≤ ‖z₀‖ + (1 - ‖z₀‖ - 2 * ρ) / 4 := by
      have hd : ‖z' - z₀‖ ≤ (1 - ‖z₀‖ - 2 * ρ) / 4 := by
        simpa [dist_eq_norm] using mem_closedBall.mp hz'
      calc ‖z'‖ ≤ ‖z₀‖ + ‖z' - z₀‖ := by simpa using norm_add_le z₀ (z' - z₀)
        _ ≤ ‖z₀‖ + (1 - ‖z₀‖ - 2 * ρ) / 4 := add_le_add le_rfl hd
    exact ⟨by linarith, hρ.trans_le hρ'.1, by linarith [hρ'.2]⟩
  have hS_cpt : IsCompact (S_param ×ˢ (univ : Set X)) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).prod isCompact_univ
  have hGW_uc : UniformContinuousOn
      (fun p : (ℂ × ℝ) × X ↦ regularizedGreenWeight p.1.1 p.1.2 p.2.1)
      (S_param ×ˢ (univ : Set X)) :=
    hS_cpt.uniformContinuousOn_of_continuous <|
      continuousOn_regularizedGreenWeight.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        fun ⟨q, x⟩ hqx ↦ ⟨hS_sub hqx.1, x.2⟩
  have hrseq_tend : Tendsto (fun j ↦ rseq (φ j)) atTop (𝓝 1) :=
    ((tendsto_nhdsWithin_iff.mp hR_tend1).1.comp
      ((tendsto_add_atTop_iff_nat M₀).mpr tendsto_id)).comp hφ_mono.tendsto_atTop
  have hparam_tend : Tendsto (fun j ↦ (z₀ / (rseq (φ j) : ℂ), ρ / rseq (φ j)))
      atTop (𝓝 (z₀, ρ)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · have h1 := (tendsto_const_nhds (x := z₀)).div
        ((Complex.continuous_ofReal.tendsto 1).comp hrseq_tend) (by simp)
      rw [Complex.ofReal_one, div_one] at h1; exact h1
    · have h1 := (tendsto_const_nhds (x := ρ)).div hrseq_tend one_ne_zero
      rw [div_one] at h1; exact h1
  have hparam_ev : ∀ᶠ j in atTop, (z₀ / (rseq (φ j) : ℂ), ρ / rseq (φ j)) ∈ S_param := by
    filter_upwards [hrseq_tend.eventually (Ioi_mem_nhds (show
      max ((‖z₀‖ + ρ) / (‖z₀‖ + ρ + (1 - ‖z₀‖ - 2 * ρ) / 4)) (1 / 2) < 1 by
        refine max_lt ?_ (by norm_num)
        rw [div_lt_one (by linarith [norm_nonneg z₀])]; linarith))] with j hj
    have hr_lt1 : rseq (φ j) < 1 := (hR_lt1 _).trans (by
      have hp : 0 < δ (φ j + M₀) := by dsimp [δ]; positivity
      linarith)
    have hr_pos : 1 / 2 < rseq (φ j) := (le_max_right _ _).trans_lt hj
    have hr_gt : (‖z₀‖ + ρ) / (‖z₀‖ + ρ + (1 - ‖z₀‖ - 2 * ρ) / 4) < rseq (φ j) :=
      (le_max_left _ _).trans_lt hj
    have hden_pos : 0 < ‖z₀‖ + ρ + (1 - ‖z₀‖ - 2 * ρ) / 4 := by linarith [norm_nonneg z₀]
    rw [div_lt_iff₀ hden_pos] at hr_gt
    refine ⟨mem_closedBall.mpr ?_, le_div_self hρ.le (by linarith) hr_lt1.le, ?_⟩
    · rw [dist_eq_norm, show z₀ / (rseq (φ j) : ℂ) - z₀ =
        ((1 / rseq (φ j) - 1 : ℝ) : ℂ) * z₀ by
          push_cast; field_simp [(Complex.ofReal_ne_zero.mpr (by linarith))],
        norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (one_le_one_div (by linarith) hr_lt1.le)),
        sub_mul, one_div_mul_eq_div, one_mul, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg z₀]
    · rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg z₀]
  let g₀ : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : X ↦ regularizedGreenWeight z₀ ρ x.1,
      continuousOn_univ.mp <| continuousOn_regularizedGreenWeight.comp
        ((continuous_const (y := (z₀, ρ))).prodMk continuous_subtype_val).continuousOn
        fun x _ ↦ ⟨⟨hz₀_lt, hρ, hρ_lt⟩, x.2⟩⟩
  have hlim_rhs : Tendsto (fun j ↦ ∫ x : X,
      regularizedGreenWeight (z₀ / (rseq (φ j) : ℂ)) (ρ / rseq (φ j)) x.1 ∂σ (φ j))
      atTop (𝓝 (∫ x : X, regularizedGreenWeight z₀ ρ x.1 ∂ν)) := by
    have hw0 := hweak g₀
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨δ_u, hδ_u, huc⟩ := Metric.uniformContinuousOn_iff.mp hGW_uc
      (ε / (2 * (Cmass + 1))) (div_pos hε (by positivity))
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hparam_tend.eventually (Metric.ball_mem_nhds _ hδ_u))
    obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp hparam_ev
    obtain ⟨J₃, hJ₃⟩ := Metric.tendsto_atTop.mp hw0 (ε / 2) (half_pos hε)
    refine ⟨max J₁ (max J₂ J₃), fun j hj ↦ ?_⟩
    have hj1 : J₁ ≤ j := (le_max_left _ _).trans hj
    have hj2 : J₂ ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
    have hj3 : J₃ ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
    let _ : IsFiniteMeasure (σ (φ j)) := ⟨(hσ_mass (φ j)).trans_lt ENNReal.ofReal_lt_top⟩
    have hgj_cont : Continuous (fun x : X ↦
        regularizedGreenWeight (z₀ / (rseq (φ j) : ℂ)) (ρ / rseq (φ j)) x.1) :=
      continuousOn_univ.mp <| continuousOn_regularizedGreenWeight.comp
        ((continuous_const).prodMk continuous_subtype_val).continuousOn
        fun x _ ↦ ⟨hS_sub (hJ₂ j hj2), x.2⟩
    have hdiff_le : |∫ x : X, regularizedGreenWeight (z₀ / (rseq (φ j) : ℂ))
          (ρ / rseq (φ j)) x.1 ∂σ (φ j) - ∫ x : X, g₀ x ∂σ (φ j)| ≤ ε / 2 := by
      rw [← integral_sub (hgj_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (g₀.integrable (μ := σ (φ j))),
        ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono
        ((hgj_cont.sub g₀.continuous).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (integrable_const (ε / (2 * (Cmass + 1)))) fun x ↦ ?_).trans ?_
      · have hd : dist ((z₀ / (rseq (φ j) : ℂ), ρ / rseq (φ j)), x) ((z₀, ρ), x) < δ_u := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hJ₁ j hj1
        exact (huc _ ⟨hJ₂ j hj2, trivial⟩ _ ⟨⟨mem_closedBall_self hη₀.le,
          ⟨le_rfl, by linarith⟩⟩, trivial⟩ hd).le
      · rw [integral_const, smul_eq_mul, measureReal_def]
        have hm_le : (σ (φ j) univ).toReal ≤ Cmass :=
          ENNReal.toReal_le_of_le_ofReal hCmass_nn (hσ_mass (φ j))
        calc (σ (φ j) univ).toReal * (ε / (2 * (Cmass + 1)))
            ≤ (Cmass + 1) * (ε / (2 * (Cmass + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε / 2 := by field_simp
    have hw_j : |∫ x : X, g₀ x ∂σ (φ j) - ∫ x : X, g₀ x ∂ν| < ε / 2 := by
      simpa [Real.dist_eq] using hJ₃ j hj3
    change |∫ x : X, regularizedGreenWeight (z₀ / (rseq (φ j) : ℂ)) (ρ / rseq (φ j)) x.1
        ∂σ (φ j) - ∫ x : X, g₀ x ∂ν| < ε
    linarith [abs_sub_le
      (∫ x : X, regularizedGreenWeight (z₀ / (rseq (φ j) : ℂ)) (ρ / rseq (φ j)) x.1 ∂σ (φ j))
      (∫ x : X, g₀ x ∂σ (φ j))
      (∫ x : X, g₀ x ∂ν)]
  have hstep_id : ∀ᶠ j in atTop,
      Real.circleAverage (fun z ↦ -u (φ j) z) z₀ ρ =
        -diskPoissonIntegral (fun θ ↦ u (φ j) ((rseq (φ j) : ℂ) * circleChar θ))
          (z₀ / (rseq (φ j) : ℂ)) +
        ∫ x : X, regularizedGreenWeight (z₀ / (rseq (φ j) : ℂ)) (ρ / rseq (φ j)) x.1
          ∂σ (φ j) := by
    filter_upwards [hparam_ev] with j hj
    have hr_pos : 0 < rseq (φ j) := by linarith [hR_pos (φ j + M₀)]
    set z' : ℂ := z₀ / (rseq (φ j) : ℂ)
    set ρ' : ℝ := ρ / rseq (φ j)
    have hq := hS_sub hj
    have hcb' : closedBall z' ρ' ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦ mem_ball_zero_iff.mpr <| by
      have h1 := mem_closedBall.mp hζ; rw [dist_eq_norm] at h1
      calc ‖ζ‖ ≤ ‖z'‖ + ‖ζ - z'‖ := by simpa using norm_add_le z' (ζ - z')
        _ < 1 := by linarith [hq.1, hq.2.2]
    have hca_vm : Real.circleAverage (fun z ↦ -u (φ j) z) z₀ ρ =
        Real.circleAverage (fun ζ ↦ -vm (φ j) ζ) z' ρ' := by
      rw [Real.circleAverage_def, Real.circleAverage_def]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [vm, z', ρ', circleMap]
      congr 2; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
    rw [hca_vm]
    have hpt_green : ∀ ζ ∈ sphere z' |ρ'|, -vm (φ j) ζ =
        -diskPoissonIntegral (fun θ ↦ vm (φ j) (circleChar θ)) ζ +
        ∫ b in ball (0 : ℂ) 1, TauCeti.planarGreenKernel b ζ * Δ (vm (φ j)) b := fun ζ hζ ↦ by
      rw [abs_of_pos hq.2.1] at hζ
      linarith [smooth_green_representation_unitDisk (hvm_smooth (φ j))
        (hcb' (sphere_subset_closedBall hζ))]
    have hvm_int : Integrable (fun θ ↦ vm (φ j) (circleChar θ)) unitCircleMeasure :=
      ((hvm_smooth (φ j)).continuous.comp continuous_circleChar).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpoiss_harm : HarmonicOnNhd
        (fun ζ ↦ -diskPoissonIntegral (fun θ ↦ vm (φ j) (circleChar θ)) ζ)
        (closedBall z' |ρ'|) := by
      rw [abs_of_pos hq.2.1]
      exact (harmonicOnNhd_diskPoissonIntegral hvm_int).neg.mono hcb'
    have hci_lhs : CircleIntegrable (fun ζ ↦ -vm (φ j) ζ) z' ρ' :=
      (hvm_smooth (φ j)).continuous.neg.continuousOn.circleIntegrable'
    have hci_p : CircleIntegrable
        (fun ζ ↦ -diskPoissonIntegral (fun θ ↦ vm (φ j) (circleChar θ)) ζ) z' ρ' :=
      (hpoiss_harm.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
    have hci_g : CircleIntegrable
        (fun ζ ↦ ∫ b in ball (0 : ℂ) 1, TauCeti.planarGreenKernel b ζ * Δ (vm (φ j)) b) z' ρ' := by
      have hcongr := fun ζ (hζ : ζ ∈ sphere z' |ρ'|) ↦
        show ∫ b in ball (0 : ℂ) 1, TauCeti.planarGreenKernel b ζ * Δ (vm (φ j)) b =
          -vm (φ j) ζ - (-diskPoissonIntegral (fun θ ↦ vm (φ j) (circleChar θ)) ζ) by
            linarith [hpt_green ζ hζ]
      exact (hci_lhs.sub hci_p).congr_codiscreteWithin
        (Filter.eventually_of_mem (self_mem_codiscreteWithin (sphere z' |ρ'|))
          fun ζ hζ ↦ (hcongr ζ hζ).symm)
    have hpt_green' : Set.EqOn (fun ζ ↦ -vm (φ j) ζ)
        ((fun ζ ↦ -diskPoissonIntegral (fun θ ↦ vm (φ j) (circleChar θ)) ζ) +
          fun ζ ↦ ∫ b in ball (0 : ℂ) 1, TauCeti.planarGreenKernel b ζ * Δ (vm (φ j)) b)
        (sphere z' |ρ'|) := fun ζ hζ ↦ hpt_green ζ hζ
    rw [Real.circleAverage_congr_sphere hpt_green', Real.circleAverage_add hci_p hci_g,
      InnerProductSpace.HarmonicOnNhd.circleAverage_eq hpoiss_harm]
    congr 1
    have hσ_integral : ∫ x : X, regularizedGreenWeight z' ρ' x.1 ∂σ (φ j) =
        ∫ b in ball (0 : ℂ) 1,
          Real.circleAverage (TauCeti.planarGreenKernel b) z' ρ' * Δ (vm (φ j)) b := by
      dsimp [σ]
      rw [integral_withDensity_eq_integral_toReal_smul (hdens_meas (φ j))
        (ae_of_all _ fun x ↦ by
          dsimp [dens]; by_cases hx : x.1 ∈ ball (0 : ℂ) 1 <;> simp [hx, ENNReal.ofReal_lt_top])]
      have hemb : MeasurableEmbedding (Subtype.val : X → ℂ) :=
        MeasurableEmbedding.subtype_coe (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).measurableSet
      have hmap_eq := MeasurableEmbedding.integral_map hemb
        (fun b : ℂ ↦ ((ball (0 : ℂ) 1).indicator
          (fun y ↦ ENNReal.ofReal ((1 - ‖y‖) * Δ (vm (φ j)) y)) b).toReal •
          regularizedGreenWeight z' ρ' b) (μ := μ₀)
      dsimp only [dens]
      rw [← hmap_eq,
        map_comap_subtype_coe (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).measurableSet]
      have hsub_eq : ∫ b in closedBall (0 : ℂ) 1,
          ((ball (0 : ℂ) 1).indicator
            (fun y ↦ ENNReal.ofReal ((1 - ‖y‖) * Δ (vm (φ j)) y)) b).toReal •
            regularizedGreenWeight z' ρ' b =
          ∫ b in ball (0 : ℂ) 1,
            Real.circleAverage (TauCeti.planarGreenKernel b) z' ρ' * Δ (vm (φ j)) b := by
        rw [← integral_indicator isClosed_closedBall.measurableSet,
          ← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
        by_cases hb : b ∈ ball (0 : ℂ) 1
        · rw [indicator_of_mem (ball_subset_closedBall hb), indicator_of_mem hb,
            indicator_of_mem hb,
            ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr (mem_ball_zero_iff.mp hb)).le
              (hvm_props (φ j) b hb).2.2),
            regularizedGreenWeight_of_lt_one ρ' (mem_ball_zero_iff.mp hb),
            circleAverage_planarGreenKernel hb hq.2.1 hcb', smul_eq_mul]
          field_simp [(sub_pos.mpr (mem_ball_zero_iff.mp hb)).ne']
        · by_cases hcb_b : b ∈ closedBall (0 : ℂ) 1
          · simp [indicator_of_mem hcb_b, indicator_of_notMem hb]
          · simp [indicator_of_notMem hcb_b, indicator_of_notMem hb]
      simpa using hsub_eq
    rw [hσ_integral]
    simp_rw [Real.circleAverage_def, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_mul_const]
    refine integral_integral_swap ?_
    have hm_prod : Measurable (Function.uncurry fun (θ : ℝ) (b : ℂ) ↦
        TauCeti.planarGreenKernel b (circleMap z' ρ' θ) * Δ (vm (φ j)) b) := by
      simp_rw [Function.uncurry_def, TauCeti.planarGreenKernel_def,
        TauCeti.planarNewtonianKernel_def]
      exact ((measurable_const.mul (Real.measurable_log.comp
        (((continuous_circleMap z' ρ').comp continuous_fst).sub
          continuous_snd).norm.measurable)).sub
        (measurable_const.mul (Real.measurable_log.comp
          (continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul
            ((continuous_circleMap z' ρ').comp continuous_fst))).norm.measurable))).mul
        ((hlap_cont (φ j)).comp continuous_snd).measurable
    refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod_symm _ hm_prod.eNorm.aemeasurable]
    obtain ⟨MΔ, hMΔ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hlap_cont (φ j)).continuousOn
    set C_g : ℝ := 2 * Real.pi * max MΔ 0 *
      ((2 * Real.pi)⁻¹ * (Real.log 2 - Real.log ρ'))
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal C_g)
      (ae_restrict_of_forall_mem measurableSet_ball fun b hb ↦ ?_)).trans_lt
      (by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
    have hgk_nn : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
        0 ≤ TauCeti.planarGreenKernel b (circleMap z' ρ' θ) * Δ (vm (φ j)) b := by
      have hcnt : Set.Countable {θ : ℝ | circleMap z' ρ' θ = b} :=
        (countable_singleton b).preimage_circleMap z' hq.2.1.ne'
      have hae_ne : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), circleMap z' ρ' θ ≠ b :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hcnt.measure_zero volume))
      filter_upwards [hae_ne] with θ hne
      exact mul_nonneg (TauCeti.planarGreenKernel_pos (mem_ball_zero_iff.mp hb)
        (mem_ball_zero_iff.mp (hcb' (sphere_subset_closedBall
          (circleMap_mem_sphere z' hq.2.1.le θ)))) hne).le (hvm_props (φ j) b hb).2.2
    have hci_b : IntervalIntegrable (fun θ ↦ TauCeti.planarGreenKernel b (circleMap z' ρ' θ))
        volume 0 (2 * Real.pi) := by
      have href_c : Continuous (fun θ ↦
          TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ b * circleMap z' ρ' θ)) := by
        rw [funext fun θ ↦ TauCeti.planarNewtonianKernel_def _]
        exact continuous_const.mul (((continuous_const.sub (continuous_const.mul
          (continuous_circleMap z' ρ'))).norm).log fun θ ↦ norm_ne_zero_iff.mpr
            (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
              (mem_ball_zero_iff.mp (hcb' (sphere_subset_closedBall
                (circleMap_mem_sphere z' hq.2.1.le θ)))).le (mem_ball_zero_iff.mp hb)))
      have hnewt_i : IntervalIntegrable
          (fun θ ↦ TauCeti.planarNewtonianKernel (circleMap z' ρ' θ - b))
          volume 0 (2 * Real.pi) := by
        have heq_n : (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - b)) =
            fun w : ℂ ↦ (-(2 * Real.pi)⁻¹) * Real.log ‖w - b‖ :=
          funext fun w ↦ TauCeti.planarNewtonianKernel_def (w - b)
        have hci : CircleIntegrable (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - b)) z' ρ' :=
          heq_n ▸ ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn
            |>.circleIntegrable_log_norm (c := z') (R := ρ')).const_mul _
        simpa [CircleIntegrable] using hci
      simpa [TauCeti.planarGreenKernel_def] using hnewt_i.sub
        (href_c.intervalIntegrable 0 (2 * Real.pi))
    have hcongr_en : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
        ‖TauCeti.planarGreenKernel b (circleMap z' ρ' θ) * Δ (vm (φ j)) b‖ₑ =
          ENNReal.ofReal (TauCeti.planarGreenKernel b (circleMap z' ρ' θ) * Δ (vm (φ j)) b) :=
      hgk_nn.mono fun θ hnn ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    dsimp only [Function.uncurry_apply_pair]
    rw [lintegral_congr_ae hcongr_en, ← ofReal_integral_eq_lintegral_ofReal
      ((hci_b.mul_const (Δ (vm (φ j)) b)).1) hgk_nn,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_mul_const]
    have hca_b := circleAverage_planarGreenKernel hb hq.2.1 hcb'
    rw [Real.circleAverage_def, smul_eq_mul] at hca_b
    have hint_b : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        TauCeti.planarGreenKernel b (circleMap z' ρ' θ) =
        Real.log ‖1 - starRingEnd ℂ b * z'‖ - Real.log (max ρ' ‖z' - b‖) := by
      have h := congrArg ((2 * Real.pi) * ·) hca_b
      field_simp [Real.two_pi_pos.ne'] at h; linarith
    rw [hint_b]; refine ENNReal.ofReal_le_ofReal ?_
    have hlog_ub : Real.log ‖1 - starRingEnd ℂ b * z'‖ - Real.log (max ρ' ‖z' - b‖) ≤
        Real.log 2 - Real.log ρ' := by
      have hden_pos : 0 < ‖1 - starRingEnd ℂ b * z'‖ := norm_pos_iff.mpr
        (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hq.1.le
          (mem_ball_zero_iff.mp hb))
      have hden_le2 : ‖1 - starRingEnd ℂ b * z'‖ ≤ 2 := by
        calc ‖1 - starRingEnd ℂ b * z'‖ ≤ 1 + ‖b‖ * ‖z'‖ := by
              simpa [norm_mul, Complex.norm_conj] using norm_sub_le (1 : ℂ) (starRingEnd ℂ b * z')
          _ ≤ 2 := by nlinarith [norm_nonneg b, norm_nonneg z', hq.1, mem_ball_zero_iff.mp hb]
      exact sub_le_sub (Real.log_le_log hden_pos hden_le2)
        (Real.log_le_log hq.2.1 (le_max_left _ _))
    have hlog_nn : 0 ≤ Real.log ‖1 - starRingEnd ℂ b * z'‖ - Real.log (max ρ' ‖z' - b‖) := by
      have hnn := regularizedGreenWeight_nonneg (mem_ball_zero_iff.mpr hq.1) hq.2.1 hq.2.2
        (ball_subset_closedBall hb)
      rw [regularizedGreenWeight_of_lt_one ρ' (mem_ball_zero_iff.mp hb)] at hnn
      have h1 := (div_nonneg_iff.mp hnn).resolve_right
        (fun ⟨_, hb2⟩ ↦ by linarith [mem_ball_zero_iff.mp hb]) |>.1
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr Real.two_pi_pos)).mp h1
    calc (Real.log ‖1 - starRingEnd ℂ b * z'‖ - Real.log (max ρ' ‖z' - b‖)) * Δ (vm (φ j)) b
        ≤ (Real.log 2 - Real.log ρ') * max MΔ 0 :=
          mul_le_mul hlog_ub
            ((le_abs_self _).trans (Real.norm_eq_abs _ ▸
              (hMΔ b (ball_subset_closedBall hb)).trans (le_max_left _ _)))
            (hvm_props (φ j) b hb).2.2 (hlog_nn.trans hlog_ub)
      _ = C_g := by dsimp [C_g]; field_simp [Real.pi_ne_zero]
  have hcb_z₀ρ : closedBall z₀ ρ ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦ mem_ball_zero_iff.mpr <| by
    have h1 := mem_closedBall.mp hζ; rw [dist_eq_norm] at h1
    calc ‖ζ‖ ≤ ‖z₀‖ + ‖ζ - z₀‖ := by simpa using norm_add_le z₀ (ζ - z₀)
      _ < 1 := by linarith
  have hlim_lhs : Tendsto (fun j ↦ Real.circleAverage (fun z ↦ -u (φ j) z) z₀ ρ)
      atTop (𝓝 (Real.circleAverage (fun z ↦ -w z) z₀ ρ)) := by
    simp only [Real.circleAverage_def, smul_eq_mul]
    refine Tendsto.const_mul _ <|
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
        intervalIntegrable_const ?_
    · exact Eventually.of_forall fun j ↦
        (((hu_smooth (φ j + M₀)).continuous.neg.comp (continuous_circleMap z₀ ρ))
          |>.aestronglyMeasurable)
    · exact Eventually.of_forall fun j ↦ Eventually.of_forall fun θ _ ↦ by
        have hb := hu_glob (φ j + M₀) (circleMap z₀ ρ θ)
        dsimp [u]
        rw [abs_neg, abs_of_nonpos hb.2]; linarith [hb.1]
    · exact Eventually.of_forall fun θ _ ↦
        (hu_tend (circleMap z₀ ρ θ)
          (hcb_z₀ρ (sphere_subset_closedBall (circleMap_mem_sphere z₀ hρ.le θ)))).neg.comp
          ((tendsto_add_atTop_iff_nat M₀).mpr tendsto_id |>.comp hφ_mono.tendsto_atTop)
  have hpoiss_nn_ev : ∀ᶠ j in atTop,
      0 ≤ -diskPoissonIntegral (fun θ ↦ u (φ j) ((rseq (φ j) : ℂ) * circleChar θ))
        (z₀ / (rseq (φ j) : ℂ)) := by
    filter_upwards [hparam_ev] with j hj
    have hq := hS_sub hj
    rw [neg_nonneg, diskPoissonIntegral_apply, ← neg_nonneg, ← integral_neg]
    exact integral_nonneg fun θ ↦ by
      rw [← mul_neg]
      exact mul_nonneg (poissonKernel_circleChar_nonneg hq.1.le θ)
        (neg_nonneg.mpr (hu_glob (φ j + M₀) _).2)
  have hge_ineq : ∫ x : X, regularizedGreenWeight z₀ ρ x.1 ∂ν ≤
      Real.circleAverage (fun z ↦ -w z) z₀ ρ :=
    le_of_tendsto_of_tendsto hlim_rhs hlim_lhs <| by
      filter_upwards [hstep_id, hpoiss_nn_ev] with j hid hnn; linarith
  refine ⟨hge_ineq, fun hrad0 ↦ le_antisymm ?_ hge_ineq⟩
  have hpoiss_tend0 : Tendsto (fun j ↦
      -diskPoissonIntegral (fun θ ↦ u (φ j) ((rseq (φ j) : ℂ) * circleChar θ))
        (z₀ / (rseq (φ j) : ℂ))) atTop (𝓝 0) := by
    have h0_rhs : Tendsto (fun j ↦ (4 / (1 - ‖z₀‖)) *
        ∫ θ, (-w ((rseq (φ j) : ℂ) * circleChar θ)) ∂unitCircleMeasure) atTop (𝓝 0) := by
      have h1 := (hrad0.comp (hR_tend1.comp ((tendsto_add_atTop_iff_nat M₀).mpr tendsto_id)
        |>.comp hφ_mono.tendsto_atTop)).const_mul (4 / (1 - ‖z₀‖))
      rw [mul_zero] at h1; exact h1
    refine squeeze_zero' hpoiss_nn_ev ?_ h0_rhs
    filter_upwards [hparam_ev] with j hj
    have hq := hS_sub hj
    have hr_pos : 0 < rseq (φ j) := by linarith [hR_pos (φ j + M₀)]
    have hpk_ub : ∀ θ, poissonKernel 0 (z₀ / (rseq (φ j) : ℂ)) (circleChar θ) ≤
        4 / (1 - ‖z₀‖) := fun θ ↦ by
      refine (poissonKernel_circleChar_le (mem_ball_zero_iff.mpr hq.1) θ).trans ?_
      have h1 : ‖z₀ / (rseq (φ j) : ℂ)‖ ≤ ‖z₀‖ + (1 - ‖z₀‖ - 2 * ρ) / 4 := by
        have hd : ‖z₀ / (rseq (φ j) : ℂ) - z₀‖ ≤ (1 - ‖z₀‖ - 2 * ρ) / 4 := by
          simpa [dist_eq_norm] using mem_closedBall.mp hj.1
        calc ‖z₀ / (rseq (φ j) : ℂ)‖
            ≤ ‖z₀‖ + ‖z₀ / (rseq (φ j) : ℂ) - z₀‖ := by
              simpa using norm_add_le z₀ (z₀ / (rseq (φ j) : ℂ) - z₀)
          _ ≤ ‖z₀‖ + (1 - ‖z₀‖ - 2 * ρ) / 4 := add_le_add le_rfl hd
      have hden_ge : (1 - ‖z₀‖) / 2 ≤ 1 - ‖z₀ / (rseq (φ j) : ℂ)‖ := by linarith
      calc (1 + ‖z₀ / (rseq (φ j) : ℂ)‖) / (1 - ‖z₀ / (rseq (φ j) : ℂ)‖)
          ≤ 2 / ((1 - ‖z₀‖) / 2) := div_le_div₀ zero_le_two (by linarith [hq.1])
              (by linarith) hden_ge
        _ = 4 / (1 - ‖z₀‖) := by field_simp [show 1 - ‖z₀‖ ≠ 0 by linarith]; ring
    obtain ⟨hw_meas, _⟩ := bounded_subharmonic_ball_and_circle_le hK hw_sub hw_bdd
    have hr_lt1' : rseq (φ j) < 1 := (hR_lt1 _).trans <| by
      have : 0 < δ (φ j + M₀) := by dsimp [δ]; positivity
      linarith
    have hw_rad_int : Integrable (fun θ ↦ -w ((rseq (φ j) : ℂ) * circleChar θ))
        unitCircleMeasure := by
      refine (integrable_const K).mono' ?_ (Eventually.of_forall fun θ ↦ ?_)
      · have heq : (fun θ ↦ -w ((rseq (φ j) : ℂ) * circleChar θ)) =
            fun θ ↦ -((ball (0 : ℂ) 1).indicator w ((rseq (φ j) : ℂ) * circleChar θ)) :=
          funext fun θ ↦ by rw [indicator_of_mem (mul_circleChar_mem_ball' hr_pos.le hr_lt1' θ)]
        rw [heq]
        exact (hw_meas.comp (continuous_const.mul continuous_circleChar).measurable).neg
          |>.aestronglyMeasurable
      · have hb := hw_bdd _ (mul_circleChar_mem_ball' hr_pos.le hr_lt1' θ)
        rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr hb.2)]; linarith [hb.1]
    have hu_rad_int : Integrable (fun θ ↦ u (φ j) ((rseq (φ j) : ℂ) * circleChar θ))
        unitCircleMeasure :=
      (((hu_smooth (φ j + M₀)).continuous.comp
        (continuous_const.mul continuous_circleChar)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    rw [diskPoissonIntegral_apply, ← integral_neg, ← integral_const_mul]
    refine integral_mono (integrable_poissonKernel_mul_of_integrable hu_rad_int
      (mem_ball_zero_iff.mpr hq.1)).neg (hw_rad_int.const_mul _) fun θ ↦ ?_
    change -(poissonKernel 0 (z₀ / (rseq (φ j) : ℂ)) (circleChar θ) *
      u (φ j) ((rseq (φ j) : ℂ) * circleChar θ)) ≤ _
    rw [← mul_neg]
    have hθ_in : (rseq (φ j) : ℂ) * circleChar θ ∈ ball (0 : ℂ) (1 - δ (φ j + M₀)) :=
      mul_circleChar_mem_ball' hr_pos.le (hR_lt1 _) θ
    have hu_ge_w := (hu_props (φ j + M₀) _ hθ_in).1
    have hu_np := (hu_props (φ j + M₀) _ hθ_in).2.1
    exact mul_le_mul (hpk_ub θ) (neg_le_neg hu_ge_w) (neg_nonneg.mpr hu_np) (by positivity)
  have hlim_sum := (hpoiss_tend0.add hlim_rhs).congr' (by
    filter_upwards [hstep_id] with j hid; exact hid.symm)
  rw [zero_add] at hlim_sum
  exact (tendsto_nhds_unique hlim_lhs hlim_sum).le
private lemma measurable_poissonKernel_zero_right (z₀ : ℂ) :
    Measurable fun w : ℂ ↦ poissonKernel 0 z₀ w := by
  have heq : (fun w : ℂ ↦ poissonKernel 0 z₀ w) =
      fun w : ℂ ↦ (‖w‖ ^ 2 - ‖z₀‖ ^ 2) / ‖w - z₀‖ ^ 2 :=
    funext fun w ↦ by simp [poissonKernel_def]
  rw [heq]
  exact (((continuous_norm.pow 2).sub continuous_const).measurable).div
    (((continuous_id.sub continuous_const).norm.pow 2).measurable)
private lemma measurable_poissonKernel_radial_pair (r : ℝ) :
    Measurable fun p : ℂ × AddCircle (1 : ℝ) ↦
      poissonKernel 0 ((r : ℂ) * circleChar p.2) p.1 := by
  have heq : (fun p : ℂ × AddCircle (1 : ℝ) ↦
        poissonKernel 0 ((r : ℂ) * circleChar p.2) p.1) =
      fun p ↦ (‖p.1‖ ^ 2 - ‖(r : ℂ) * circleChar p.2‖ ^ 2) /
        ‖p.1 - (r : ℂ) * circleChar p.2‖ ^ 2 :=
    funext fun p ↦ by simp [poissonKernel_def]
  rw [heq]
  have hc : Continuous fun p : ℂ × AddCircle (1 : ℝ) ↦ (r : ℂ) * circleChar p.2 :=
    continuous_const.mul (continuous_circleChar.comp continuous_snd)
  exact ((((continuous_fst.norm.pow 2).sub (hc.norm.pow 2))).measurable).div
    (((continuous_fst.sub hc).norm.pow 2).measurable)
/-- **Riesz–Green potential representation** of a non-positive subharmonic function `u₀ ≤ 0` on
`ball (0 : ℂ) 1` (`u₀ z₁ ≠ ⊥`) with vanishing radial `L¹` mean. -/
theorem exists_green_potential_of_subharmonic_nonpos {u₀ : ℂ → EReal}
    (hu₀ : IsSubharmonicERealOn u₀ (ball (0 : ℂ) 1))
    (hnp : ∀ z ∈ ball (0 : ℂ) 1, u₀ z ≤ 0)
    {z₁ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hne_bot : u₀ z₁ ≠ ⊥)
    (hrad0 : Tendsto (fun r : ℝ ↦ ∫ θ, (-(u₀ ((r : ℂ) * circleChar θ)).toReal) ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ (ball (0 : ℂ) 1)ᶜ = 0 ∧
      ∀ z₀ ∈ ball (0 : ℂ) 1,
        (-u₀ z₀).toENNReal = ∫⁻ a in ball (0 : ℂ) 1, erealGreenPotentialKernel z₀ a ∂μ := by
  let wk : ℕ → ℂ → ℝ := fun k z ↦ (max (u₀ z) (-(k : EReal))).toReal
  have hwk_ereal : ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
      (wk k z : EReal) = max (u₀ z) (-(k : EReal)) := fun k z hz ↦ by
    have htop : max (u₀ z) (-(k : EReal)) ≠ ⊤ :=
      (max_lt (hu₀.lt_top hz) (by simpa using EReal.coe_lt_top (-(k : ℝ)))).ne
    have hbot : max (u₀ z) (-(k : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (by simpa using EReal.bot_lt_coe (-(k : ℝ))) le_sup_right).ne'
    exact EReal.coe_toReal htop hbot
  have hwk_sub : ∀ k, IsSubharmonicERealOn (fun z ↦ (wk k z : EReal)) (ball (0 : ℂ) 1) :=
    fun k ↦ by
      have hc : IsSubharmonicERealOn (fun _ : ℂ ↦ (-(k : EReal))) (ball (0 : ℂ) 1) := by
        simpa using isSubharmonicERealOn_coe_const (E := ℂ) (-(k : ℝ)) (ball (0 : ℂ) 1)
      exact (hu₀.max hc).congr fun z hz ↦ (hwk_ereal k z hz).symm
  have hwk_bdd : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) 1, -(k : ℝ) ≤ wk k z ∧ wk k z ≤ 0 := fun k z hz ↦ by
    rw [← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff, hwk_ereal k z hz]
    exact ⟨by simp, max_le (hnp z hz) (by simp)⟩
  have hwk_anti : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, wk (k + 1) z ≤ wk k z := fun k z hz ↦ by
    rw [← EReal.coe_le_coe_iff, hwk_ereal (k + 1) z hz, hwk_ereal k z hz]
    refine max_le_max le_rfl ?_
    have hle : (-(k + 1 : ℝ) : EReal) ≤ (-(k : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    simpa using hle
  have hwk_le_u₀ : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, u₀ z ≠ ⊥ → -wk k z ≤ -(u₀ z).toReal :=
    fun k z hz hnb ↦ neg_le_neg <| EReal.coe_le_coe_iff.mp <| by
      rw [hwk_ereal k z hz, EReal.coe_toReal (hu₀.ne_top hz) hnb]; exact le_max_left _ _
  have hwk_rad0 : ∀ k,
      Tendsto (fun r : ℝ ↦ ∫ θ, (-wk k ((r : ℂ) * circleChar θ)) ∂unitCircleMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := fun k ↦ by
    refine squeeze_zero' ?_ ?_ hrad0
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact integral_nonneg fun θ ↦
        neg_nonneg.mpr (hwk_bdd k _ (mul_circleChar_mem_ball' hr.1.le hr.2 θ)).2
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      obtain ⟨hwm, _⟩ := bounded_subharmonic_ball_and_circle_le (Nat.cast_nonneg k) (hwk_sub k)
        (hwk_bdd k)
      have hwk_int : Integrable (fun θ ↦ -wk k ((r : ℂ) * circleChar θ)) unitCircleMeasure := by
        refine (integrable_const (k : ℝ)).mono' ?_ (Eventually.of_forall fun θ ↦ ?_)
        · have heq : (fun θ ↦ -wk k ((r : ℂ) * circleChar θ)) =
              fun θ ↦ -((ball (0 : ℂ) 1).indicator (wk k) ((r : ℂ) * circleChar θ)) :=
            funext fun θ ↦ by rw [indicator_of_mem (mul_circleChar_mem_ball' hr.1.le hr.2 θ)]
          rw [heq]
          exact (hwm.comp (continuous_const.mul continuous_circleChar).measurable).neg
            |>.aestronglyMeasurable
        · have hb := hwk_bdd k _ (mul_circleChar_mem_ball' hr.1.le hr.2 θ)
          rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr hb.2)]; linarith [hb.1]
      exact integral_mono_ae hwk_int
        (integrable_toReal_radial_of_isSubharmonicERealOn hu₀ ⟨z₁, hz₁, hne_bot⟩ hr).neg
        ((ae_ne_bot_radial_of_isSubharmonicERealOn hu₀ ⟨z₁, hz₁, hne_bot⟩ hr).mono fun θ hnb ↦
          hwk_le_u₀ k _ (mul_circleChar_mem_ball' hr.1.le hr.2 θ) hnb)
  let X : Set ℂ := closedBall (0 : ℂ) 1
  have hex_k : ∀ k, ∃ ν : Measure X, IsFiniteMeasure ν ∧
      ν univ ≤ ENNReal.ofReal
        ((16 * Real.pi / (1 - ((1 + ‖z₁‖) / 2) ^ 2)) * (-(u₀ z₁).toReal)) ∧
      ∀ z₀ ∈ ball (0 : ℂ) 1, ∀ ρ : ℝ, 0 < ρ → ρ < (1 - ‖z₀‖) / 2 →
        Real.circleAverage (fun z ↦ -wk k z) z₀ ρ =
          ∫ x : X, regularizedGreenWeight z₀ ρ x.1 ∂ν := fun k ↦ by
    obtain ⟨ν, hν_fin, hν_mass, hν_eq⟩ := exists_riesz_measure_of_bounded_subharmonic
      (Nat.cast_nonneg k) (hwk_sub k) (hwk_bdd k) hz₁
    refine ⟨ν, hν_fin, hν_mass.trans (ENNReal.ofReal_le_ofReal ?_),
      fun z₀ hz₀ ρ hρ hρ_lt ↦ (hν_eq z₀ hz₀ ρ hρ hρ_lt).2 (hwk_rad0 k)⟩
    have hhalf : (1 + ‖z₁‖) / 2 < 1 := by linarith [mem_ball_zero_iff.mp hz₁]
    exact mul_le_mul_of_nonneg_left (hwk_le_u₀ k z₁ hz₁ hne_bot)
      (div_nonneg (by positivity) (by nlinarith [norm_nonneg z₁]))
  choose νk hνk_fin hνk_mass hνk_eq using hex_k
  set C₁ : ℝ := (16 * Real.pi / (1 - ((1 + ‖z₁‖) / 2) ^ 2)) * (-(u₀ z₁).toReal)
  have hC₁_nn : 0 ≤ C₁ := by
    have hhalf : (1 + ‖z₁‖) / 2 < 1 := by linarith [mem_ball_zero_iff.mp hz₁]
    have hu₀_z₁_np : (u₀ z₁).toReal ≤ 0 := EReal.coe_nonpos.mp
      (EReal.coe_toReal (hu₀.ne_top hz₁) hne_bot ▸ hnp z₁ hz₁)
    exact mul_nonneg (div_nonneg (by positivity) (by nlinarith [norm_nonneg z₁]))
      (neg_nonneg.mpr hu₀_z₁_np)
  have htight_k : IsTightMeasureSet (Set.range νk) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦
      ⟨univ, isCompact_univ, fun _ _ ↦ by simp⟩
  obtain ⟨νX, ψ, hνX_fin, hψ_mono, _, hweak_k⟩ :=
    TauCeti.finite_measure_subseq_limit νk C₁.toNNReal hνk_mass htight_k
  let _ : IsFiniteMeasure νX := hνX_fin
  have hreg_eq : ∀ z₀ ∈ ball (0 : ℂ) 1, ∀ ρ : ℝ, 0 < ρ → ρ < (1 - ‖z₀‖) / 2 →
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (-u₀ (circleMap z₀ ρ θ)).toENNReal) =
        ∫⁻ x : X, ENNReal.ofReal (regularizedGreenWeight z₀ ρ x.1) ∂νX :=
    fun z₀ hz₀ ρ hρ hρ_lt ↦ by
      have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
      have hcb : closedBall z₀ ρ ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦ mem_ball_zero_iff.mpr <| by
        have h1 := mem_closedBall.mp hζ; rw [dist_eq_norm] at h1
        calc ‖ζ‖ ≤ ‖z₀‖ + ‖ζ - z₀‖ := by simpa using norm_add_le z₀ (ζ - z₀)
          _ < 1 := by linarith
      let g₀ : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun x : X ↦ regularizedGreenWeight z₀ ρ x.1,
          continuousOn_univ.mp <| continuousOn_regularizedGreenWeight.comp
            ((continuous_const (y := (z₀, ρ))).prodMk continuous_subtype_val).continuousOn
            fun x _ ↦ ⟨⟨hz₀_lt, hρ, hρ_lt⟩, x.2⟩⟩
      have hrhs_tend : Tendsto (fun j ↦ ENNReal.ofReal
          (∫ x : X, regularizedGreenWeight z₀ ρ x.1 ∂νk (ψ j))) atTop
          (𝓝 (∫⁻ x : X, ENNReal.ofReal (regularizedGreenWeight z₀ ρ x.1) ∂νX)) := by
        have hconv := ofReal_integral_eq_lintegral_ofReal (g₀.integrable (μ := νX))
          (Eventually.of_forall fun x : X ↦ regularizedGreenWeight_nonneg hz₀ hρ hρ_lt x.2)
        change ENNReal.ofReal (∫ x : X, g₀ x ∂νX) =
          ∫⁻ x : X, ENNReal.ofReal (regularizedGreenWeight z₀ ρ x.1) ∂νX at hconv
        rw [← hconv]
        exact (ENNReal.continuous_ofReal.tendsto _).comp (hweak_k g₀)
      have hlhs_mono : Monotone (fun j (θ : ℝ) ↦
          ENNReal.ofReal (-wk (ψ j) (circleMap z₀ ρ θ))) := fun a b hab θ ↦ by
        have hm : circleMap z₀ ρ θ ∈ ball (0 : ℂ) 1 :=
          hcb (sphere_subset_closedBall (circleMap_mem_sphere z₀ hρ.le θ))
        have hanti : Antitone (fun k ↦ wk k (circleMap z₀ ρ θ)) :=
          antitone_nat_of_succ_le fun k ↦ hwk_anti k _ hm
        exact ENNReal.ofReal_le_ofReal (neg_le_neg (hanti (hψ_mono.monotone hab)))
      have hlhs_meas : ∀ j, Measurable (fun θ : ℝ ↦
          ENNReal.ofReal (-wk (ψ j) (circleMap z₀ ρ θ))) := fun j ↦ by
        obtain ⟨hwm, _⟩ := bounded_subharmonic_ball_and_circle_le (Nat.cast_nonneg (ψ j))
          (hwk_sub (ψ j)) (hwk_bdd (ψ j))
        have heq : (fun θ : ℝ ↦ -wk (ψ j) (circleMap z₀ ρ θ)) =
            fun θ : ℝ ↦ -((ball (0 : ℂ) 1).indicator (wk (ψ j)) (circleMap z₀ ρ θ)) :=
          funext fun θ ↦ by
            rw [indicator_of_mem (hcb (sphere_subset_closedBall (circleMap_mem_sphere z₀ hρ.le θ)))]
        rw [show (fun θ : ℝ ↦ ENNReal.ofReal (-wk (ψ j) (circleMap z₀ ρ θ))) =
          ENNReal.ofReal ∘ fun θ : ℝ ↦ -wk (ψ j) (circleMap z₀ ρ θ) from rfl, heq]
        exact ENNReal.measurable_ofReal.comp
          (hwm.comp (continuous_circleMap z₀ ρ).measurable).neg
      have hlhs_sup : ∀ θ : ℝ, (⨆ j, ENNReal.ofReal (-wk (ψ j) (circleMap z₀ ρ θ))) =
          (-u₀ (circleMap z₀ ρ θ)).toENNReal := fun θ ↦ by
        set ζ := circleMap z₀ ρ θ
        have hζ : ζ ∈ ball (0 : ℂ) 1 :=
          hcb (sphere_subset_closedBall (circleMap_mem_sphere z₀ hρ.le θ))
        rcases eq_or_ne (u₀ ζ) ⊥ with hb | hnb
        · rw [hb, EReal.neg_bot, EReal.toENNReal_top]
          by_contra hfin
          set M : ℝ := (⨆ j, ENNReal.ofReal (-wk (ψ j) ζ)).toReal
          obtain ⟨j, hj⟩ : ∃ j, M < (ψ j : ℝ) := by
            obtain ⟨N, hN⟩ := exists_nat_gt M
            exact ⟨N, hN.trans_le (Nat.cast_le.mpr (hψ_mono.id_le N))⟩
          have hw_val : -wk (ψ j) ζ = (ψ j : ℝ) := by
            have he := hwk_ereal (ψ j) ζ hζ
            rw [hb, max_eq_right bot_le] at he
            have hr : wk (ψ j) ζ = -(ψ j : ℝ) := EReal.coe_eq_coe_iff.mp (by simpa using he)
            linarith
          have hle := le_iSup (fun i ↦ ENNReal.ofReal (-wk (ψ i) ζ)) j
          rw [hw_val] at hle
          linarith [(ENNReal.ofReal_le_iff_le_toReal hfin).mp hle]
        · lift u₀ ζ to ℝ using ⟨hu₀.ne_top hζ, hnb⟩ with r hr
          obtain ⟨N, hN⟩ := exists_nat_gt (-r)
          refine le_antisymm (iSup_le fun j ↦ ?_) ?_
          · have he := hwk_ereal (ψ j) ζ hζ; rw [← hr] at he
            have hge : r ≤ wk (ψ j) ζ := EReal.coe_le_coe_iff.mp (he ▸ le_max_left _ _)
            rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
            exact ENNReal.ofReal_le_ofReal (neg_le_neg hge)
          · refine le_trans ?_ (le_iSup (fun j ↦ ENNReal.ofReal (-wk (ψ j) ζ)) N)
            have he := hwk_ereal (ψ N) ζ hζ; rw [← hr] at he
            have hpsi_gt : -r < (ψ N : ℝ) := hN.trans_le (Nat.cast_le.mpr (hψ_mono.id_le N))
            have hle_r : (-(ψ N : EReal)) ≤ (r : EReal) := by
              have h1 : (-(ψ N : ℝ) : EReal) ≤ (r : EReal) :=
                EReal.coe_le_coe_iff.mpr (by linarith)
              simpa using h1
            rw [max_eq_left hle_r] at he
            rw [EReal.coe_eq_coe_iff.mp he, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      have hlhs_eq : ∀ j, ENNReal.ofReal (Real.circleAverage (fun z ↦ -wk (ψ j) z) z₀ ρ) =
          (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (-wk (ψ j) (circleMap z₀ ρ θ)) := fun j ↦ by
        obtain ⟨hwm, _⟩ := bounded_subharmonic_ball_and_circle_le (Nat.cast_nonneg (ψ j))
          (hwk_sub (ψ j)) (hwk_bdd (ψ j))
        have hγ_int : IntegrableOn (fun θ : ℝ ↦ -wk (ψ j) (circleMap z₀ ρ θ))
            (Ioc 0 (2 * Real.pi)) volume := by
          refine (integrableOn_const (C := (ψ j : ℝ))
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
          · have heq : (fun θ : ℝ ↦ -wk (ψ j) (circleMap z₀ ρ θ)) =
                fun θ : ℝ ↦ -((ball (0 : ℂ) 1).indicator (wk (ψ j)) (circleMap z₀ ρ θ)) :=
              funext fun θ ↦ by
                rw [indicator_of_mem
                  (hcb (sphere_subset_closedBall (circleMap_mem_sphere z₀ hρ.le θ)))]
            rw [heq]
            exact (hwm.comp (continuous_circleMap z₀ ρ).measurable).neg
              |>.aestronglyMeasurable.restrict
          · exact ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ by
              have hb := hwk_bdd (ψ j) _
                (hcb (sphere_subset_closedBall (circleMap_mem_sphere z₀ hρ.le θ)))
              rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr hb.2)]; linarith [hb.1]
        rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
          ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
          ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
          ofReal_integral_eq_lintegral_ofReal hγ_int (ae_restrict_of_forall_mem measurableSet_Ioc
            fun θ _ ↦ neg_nonneg.mpr (hwk_bdd (ψ j) _
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere z₀ hρ.le θ)))).2)]
      have hlhs_tend : Tendsto (fun j ↦
          ENNReal.ofReal (Real.circleAverage (fun z ↦ -wk (ψ j) z) z₀ ρ)) atTop
          (𝓝 ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (-u₀ (circleMap z₀ ρ θ)).toENNReal)) := by
        simp_rw [hlhs_eq, ← hlhs_sup]
        rw [lintegral_iSup hlhs_meas hlhs_mono, ENNReal.mul_iSup]
        exact tendsto_atTop_iSup (fun a b hab ↦ mul_le_mul_of_nonneg_left
          (lintegral_mono fun θ ↦ hlhs_mono hab θ) zero_le)
      exact tendsto_nhds_unique (hlhs_tend.congr fun j ↦ by rw [hνk_eq (ψ j) z₀ hz₀ ρ hρ hρ_lt])
        hrhs_tend
  set S_in : Set X := {x : X | x.1 ∈ ball (0 : ℂ) 1}
  set S_bd : Set X := {x : X | ‖x.1‖ = 1}
  have hS_in_m : MeasurableSet S_in := measurableSet_ball.preimage continuous_subtype_val.measurable
  have hS_bd_m : MeasurableSet S_bd :=
    isClosed_eq continuous_subtype_val.norm continuous_const |>.measurableSet
  have hpart : S_in ∪ S_bd = univ ∧ Disjoint S_in S_bd := ⟨by
    ext x; simp only [S_in, S_bd, mem_union, mem_ofPred, mem_ball_zero_iff, mem_univ, iff_true]
    exact (mem_closedBall_zero_iff.mp x.2).lt_or_eq,
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ (mem_ball_zero_iff.mp hx1).ne hx2⟩
  have hpk_meas : ∀ z₀ : ℂ, Measurable (fun x : X ↦
      ENNReal.ofReal (poissonKernel 0 z₀ x.1)) := fun z₀ ↦
    ENNReal.measurable_ofReal.comp
      ((measurable_poissonKernel_zero_right z₀).comp continuous_subtype_val.measurable)
  have hpt_rep : ∀ z₀ ∈ ball (0 : ℂ) 1,
      (-u₀ z₀).toENNReal =
        (∫⁻ x in S_in, erealGreenPotentialKernel z₀ x.1 ∂νX) +
          ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            ∫⁻ x in S_bd, ENNReal.ofReal (poissonKernel 0 z₀ x.1) ∂νX := fun z₀ hz₀ ↦ by
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    let ρn : ℕ → ℝ := fun n ↦ (1 - ‖z₀‖) / ((n : ℝ) + 3)
    have hρn_pos : ∀ n, 0 < ρn n := fun n ↦ div_pos (sub_pos.mpr hz₀_lt) (by positivity)
    have hρn_lt : ∀ n, ρn n < (1 - ‖z₀‖) / 2 := fun n ↦
      div_lt_div_of_pos_left (sub_pos.mpr hz₀_lt) two_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hρn_anti : Antitone ρn := fun a b hab ↦
      div_le_div_of_nonneg_left (sub_pos.mpr hz₀_lt).le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 3)
    have hρn_zero : Tendsto ρn atTop (𝓝 0) := by
      simpa [ρn, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).const_mul (1 - ‖z₀‖)
    have hsplit : ∀ n, (∫⁻ x : X, ENNReal.ofReal (regularizedGreenWeight z₀ (ρn n) x.1) ∂νX) =
        (∫⁻ x in S_in, ENNReal.ofReal (regularizedGreenWeight z₀ (ρn n) x.1) ∂νX) +
          ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            ∫⁻ x in S_bd, ENNReal.ofReal (poissonKernel 0 z₀ x.1) ∂νX := fun n ↦ by
      rw [← setLIntegral_univ, ← hpart.1, lintegral_union hS_bd_m hpart.2,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      refine setLIntegral_congr_fun hS_bd_m fun x hx ↦ ?_
      rw [regularizedGreenWeight_of_norm_eq_one (ρn n) hx, ENNReal.ofReal_mul (by positivity)]
    have hin_mono : Monotone (fun n (x : X) ↦
        S_in.indicator (fun y ↦ ENNReal.ofReal (regularizedGreenWeight z₀ (ρn n) y.1)) x) :=
      fun a b hab x ↦ by
        by_cases hx : x ∈ S_in
        · simp only [indicator_of_mem hx]
          exact (tendsto_regularizedGreenWeight_zero hz₀ hx hρn_pos hρn_anti hρn_zero).1 hab
        · simp [indicator_of_notMem hx]
    have hin_meas : ∀ n, Measurable (fun x : X ↦
        S_in.indicator (fun y ↦ ENNReal.ofReal (regularizedGreenWeight z₀ (ρn n) y.1)) x) :=
      fun n ↦ (ENNReal.measurable_ofReal.comp
        (continuousOn_univ.mp <| continuousOn_regularizedGreenWeight.comp
          ((continuous_const (y := (z₀, ρn n))).prodMk continuous_subtype_val).continuousOn
          fun x _ ↦ ⟨⟨hz₀_lt, hρn_pos n, hρn_lt n⟩, x.2⟩).measurable).indicator hS_in_m
    have hin_sup : ∀ x : X, (⨆ n, S_in.indicator
        (fun y ↦ ENNReal.ofReal (regularizedGreenWeight z₀ (ρn n) y.1)) x) =
        S_in.indicator (fun y ↦ erealGreenPotentialKernel z₀ y.1) x := fun x ↦ by
      by_cases hx : x ∈ S_in
      · simp only [indicator_of_mem hx]
        exact (tendsto_regularizedGreenWeight_zero hz₀ hx hρn_pos hρn_anti hρn_zero).2
      · simp [indicator_of_notMem hx]
    have hrhs_tend : Tendsto (fun n ↦
        ∫⁻ x : X, ENNReal.ofReal (regularizedGreenWeight z₀ (ρn n) x.1) ∂νX) atTop
        (𝓝 ((∫⁻ x in S_in, erealGreenPotentialKernel z₀ x.1 ∂νX) +
          ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            ∫⁻ x in S_bd, ENNReal.ofReal (poissonKernel 0 z₀ x.1) ∂νX)) := by
      simp_rw [hsplit, ← lintegral_indicator hS_in_m]
      have hsup_int := lintegral_iSup (μ := νX) hin_meas hin_mono
      simp_rw [hin_sup] at hsup_int
      rw [hsup_int]
      exact (tendsto_atTop_iSup (fun a b hab ↦ lintegral_mono (hin_mono hab))).add
        tendsto_const_nhds
    set Rval := (∫⁻ x in S_in, erealGreenPotentialKernel z₀ x.1 ∂νX) +
      ENNReal.ofReal ((2 * Real.pi)⁻¹) *
        ∫⁻ x in S_bd, ENNReal.ofReal (poissonKernel 0 z₀ x.1) ∂νX
    have hpsh := (isSubharmonicERealOn_iff_isPlurisubharmonicOn isOpen_ball).mp hu₀
    have hle_u₀ : Rval ≤ (-u₀ z₀).toENNReal := by
      refine le_of_tendsto hrhs_tend (Eventually.of_forall fun n ↦ ?_)
      rw [← hreg_eq z₀ hz₀ (ρn n) (hρn_pos n) (hρn_lt n)]
      have hD : (fun ζ : ℂ ↦ z₀ + ζ • (ρn n : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 := by
        rintro _ ⟨ζ, hζ, rfl⟩; refine mem_ball_zero_iff.mpr ?_
        have h1 : ‖ζ • (ρn n : ℂ)‖ ≤ ρn n := by
          rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρn_pos n).le]
          exact mul_le_of_le_one_left (hρn_pos n).le (mem_closedBall_zero_iff.mp hζ)
        calc ‖z₀ + ζ • (ρn n : ℂ)‖ ≤ ‖z₀‖ + ‖ζ • (ρn n : ℂ)‖ := norm_add_le _ _
          _ < 1 := by linarith [hρn_lt n]
      have hdef := hpsh.deficit_lintegral_le hz₀ hD (M := 0) fun θ _ ↦
        (hnp _ (hD ⟨circleMap 0 1 θ,
          sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ), rfl⟩)).trans_eq
          EReal.coe_zero.symm
      simpa [circleMap, smul_eq_mul, mul_comm, EReal.coe_zero, zero_sub] using hdef
    have hc_le_R : ∀ c : ℝ, 0 ≤ c → u₀ z₀ < ((-c : ℝ) : EReal) → ENNReal.ofReal c ≤ Rval :=
      fun c _ hlt_c ↦ by
        have husc_z₀ := hu₀.upperSemicontinuousOn z₀ hz₀ ((-c : ℝ) : EReal) hlt_c
        rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hz₀)] at husc_z₀
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.eventually_nhds_iff.mp husc_z₀
        refine ge_of_tendsto hrhs_tend ?_
        filter_upwards [hρn_zero.eventually (gt_mem_nhds hη_pos)] with n hn
        rw [← hreg_eq z₀ hz₀ (ρn n) (hρn_pos n) (hρn_lt n)]
        have hconst : ENNReal.ofReal c = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ _ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm (ENNReal.ofReal c),
            ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
        rw [hconst]
        refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_)
          zero_le
        have hd : dist (circleMap z₀ (ρn n) θ) z₀ < η := by
          simp [circleMap, abs_of_pos (hρn_pos n), hn]
        rw [← EReal.real_coe_toENNReal]
        exact EReal.toENNReal_le_toENNReal (by
          have h1 := EReal.neg_le_neg_iff.mpr (hη_sub hd).le
          rwa [← EReal.coe_neg, neg_neg] at h1)
    refine le_antisymm ?_ hle_u₀
    rcases eq_or_ne (u₀ z₀) ⊥ with hbot | hnbot
    · rw [hbot, EReal.neg_bot, EReal.toENNReal_top, top_le_iff]
      by_contra hfin
      obtain ⟨N, hN⟩ := exists_nat_gt Rval.toReal
      have hle_N := hc_le_R (N : ℝ) (Nat.cast_nonneg N) (hbot ▸ EReal.bot_lt_coe (-(N : ℝ)))
      linarith [(ENNReal.ofReal_le_iff_le_toReal hfin).mp hle_N]
    · lift u₀ z₀ to ℝ using ⟨hu₀.ne_top hz₀, hnbot⟩ with r₀ hr₀
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      rcases le_or_gt (-r₀) (ε : ℝ) with hsmall | hbig
      · exact (ENNReal.ofReal_le_ofReal hsmall).trans
          (by rw [ENNReal.ofReal_coe_nnreal]; exact le_add_self)
      · have hle_c := hc_le_R (-r₀ - (ε : ℝ)) (by linarith)
          (EReal.coe_lt_coe_iff.mpr (by linarith))
        calc ENNReal.ofReal (-r₀)
            = ENNReal.ofReal (-r₀ - (ε : ℝ)) + (ε : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal,
                ← ENNReal.ofReal_add (by linarith) (NNReal.coe_nonneg ε)]
              congr 1; ring
          _ ≤ Rval + (ε : ℝ≥0∞) := by gcongr
  have hS_bd_zero : νX S_bd = 0 := by
    have hmul_zero : ENNReal.ofReal ((2 * Real.pi)⁻¹) * νX S_bd = 0 := by
      refine le_antisymm ?_ zero_le
      have hrad0_enn : Tendsto
          (fun r : ℝ ↦ ENNReal.ofReal (∫ θ, (-(u₀ ((r : ℂ) * circleChar θ)).toReal)
            ∂unitCircleMeasure)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hrad0
        rw [ENNReal.ofReal_zero] at h1; exact h1
      refine ge_of_tendsto hrad0_enn ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have h1_int : ∀ x ∈ S_bd, ∫⁻ θ,
          ENNReal.ofReal (poissonKernel 0 ((r : ℂ) * circleChar θ) x.1) ∂unitCircleMeasure = 1 :=
        fun x hx ↦ by
          obtain ⟨ψ, hψ⟩ : ∃ ψ : AddCircle (1 : ℝ), circleChar ψ = x.1 := by
            obtain ⟨ψ, hψ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective
              ⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩
            exact ⟨ψ, by
              rw [circleChar_eq_toCircle, ← AddCircle.homeomorphCircle_apply one_ne_zero ψ]
              exact congrArg Subtype.val hψ⟩
          rw [← hψ]
          have hpt : ∀ θ, poissonKernel 0 ((r : ℂ) * circleChar θ) (circleChar ψ) =
              poissonKernel 0 ((r : ℂ) * circleChar ψ) (circleChar θ) := fun θ ↦ by
            rw [poissonKernel_mul_circleChar_eq, poissonKernel_mul_circleChar_eq,
              ← neg_sub ψ θ, PolydiscHardyCore.poissonKernel_neg]
          simp_rw [hpt]
          have hz_r := mul_circleChar_mem_ball' hr.1.le hr.2 ψ
          have hc_pk := continuous_poissonKernel_circleChar fun hs ↦
            (mem_ball_zero_iff.mp hz_r).ne (mem_sphere_zero_iff_norm.mp hs)
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hc_pk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall fun θ ↦
              poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hz_r).le θ),
            integral_poissonKernel_circleChar_eq_one hz_r, ENNReal.ofReal_one]
      have hswap_m : Measurable (Function.uncurry fun (x : X) (θ : AddCircle (1 : ℝ)) ↦
          ENNReal.ofReal (poissonKernel 0 ((r : ℂ) * circleChar θ) x.1)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_poissonKernel_radial_pair r).comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).measurable)
      have hbd_eq : ENNReal.ofReal ((2 * Real.pi)⁻¹) * νX S_bd =
          ∫⁻ θ, ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            (∫⁻ x in S_bd, ENNReal.ofReal (poissonKernel 0 ((r : ℂ) * circleChar θ) x.1) ∂νX)
              ∂unitCircleMeasure := by
        have h1 : νX S_bd = ∫⁻ x in S_bd,
            (∫⁻ θ, ENNReal.ofReal (poissonKernel 0 ((r : ℂ) * circleChar θ) x.1)
              ∂unitCircleMeasure) ∂νX := by
          rw [← setLIntegral_one S_bd]
          exact setLIntegral_congr_fun hS_bd_m (fun x hx ↦ (h1_int x hx).symm)
        rw [h1, lintegral_lintegral_swap hswap_m.aemeasurable,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hbd_eq]
      have hae_congr : (fun θ ↦ (-u₀ ((r : ℂ) * circleChar θ)).toENNReal) =ᵐ[unitCircleMeasure]
          fun θ ↦ ENNReal.ofReal (-(u₀ ((r : ℂ) * circleChar θ)).toReal) :=
        (ae_ne_bot_radial_of_isSubharmonicERealOn hu₀ ⟨z₁, hz₁, hne_bot⟩ hr).mono fun θ hnb ↦ by
          dsimp only
          have hz_θ := mul_circleChar_mem_ball' hr.1.le hr.2 θ
          rw [← EReal.coe_toReal (hu₀.ne_top hz_θ) hnb, ← EReal.coe_neg,
            EReal.real_coe_toENNReal, EReal.toReal_coe]
      have hneg_int : Integrable (fun θ ↦ -(u₀ ((r : ℂ) * circleChar θ)).toReal)
          unitCircleMeasure :=
        (integrable_toReal_radial_of_isSubharmonicERealOn hu₀ ⟨z₁, hz₁, hne_bot⟩ hr).neg
      rw [ofReal_integral_eq_lintegral_ofReal hneg_int
        ((ae_ne_bot_radial_of_isSubharmonicERealOn hu₀ ⟨z₁, hz₁, hne_bot⟩ hr).mono fun θ hnb ↦ by
          have hz_θ := mul_circleChar_mem_ball' hr.1.le hr.2 θ
          exact neg_nonneg.mpr (EReal.coe_nonpos.mp
            (EReal.coe_toReal (hu₀.ne_top hz_θ) hnb ▸ hnp _ hz_θ))),
        ← lintegral_congr_ae hae_congr]
      exact lintegral_mono fun θ ↦ by
        rw [hpt_rep _ (mul_circleChar_mem_ball' hr.1.le hr.2 θ)]; exact le_add_self
    exact (mul_eq_zero.mp hmul_zero).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let μ : Measure ℂ := Measure.map Subtype.val (νX.restrict S_in)
  have hemb : MeasurableEmbedding (Subtype.val : X → ℂ) :=
    MeasurableEmbedding.subtype_coe (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).measurableSet
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ Subtype.val
  refine ⟨μ, inferInstance, ?_, fun z₀ hz₀ ↦ ?_⟩
  · rw [Measure.map_apply continuous_subtype_val.measurable measurableSet_ball.compl,
      Measure.restrict_apply (measurableSet_ball.compl.preimage continuous_subtype_val.measurable),
      show Subtype.val ⁻¹' (ball (0 : ℂ) 1)ᶜ ∩ S_in = ∅ by ext x; simp [S_in], measure_empty]
  · rw [hpt_rep z₀ hz₀, setLIntegral_measure_zero S_bd _ hS_bd_zero, mul_zero, add_zero]
    dsimp [μ]; rw [← lintegral_indicator measurableSet_ball, hemb.lintegral_map]
    exact setLIntegral_congr_fun hS_in_m fun x hx ↦
      (indicator_of_mem (show x.1 ∈ ball (0 : ℂ) 1 from hx) _).symm
end RieszGreen
end Papers.arxiv_1105_4374
end
