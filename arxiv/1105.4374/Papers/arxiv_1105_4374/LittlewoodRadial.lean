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

public import Papers.arxiv_1105_4374.RieszMeasure
public import Papers.arxiv_1105_4374.RonkinVitali

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Littlewood's Radial Limit Theorem and Subharmonic Poisson Majorization

Completes Littlewood's 1928 radial limit theorem (`ae_tendsto_radial_subharmonicEReal`), boundary
integrability (`integrable_subharmonicRadialBoundaryValue`), and Smirnov–Privalov Poisson
majorization (`subharmonicEReal_le_diskPoissonIntegral_of_unifIntegrable_pos`) on
`Metric.ball (0 : ℂ) 1` for Section 2 of Marković's `arXiv:1105.4374v3`.

## Source correspondence

* `main.tex` lines 574–624 (Section 2, Lemma 2.1).

## Formalization notes

None for the results in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_1105_4374

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar norm_circleChar continuous_circleChar)
open scoped ENNReal NNReal Real ComplexConjugate

private instance instFactPosOneRealLR : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma mul_circleChar_mem_ball' {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hrR

private def circleArgOne' (z : ℂ) : AddCircle (1 : ℝ) :=
  AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero
    (Complex.arg z : AddCircle (2 * Real.pi))

private lemma measurable_circleArgOne' : Measurable circleArgOne' :=
  (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne'
    one_ne_zero).continuous.measurable.comp
    (QuotientAddGroup.continuous_mk.measurable.comp Complex.measurable_arg)

private lemma circleChar_circleArgOne' {z : ℂ} (hz : z ≠ 0) :
    circleChar (circleArgOne' z) = z / ‖z‖ := by
  rw [circleChar_eq_toCircle, circleArgOne', AddCircle.homeomorphAddCircle_apply_mk,
    AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hmul : 2 * Real.pi / (1 : ℝ) * (Complex.arg z * ((2 * Real.pi)⁻¹ * 1)) = Complex.arg z := by
    field_simp [Real.two_pi_pos.ne']
  rw [hmul]; have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  exact mul_left_cancel₀ hn (by rw [mul_div_cancel₀ _ hn, Complex.norm_mul_exp_arg_mul_I])

/-! ### Section 1: Almost-Everywhere Radial Vanishing of Unit-Disk Green Potentials -/

section GreenPotentialRadial

private lemma four_mul_abs_le_norm_circleChar_sub_one {t : ℝ} (ht : t ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    4 * |t| ≤ ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖ := by
  have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hsq : ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * t) ^ 2 := by
    rw [PolydiscHardyCore.circleChar_coe_real, Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp (2 * ↑Real.pi * I * ↑t) - 1).re =
        Real.cos (2 * Real.pi * t) - 1 := by
      rw [show (2 * ↑Real.pi * I * ↑t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
        sub_re, Complex.exp_ofReal_mul_I_re, one_re]
    have him : (Complex.exp (2 * ↑Real.pi * I * ↑t) - 1).im =
        Real.sin (2 * Real.pi * t) := by
      rw [show (2 * ↑Real.pi * I * ↑t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
        sub_im, Complex.exp_ofReal_mul_I_im, one_im, sub_zero]
    rw [hre, him]
    have h2 : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul,
        ← Real.sin_sq_add_cos_sq (Real.pi * t)]
      ring
    have hs2 : Real.sin (2 * Real.pi * t) ^ 2 =
        4 * Real.sin (Real.pi * t) ^ 2 * (1 - Real.sin (Real.pi * t) ^ 2) := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul,
        ← Real.sin_sq_add_cos_sq (Real.pi * t)]
      ring
    calc (Real.cos (2 * Real.pi * t) - 1) * (Real.cos (2 * Real.pi * t) - 1) +
          Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)
        = (Real.cos (2 * Real.pi * t) - 1) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 := by ring
      _ = 4 * Real.sin (Real.pi * t) ^ 2 := by rw [h2, hs2]; ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_sin : ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs,
      hsqrt4] at h
  rw [hnorm_sin]
  have hsin := Real.mul_le_sin (x := Real.pi * |t|) (by positivity)
    (by nlinarith [Real.pi_pos, habs])
  rw [show 2 / Real.pi * (Real.pi * |t|) = 2 * |t| by field_simp [Real.pi_ne_zero]] at hsin
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hsin ⊢; linarith [hsin.trans (le_abs_self _)]
  · rw [abs_of_neg ht0] at hsin ⊢
    rw [show Real.pi * -t = -(Real.pi * t) by ring, Real.sin_neg] at hsin
    linarith [hsin.trans (neg_le_abs _)]

private def nearFieldKernel (k : ℕ) (a : ℂ) (θ : AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  if ‖circleChar θ - a / ‖a‖‖ < (2 : ℝ) ^ (-(k : ℤ)) then
    if circleChar θ = a / ‖a‖ then ⊤
    else ENNReal.ofReal ((2 * Real.pi)⁻¹ * (2 : ℝ) ^ (k + 2) *
      Real.log (5 * (2 : ℝ) ^ (-(k : ℤ)) / ‖circleChar θ - a / ‖a‖‖))
  else 0

private lemma measurable_nearFieldKernel (k : ℕ) :
    Measurable (Function.uncurry (nearFieldKernel k)) := by
  have hd : Measurable (fun p : ℂ × AddCircle (1 : ℝ) ↦
      ‖circleChar p.2 - p.1 / (‖p.1‖ : ℂ)‖) :=
    ((continuous_circleChar.comp continuous_snd).measurable.sub
      (measurable_fst.div (Complex.continuous_ofReal.comp continuous_fst.norm).measurable)).norm
  have hlt_m : MeasurableSet {p : ℂ × AddCircle (1 : ℝ) |
      ‖circleChar p.2 - p.1 / ‖p.1‖‖ < (2 : ℝ) ^ (-(k : ℤ))} :=
    measurableSet_lt hd measurable_const
  have heq_m : MeasurableSet {p : ℂ × AddCircle (1 : ℝ) |
      circleChar p.2 = p.1 / ‖p.1‖} := by
    have h0 : {p : ℂ × AddCircle (1 : ℝ) | circleChar p.2 = p.1 / ‖p.1‖} =
        {p | ‖circleChar p.2 - p.1 / ‖p.1‖‖ = 0} := by
      ext p; simp [sub_eq_zero]
    rw [h0]; exact measurableSet_eq_fun hd measurable_const
  have hval_m : Measurable (fun p : ℂ × AddCircle (1 : ℝ) ↦
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (2 : ℝ) ^ (k + 2) *
        Real.log (5 * (2 : ℝ) ^ (-(k : ℤ)) / ‖circleChar p.2 - p.1 / ‖p.1‖‖))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_log.comp (measurable_const.div hd)))
  exact Measurable.ite hlt_m (Measurable.ite heq_m measurable_const hval_m) measurable_const

private lemma lintegral_nearFieldKernel_le (k : ℕ) {a : ℂ} (ha0 : a ≠ 0) :
    ∫⁻ θ, nearFieldKernel k a θ ∂unitCircleMeasure ≤ 96 := by
  set δ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set ψ : AddCircle (1 : ℝ) := circleArgOne' a
  have hψ : circleChar ψ = a / ‖a‖ := circleChar_circleArgOne' ha0
  let F0 : AddCircle (1 : ℝ) → ℝ≥0∞ := fun θ ↦
    if ‖circleChar θ - 1‖ < δ then
      if circleChar θ = 1 then ⊤
      else ENNReal.ofReal ((2 * Real.pi)⁻¹ * (2 : ℝ) ^ (k + 2) *
        Real.log (5 * δ / ‖circleChar θ - 1‖))
    else 0
  have hshift_pt : ∀ θ, nearFieldKernel k a θ = F0 (θ - ψ) := fun θ ↦ by
    have hnorm : ‖circleChar (θ - ψ) - 1‖ = ‖circleChar θ - a / ‖a‖‖ := by
      have hmul : circleChar ψ * (circleChar (θ - ψ) - 1) = circleChar θ - circleChar ψ := by
        rw [mul_sub, mul_one, ← PolydiscHardyCore.circleChar_add, add_sub_cancel]
      rw [← hψ, ← hmul, norm_mul, norm_circleChar, one_mul]
    have heq1 : (circleChar (θ - ψ) = 1) ↔ (circleChar θ = a / ‖a‖) := by
      rw [← sub_eq_zero, ← norm_eq_zero, hnorm, norm_eq_zero, sub_eq_zero]
    dsimp [nearFieldKernel, F0, δ]
    rw [hnorm]; simp only [heq1]
  simp_rw [hshift_pt]
  have htrans : ∫⁻ θ, F0 (θ - ψ) ∂unitCircleMeasure = ∫⁻ θ, F0 θ ∂unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    simpa [sub_eq_add_neg] using lintegral_add_right_eq_self
      (μ := @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) F0 (-ψ)
  rw [htrans, PolydiscHardyMaximal.unitCircleMeasure_eq_volume,
    ← AddCircle.lintegral_preimage (T := 1) (-1 / 2) F0,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  let g_m : ℕ → ℝ → ℝ≥0∞ := fun m t ↦
    (Ioo (-(δ * (4 : ℝ) ^ (-(m : ℤ)))) (δ * (4 : ℝ) ^ (-(m : ℤ)))).indicator
      (fun _ ↦ (24 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (k + m)) t
  have hae_t0 : ∀ᵐ t ∂volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2)), t ≠ 0 :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : ℝ)))
  have hdom_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2)),
      F0 (↑t : AddCircle (1 : ℝ)) ≤ ∑' m : ℕ, g_m m t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_t0] with t ht ht0
    dsimp [F0]
    split_ifs with hlt heq1
    · exfalso
      have h4 := four_mul_abs_le_norm_circleChar_sub_one ht
      rw [heq1, sub_self, norm_zero] at h4
      exact (abs_pos.mpr ht0).not_ge (by linarith)
    · have h4 := four_mul_abs_le_norm_circleChar_sub_one ht
      have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have ht_lt_δ : |t| < δ := by linarith
      have hex_n : ∃ n : ℕ, δ * (4 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ |t| := by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos habs_pos hδ_pos)
        refine ⟨N, ?_⟩
        rw [← le_div_iff₀' hδ_pos]
        refine le_trans ?_ hN.le
        rw [one_div]
        have hpow : (N : ℝ) + 1 ≤ (4 : ℝ) ^ (N + 1) := by
          calc (N : ℝ) + 1 ≤ (2 : ℝ) ^ (N + 1) := by
                exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le
            _ ≤ (4 : ℝ) ^ (N + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hinv := inv_anti₀ (by positivity) hpow
        rwa [← zpow_natCast, ← zpow_neg] at hinv
      classical
      let n := Nat.find hex_n
      have hn_ge : δ * (4 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ |t| := Nat.find_spec hex_n
      have hn_lt : |t| < δ * (4 : ℝ) ^ (-(n : ℤ)) := by
        rcases eq_or_ne n 0 with hn0 | hn0
        · rw [hn0]; simpa using ht_lt_δ
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          have hlt_n : m < n := by omega
          rw [hm]; exact not_le.mp (Nat.find_min hex_n hlt_n)
      refine le_trans ?_ (le_tsum (fun m ↦ g_m m t) n)
      have ht_in : t ∈ Ioo (-(δ * (4 : ℝ) ^ (-(n : ℤ)))) (δ * (4 : ℝ) ^ (-(n : ℤ))) :=
        abs_lt.mp hn_lt
      dsimp [g_m]; rw [indicator_of_mem ht_in]
      have hquot_pos : 0 < 5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖ :=
        div_pos (by positivity) (by linarith)
      have hlog_ub : Real.log (5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖) ≤
          6 * (2 : ℝ) ^ n := by
        have hq_le : 5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖ ≤ 5 * (4 : ℝ) ^ n := by
          calc 5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖
              ≤ 5 * δ / (4 * |t|) := div_le_div_of_nonneg_left (by positivity) (by positivity) h4
            _ ≤ 5 * δ / (4 * (δ * (4 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hn_ge (by norm_num))
            _ = 5 * (4 : ℝ) ^ n := by
                have h4n : 4 * (δ * (4 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) = δ * (4 : ℝ) ^ (-(n : ℤ)) := by
                  rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega,
                    zpow_sub₀ (by norm_num), zpow_one]
                  ring
                rw [h4n, div_mul_eq_div_div, mul_div_cancel_right₀ 5 hδ_pos.ne',
                  div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast]
        calc Real.log (5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖)
            ≤ 2 * Real.sqrt (5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖) :=
              log_le_two_mul_sqrt hquot_pos
          _ ≤ 2 * Real.sqrt (5 * (4 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq_le) zero_le_two
          _ = 2 * Real.sqrt 5 * (2 : ℝ) ^ n := by
              have h4_eq : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              rw [Real.sqrt_mul (by norm_num), h4_eq, Real.sqrt_sq (by positivity)]
              ring
          _ ≤ 6 * (2 : ℝ) ^ n := by
              have hs5 : Real.sqrt 5 ≤ 3 := by
                rw [Real.sqrt_le_iff]; norm_num
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
      have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hprod_le : (2 * Real.pi)⁻¹ * (2 : ℝ) ^ (k + 2) *
          Real.log (5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖) ≤
          24 * (2 : ℝ) ^ (k + n) := by
        have hinv1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi_ge
        rcases le_or_gt (Real.log (5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖)) 0
          with hln | hlp
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hln).trans (by positivity)
        · calc (2 * Real.pi)⁻¹ * (2 : ℝ) ^ (k + 2) *
                Real.log (5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖)
              ≤ 1 * (2 : ℝ) ^ (k + 2) * (6 * (2 : ℝ) ^ n) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hinv1 (by positivity)) hlog_ub hlp.le
                  (by positivity)
            _ = 24 * (2 : ℝ) ^ (k + n) := by rw [pow_add, pow_add]; ring
      calc ENNReal.ofReal ((2 * Real.pi)⁻¹ * (2 : ℝ) ^ (k + 2) *
              Real.log (5 * δ / ‖circleChar (t : AddCircle (1 : ℝ)) - 1‖))
          ≤ ENNReal.ofReal ((24 : ℝ) * (2 : ℝ) ^ (k + n)) := ENNReal.ofReal_le_ofReal hprod_le
        _ = (24 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (k + n) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
              ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    · exact bot_le
  have hg_meas : ∀ m, Measurable (g_m m) := fun m ↦ measurable_const.indicator measurableSet_Ioo
  refine (lintegral_mono_ae hdom_ae).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_tsum fun m ↦ (hg_meas m).aemeasurable]
  have hterm : ∀ m : ℕ, ∫⁻ t : ℝ, g_m m t = (48 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ m := fun m ↦ by
    dsimp [g_m]
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
    have hlen : δ * (4 : ℝ) ^ (-(m : ℤ)) - -(δ * (4 : ℝ) ^ (-(m : ℤ))) =
        2 * (2 : ℝ) ^ (-(k : ℤ)) * (4 : ℝ) ^ (-(m : ℤ)) := by dsimp [δ]; ring
    have hval : (24 : ℝ) * (2 : ℝ) ^ (k + m) *
        (2 * (2 : ℝ) ^ (-(k : ℤ)) * (4 : ℝ) ^ (-(m : ℤ))) = 48 * ((2 : ℝ)⁻¹) ^ m := by
      have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [← mul_pow]; congr 1; norm_num
      rw [pow_add, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, h4m, inv_pow]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2k, h2m]; norm_num
    have h24_eq : (24 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (k + m) =
        ENNReal.ofReal ((24 : ℝ) * (2 : ℝ) ^ (k + m)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [hlen, h24_eq, ← ENNReal.ofReal_mul (by positivity), hval,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by simp)
      (by simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm)
  rw [hsub, inv_inv]; norm_num

private lemma erealGreenPotentialKernel_le_nearFieldKernel {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr : r ∈ Icc (1 - (2 : ℝ) ^ (-(k : ℤ))) (1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))))
    (θ : AddCircle (1 : ℝ)) {a : ℂ}
    (ha_near : a ∈ ball ((r : ℂ) * circleChar θ) ((1 - r) / 2)) :
    a ∈ ball (0 : ℂ) 1 ∧ a ≠ 0 ∧
      (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) < 1 - ‖a‖ ∧
      1 - ‖a‖ < (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) ∧
      erealGreenPotentialKernel ((r : ℂ) * circleChar θ) a ≤ nearFieldKernel k a θ := by
  set z : ℂ := (r : ℂ) * circleChar θ
  by_cases hza : z = a
  · subst hza
    have hk_pow_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 4 := by
      have h1 : (-(k : ℤ)) ≤ (-2 : ℤ) := by omega
      exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1).trans_eq (by norm_num)
    have hr_ge : 3 / 4 ≤ r := by linarith [hr.1]
    have h2k1_pos : 0 < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
    have hr_lt : r < 1 := by linarith [hr.2]
    have hz_norm : ‖z‖ = r := by
      dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_circleChar, mul_one]
    have hk2_lt : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hkm1_gt : (2 : ℝ) ^ (-(k : ℤ)) < (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hunit : z / ‖z‖ = circleChar θ := by
      rw [hz_norm]; dsimp [z]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))
    refine ⟨mem_ball_zero_iff.mpr (hz_norm ▸ hr_lt), norm_pos_iff.mp (by linarith),
      by linarith [hr.2], by linarith [hr.1], ?_⟩
    have h2k_pos : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    dsimp [nearFieldKernel]
    simp only [hunit, sub_self, norm_zero, h2k_pos, ↓reduceIte, le_top]
  · obtain ⟨ha_b, ha0, h1, h2, hlt, hbd⟩ := near_field_dyadic_est hk hr θ ha_near hza
    refine ⟨ha_b, ha0, h1, h2, ?_⟩
    have hne' : a ≠ z := Ne.symm hza
    simp only [erealGreenPotentialKernel_def, hne', ↓reduceIte, nearFieldKernel, hlt]
    by_cases hang : circleChar θ = a / ‖a‖
    · simp [hang]
    · simp only [hang, ↓reduceIte]; exact ENNReal.ofReal_le_ofReal (hbd hang)

private lemma measurable_erealGreenPotentialKernel (z : ℂ) :
    Measurable (erealGreenPotentialKernel z) := by
  have hgk_m : Measurable (fun a : ℂ ↦ TauCeti.planarGreenKernel a z) := by
    have heq : (fun a : ℂ ↦ TauCeti.planarGreenKernel a z) = fun a : ℂ ↦
        -(2 * Real.pi)⁻¹ * Real.log ‖z - a‖ -
          -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ a * z‖ :=
      funext fun a ↦ by
        rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
          TauCeti.planarNewtonianKernel_def]
    rw [heq]
    exact (measurable_const.mul (Real.measurable_log.comp
      (continuous_const.sub continuous_id).norm.measurable)).sub
      (measurable_const.mul (Real.measurable_log.comp
        (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.measurable))
  rw [funext (erealGreenPotentialKernel_def z)]
  exact Measurable.ite (measurableSet_singleton z) measurable_const
    (ENNReal.measurable_ofReal.comp (hgk_m.div (continuous_const.sub continuous_norm).measurable))

/-- **Littlewood's Radial Theorem for Unit-Disk Green Potentials** (1928): for every finite
Borel measure `μ` supported on `ball (0 : ℂ) 1` (`μ (ball 0 1)ᶜ = 0`), the Green potential
`z ↦ ∫⁻ a, erealGreenPotentialKernel z a ∂μ` converges radially to `0` almost everywhere on
`AddCircle (1 : ℝ)`. -/
theorem ae_tendsto_green_potential_zero (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hsupp : μ (ball (0 : ℂ) 1)ᶜ = 0) :
    ∀ᵐ θ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ ∫⁻ a, erealGreenPotentialKernel ((r : ℂ) * circleChar θ) a ∂μ)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  set S₀ : Set ℂ := ball (0 : ℂ) 1 \ {0}
  have hS₀_m : MeasurableSet S₀ := measurableSet_ball.diff (measurableSet_singleton 0)
  let μ₁ : Measure ℂ := μ.restrict S₀
  have : IsFiniteMeasure μ₁ := inferInstance
  have hsplit_μ : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : AddCircle (1 : ℝ),
      (∫⁻ a, erealGreenPotentialKernel ((r : ℂ) * circleChar θ) a ∂μ) =
        ENNReal.ofReal (-(2 * Real.pi)⁻¹ * Real.log r) * μ {0} +
          ∫⁻ a, erealGreenPotentialKernel ((r : ℂ) * circleChar θ) a ∂μ₁ := fun r hr θ ↦ by
    set z : ℂ := (r : ℂ) * circleChar θ
    have hz_norm : ‖z‖ = r := by
      dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_circleChar,
        mul_one]
    have hz0 : (0 : ℂ) ≠ z := fun h ↦ hr.1.ne (by rw [← hz_norm, ← h, norm_zero])
    have hb_eq : ∫⁻ a, erealGreenPotentialKernel z a ∂μ =
        ∫⁻ a in ball (0 : ℂ) 1, erealGreenPotentialKernel z a ∂μ := by
      rw [← lintegral_add_compl _ measurableSet_ball,
        setLIntegral_measure_zero _ _ hsupp, add_zero]
    have hunion : ({0} : Set ℂ) ∪ S₀ = ball (0 : ℂ) 1 :=
      union_sdiff_cancel (singleton_subset_iff.mpr (mem_ball_self zero_lt_one))
    have hdisj : Disjoint ({0} : Set ℂ) S₀ := disjoint_sdiff_self_right
    rw [hb_eq, ← hunion, lintegral_union hS₀_m hdisj, lintegral_singleton]
    congr 1
    simp only [erealGreenPotentialKernel_def, hz0, ↓reduceIte, TauCeti.planarGreenKernel_def,
      TauCeti.planarNewtonianKernel_def, sub_zero, map_zero, zero_mul, norm_one, Real.log_one,
      mul_zero, norm_zero, div_one, hz_norm]
  have h0_tend : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal (-(2 * Real.pi)⁻¹ * Real.log r) * μ {0})
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hreal : Tendsto (fun r : ℝ ↦ -(2 * Real.pi)⁻¹ * Real.log r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ -(2 * Real.pi)⁻¹ * Real.log r) 1 :=
        continuousAt_const.mul (Real.continuousAt_log one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at hof
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hof (Or.inr (measure_ne_top μ {0}))
  suffices hae1 : ∀ᵐ θ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ ∫⁻ a, erealGreenPotentialKernel ((r : ℂ) * circleChar θ) a ∂μ₁)
        (𝓝[<] (1 : ℝ)) (𝓝 0) by
    filter_upwards [hae1] with θ hθ
    have hsum := h0_tend.add hθ
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (hsplit_μ r hr θ).symm
  -- Near-field shell Integrability and a.e. decay:
  let Sh : ℕ → Set ℂ := fun k ↦
    {a ∈ S₀ | (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) < 1 - ‖a‖ ∧
      1 - ‖a‖ < (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ))}
  have hSh_m : ∀ k, MeasurableSet (Sh k) := fun k ↦ by
    have hm1 : Measurable (fun a : ℂ ↦ 1 - ‖a‖) :=
      (continuous_const.sub continuous_norm).measurable
    exact hS₀_m.inter ((measurableSet_lt measurable_const hm1).inter
      (measurableSet_lt hm1 measurable_const))
  have hSh_overlap : ∑' m : ℕ, μ₁ (Sh (m + 2)) ≤ 3 * μ₁ univ := by
    have hpt : ∀ a : ℂ, (∑' m : ℕ, (Sh (m + 2)).indicator (1 : ℂ → ℝ≥0∞) a) ≤ 3 := fun a ↦ by
      classical
      by_cases hex : ∃ m : ℕ, a ∈ Sh (m + 2)
      · let m₀ := Nat.find hex
        have hm₀ : a ∈ Sh (m₀ + 2) := Nat.find_spec hex
        have hvan : ∀ m ∉ Finset.Ico m₀ (m₀ + 3),
            (Sh (m + 2)).indicator (1 : ℂ → ℝ≥0∞) a = 0 := fun m hm ↦ by
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
          refine indicator_of_notMem (fun hmem ↦ ?_) _
          rcases hm with hlt | hge
          · exact Nat.find_min hex hlt hmem
          · have hpow : (2 : ℝ) ^ (-((m + 2 - 1 : ℕ) : ℤ)) ≤
                (2 : ℝ) ^ (-((m₀ + 2 + 2 : ℕ) : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            linarith [hm₀.2.1, hmem.2.2]
        rw [tsum_eq_sum hvan]
        calc ∑ m ∈ Finset.Ico m₀ (m₀ + 3), (Sh (m + 2)).indicator (1 : ℂ → ℝ≥0∞) a
            ≤ ∑ _ ∈ Finset.Ico m₀ (m₀ + 3), (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun m _ ↦ Set.indicator_le_self _ _ a
          _ = 3 := by simp
      · push Not at hex; simp [indicator_of_notMem (hex _)]
    calc ∑' m : ℕ, μ₁ (Sh (m + 2))
        = ∑' m : ℕ, ∫⁻ a, (Sh (m + 2)).indicator (1 : ℂ → ℝ≥0∞) a ∂μ₁ := by
          congr 1; ext m; exact (lintegral_indicator_one (hSh_m _)).symm
      _ = ∫⁻ a, (∑' m : ℕ, (Sh (m + 2)).indicator (1 : ℂ → ℝ≥0∞) a) ∂μ₁ :=
          (lintegral_tsum fun m ↦ measurable_const.indicator (hSh_m _) |>.aemeasurable).symm
      _ ≤ ∫⁻ _ : ℂ, (3 : ℝ≥0∞) ∂μ₁ := lintegral_mono hpt
      _ = 3 * μ₁ univ := by rw [lintegral_const]
  let J : ℕ → AddCircle (1 : ℝ) → ℝ≥0∞ := fun m θ ↦
    ∫⁻ a in Sh (m + 2), nearFieldKernel (m + 2) a θ ∂μ₁
  have hJ_meas : ∀ m, Measurable (J m) := fun m ↦
    (measurable_nearFieldKernel (m + 2)).lintegral_prod_left'
  have hJ_sum_lt : ∫⁻ θ, (∑' m : ℕ, J m θ) ∂unitCircleMeasure < ⊤ := by
    rw [lintegral_tsum fun m ↦ (hJ_meas m).aemeasurable]
    have hJ_int : ∀ m, ∫⁻ θ, J m θ ∂unitCircleMeasure ≤ 96 * μ₁ (Sh (m + 2)) := fun m ↦ by
      dsimp [J]
      rw [← lintegral_lintegral_swap (measurable_nearFieldKernel (m + 2)).aemeasurable]
      calc ∫⁻ a in Sh (m + 2), (∫⁻ θ, nearFieldKernel (m + 2) a θ ∂unitCircleMeasure) ∂μ₁
          ≤ ∫⁻ _ in Sh (m + 2), (96 : ℝ≥0∞) ∂μ₁ :=
            setLIntegral_mono' (hSh_m _) fun a ha ↦ lintegral_nearFieldKernel_le (m + 2) ha.1.2
        _ = 96 * μ₁ (Sh (m + 2)) := by rw [setLIntegral_const]
    calc ∑' m : ℕ, ∫⁻ θ, J m θ ∂unitCircleMeasure
        ≤ ∑' m : ℕ, 96 * μ₁ (Sh (m + 2)) := tsum_le_tsum hJ_int
      _ = 96 * ∑' m : ℕ, μ₁ (Sh (m + 2)) := ENNReal.tsum_mul_left
      _ ≤ 96 * (3 * μ₁ univ) := mul_le_mul_of_nonneg_left hSh_overlap zero_le
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num)
          (ENNReal.mul_lt_top (by norm_num) (measure_lt_top μ₁ univ))
  have hae_J0 : ∀ᵐ θ ∂unitCircleMeasure, Tendsto (fun m ↦ J m θ) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top (Measurable.tsum hJ_meas) hJ_sum_lt.ne] with θ hlt
    have hfin : ∀ m, J m θ ≠ ⊤ := fun m hm_top ↦
      hlt.ne (top_unique (hm_top ▸ le_tsum (fun i ↦ J i θ) m))
    have hsum_real : Summable (fun m ↦ (J m θ).toReal) :=
      ENNReal.summable_toReal hlt.ne
    have h0 := hsum_real.tendsto_atTop_zero
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr fun m ↦ ENNReal.ofReal_toReal (hfin m)
  set NullNF : Set (AddCircle (1 : ℝ)) := {θ | ¬ Tendsto (fun m ↦ J m θ) atTop (𝓝 0)}
  have hNullNF : unitCircleMeasure NullNF = 0 := ae_iff.mp hae_J0
  let G₁ : ℝ → AddCircle (1 : ℝ) → ℝ≥0∞ := fun r θ ↦
    ∫⁻ a, erealGreenPotentialKernel ((r : ℂ) * circleChar θ) a ∂μ₁
  rw [ae_iff]
  let Bad : ℕ → Set (AddCircle (1 : ℝ)) := fun q ↦
    {θ | ∀ r₀ < (1 : ℝ), ∃ r ∈ Ioo r₀ 1, ((q : ℝ≥0∞) + 1)⁻¹ < G₁ r θ}
  have hsub_bad : {θ | ¬ Tendsto (fun r ↦ G₁ r θ) (𝓝[<] (1 : ℝ)) (𝓝 0)} ⊆ ⋃ q : ℕ, Bad q := by
    intro θ hnot
    rw [mem_iUnion]; by_contra hall
    simp only [not_exists, Bad, mem_ofPred_eq, not_forall, not_and, not_lt] at hall
    apply hnot
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨q, hq⟩ : ∃ q : ℕ, ((q : ℝ≥0∞) + 1)⁻¹ ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hne
      · exact ⟨0, le_top⟩
      · obtain ⟨q, hq⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hne)
        refine ⟨q, ?_⟩
        rw [← ENNReal.ofReal_toReal hne]
        have h1 : (((q : ℝ) + 1)⁻¹ : ℝ) ≤ ε.toReal := by simpa [one_div] using hq.le
        have h2 := ENNReal.ofReal_le_ofReal h1
        rwa [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg q)
          zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one] at h2
    obtain ⟨r₀, hr₀_lt, hbd⟩ := hall q
    filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r hr
    exact (hbd r hr).trans hq
  refine le_antisymm ((measure_mono hsub_bad).trans ((measure_iUnion_le Bad).trans ?_)) zero_le
  suffices hBad0 : ∀ q : ℕ, unitCircleMeasure (Bad q) = 0 by simp [hBad0]
  intro q
  set η : ℝ≥0∞ := ((q : ℝ≥0∞) + 1)⁻¹ / 4
  have hq_ne_top : ((q : ℝ≥0∞) + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top q, ENNReal.one_ne_top⟩
  have hη_pos : 0 < η :=
    ENNReal.div_pos (ENNReal.inv_pos.mpr hq_ne_top).ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
  have hη_ne_top : η ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) (by norm_num : (4 : ℝ≥0∞) ≠ 0)
  set t₀ : ℝ≥0∞ := η / ENNReal.ofReal (8 / Real.pi)
  have hc8_pos : 0 < ENNReal.ofReal (8 / Real.pi) := ENNReal.ofReal_pos.mpr (by positivity)
  have ht₀_pos : 0 < t₀ := ENNReal.div_pos hη_pos.ne' ENNReal.ofReal_ne_top
  have ht₀_ne_top : t₀ ≠ ⊤ := ENNReal.div_ne_top hη_ne_top hc8_pos.ne'
  -- Annular tail `T N = {a ∈ S₀ | 1 - 2^(-(N+2)) < ‖a‖}` shrinks to `∅`:
  let Rcut : ℕ → ℝ := fun N ↦ 1 - (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ))
  let T : ℕ → Set ℂ := fun N ↦ {a ∈ S₀ | Rcut N < ‖a‖}
  have hT_m : ∀ N, MeasurableSet (T N) := fun N ↦
    hS₀_m.inter (measurableSet_lt measurable_const continuous_norm.measurable)
  have hT_anti : Antitone T := fun i j hij a ha ↦ ⟨ha.1, lt_of_le_of_lt (by
    change 1 - (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) ≤ 1 - (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ))
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show -((j + 2 : ℕ) : ℤ) ≤ -((i + 2 : ℕ) : ℤ) by omega)
    linarith) ha.2⟩
  have hT_inter : (⋂ N : ℕ, T N) = ∅ := by
    ext a; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases ha : a ∈ S₀
    · have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr (mem_ball_zero_iff.mp ha.1)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt h1a
      refine ⟨N, fun hmem ↦ ?_⟩
      have hpow : (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) ≤ 1 / ((N : ℝ) + 1) := by
        rw [one_div, zpow_neg, zpow_natCast]
        refine inv_anti₀ (by positivity) ?_
        calc (N : ℝ) + 1 ≤ (2 : ℝ) ^ (N + 1) := by
              exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le
          _ ≤ (2 : ℝ) ^ (N + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hgt : 1 - (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) < ‖a‖ := hmem.2
      linarith
    · exact ⟨0, fun hmem ↦ ha hmem.1⟩
  have hT_tend0 : Tendsto (fun N ↦ μ₁ (T N)) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop (fun N ↦ (hT_m N).nullMeasurableSet)
      hT_anti ⟨0, measure_ne_top μ₁ _⟩
    rwa [hT_inter, measure_empty] at h
  have hBad_le : ∀ N : ℕ, unitCircleMeasure (Bad q) ≤ (1024 * μ₁ (T N)) / t₀ := fun N ↦ by
    let νN : Measure (AddCircle (1 : ℝ)) := Measure.map circleArgOne' (μ₁.restrict (T N))
    have : IsFiniteMeasure νN := Measure.isFiniteMeasure_map _ _
    have hνN_univ : νN univ = μ₁ (T N) := by
      rw [Measure.map_apply measurable_circleArgOne' MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
    let MN : AddCircle (1 : ℝ) → ℝ≥0∞ := fun θ ↦
      ⨆ r ∈ Ioo (0 : ℝ) 1, ∫⁻ ψ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - ψ)) ∂νN
    have hsub_MN : Bad q \ NullNF ⊆ {θ | t₀ < MN θ} := fun θ ⟨hbad, hgood⟩ ↦ by
      replace hgood : Tendsto (fun m ↦ J m θ) atTop (𝓝 0) := not_not.mp hgood
      by_contra hle_t₀; rw [mem_ofPred_eq, not_lt] at hle_t₀
      -- Piece 1 (`K_N = S₀ \ T N`) tends to 0 as `r → 1⁻`:
      let RN : ℝ := Rcut N
      have hRN_ge : 3 / 4 ≤ RN := by
        change 3 / 4 ≤ 1 - (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ))
        have h1 : (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) ≤ 1 / 4 :=
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by omega : -((N + 2 : ℕ) : ℤ) ≤ -2)).trans_eq (by norm_num)
        linarith
      have hRN_lt : RN < 1 := by
        change 1 - (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) < 1
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) by positivity]
      have hp1_tend : Tendsto (fun r : ℝ ↦
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (r - RN) ^ 2)) * μ₁ univ)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (r - RN) ^ 2)) 1 :=
          continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).div
            ((continuousAt_id.sub continuousAt_const).pow 2)
            (pow_ne_zero 2 (sub_pos.mpr hRN_lt).ne'))
        have h1 : Tendsto (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (r - RN) ^ 2))
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h0 : Tendsto (fun r : ℝ ↦
            ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (r - RN) ^ 2)))
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hc0 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
          rw [ENNReal.ofReal_zero] at hc0
          exact hc0.congr fun _ ↦ rfl
        simpa [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ne_top μ₁ univ))
      obtain ⟨r₁, hr₁_lt, hp1_lt⟩ := eventually_nhdsWithin_iff.mp
        (hp1_tend.eventually (Iio_mem_nhds hη_pos)) |> Metric.mem_nhds_iff.mp
      obtain ⟨M₀, hM₀⟩ := (hgood.eventually (Iio_mem_nhds hη_pos)).exists_forall_of_atTop
      set r₀ : ℝ := max (max ((1 + RN) / 2) (1 - r₁ / 2)) (1 - (2 : ℝ) ^ (-((M₀ + 2 : ℕ) : ℤ)))
      have hr₀_lt1 : r₀ < 1 := max_lt (max_lt (by linarith) (by linarith [hr₁_lt]))
        (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-((M₀ + 2 : ℕ) : ℤ)) by positivity])
      obtain ⟨r, ⟨hr_gt, hr_lt1⟩, hG₁_gt⟩ := hbad r₀ hr₀_lt1
      have hr_gt_half : (1 + RN) / 2 < r :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hr_gt
      have hr_pos : 0 < r := by linarith
      have hr_ge34 : 3 / 4 ≤ r := by linarith
      -- Bound `G₁ r θ ≤ Piece1 + Piece2 + Piece3 ≤ η + η + η < 4 * η = ((q : ℝ≥0∞) + 1)⁻¹`:
      set z : ℂ := (r : ℂ) * circleChar θ
      have hz_norm : ‖z‖ = r := by
        dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          norm_circleChar, mul_one]
      -- Piece 1 bound:
      have hp1_le : ∫⁻ a in (T N)ᶜ, erealGreenPotentialKernel z a ∂μ₁ < η := by
        have hpt1 : ∀ a ∈ S₀, a ∉ T N → erealGreenPotentialKernel z a ≤
            ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (r - RN) ^ 2)) := fun a ha hnotT ↦ by
          have ha_le : ‖a‖ ≤ RN := not_lt.mp fun hgt ↦ hnotT ⟨ha, hgt⟩
          have hdist : r - RN ≤ ‖z - a‖ := by
            have htri : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
            rw [hz_norm] at htri; linarith
          have hza_pos : 0 < ‖z - a‖ := (by linarith : 0 < r - RN).trans_le hdist
          have hza : z ≠ a := sub_ne_zero.mp (norm_pos_iff.mp hza_pos)
          simp only [erealGreenPotentialKernel_def, hza.symm, ↓reduceIte]
          refine ENNReal.ofReal_le_ofReal
            ((planarGreenKernel_div_one_sub_norm_le ha.1
              (mul_circleChar_mem_ball' hr_pos.le hr_lt1 θ) hza).trans ?_)
          rw [hz_norm]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
            (sub_nonneg.mpr (sq_le_one_iff₀ hr_pos.le |>.mpr hr_lt1.le))
            (sq_pos_of_pos (by linarith : 0 < r - RN))
            (pow_le_pow_left₀ (by linarith) hdist 2)) (by positivity)
        have hmono1 : ∫⁻ a in (T N)ᶜ, erealGreenPotentialKernel z a ∂μ₁ ≤
            ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (r - RN) ^ 2)) * μ₁ univ := by
          rw [← lintegral_indicator (hT_m N).compl]
          have hae_s : ∀ᵐ a ∂μ₁, (T N)ᶜ.indicator (erealGreenPotentialKernel z) a ≤
              ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (r - RN) ^ 2)) :=
            (ae_restrict_mem hS₀_m).mono fun a ha ↦ by
              by_cases hmem : a ∈ (T N)ᶜ
              · rw [indicator_of_mem hmem]; exact hpt1 a ha hmem
              · rw [indicator_of_notMem hmem]; exact bot_le
          exact (lintegral_mono_ae hae_s).trans_eq (lintegral_const _)
        have hdist_r1 : dist r 1 < r₁ := by
          have hr_gt2 : 1 - r₁ / 2 < r :=
            ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hr_gt
          rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hr₁_lt]
        exact hmono1.trans_lt (hp1_lt hdist_r1 hr_lt1)
      -- Choose dyadic index `m ≥ M₀` with `r ∈ Icc (1 - 2^(-(m+2))) (1 - 2^(-(m+3)))`:
      have hex_k : ∃ m : ℕ, r ≤ 1 - (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) := by
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hr_lt1)
        refine ⟨K, ?_⟩
        have hpow : (2 : ℝ) ^ (-((K + 3 : ℕ) : ℤ)) ≤ 1 / ((K : ℝ) + 1) := by
          rw [one_div, zpow_neg, zpow_natCast]
          refine inv_anti₀ (by positivity) ?_
          calc (K : ℝ) + 1 ≤ (2 : ℝ) ^ (K + 1) := by
                exact_mod_cast (Nat.lt_two_pow_self (n := K + 1)).le
            _ ≤ (2 : ℝ) ^ (K + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      classical
      let m := Nat.find hex_k
      have hm_hi : r ≤ 1 - (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) := Nat.find_spec hex_k
      have hm_lo : 1 - (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) ≤ r := by
        rcases eq_or_ne m 0 with hm0 | hm0
        · rw [hm0]; norm_num; exact hr_ge34
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hlt_m : j < m := by omega
          rw [hj]; exact le_of_lt (not_le.mp (Nat.find_min hex_k hlt_m))
      have hm_ge_M₀ : M₀ ≤ m := by
        by_contra hlt_M₀; rw [not_le] at hlt_M₀
        have hr_gt_M₀ : 1 - (2 : ℝ) ^ (-((M₀ + 2 : ℕ) : ℤ)) < r :=
          (le_max_right _ _).trans_lt hr_gt
        have hpow : (2 : ℝ) ^ (-((M₀ + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      -- Piece 2 bound (near-field inside `ball z ((1 - r) / 2)`):
      have hp2_le : ∫⁻ a in T N ∩ ball z ((1 - r) / 2), erealGreenPotentialKernel z a ∂μ₁ < η := by
        have hle_J : ∫⁻ a in T N ∩ ball z ((1 - r) / 2), erealGreenPotentialKernel z a ∂μ₁ ≤
            J m θ := by
          rw [← lintegral_indicator ((hT_m N).inter measurableSet_ball)]
          dsimp [J]; rw [← lintegral_indicator (hSh_m (m + 2))]
          refine lintegral_mono fun a ↦ ?_
          by_cases hmem : a ∈ T N ∩ ball z ((1 - r) / 2)
          · rw [indicator_of_mem hmem]
            obtain ⟨_, _, h1, h2, hker⟩ := erealGreenPotentialKernel_le_nearFieldKernel
              (k := m + 2) (by omega) ⟨hm_lo, hm_hi⟩ θ hmem.2
            have ha_sh : a ∈ Sh (m + 2) := ⟨hmem.1.1, h1, h2⟩
            rwa [indicator_of_mem ha_sh]
          · rw [indicator_of_notMem hmem]; exact bot_le
        exact hle_J.trans_lt (hM₀ m hm_ge_M₀)
      -- Piece 3 bound (far-field `T N \ ball z ((1 - r) / 2)`):
      have hp3_le : ∫⁻ a in T N \ ball z ((1 - r) / 2), erealGreenPotentialKernel z a ∂μ₁ ≤ η := by
        have hpt3 : ∀ a ∈ T N \ ball z ((1 - r) / 2),
            erealGreenPotentialKernel z a ≤ ENNReal.ofReal (8 / Real.pi) *
              ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - circleArgOne' a)) :=
          fun a ⟨haT, hfar_b⟩ ↦ by
            have hfar : (1 - r) / 2 ≤ ‖z - a‖ := by
              rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hfar_b; exact hfar_b
            have hza_pos : 0 < ‖z - a‖ := (half_pos (sub_pos.mpr hr_lt1)).trans_le hfar
            have hza : z ≠ a := sub_ne_zero.mp (norm_pos_iff.mp hza_pos)
            simp only [erealGreenPotentialKernel_def, hza.symm, ↓reduceIte]
            have h1 := planarGreenKernel_div_le_poissonKernel ⟨hr_pos, hr_lt1⟩ θ haT.1.1 haT.1.2
              hfar
            rw [← circleChar_circleArgOne' haT.1.2, poissonKernel_mul_circleChar_eq] at h1
            exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_mul (by positivity))
        calc ∫⁻ a in T N \ ball z ((1 - r) / 2), erealGreenPotentialKernel z a ∂μ₁
            ≤ ∫⁻ a in T N \ ball z ((1 - r) / 2), ENNReal.ofReal (8 / Real.pi) *
                ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - circleArgOne' a)) ∂μ₁ :=
              setLIntegral_mono' ((hT_m N).diff measurableSet_ball) hpt3
          _ ≤ ∫⁻ a in T N, ENNReal.ofReal (8 / Real.pi) *
                ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - circleArgOne' a)) ∂μ₁ :=
              lintegral_mono' (Measure.restrict_mono sdiff_subset le_rfl) le_rfl
          _ = ENNReal.ofReal (8 / Real.pi) *
                ∫⁻ ψ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - ψ)) ∂νN := by
              have hpk_m : Measurable fun ψ : AddCircle (1 : ℝ) ↦
                  ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - ψ)) :=
                (PolydiscHardyCore.continuous_poissonKernel hr_pos.le hr_lt1 |>.comp
                  (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
              have hpk_comp_m : Measurable fun a : ℂ ↦
                  ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (θ - circleArgOne' a)) :=
                hpk_m.comp measurable_circleArgOne'
              rw [lintegral_const_mul _ hpk_comp_m]
              congr 1
              exact (lintegral_map hpk_m measurable_circleArgOne').symm
          _ ≤ ENNReal.ofReal (8 / Real.pi) * MN θ :=
              mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun s (_ : s ∈ Ioo (0 : ℝ) 1) ↦
                ∫⁻ ψ, ENNReal.ofReal (PolydiscHardyCore.poissonKernel s (θ - ψ)) ∂νN)
                r ⟨hr_pos, hr_lt1⟩) zero_le
          _ ≤ ENNReal.ofReal (8 / Real.pi) * t₀ := mul_le_mul_of_nonneg_left hle_t₀ zero_le
          _ = η := ENNReal.mul_div_cancel hc8_pos.ne' ENNReal.ofReal_ne_top
      -- Combine the 3 pieces:
      have hG_eq : G₁ r θ = (∫⁻ a in (T N)ᶜ, erealGreenPotentialKernel z a ∂μ₁) +
          ((∫⁻ a in T N ∩ ball z ((1 - r) / 2), erealGreenPotentialKernel z a ∂μ₁) +
            ∫⁻ a in T N \ ball z ((1 - r) / 2), erealGreenPotentialKernel z a ∂μ₁) := by
        change (∫⁻ a, erealGreenPotentialKernel z a ∂μ₁) = _
        rw [← lintegral_add_compl _ (hT_m N), add_comm (∫⁻ a in T N, _ ∂μ₁)]
        congr 1
        rw [← lintegral_union ((hT_m N).diff measurableSet_ball)
          (disjoint_sdiff_self_right.mono_left inter_subset_right),
          Set.inter_union_sdiff]
      have hsum_le : G₁ r θ ≤ η + (η + η) := by
        rw [hG_eq]; exact add_le_add hp1_le.le (add_le_add hp2_le.le hp3_le)
      have h3_lt_4 : η + (η + η) < ((q : ℝ≥0∞) + 1)⁻¹ := by
        have h4 : 4 * η = ((q : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.mul_div_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
        rw [← h4]
        calc η + (η + η) = η * 3 := by ring
          _ < η * 4 := ENNReal.mul_lt_mul_right hη_pos.ne' hη_ne_top (by norm_num)
          _ = 4 * η := mul_comm _ _
      exact (hsum_le.trans_lt h3_lt_4).not_gt hG₁_gt
    have hweak := mul_measure_lt_iSup_lintegral_poissonKernel_le νN t₀
    rw [hνN_univ] at hweak
    have hm_le : unitCircleMeasure {θ | t₀ < MN θ} ≤ (1024 * μ₁ (T N)) / t₀ :=
      ENNReal.le_div_iff_mul_le (Or.inl ht₀_pos.ne') (Or.inl ht₀_ne_top)
        |>.mpr (mul_comm t₀ _ ▸ hweak)
    calc unitCircleMeasure (Bad q)
        ≤ unitCircleMeasure (Bad q \ NullNF ∪ NullNF) := measure_mono fun x hx ↦ by
          by_cases h : x ∈ NullNF; exacts [Or.inr h, Or.inl ⟨hx, h⟩]
      _ ≤ unitCircleMeasure (Bad q \ NullNF) + unitCircleMeasure NullNF := measure_union_le _ _
      _ ≤ unitCircleMeasure {θ | t₀ < MN θ} + 0 := add_le_add (measure_mono hsub_MN) hNullNF.le
      _ ≤ (1024 * μ₁ (T N)) / t₀ := by rw [add_zero]; exact hm_le
  have hrhs0 : Tendsto (fun N ↦ (1024 * μ₁ (T N)) / t₀) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ 1024 * μ₁ (T N)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hT_tend0 (Or.inr (by norm_num))
    simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const h1 (Or.inr ht₀_pos.ne')
  exact le_antisymm (ge_of_tendsto hrhs0 (Eventually.of_forall hBad_le)) zero_le

end GreenPotentialRadial

/-! ### Section 2: Littlewood's Radial Theorem and Smirnov–Privalov Majorization -/

section SubharmonicRadial

private lemma tendsto_ereal_toReal_of_coe {α : Type*} {l : Filter α} {f : α → EReal} {L : ℝ}
    (hf : Tendsto f l (𝓝 (L : EReal))) :
    Tendsto (fun x ↦ (f x).toReal) l (𝓝 L) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [hf.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr ha)),
      hf.eventually (Iio_mem_nhds (EReal.coe_lt_top L))] with x hgt hlt
    have hnb : f x ≠ ⊥ := ((EReal.bot_lt_coe a).trans hgt).ne'
    have hnt : f x ≠ ⊤ := hlt.ne
    exact EReal.coe_lt_coe_iff.mp (by rwa [EReal.coe_toReal hnt hnb])
  · filter_upwards [hf.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hb)),
      hf.eventually (Ioi_mem_nhds (EReal.bot_lt_coe L))] with x hlt hgt
    have hnb : f x ≠ ⊥ := hgt.ne'
    have hnt : f x ≠ ⊤ := (hlt.trans (EReal.coe_lt_top b)).ne
    exact EReal.coe_lt_coe_iff.mp (by rwa [EReal.coe_toReal hnt hnb])

/-- Explicit radial boundary value `v*(θ) = (liminf_{n → ∞} v((1 - (n+2)⁻¹) e^{2πiθ})).toReal`
of a subharmonic function `v : ℂ → EReal` on `ball (0 : ℂ) 1`. -/
def subharmonicRadialBoundaryValue (v : ℂ → EReal) (θ : AddCircle (1 : ℝ)) : ℝ :=
  (liminf (fun n : ℕ ↦ v (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ)) atTop).toReal

theorem subharmonicRadialBoundaryValue_def (v : ℂ → EReal) :
    subharmonicRadialBoundaryValue v = fun θ ↦
      (liminf (fun n : ℕ ↦ v (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ)) atTop).toReal := by
  rfl

@[simp, grind =] theorem subharmonicRadialBoundaryValue_apply (v : ℂ → EReal)
    (θ : AddCircle (1 : ℝ)) :
    subharmonicRadialBoundaryValue v θ =
      (liminf (fun n : ℕ ↦ v (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ)) atTop).toReal := by
  rfl

private lemma measurable_radial_subharmonicEReal {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Measurable (fun θ : AddCircle (1 : ℝ) ↦ v ((r : ℂ) * circleChar θ)) := by
  classical
  have hm := measurable_upperSemicontinuousOn_set measurableSet_ball hv.upperSemicontinuousOn
  have heq : (fun θ : AddCircle (1 : ℝ) ↦ v ((r : ℂ) * circleChar θ)) =
      fun θ ↦ (if (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 then v ((r : ℂ) * circleChar θ)
        else ⊥) :=
    funext fun θ ↦ by simp [mul_circleChar_mem_ball' hr.1 hr.2 θ]
  rw [heq]; exact hm.comp (continuous_const.mul continuous_circleChar).measurable

theorem measurable_subharmonicRadialBoundaryValue {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1)) :
    Measurable (subharmonicRadialBoundaryValue v) := by
  have hm : ∀ n : ℕ, Measurable (fun θ : AddCircle (1 : ℝ) ↦
      v (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ)) := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact measurable_radial_subharmonicEReal hv
      ⟨by linarith [inv_lt_one_of_one_lt₀ h2], by linarith [inv_pos.mpr (zero_lt_one.trans h2)]⟩
  exact (Measurable.liminf hm).ereal_toReal

/-- **Littlewood's Subharmonic Radial Limit Theorem** (1928): every subharmonic function
`v : ℂ → EReal` on `ball (0 : ℂ) 1` (`v ≢ ⊥`) with bounded positive radial `L¹` means converges
radially to a finite real value `subharmonicRadialBoundaryValue v θ` almost everywhere on
`AddCircle (1 : ℝ)`. -/
theorem ae_tendsto_radial_subharmonicEReal {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥) {C : ℝ}
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0 ∂unitCircleMeasure ≤ C) :
    ∀ᵐ θ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ v ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (subharmonicRadialBoundaryValue v θ : EReal)) ∧
      Tendsto (fun r : ℝ ↦ (v ((r : ℂ) * circleChar θ)).toReal) (𝓝[<] (1 : ℝ))
        (𝓝 (subharmonicRadialBoundaryValue v θ)) := by
  obtain ⟨z₁, hz₁, hne_bot⟩ := hne
  let h := subharmonicLeastHarmonicMajorant v
  have hh_harm : HarmonicOnNhd h (ball (0 : ℂ) 1) :=
    harmonicOnNhd_subharmonicLeastHarmonicMajorant hv ⟨z₁, hz₁, hne_bot⟩ hbdd
  have hv_le_h : ∀ z ∈ ball (0 : ℂ) 1, v z ≤ (h z : EReal) := fun z hz ↦
    le_subharmonicLeastHarmonicMajorant hv ⟨z₁, hz₁, hne_bot⟩ hbdd hz
  let u₀ : ℂ → EReal := fun z ↦ v z - (h z : EReal)
  have hu₀ : IsSubharmonicERealOn u₀ (ball (0 : ℂ) 1) := hv.sub_harmonicOnNhd hh_harm
  have hu₀_np : ∀ z ∈ ball (0 : ℂ) 1, u₀ z ≤ 0 := fun z hz ↦ by
    dsimp [u₀]
    rcases eq_or_ne (v z) ⊥ with hb | hnb
    · simp [hb]
    · lift v z to ℝ using ⟨hv.ne_top hz, hnb⟩ with vz hvz
      rw [← EReal.coe_sub]
      exact EReal.coe_nonpos.mpr (sub_nonpos.mpr (EReal.coe_le_coe_iff.mp (hvz ▸ hv_le_h z hz)))
  have hu₀_ne_bot : u₀ z₁ ≠ ⊥ := by
    change v z₁ - (h z₁ : EReal) ≠ ⊥
    lift v z₁ to ℝ using ⟨hv.ne_top hz₁, hne_bot⟩ with vz₁
    rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
  have hu₀_rad0 : Tendsto
      (fun r : ℝ ↦ ∫ θ, (-(u₀ ((r : ℂ) * circleChar θ)).toReal) ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hv_mean_tend : Tendsto
        (fun r : ℝ ↦ ∫ θ, (v ((r : ℂ) * circleChar θ)).toReal ∂unitCircleMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 (h 0)) := by
      have ht := tendsto_subharmonicDiscMajorant hv ⟨z₁, hz₁, hne_bot⟩ hbdd
        (mem_ball_self zero_lt_one)
      refine ht.congr fun r ↦ ?_
      rw [subharmonicDiscMajorant_apply, zero_div, diskPoissonIntegral_zero_right]
    have hcongr : ∀ r ∈ Ioo (0 : ℝ) 1,
        (∫ θ, (-(u₀ ((r : ℂ) * circleChar θ)).toReal) ∂unitCircleMeasure) =
          h 0 - ∫ θ, (v ((r : ℂ) * circleChar θ)).toReal ∂unitCircleMeasure := fun r hr ↦ by
      have hh_mean : ∫ θ, h ((r : ℂ) * circleChar θ) ∂unitCircleMeasure = h 0 := by
        have hm := (show HarmonicOnNhd h (closedBall (0 : ℂ) |r|) by
          rw [abs_of_pos hr.1]; exact hh_harm.mono (closedBall_subset_ball hr.2)).circleAverage_eq
        rwa [circleAverage_eq_integral_unitCircleMeasure] at hm
      have hh_int : Integrable (fun θ ↦ h ((r : ℂ) * circleChar θ)) unitCircleMeasure :=
        ((continuousOn_univ.mp <| hh_harm.continuousOn.comp
          (continuous_const.mul continuous_circleChar).continuousOn fun θ _ ↦
            mul_circleChar_mem_ball' hr.1.le hr.2 θ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hv_int := integrable_toReal_radial_of_isSubharmonicERealOn hv ⟨z₁, hz₁, hne_bot⟩ hr
      rw [← hh_mean, ← integral_sub hh_int hv_int]
      refine integral_congr_ae
        ((ae_ne_bot_radial_of_isSubharmonicERealOn hv ⟨z₁, hz₁, hne_bot⟩ hr).mono fun θ hnb ↦ ?_)
      have hz_θ := mul_circleChar_mem_ball' hr.1.le hr.2 θ
      change -(v ((r : ℂ) * circleChar θ) - (h ((r : ℂ) * circleChar θ) : EReal)).toReal =
        h ((r : ℂ) * circleChar θ) - (v ((r : ℂ) * circleChar θ)).toReal
      lift v ((r : ℂ) * circleChar θ) to ℝ using ⟨hv.ne_top hz_θ, hnb⟩ with vr
      rw [← EReal.coe_sub, EReal.toReal_coe, EReal.toReal_coe]; ring
    have hsub_t := (tendsto_const_nhds (x := h 0)).sub hv_mean_tend
    rw [sub_self] at hsub_t
    exact hsub_t.congr'
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact (hcongr r hr).symm)
  obtain ⟨μ, hμ_fin, hμ_supp, hμ_rep⟩ := exists_green_potential_of_subharmonic_nonpos
    hu₀ hu₀_np hz₁ hu₀_ne_bot hu₀_rad0
  have : IsFiniteMeasure μ := hμ_fin
  let rn : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hrn_tend : Tendsto rn atTop (𝓝[<] (1 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [rn] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
    Eventually.of_forall fun n ↦ by
      rw [mem_Iio]
      have h2 : 0 < (n : ℝ) + 2 := by positivity
      dsimp [rn]; linarith [inv_pos.mpr h2]⟩
  filter_upwards [ae_tendsto_green_potential_zero μ hμ_supp,
    ae_exists_tendsto_radial_subharmonicLeastHarmonicMajorant hv ⟨z₁, hz₁, hne_bot⟩ hbdd]
    with θ hgp0 ⟨L, hL⟩
  have hu₀_tend0 : Tendsto (fun r : ℝ ↦ u₀ ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
      (𝓝 (0 : EReal)) := by
    have hneg_enn : Tendsto (fun r : ℝ ↦ (-u₀ ((r : ℂ) * circleChar θ)).toENNReal)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := hgp0.congr' <| by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [hμ_rep _ (mul_circleChar_mem_ball' hr.1.le hr.2 θ),
        ← lintegral_add_compl _ measurableSet_ball, setLIntegral_measure_zero _ _ hμ_supp,
        add_zero]
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha_neg : 0 < -a := EReal.neg_pos.mpr ha
      obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) < -a := by
        induction a using EReal.rec with
        | bot =>
            rw [EReal.neg_bot]
            exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
        | coe c =>
            have hc0 : c < 0 := EReal.coe_neg'.mp ha
            refine ⟨-c / 2, by linarith, ?_⟩
            rw [← EReal.coe_neg]
            exact EReal.coe_lt_coe_iff.mpr (by linarith)
        | top => simp at ha
      filter_upwards [hneg_enn.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε_pos)),
        Ioo_mem_nhdsLT zero_lt_one] with r hlt hr
      have hz_θ := mul_circleChar_mem_ball' hr.1.le hr.2 θ
      have hnb : u₀ ((r : ℂ) * circleChar θ) ≠ ⊥ := fun hb ↦ by
        rw [hb, EReal.neg_bot, EReal.toENNReal_top] at hlt
        exact not_top_lt hlt
      lift u₀ ((r : ℂ) * circleChar θ) to ℝ using ⟨hu₀.ne_top hz_θ, hnb⟩ with ur hur
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal] at hlt
      have hur_gt : -ε < ur := by
        have h := (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hlt
        linarith
      have h1 : (- -a) < ((-ε : ℝ) : EReal) := by
        have h := EReal.neg_lt_neg_iff.mpr hε_lt
        rwa [EReal.coe_neg]
      rw [neg_neg] at h1
      exact h1.trans (EReal.coe_lt_coe_iff.mpr hur_gt)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (hu₀_np _ (mul_circleChar_mem_ball' hr.1.le hr.2 θ)).trans_lt hb
  have hv_tend : Tendsto (fun r : ℝ ↦ v ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
      (𝓝 (L : EReal)) := by
    have hu₀_real : Tendsto (fun r : ℝ ↦ (u₀ ((r : ℂ) * circleChar θ)).toReal)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := tendsto_ereal_toReal_of_coe hu₀_tend0
    have hsum_r := hu₀_real.add hL
    rw [zero_add] at hsum_r
    have hsum_e : Tendsto
        (fun r : ℝ ↦ (((u₀ ((r : ℂ) * circleChar θ)).toReal +
          h ((r : ℂ) * circleChar θ)) : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 (L : EReal)) :=
      ((continuous_coe_real_ereal.tendsto L).comp hsum_r).congr fun _ ↦ rfl
    refine hsum_e.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      hu₀_tend0.eventually (Ioi_mem_nhds (by norm_num : ((-1 : ℝ) : EReal) < 0))] with r hr hgt
    have hz_θ := mul_circleChar_mem_ball' hr.1.le hr.2 θ
    have hu₀_nb : u₀ ((r : ℂ) * circleChar θ) ≠ ⊥ := ((EReal.bot_lt_coe (-1)).trans hgt).ne'
    have hv_nb : v ((r : ℂ) * circleChar θ) ≠ ⊥ := fun hb ↦
      hu₀_nb (by change v _ - _ = ⊥; simp [hb])
    change (((v ((r : ℂ) * circleChar θ) - (h ((r : ℂ) * circleChar θ) : EReal)).toReal +
      h ((r : ℂ) * circleChar θ)) : EReal) = v ((r : ℂ) * circleChar θ)
    lift v ((r : ℂ) * circleChar θ) to ℝ using ⟨hv.ne_top hz_θ, hv_nb⟩ with vr
    rw [← EReal.coe_sub, EReal.toReal_coe, ← EReal.coe_add]; congr 1; ring
  have hL_eq : subharmonicRadialBoundaryValue v θ = L := by
    have hseq : Tendsto
        (fun n : ℕ ↦ v (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ))
        atTop (𝓝 (L : EReal)) := (hv_tend.comp hrn_tend).congr fun _ ↦ rfl
    rw [subharmonicRadialBoundaryValue_apply, hseq.liminf_eq, EReal.toReal_coe]
  rw [hL_eq]
  exact ⟨hv_tend, tendsto_ereal_toReal_of_coe hv_tend⟩

/-- Circle `L¹` integrability of `subharmonicRadialBoundaryValue v` under bounded positive radial
means. -/
theorem integrable_subharmonicRadialBoundaryValue {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥) {C : ℝ}
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0 ∂unitCircleMeasure ≤ C) :
    Integrable (subharmonicRadialBoundaryValue v) unitCircleMeasure := by
  let rn : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hrn : ∀ n, rn n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [rn]; linarith [inv_lt_one_of_one_lt₀ h2],
      by dsimp [rn]; linarith [inv_pos.mpr (zero_lt_one.trans h2)]⟩
  have hrn_ge : ∀ n, 1 / 2 ≤ rn n := fun n ↦ by
    dsimp [rn]
    have h : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hrn_tend : Tendsto rn atTop (𝓝[<] (1 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [rn] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
    Eventually.of_forall fun n ↦ (hrn n).2⟩
  let fn : ℕ → AddCircle (1 : ℝ) → ℝ := fun n θ ↦ (v ((rn n : ℂ) * circleChar θ)).toReal
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦
    (measurable_radial_subharmonicEReal hv ⟨(hrn n).1.le, (hrn n).2⟩).ereal_toReal
  set m₀ : ℝ := ∫ θ, (v (((1 / 2 : ℝ) : ℂ) * circleChar θ)).toReal ∂unitCircleMeasure
  have hnorm_le : ∀ n, ∫⁻ θ, ‖fn n θ‖ₑ ∂unitCircleMeasure ≤ ENNReal.ofReal (2 * C - m₀) :=
    fun n ↦ by
      have hfn_int : Integrable (fn n) unitCircleMeasure :=
        integrable_toReal_radial_of_isSubharmonicERealOn hv hne (hrn n)
      have hpos_int : Integrable (fun θ ↦ max (fn n θ) 0) unitCircleMeasure :=
        hfn_int.sup (integrable_const 0)
      have hm₀_le : m₀ ≤ ∫ θ, fn n θ ∂unitCircleMeasure := by
        have hm := subharmonicDiscMajorant_mono hv hne (by norm_num : (0 : ℝ) < 1 / 2)
          (hrn_ge n) (hrn n).2 (mem_ball_self (by norm_num))
        rw [subharmonicDiscMajorant_apply, subharmonicDiscMajorant_apply, zero_div, zero_div,
          diskPoissonIntegral_zero_right, diskPoissonIntegral_zero_right] at hm
        exact hm
      have habs_eq : (fun θ ↦ |fn n θ|) = fun θ ↦ 2 * max (fn n θ) 0 - fn n θ :=
        funext fun θ ↦ by
          rcases le_total (fn n θ) 0 with hnp | hnn
          · rw [abs_of_nonpos hnp, max_eq_right hnp]; ring
          · rw [abs_of_nonneg hnn, max_eq_left hnn]; ring
      have hint_abs : ∫ θ, |fn n θ| ∂unitCircleMeasure ≤ 2 * C - m₀ := by
        rw [habs_eq, integral_sub (hpos_int.const_mul 2) hfn_int, integral_const_mul]
        linarith [hbdd (rn n) (hrn n)]
      have heq_lint : ∫⁻ θ, ‖fn n θ‖ₑ ∂unitCircleMeasure =
          ENNReal.ofReal (∫ θ, |fn n θ| ∂unitCircleMeasure) := by
        rw [ofReal_integral_eq_lintegral_ofReal hfn_int.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun θ ↦ by rw [← ofReal_norm, Real.norm_eq_abs]
      rw [heq_lint]; exact ENNReal.ofReal_le_ofReal hint_abs
  refine ⟨(measurable_subharmonicRadialBoundaryValue hv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have hae_lim : (fun θ ↦ ‖subharmonicRadialBoundaryValue v θ‖ₑ) =ᵐ[unitCircleMeasure]
      fun θ ↦ liminf (fun n ↦ ‖fn n θ‖ₑ) atTop := by
    filter_upwards [ae_tendsto_radial_subharmonicEReal hv hne hbdd] with θ ⟨_, ht⟩
    exact (((continuous_eNorm.tendsto _).comp (ht.comp hrn_tend)).liminf_eq).symm
  rw [lintegral_congr_ae hae_lim]
  exact (lintegral_liminf_le fun n ↦ (hfn_meas n).eNorm).trans_lt
    ((liminf_le_of_frequently_le' (Frequently.of_forall hnorm_le)).trans_lt ENNReal.ofReal_lt_top)

/-- **Smirnov–Privalov Subharmonic Poisson Majorization**: if `v : ℂ → EReal` is subharmonic on
`ball (0 : ℂ) 1` (`v ≢ ⊥`) with bounded and uniformly integrable positive radial parts along
`rn n = 1 - (n + 2)⁻¹`, then `v z ≤ diskPoissonIntegral (subharmonicRadialBoundaryValue v) z`
for every `z ∈ ball (0 : ℂ) 1`. -/
theorem subharmonicEReal_le_diskPoissonIntegral_of_unifIntegrable_pos {v : ℂ → EReal}
    (hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, v z₀ ≠ ⊥) {C : ℝ}
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0 ∂unitCircleMeasure ≤ C)
    (hui : UnifIntegrable
      (fun n : ℕ ↦ fun θ ↦
        max ((v (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ)).toReal) 0)
      1 unitCircleMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    v z ≤ (diskPoissonIntegral (subharmonicRadialBoundaryValue v) z : EReal) := by
  rcases eq_or_ne (v z) ⊥ with hb | hnb; · simp [hb]
  lift v z to ℝ using ⟨hv.ne_top hz, hnb⟩ with vz hvz
  rw [EReal.coe_le_coe_iff]
  let rn : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hrn : ∀ n, rn n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [rn]; linarith [inv_lt_one_of_one_lt₀ h2],
      by dsimp [rn]; linarith [inv_pos.mpr (zero_lt_one.trans h2)]⟩
  have hrn_tend1 : Tendsto rn atTop (𝓝 1) := by
    simpa [rn] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hrn_tend : Tendsto rn atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrn_tend1, Eventually.of_forall fun n ↦ (hrn n).2⟩
  set r₀ : ℝ := (‖z‖ + 1) / 2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr₀_gt : ‖z‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  obtain ⟨N₀, hN₀⟩ := (hrn_tend1.eventually (Ioi_mem_nhds hr₀_lt)).exists_forall_of_atTop
  set vstar := subharmonicRadialBoundaryValue v
  have hvstar_int : Integrable vstar unitCircleMeasure :=
    integrable_subharmonicRadialBoundaryValue hv hne hbdd
  let K : AddCircle (1 : ℝ) → ℝ := fun θ ↦ poissonKernel 0 z (circleChar θ)
  let Kn : ℕ → AddCircle (1 : ℝ) → ℝ := fun k θ ↦
    poissonKernel 0 (z / (rn (k + N₀) : ℂ)) (circleChar θ)
  let fn : ℕ → AddCircle (1 : ℝ) → ℝ := fun k θ ↦
    (v ((rn (k + N₀) : ℂ) * circleChar θ)).toReal
  let fp : ℕ → AddCircle (1 : ℝ) → ℝ := fun k θ ↦ max (fn k θ) 0
  let fm : ℕ → AddCircle (1 : ℝ) → ℝ := fun k θ ↦ max (-fn k θ) 0
  have hzn_ball : ∀ k, z / (rn (k + N₀) : ℂ) ∈ ball (0 : ℂ) 1 := fun k ↦ by
    have hgt := hr₀_gt.trans (hN₀ (k + N₀) (Nat.le_add_left _ _))
    have hpos := (norm_nonneg z).trans_lt hgt
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact (div_lt_one hpos).mpr hgt
  set C_K : ℝ := 2 / (r₀ - ‖z‖)
  have hCK_pos : 0 < C_K := div_pos two_pos (sub_pos.mpr hr₀_gt)
  have hKn_nn : ∀ k θ, 0 ≤ Kn k θ := fun k θ ↦
    poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp (hzn_ball k)).le θ
  have hKn_le : ∀ k θ, Kn k θ ≤ C_K := fun k θ ↦ by
    have hgt := hN₀ (k + N₀) (Nat.le_add_left _ _)
    have hpos : 0 < rn (k + N₀) := (norm_nonneg z).trans_lt (hr₀_gt.trans hgt)
    have h1 := poissonKernel_circleChar_le (hzn_ball k) θ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      show (1 + ‖z‖ / rn (k + N₀)) / (1 - ‖z‖ / rn (k + N₀)) =
        (rn (k + N₀) + ‖z‖) / (rn (k + N₀) - ‖z‖) by field_simp [hpos.ne']] at h1
    exact h1.trans (div_le_div₀ two_pos.le (by linarith [(hrn (k + N₀)).2])
      (sub_pos.mpr hr₀_gt) (by linarith))
  have hKn_tend : ∀ θ, Tendsto (fun k ↦ Kn k θ) atTop (𝓝 (K θ)) := fun θ ↦ by
    dsimp [Kn, K]; simp_rw [poissonKernel_def, sub_zero]
    have hdiv_tend : Tendsto (fun k : ℕ ↦ z / (rn (k + N₀) : ℂ)) atTop (𝓝 z) := by
      have h1 : Tendsto (fun k : ℕ ↦ (rn (k + N₀) : ℂ)) atTop (𝓝 1) :=
        ((Complex.continuous_ofReal.tendsto 1).comp
          (hrn_tend1.comp (tendsto_add_atTop_nat N₀))).congr fun _ ↦ rfl
      have h2 := (tendsto_const_nhds (x := z)).div h1 one_ne_zero
      rwa [div_one] at h2
    have hne : ‖circleChar θ - z‖ ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
      rw [← h, norm_circleChar] at hz1; exact lt_irrefl 1 hz1
    exact ((tendsto_const_nhds.sub (hdiv_tend.norm.pow 2)).div
      ((tendsto_const_nhds.sub hdiv_tend).norm.pow 2) hne)
  -- Vitali convergence of `∫ Kn k * fp k`:
  have hKfp_int : ∀ k, Integrable (fun θ ↦ Kn k θ * fp k θ) unitCircleMeasure := fun k ↦
    integrable_poissonKernel_mul_of_integrable
      ((integrable_toReal_radial_of_isSubharmonicERealOn hv hne (hrn (k + N₀))).sup
        (integrable_const 0)) (hzn_ball k)
  have hKfp_ui : UnifIntegrable (fun k θ ↦ Kn k θ * fp k θ) 1 unitCircleMeasure := by
    refine unifIntegrable_iff.mpr fun ε hε ↦ ?_
    have hc_pos : 0 < ENNReal.ofReal C_K := ENNReal.ofReal_pos.mpr hCK_pos
    obtain ⟨δ, hδ, hδ_le⟩ := unifIntegrable_iff.mp hui (ε / ENNReal.ofReal C_K)
      (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
    refine ⟨δ, hδ, fun k s hs ↦ ?_⟩
    have hdom : ∀ᵐ θ ∂unitCircleMeasure.restrict s,
        ‖Kn k θ * fp k θ‖ ≤ C_K * ‖fp k θ‖ := Eventually.of_forall fun θ ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hKn_nn k θ)]
      exact mul_le_mul_of_nonneg_right (hKn_le k θ) (norm_nonneg _)
    calc eLpNorm (fun θ ↦ Kn k θ * fp k θ) 1 (unitCircleMeasure.restrict s)
        ≤ eLpNorm (fun θ ↦ C_K * fp k θ) 1 (unitCircleMeasure.restrict s) := by
          refine eLpNorm_mono_ae_real (hKfp_int k).aestronglyMeasurable.restrict ?_
          exact hdom.mono fun θ h ↦ h.trans_eq
            (by rw [Real.norm_of_nonneg (le_max_right _ _)])
      _ = ENNReal.ofReal C_K * eLpNorm (fp k) 1 (unitCircleMeasure.restrict s) := by
          rw [show (fun θ ↦ C_K * fp k θ) = C_K • fp k from rfl,
            eLpNorm_const_smul (fp k) (c := C_K), Real.eNorm_eq_ofReal hCK_pos.le]
      _ ≤ ENNReal.ofReal C_K * (ε / ENNReal.ofReal C_K) :=
          mul_le_mul_of_nonneg_left (hδ_le (k + N₀) s hs) bot_le
      _ = ε := ENNReal.mul_div_cancel hc_pos.ne' ENNReal.ofReal_ne_top
  have hae_fn : ∀ᵐ θ ∂unitCircleMeasure, Tendsto (fun k ↦ fn k θ) atTop (𝓝 (vstar θ)) := by
    filter_upwards [ae_tendsto_radial_subharmonicEReal hv hne hbdd] with θ ⟨_, ht⟩
    exact ht.comp (hrn_tend.comp (tendsto_add_atTop_nat N₀))
  have hpos_tend : Tendsto (fun k ↦ ∫ θ, Kn k θ * fp k θ ∂unitCircleMeasure) atTop
      (𝓝 (∫ θ, K θ * max (vstar θ) 0 ∂unitCircleMeasure)) :=
    vitali_tendsto_integral hKfp_int hKfp_ui
      (hae_fn.mono fun θ hθ ↦ (hKn_tend θ).mul (hθ.max tendsto_const_nhds))
  -- Fatou lower bound for `∫ Kn k * fm k`:
  have hKfm_int : ∀ k, Integrable (fun θ ↦ Kn k θ * fm k θ) unitCircleMeasure := fun k ↦
    integrable_poissonKernel_mul_of_integrable
      ((integrable_toReal_radial_of_isSubharmonicERealOn hv hne (hrn (k + N₀))).neg.sup
        (integrable_const 0)) (hzn_ball k)
  have hKv_pos_int : Integrable (fun θ ↦ K θ * max (vstar θ) 0) unitCircleMeasure :=
    integrable_poissonKernel_mul_of_integrable (hvstar_int.sup (integrable_const 0)) hz
  have hKv_neg_int : Integrable (fun θ ↦ K θ * max (-vstar θ) 0) unitCircleMeasure :=
    integrable_poissonKernel_mul_of_integrable (hvstar_int.neg.sup (integrable_const 0)) hz
  have hneg_fatou : ENNReal.ofReal (∫ θ, K θ * max (-vstar θ) 0 ∂unitCircleMeasure) ≤
      liminf (fun k ↦ ENNReal.ofReal (∫ θ, Kn k θ * fm k θ ∂unitCircleMeasure)) atTop := by
    have hm_k : ∀ k, Measurable (fun θ ↦ ENNReal.ofReal (Kn k θ * fm k θ)) := fun k ↦
      ENNReal.measurable_ofReal.comp
        (((continuous_poissonKernel_circleChar fun hs ↦
          (mem_ball_zero_iff.mp (hzn_ball k)).ne (mem_sphere_zero_iff_norm.mp hs)).measurable).mul
          (((measurable_radial_subharmonicEReal hv
            ⟨(hrn (k + N₀)).1.le, (hrn (k + N₀)).2⟩).ereal_toReal.neg).max measurable_const))
    have hae_eq : (fun θ ↦ ENNReal.ofReal (K θ * max (-vstar θ) 0)) =ᵐ[unitCircleMeasure]
        fun θ ↦ liminf (fun k ↦ ENNReal.ofReal (Kn k θ * fm k θ)) atTop := by
      filter_upwards [hae_fn] with θ hθ
      exact (((ENNReal.continuous_ofReal.tendsto _).comp
        ((hKn_tend θ).mul (hθ.neg.max tendsto_const_nhds))).liminf_eq).symm
    rw [ofReal_integral_eq_lintegral_ofReal hKv_neg_int
      (Eventually.of_forall fun θ ↦ mul_nonneg (poissonKernel_circleChar_nonneg hz1.le θ)
        (le_max_right _ _)), lintegral_congr_ae hae_eq]
    refine (lintegral_liminf_le hm_k).trans_eq ?_
    congr 1; ext k
    exact (ofReal_integral_eq_lintegral_ofReal (hKfm_int k)
      (Eventually.of_forall fun θ ↦ mul_nonneg (hKn_nn k θ) (le_max_right _ _))).symm
  -- Conclude `vz ≤ diskPoissonIntegral vstar z` by `ε`-testing:
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hev_pos : ∀ᶠ k in atTop, ∫ θ, Kn k θ * fp k θ ∂unitCircleMeasure <
      (∫ θ, K θ * max (vstar θ) 0 ∂unitCircleMeasure) + ε / 2 :=
    hpos_tend.eventually (Iio_mem_nhds (by linarith))
  have hev_neg : ∀ᶠ k in atTop,
      (∫ θ, K θ * max (-vstar θ) 0 ∂unitCircleMeasure) - ε / 2 ≤
        ∫ θ, Kn k θ * fm k θ ∂unitCircleMeasure := by
    set I_neg : ℝ := ∫ θ, K θ * max (-vstar θ) 0 ∂unitCircleMeasure
    rcases le_or_gt (I_neg - ε / 2) 0 with hnp | hpos
    · exact Eventually.of_forall fun k ↦
        hnp.trans (integral_nonneg fun θ ↦ mul_nonneg (hKn_nn k θ) (le_max_right _ _))
    · have hlt_lim : ENNReal.ofReal (I_neg - ε / 2) <
          liminf (fun k ↦ ENNReal.ofReal (∫ θ, Kn k θ * fm k θ ∂unitCircleMeasure)) atTop :=
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < I_neg)).mpr (by linarith)).trans_le
          hneg_fatou
      filter_upwards [eventually_lt_of_lt_liminf hlt_lim] with k hk
      by_contra! hlt
      exact hk.not_ge (ENNReal.ofReal_le_ofReal hlt.le)
  obtain ⟨k, hkp, hkm⟩ := (hev_pos.and hev_neg).exists
  have hvz_le_k : vz ≤ (∫ θ, Kn k θ * fp k θ ∂unitCircleMeasure) -
      ∫ θ, Kn k θ * fm k θ ∂unitCircleMeasure := by
    have hz_in : z ∈ ball (0 : ℂ) (rn (k + N₀)) :=
      mem_ball_zero_iff.mpr (hr₀_gt.trans (hN₀ (k + N₀) (Nat.le_add_left _ _)))
    have hle := EReal.coe_le_coe_iff.mp
      (hvz ▸ le_subharmonicDiscMajorant_of_mem_ball hv hne (hrn (k + N₀)) hz_in)
    refine hle.trans_eq ?_
    rw [subharmonicDiscMajorant_apply, diskPoissonIntegral_apply,
      ← integral_sub (hKfp_int k) (hKfm_int k)]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp [Kn, fn, fp, fm]
    rw [← mul_sub]; congr 1
    rcases le_total ((v ((rn (k + N₀) : ℂ) * circleChar θ)).toReal) 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_left (neg_nonneg.mpr h1)]; ring
    · rw [max_eq_left h1, max_eq_right (neg_nonpos.mpr h1)]; ring
  have hpoiss_split : diskPoissonIntegral vstar z =
      (∫ θ, K θ * max (vstar θ) 0 ∂unitCircleMeasure) -
        ∫ θ, K θ * max (-vstar θ) 0 ∂unitCircleMeasure := by
    rw [diskPoissonIntegral_apply, ← integral_sub hKv_pos_int hKv_neg_int]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp [K]; rw [← mul_sub]; congr 1
    rcases le_total (vstar θ) 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_left (neg_nonneg.mpr h1)]; ring
    · rw [max_eq_left h1, max_eq_right (neg_nonpos.mpr h1)]; ring
  rw [hpoiss_split]; linarith

end SubharmonicRadial

end Papers.arxiv_1105_4374
end
