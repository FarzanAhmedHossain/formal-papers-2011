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

public import Papers.arxiv_1105_4374.LittlewoodGreen
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
public import TauCeti.Analysis.PDE.GreenFunction.Planar

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

/-!
# Unit-Disk Green Kernel Estimates and Smooth Green Representation

Establishes the quantitative interior, far-field Poisson, near-field dyadic, and regularized
circle-average properties of `TauCeti.planarGreenKernel` on `Metric.ball (0 : ℂ) 1`, together with
the smooth unit-disk Green representation formula (`smooth_green_representation_unitDisk`) used to
construct Riesz–Green potentials in `RieszMeasure` and `LittlewoodRadial`.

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
open scoped ENNReal NNReal Real ComplexConjugate Convolution ContDiff

/-! ### Section 1: Unit-Disk Green Kernel Bounds and Regularized Circle Averages -/

section GreenKernelBounds

private instance instFactPosOneRealLR : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma mul_circleChar_mem_ball' {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hrR

theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1; linarith

/-- Algebraic log-defect formula for `TauCeti.planarGreenKernel` inside `ball (0 : ℂ) 1`. -/
theorem planarGreenKernel_eq_quarter_pi_log {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) (hza : z ≠ a) :
    TauCeti.planarGreenKernel a z =
      (4 * Real.pi)⁻¹ * Real.log (1 + (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2) := by
  have hza_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp ha))
  have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
  have hquot : ‖1 - starRingEnd ℂ a * z‖ ^ 2 / ‖z - a‖ ^ 2 =
      1 + (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2 := by
    have hne : ‖z - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 hza_pos.ne'
    rw [div_eq_iff hne, add_mul, one_mul, div_mul_cancel₀ _ hne, mul_comm (1 - ‖a‖ ^ 2)]
    linarith [hsq]
  rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
    TauCeti.planarNewtonianKernel_def, ← hquot,
    Real.log_div (pow_ne_zero 2 hden_pos.ne') (pow_ne_zero 2 hza_pos.ne'),
    Real.log_pow, Real.log_pow]
  ring

/-- Interior lower bound `((1 - ‖z‖²) / (16π)) (1 - ‖a‖) ≤ G(a, z)` on `ball (0 : ℂ) 1`. -/
theorem le_planarGreenKernel_of_mem_ball {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) (hza : z ≠ a) :
    ((1 - ‖z‖ ^ 2) / (16 * Real.pi)) * (1 - ‖a‖) ≤ TauCeti.planarGreenKernel a z := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hza_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  set t : ℝ := (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2
  have ht_pos : 0 < t := div_pos (mul_pos (by nlinarith [norm_nonneg a])
    (by nlinarith [norm_nonneg z])) (sq_pos_of_pos hza_pos)
  have hlog : t / (1 + t) ≤ Real.log (1 + t) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
    rwa [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp; ring] at h
  have hden_le : ‖1 - starRingEnd ℂ a * z‖ ≤ 2 := by
    calc ‖1 - starRingEnd ℂ a * z‖ ≤ 1 + ‖starRingEnd ℂ a * z‖ := by
          simpa using norm_sub_le (1 : ℂ) (starRingEnd ℂ a * z)
      _ = 1 + ‖a‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 2 := by nlinarith [norm_nonneg a, norm_nonneg z]
  have ha_sq : ‖a‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg a) |>.mpr ha1
  have hz_sq : ‖z‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg z) |>.mpr hz1
  have ht_div : t / (1 + t) =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
    have hne : ‖z - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 hza_pos.ne'
    have h1 : 1 + t = ‖1 - starRingEnd ℂ a * z‖ ^ 2 / ‖z - a‖ ^ 2 := by
      rw [eq_div_iff hne, add_mul, one_mul]
      dsimp [t]
      rw [div_mul_cancel₀ _ hne, mul_comm (1 - ‖a‖ ^ 2)]
      linarith [hsq]
    rw [h1]; dsimp [t]
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ hne]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha1)
  have hden_sq : ‖1 - starRingEnd ℂ a * z‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (1 - starRingEnd ℂ a * z)]
  have hfrac_ge : (1 - ‖a‖) * (1 - ‖z‖ ^ 2) / 4 ≤ t / (1 + t) := by
    rw [ht_div]
    calc (1 - ‖a‖) * (1 - ‖z‖ ^ 2) / 4
        ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg a]) (by linarith))
            (by norm_num)
      _ ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith))
            (sq_pos_of_pos hden_pos) hden_sq
  rw [planarGreenKernel_eq_quarter_pi_log ha hz hza]
  calc ((1 - ‖z‖ ^ 2) / (16 * Real.pi)) * (1 - ‖a‖)
      = (4 * Real.pi)⁻¹ * ((1 - ‖a‖) * (1 - ‖z‖ ^ 2) / 4) := by ring
    _ ≤ (4 * Real.pi)⁻¹ * Real.log (1 + t) :=
        mul_le_mul_of_nonneg_left (hfrac_ge.trans hlog) (by positivity)

/-- Global upper bound `G(a, z) / (1 - ‖a‖) ≤ (2π)⁻¹ (1 - ‖z‖²) / ‖z - a‖²` on `ball 0 1`. -/
theorem planarGreenKernel_div_one_sub_norm_le {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) (hza : z ≠ a) :
    TauCeti.planarGreenKernel a z / (1 - ‖a‖) ≤
      (2 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hza_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  set t : ℝ := (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2
  have ht_pos : 0 < t := div_pos (mul_pos (by nlinarith [norm_nonneg a])
    (by nlinarith [norm_nonneg z])) (sq_pos_of_pos hza_pos)
  have hlog : Real.log (1 + t) ≤ t := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
  rw [planarGreenKernel_eq_quarter_pi_log ha hz hza, div_le_iff₀ (sub_pos.mpr ha1)]
  calc (4 * Real.pi)⁻¹ * Real.log (1 + t)
      ≤ (4 * Real.pi)⁻¹ * t := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (4 * Real.pi)⁻¹ * ((1 + ‖a‖) * (1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2) * (1 - ‖a‖) := by
        dsimp [t]; ring
    _ ≤ (2 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2) * (1 - ‖a‖) := by
        have hz_sq : ‖z‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg z) |>.mpr hz1
        refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr ha1).le
        calc (4 * Real.pi)⁻¹ * ((1 + ‖a‖) * (1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2)
            ≤ (4 * Real.pi)⁻¹ * (2 * (1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
                  (sq_nonneg _))
                (by positivity)
          _ = (2 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2) := by ring

/-- Far-field bound outside the hyperbolic disc `ball z ((1 - r) / 2)`:
`G(a, r e^{2πiθ}) / (1 - ‖a‖) ≤ (8 / π) P(r e^{2πiθ}, a / ‖a‖)`. -/
theorem planarGreenKernel_div_le_poissonKernel {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (θ : AddCircle (1 : ℝ)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha0 : a ≠ 0)
    (hfar : (1 - r) / 2 ≤ ‖(r : ℂ) * circleChar θ - a‖) :
    TauCeti.planarGreenKernel a ((r : ℂ) * circleChar θ) / (1 - ‖a‖) ≤
      (8 / Real.pi) * poissonKernel 0 ((r : ℂ) * circleChar θ) (a / ‖a‖) := by
  set z : ℂ := (r : ℂ) * circleChar θ
  have hz_norm : ‖z‖ = r := by
    dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_circleChar,
      mul_one]
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_norm ▸ hr.2)
  have hza_pos : 0 < ‖z - a‖ := (half_pos (sub_pos.mpr hr.2)).trans_le hfar
  have hza : z ≠ a := sub_ne_zero.mp (norm_pos_iff.mp hza_pos)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set u : ℂ := a / ‖a‖
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
      div_self ha_pos.ne']
  have hua : ‖u - a‖ = 1 - ‖a‖ := by
    have heq : u - a = ((1 - ‖a‖ : ℝ) : ℂ) * u := by
      dsimp [u]; push_cast
      have hne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      field_simp [hne]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ha1).le, hu_norm,
      mul_one]
  have h1a_le : 1 - ‖a‖ ≤ 3 * ‖z - a‖ := by
    have htri : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    rw [hz_norm] at htri; linarith
  have huz_le : ‖u - z‖ ≤ 4 * ‖z - a‖ := by
    calc ‖u - z‖ ≤ ‖u - a‖ + ‖a - z‖ := norm_sub_le_norm_sub_add_norm_sub u a z
      _ = (1 - ‖a‖) + ‖z - a‖ := by rw [hua, norm_sub_rev]
      _ ≤ 4 * ‖z - a‖ := by linarith
  have huz_pos : 0 < ‖u - z‖ := by
    have htri : ‖u‖ - ‖z‖ ≤ ‖u - z‖ := norm_sub_norm_le u z
    rw [hu_norm, hz_norm] at htri; linarith [hr.2]
  refine (planarGreenKernel_div_one_sub_norm_le ha hz_ball hza).trans ?_
  rw [poissonKernel_def]
  simp only [sub_zero, hu_norm, one_pow]
  have hz_sq : ‖z‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg z) |>.mpr (hz_norm ▸ hr.2)
  have hsq : ‖u - z‖ ^ 2 ≤ 16 * ‖z - a‖ ^ 2 := by nlinarith [norm_nonneg (u - z)]
  have hdiv : (1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2 ≤ 16 * ((1 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos huz_pos), div_mul_eq_mul_div,
      div_le_iff₀ (sq_pos_of_pos hza_pos)]
    calc (1 - ‖z‖ ^ 2) * ‖u - z‖ ^ 2
        ≤ (1 - ‖z‖ ^ 2) * (16 * ‖z - a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = 16 * (1 - ‖z‖ ^ 2) * ‖z - a‖ ^ 2 := by ring
  calc (2 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) / ‖z - a‖ ^ 2)
      ≤ (2 * Real.pi)⁻¹ * (16 * ((1 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = (8 / Real.pi) * ((1 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2) := by ring

private lemma chord_le_radial_dist {r : ℝ} (hr : 1 / 2 ≤ r) {u : ℂ} (hu : ‖u‖ = 1)
    {a : ℂ} (ha : 1 / 2 ≤ ‖a‖) :
    (1 / 2) * ‖u - a / ‖a‖‖ ≤ ‖(r : ℂ) * u - a‖ := by
  have ha_pos : 0 < ‖a‖ := by linarith
  set v : ℂ := a / ‖a‖
  have hv : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
      div_self ha_pos.ne']
  have ha_eq : a = (‖a‖ : ℂ) * v := by
    dsimp [v]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha_pos.ne')]
  have hu_sq : u.re * u.re + u.im * u.im = 1 := by
    have h : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h
  have hv_sq : v.re * v.re + v.im * v.im = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h
  have hid : ‖(r : ℂ) * u - a‖ ^ 2 = (r - ‖a‖) ^ 2 + r * ‖a‖ * ‖u - v‖ ^ 2 := by
    calc ‖(r : ℂ) * u - a‖ ^ 2
        = (r * u.re - ‖a‖ * v.re) * (r * u.re - ‖a‖ * v.re) +
            (r * u.im - ‖a‖ * v.im) * (r * u.im - ‖a‖ * v.im) := by
          conv_lhs => rw [ha_eq]
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [sub_re, sub_im, mul_re, mul_im]
      _ = r ^ 2 * (u.re * u.re + u.im * u.im) + ‖a‖ ^ 2 * (v.re * v.re + v.im * v.im) -
            2 * r * ‖a‖ * (u.re * v.re + u.im * v.im) := by ring
      _ = r ^ 2 * 1 + ‖a‖ ^ 2 * 1 - 2 * r * ‖a‖ * (u.re * v.re + u.im * v.im) := by
          rw [hu_sq, hv_sq]
      _ = (r - ‖a‖) ^ 2 + r * ‖a‖ * ((u.re * u.re + u.im * u.im) +
            (v.re * v.re + v.im * v.im) - 2 * (u.re * v.re + u.im * v.im)) := by
          rw [hu_sq, hv_sq]; ring
      _ = (r - ‖a‖) ^ 2 + r * ‖a‖ * ‖u - v‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [sub_re, sub_im]; ring
  have hprod : (1 / 4 : ℝ) * ‖u - v‖ ^ 2 ≤ ‖(r : ℂ) * u - a‖ ^ 2 := by
    rw [hid]
    have h1 : (1 / 4 : ℝ) ≤ r * ‖a‖ := by nlinarith
    nlinarith [sq_nonneg (r - ‖a‖), sq_nonneg ‖u - v‖]
  have hsqrt := Real.sqrt_le_sqrt hprod
  have hquarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    hquarter] at hsqrt

/-- Near-field dyadic shell localization and angular log bound inside `ball z ((1 - r) / 2)`. -/
theorem near_field_dyadic_est {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr : r ∈ Icc (1 - (2 : ℝ) ^ (-(k : ℤ))) (1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))))
    (θ : AddCircle (1 : ℝ)) {a : ℂ}
    (ha_near : a ∈ ball ((r : ℂ) * circleChar θ) ((1 - r) / 2))
    (hza : (r : ℂ) * circleChar θ ≠ a) :
    a ∈ ball (0 : ℂ) 1 ∧ a ≠ 0 ∧
      (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) < 1 - ‖a‖ ∧
      1 - ‖a‖ < (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) ∧
      ‖circleChar θ - a / ‖a‖‖ < (2 : ℝ) ^ (-(k : ℤ)) ∧
      (circleChar θ ≠ a / ‖a‖ →
        TauCeti.planarGreenKernel a ((r : ℂ) * circleChar θ) / (1 - ‖a‖) ≤
          (2 * Real.pi)⁻¹ * (2 : ℝ) ^ (k + 2) *
            Real.log (5 * (2 : ℝ) ^ (-(k : ℤ)) / ‖circleChar θ - a / ‖a‖‖)) := by
  have hk_pow_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 4 := by
    have h1 : (-(k : ℤ)) ≤ (-2 : ℤ) := by omega
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1).trans_eq (by norm_num)
  have hr_ge : 3 / 4 ≤ r := by linarith [hr.1]
  have h2k1_pos : 0 < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
  have hr_lt : r < 1 := by linarith [hr.2]
  set z : ℂ := (r : ℂ) * circleChar θ
  have hz_norm : ‖z‖ = r := by
    dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      norm_circleChar, mul_one]
  have hd_lt : ‖z - a‖ < (1 - r) / 2 := by
    rw [mem_ball, dist_comm, dist_eq_norm] at ha_near; exact ha_near
  have ha_ge : 1 / 2 ≤ ‖a‖ := by
    have htri : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    rw [hz_norm] at htri; linarith
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1a_gt : (1 - r) / 2 < 1 - ‖a‖ := by
    have htri : ‖a‖ - ‖z‖ ≤ ‖a - z‖ := norm_sub_norm_le a z
    rw [hz_norm, norm_sub_rev] at htri; linarith
  have h1a_lt : 1 - ‖a‖ < 3 * (1 - r) / 2 := by
    have htri : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    rw [hz_norm] at htri; linarith
  have hk2_eq : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) / 2 := by
    rw [show -((k + 2 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) - 1 by omega,
      zpow_sub₀ two_ne_zero, zpow_one]
  have hkm1_eq : (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [show -((k - 1 : ℕ) : ℤ) = 1 + -(k : ℤ) by omega, zpow_add₀ two_ne_zero, zpow_one]
  have h1a_low : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) < 1 - ‖a‖ := by linarith [hr.2, hk2_eq]
  have h1a_high : 1 - ‖a‖ < (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := by
    have h1r : 1 - r ≤ (2 : ℝ) ^ (-(k : ℤ)) := by linarith [hr.1]
    have hpos_k : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    linarith [hkm1_eq]
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hchord_le : (1 / 2) * ‖circleChar θ - a / ‖a‖‖ ≤ ‖z - a‖ :=
    chord_le_radial_dist (by linarith) (norm_circleChar θ) ha_ge
  have hchord_lt : ‖circleChar θ - a / ‖a‖‖ < (2 : ℝ) ^ (-(k : ℤ)) := by
    linarith [hr.1]
  refine ⟨ha_ball, ha0, h1a_low, h1a_high, hchord_lt, fun hne_ang ↦ ?_⟩
  have hden_le : ‖1 - starRingEnd ℂ a * z‖ ≤ (5 / 2) * (1 - r) := by
    have hid : 1 - starRingEnd ℂ a * z = (1 - starRingEnd ℂ z * z) + starRingEnd ℂ (z - a) * z := by
      rw [map_sub]; ring
    have hzz : starRingEnd ℂ z * z = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', hz_norm]; push_cast; rfl
    calc ‖1 - starRingEnd ℂ a * z‖
        ≤ ‖1 - starRingEnd ℂ z * z‖ + ‖starRingEnd ℂ (z - a) * z‖ := by
          rw [hid]; exact norm_add_le _ _
      _ = (1 - r ^ 2) + ‖z - a‖ * r := by
          rw [hzz, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (by nlinarith), norm_mul, Complex.norm_conj, hz_norm]
      _ ≤ 2 * (1 - r) + (1 - r) / 2 := by nlinarith
      _ = (5 / 2) * (1 - r) := by ring
  have hza_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hang_pos : 0 < ‖circleChar θ - a / ‖a‖‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_ang)
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (hz_norm.trans_lt hr_lt).le (mem_ball_zero_iff.mp ha_ball))
  have hgk_le : TauCeti.planarGreenKernel a z ≤
      (2 * Real.pi)⁻¹ * Real.log (5 * (2 : ℝ) ^ (-(k : ℤ)) / ‖circleChar θ - a / ‖a‖‖) := by
    rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
      TauCeti.planarNewtonianKernel_def]
    have hlog_eq : -(2 * Real.pi)⁻¹ * Real.log ‖z - a‖ -
        -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ a * z‖ =
        (2 * Real.pi)⁻¹ * Real.log (‖1 - starRingEnd ℂ a * z‖ / ‖z - a‖) := by
      rw [Real.log_div hden_pos.ne' hza_pos.ne']; ring
    rw [hlog_eq]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hden_pos hza_pos) ?_) (by positivity)
    calc ‖1 - starRingEnd ℂ a * z‖ / ‖z - a‖
        ≤ ((5 / 2) * (1 - r)) / ((1 / 2) * ‖circleChar θ - a / ‖a‖‖) :=
          div_le_div₀ (by linarith) hden_le (by positivity) hchord_le
      _ = 5 * (1 - r) / ‖circleChar θ - a / ‖a‖‖ := by ring
      _ ≤ 5 * (2 : ℝ) ^ (-(k : ℤ)) / ‖circleChar θ - a / ‖a‖‖ := by
          gcongr; linarith [hr.1]
  have hgk_pos : 0 < TauCeti.planarGreenKernel a z :=
    TauCeti.planarGreenKernel_pos (mem_ball_zero_iff.mp ha_ball) (hz_norm ▸ hr_lt) hza
  have hinv_le : (1 - ‖a‖)⁻¹ ≤ (2 : ℝ) ^ (k + 2) := by
    have h1 := inv_anti₀ (by positivity) h1a_low.le
    rwa [← zpow_neg, neg_neg, zpow_natCast] at h1
  calc TauCeti.planarGreenKernel a z / (1 - ‖a‖)
      = (1 - ‖a‖)⁻¹ * TauCeti.planarGreenKernel a z := div_eq_inv_mul _ _
    _ ≤ (2 : ℝ) ^ (k + 2) *
          ((2 * Real.pi)⁻¹ * Real.log (5 * (2 : ℝ) ^ (-(k : ℤ)) / ‖circleChar θ - a / ‖a‖‖)) :=
        mul_le_mul hinv_le hgk_le hgk_pos.le (by positivity)
    _ = (2 * Real.pi)⁻¹ * (2 : ℝ) ^ (k + 2) *
          Real.log (5 * (2 : ℝ) ^ (-(k : ℤ)) / ‖circleChar θ - a / ‖a‖‖) := by ring

/-- Closed-form circle average of `TauCeti.planarGreenKernel a` around `z₀ ∈ ball (0 : ℂ) 1`. -/
theorem circleAverage_planarGreenKernel {a z₀ : ℂ} {ρ : ℝ} (ha : a ∈ ball (0 : ℂ) 1)
    (hρ : 0 < ρ) (hcb : closedBall z₀ ρ ⊆ ball (0 : ℂ) 1) :
    Real.circleAverage (TauCeti.planarGreenKernel a) z₀ ρ =
      (2 * Real.pi)⁻¹ * (Real.log ‖1 - starRingEnd ℂ a * z₀‖ - Real.log (max ρ ‖z₀ - a‖)) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have href_harm : HarmonicOnNhd
      (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ a * w))
      (closedBall z₀ |ρ|) := by
    rw [abs_of_pos hρ]; intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hcb hw)
    exact (by fun_prop : AnalyticAt ℂ (fun ζ ↦ 1 - starRingEnd ℂ a * ζ) w)
      |>.harmonicAt_planarNewtonianKernel
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le ha1)
  have hci_newt : CircleIntegrable (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - a)) z₀ ρ := by
    have heq : (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - a)) =
        fun w : ℂ ↦ (-(2 * Real.pi)⁻¹) * Real.log ‖w - a‖ :=
      funext fun w ↦ TauCeti.planarNewtonianKernel_def (w - a)
    rw [heq]
    exact ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
      (c := z₀) (R := ρ)).const_mul _
  have hci_ref : CircleIntegrable
      (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ a * w)) z₀ ρ :=
    (href_harm.continuousOn.mono (by rw [abs_of_pos hρ]; exact sphere_subset_closedBall))
      |>.circleIntegrable'
  have hfun : TauCeti.planarGreenKernel a =
      (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - a)) -
        fun w : ℂ ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ a * w) :=
    funext (TauCeti.planarGreenKernel_def a)
  rw [hfun, Real.circleAverage_sub hci_newt hci_ref, href_harm.circleAverage_eq,
    TauCeti.planarNewtonianKernel_def (1 - starRingEnd ℂ a * z₀)]
  have hnewt_avg : Real.circleAverage (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - a)) z₀ ρ =
      -(2 * Real.pi)⁻¹ * Real.log (max ρ ‖z₀ - a‖) := by
    have heq : (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - a)) =
        fun w : ℂ ↦ (-(2 * Real.pi)⁻¹ : ℝ) • Real.log ‖w - a‖ :=
      funext fun w ↦ TauCeti.planarNewtonianKernel_def (w - a)
    rw [heq, Real.circleAverage_fun_smul, smul_eq_mul,
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hρ.ne']
    congr 1
    rcases le_or_gt ‖z₀ - a‖ ρ with hle | hgt
    · rw [max_eq_left hle, (Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_mul, abs_of_pos (inv_pos.mpr hρ), abs_of_nonneg (norm_nonneg _)]
            exact inv_mul_le_one_of_le₀ hle hρ.le), add_zero]
    · rw [max_eq_right hgt.le, Real.posLog_eq_log
        (by rw [abs_mul, abs_of_pos (inv_pos.mpr hρ), abs_of_nonneg (norm_nonneg _)]
            exact (one_le_inv_mul₀ hρ).mpr hgt.le),
        Real.log_mul (inv_ne_zero hρ.ne') (hρ.trans hgt).ne', Real.log_inv]
      ring
  rw [hnewt_avg]; ring

/-- Continuous extension to `closedBall (0 : ℂ) 1` of `(1 - ‖a‖)⁻¹ * circleAverage G(a, ·) z₀ ρ`. -/
def regularizedGreenWeight (z₀ : ℂ) (ρ : ℝ) (a : ℂ) : ℝ :=
  if ‖a‖ < 1 then
    (2 * Real.pi)⁻¹ * (Real.log ‖1 - starRingEnd ℂ a * z₀‖ - Real.log (max ρ ‖z₀ - a‖)) /
      (1 - ‖a‖)
  else
    (2 * Real.pi)⁻¹ * poissonKernel 0 z₀ a

theorem regularizedGreenWeight_of_lt_one {z₀ a : ℂ} (ρ : ℝ) (ha : ‖a‖ < 1) :
    regularizedGreenWeight z₀ ρ a =
      (2 * Real.pi)⁻¹ * (Real.log ‖1 - starRingEnd ℂ a * z₀‖ - Real.log (max ρ ‖z₀ - a‖)) /
        (1 - ‖a‖) := by
  simp [regularizedGreenWeight, ha]

theorem regularizedGreenWeight_of_norm_eq_one {z₀ a : ℂ} (ρ : ℝ) (ha : ‖a‖ = 1) :
    regularizedGreenWeight z₀ ρ a = (2 * Real.pi)⁻¹ * poissonKernel 0 z₀ a := by
  have h : ¬ ‖a‖ < 1 := by linarith
  simp [regularizedGreenWeight, h]

/-- Joint continuity of `(z, ρ, a) ↦ regularizedGreenWeight z ρ a` on
`{(z, ρ) | ‖z‖ < 1 ∧ 0 < ρ ∧ ρ < (1 - ‖z‖) / 2} × closedBall (0 : ℂ) 1`. -/
theorem continuousOn_regularizedGreenWeight :
    ContinuousOn (fun p : (ℂ × ℝ) × ℂ ↦ regularizedGreenWeight p.1.1 p.1.2 p.2)
      ({q : ℂ × ℝ | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < (1 - ‖q.1‖) / 2} ×ˢ closedBall (0 : ℂ) 1) := by
  intro ⟨⟨z₀, ρ₀⟩, a₀⟩ ⟨⟨hz₀, hρ₀_pos, hρ₀_lt⟩, ha₀_cb⟩
  have ha₀_le : ‖a₀‖ ≤ 1 := mem_closedBall_zero_iff.mp ha₀_cb
  rcases ha₀_le.lt_or_eq with ha₀_lt | ha₀_eq
  · have hopen : IsOpen ({q : ℂ × ℝ | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < (1 - ‖q.1‖) / 2} ×ˢ
        ball (0 : ℂ) 1) :=
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd ((continuous_const.sub
            (continuous_norm.comp continuous_fst)).div_const 2)))).prod isOpen_ball
    have hmem : ((z₀, ρ₀), a₀) ∈
        {q : ℂ × ℝ | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < (1 - ‖q.1‖) / 2} ×ˢ ball (0 : ℂ) 1 :=
      ⟨⟨hz₀, hρ₀_pos, hρ₀_lt⟩, mem_ball_zero_iff.mpr ha₀_lt⟩
    have hc : ContinuousAt (fun p : (ℂ × ℝ) × ℂ ↦
        (2 * Real.pi)⁻¹ *
          (Real.log ‖1 - starRingEnd ℂ p.2 * p.1.1‖ - Real.log (max p.1.2 ‖p.1.1 - p.2‖)) /
          (1 - ‖p.2‖)) ((z₀, ρ₀), a₀) := by
      have hne1 : ‖1 - starRingEnd ℂ a₀ * z₀‖ ≠ 0 := norm_ne_zero_iff.mpr
        (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz₀.le ha₀_lt)
      have hne2 : max ρ₀ ‖z₀ - a₀‖ ≠ 0 := (hρ₀_pos.trans_le (le_max_left _ _)).ne'
      have hne3 : 1 - ‖a₀‖ ≠ 0 := (sub_pos.mpr ha₀_lt).ne'
      have hc_conj : Continuous fun p : (ℂ × ℝ) × ℂ ↦ ‖1 - starRingEnd ℂ p.2 * p.1.1‖ :=
        (continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul
          (continuous_fst.comp continuous_fst))).norm
      have hc_max : Continuous fun p : (ℂ × ℝ) × ℂ ↦ max p.1.2 ‖p.1.1 - p.2‖ :=
        (continuous_snd.comp continuous_fst).max
          ((continuous_fst.comp continuous_fst).sub continuous_snd).norm
      exact ((continuousAt_const.mul ((hc_conj.continuousAt.log hne1).sub
        (hc_max.continuousAt.log hne2))).div
          (continuousAt_const.sub continuous_snd.norm.continuousAt) hne3)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact (regularizedGreenWeight_of_lt_one p.1.2 (mem_ball_zero_iff.mp hp.2)).symm
  · set U : Set ((ℂ × ℝ) × ℂ) := {p | ‖p.1.1‖ < (1 + ‖z₀‖) / 2 ∧
      p.1.2 < (1 - ‖p.1.1‖) / 2 ∧ (3 + ‖z₀‖) / 4 < ‖p.2‖}
    have hU_open : IsOpen U :=
      (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_fst)) continuous_const).inter
        ((isOpen_lt (continuous_snd.comp continuous_fst) ((continuous_const.sub
          (continuous_norm.comp (continuous_fst.comp continuous_fst))).div_const 2)).inter
          (isOpen_lt continuous_const (continuous_norm.comp continuous_snd)))
    have hU_mem : ((z₀, ρ₀), a₀) ∈ U :=
      ⟨by linarith, hρ₀_lt, by rw [ha₀_eq]; linarith⟩
    let X : (ℂ × ℝ) × ℂ → ℝ := fun p ↦
      (1 + ‖p.2‖) * (1 - ‖p.1.1‖ ^ 2) / ‖p.1.1 - p.2‖ ^ 2
    have hza₀_pos : 0 < ‖z₀ - a₀‖ := by
      have htri : ‖a₀‖ - ‖z₀‖ ≤ ‖a₀ - z₀‖ := norm_sub_norm_le a₀ z₀
      rw [ha₀_eq, norm_sub_rev] at htri; linarith
    have hX_cont : ContinuousAt X ((z₀, ρ₀), a₀) := by
      dsimp [X]
      have hc1 : Continuous fun p : (ℂ × ℝ) × ℂ ↦ (1 + ‖p.2‖) * (1 - ‖p.1.1‖ ^ 2) :=
        (continuous_const.add continuous_snd.norm).mul
          (continuous_const.sub ((continuous_fst.comp continuous_fst).norm.pow 2))
      have hc2 : Continuous fun p : (ℂ × ℝ) × ℂ ↦ ‖p.1.1 - p.2‖ ^ 2 :=
        ((continuous_fst.comp continuous_fst).sub continuous_snd).norm.pow 2
      exact hc1.continuousAt.div hc2.continuousAt (pow_ne_zero 2 hza₀_pos.ne')
    let L : ℝ → ℝ := fun t ↦ if t = 0 then 1 else Real.log (1 + t) / t
    have hL_cont : ContinuousAt L 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ) |>.const_add 1).log (by norm_num)
      rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hd
      obtain ⟨δ, hδ, hball⟩ := hd ε hε
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      by_cases ht_zero : t = 0
      · subst ht_zero; simpa [L] using hε
      · have h := hball (mem_compl_singleton_iff.mpr ht_zero) ht
        simpa [L, ht_zero, slope_def_field] using h
    let G : (ℂ × ℝ) × ℂ → ℝ := fun p ↦ (4 * Real.pi)⁻¹ * X p * L ((1 - ‖p.2‖) * X p)
    have ht0 : (1 - ‖a₀‖) * X ((z₀, ρ₀), a₀) = 0 := by rw [ha₀_eq, sub_self, zero_mul]
    have hG_cont : ContinuousAt G ((z₀, ρ₀), a₀) := by
      have hinner : ContinuousAt (fun p : (ℂ × ℝ) × ℂ ↦ (1 - ‖p.2‖) * X p) ((z₀, ρ₀), a₀) :=
        (continuousAt_const.sub continuous_snd.norm.continuousAt).mul hX_cont
      have hcomp : ContinuousAt (fun p : (ℂ × ℝ) × ℂ ↦ L ((1 - ‖p.2‖) * X p)) ((z₀, ρ₀), a₀) :=
        ContinuousAt.comp (g := L) (f := fun p : (ℂ × ℝ) × ℂ ↦ (1 - ‖p.2‖) * X p)
          (by rwa [ht0]) hinner
      exact (continuousAt_const.mul hX_cont).mul hcomp
    have hG_val : G ((z₀, ρ₀), a₀) = regularizedGreenWeight z₀ ρ₀ a₀ := by
      rw [regularizedGreenWeight_of_norm_eq_one ρ₀ ha₀_eq, poissonKernel_def]
      dsimp [G, X]
      rw [ht0, show L 0 = 1 by simp [L], sub_zero, ha₀_eq]
      norm_num; rw [norm_sub_rev]; ring
    refine hG_cont.continuousWithinAt.congr_of_eventuallyEq ?_ hG_val.symm
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hU_mem), self_mem_nhdsWithin]
      with p hpU hpS
    have hp_cb : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hpS.2
    have hpz_lt : ‖p.1.1‖ < 1 := hpS.1.1
    have hp_dist : p.1.2 < ‖p.1.1 - p.2‖ := by
      have htri : ‖p.2‖ - ‖p.1.1‖ ≤ ‖p.2 - p.1.1‖ := norm_sub_norm_le p.2 p.1.1
      rw [norm_sub_rev] at htri
      linarith [hpU.1, hpU.2.1, hpU.2.2]
    have hp_za_pos : 0 < ‖p.1.1 - p.2‖ := hpS.1.2.1.trans hp_dist
    rcases hp_cb.lt_or_eq with hp_lt | hp_eq
    · rw [regularizedGreenWeight_of_lt_one _ hp_lt, max_eq_right hp_dist.le]
      have hza_ne : p.1.1 ≠ p.2 := sub_ne_zero.mp (norm_pos_iff.mp hp_za_pos)
      have hgk := planarGreenKernel_eq_quarter_pi_log (mem_ball_zero_iff.mpr hp_lt)
        (mem_ball_zero_iff.mpr hpz_lt) hza_ne
      rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
        TauCeti.planarNewtonianKernel_def] at hgk
      have hlog_sub : (2 * Real.pi)⁻¹ *
          (Real.log ‖1 - starRingEnd ℂ p.2 * p.1.1‖ - Real.log ‖p.1.1 - p.2‖) =
          (4 * Real.pi)⁻¹ *
            Real.log (1 + (1 - ‖p.2‖ ^ 2) * (1 - ‖p.1.1‖ ^ 2) / ‖p.1.1 - p.2‖ ^ 2) := by
        linarith
      rw [hlog_sub]
      have hXp_pos : 0 < X p := div_pos (mul_pos (by positivity) (by nlinarith [norm_nonneg p.1.1]))
        (sq_pos_of_pos hp_za_pos)
      have htp_ne : (1 - ‖p.2‖) * X p ≠ 0 := mul_ne_zero (sub_pos.mpr hp_lt).ne' hXp_pos.ne'
      dsimp [G, L]; simp only [htp_ne, ↓reduceIte]
      have hprod : (1 - ‖p.2‖) * X p =
          (1 - ‖p.2‖ ^ 2) * (1 - ‖p.1.1‖ ^ 2) / ‖p.1.1 - p.2‖ ^ 2 := by
        dsimp [X]; ring
      rw [← hprod]; field_simp [(sub_pos.mpr hp_lt).ne', hXp_pos.ne']
    · rw [regularizedGreenWeight_of_norm_eq_one _ hp_eq, poissonKernel_def]
      dsimp [G, X]
      have h0 : (1 - ‖p.2‖) * ((1 + ‖p.2‖) * (1 - ‖p.1.1‖ ^ 2) / ‖p.1.1 - p.2‖ ^ 2) = 0 := by
        rw [hp_eq, sub_self, zero_mul]
      rw [h0, show L 0 = 1 by simp [L], sub_zero, hp_eq]
      norm_num; rw [norm_sub_rev]; ring

/-- Nonnegativity of `regularizedGreenWeight` on `closedBall (0 : ℂ) 1`. -/
theorem regularizedGreenWeight_nonneg {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ_lt : ρ < (1 - ‖z₀‖) / 2) {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) :
    0 ≤ regularizedGreenWeight z₀ ρ a := by
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have ha1 : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha
  rcases ha1.lt_or_eq with hlt | heq
  · rw [regularizedGreenWeight_of_lt_one ρ hlt]
    refine div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ?_)) (sub_pos.mpr hlt).le
    have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z₀‖ := norm_pos_iff.mpr
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz₀1.le hlt)
    refine Real.log_le_log (hρ.trans_le (le_max_left _ _)) (max_le ?_ ?_)
    · have htri : 1 - ‖a‖ * ‖z₀‖ ≤ ‖1 - starRingEnd ℂ a * z₀‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * z₀)
        simpa [norm_mul, Complex.norm_conj] using h
      have hmul : ‖a‖ * ‖z₀‖ ≤ ‖z₀‖ := mul_le_of_le_one_left (norm_nonneg z₀) ha1
      linarith
    · by_cases hza : z₀ = a
      · have h0 : ‖z₀ - a‖ = 0 := by simp [hza]
        rw [h0]; exact hden_pos.le
      · exact (TauCeti.norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hz₀1 hlt).le
  · rw [regularizedGreenWeight_of_norm_eq_one ρ heq, poissonKernel_def]
    simp only [sub_zero, heq, one_pow]
    exact mul_nonneg (by positivity)
      (div_nonneg (sub_nonneg.mpr (sq_le_one_iff₀ (norm_nonneg z₀) |>.mpr hz₀1.le)) (sq_nonneg _))

/-- Extended-nonnegative Green potential kernel `G(a, z₀) / (1 - ‖a‖)` (`⊤` at `a = z₀`). -/
def erealGreenPotentialKernel (z₀ a : ℂ) : ℝ≥0∞ :=
  if a = z₀ then ⊤ else ENNReal.ofReal (TauCeti.planarGreenKernel a z₀ / (1 - ‖a‖))

theorem erealGreenPotentialKernel_def (z₀ a : ℂ) :
    erealGreenPotentialKernel z₀ a =
      if a = z₀ then ⊤ else ENNReal.ofReal (TauCeti.planarGreenKernel a z₀ / (1 - ‖a‖)) := by
  rfl

/-- Monotone convergence of `regularizedGreenWeight z₀ ρ_n a` as `ρ_n ↓ 0` on `ball (0 : ℂ) 1`. -/
theorem tendsto_regularizedGreenWeight_zero {z₀ a : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (ha : a ∈ ball (0 : ℂ) 1) {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_anti : Antitone ρ) (hρ_zero : Tendsto ρ atTop (𝓝 0)) :
    Monotone (fun n ↦ ENNReal.ofReal (regularizedGreenWeight z₀ (ρ n) a)) ∧
      (⨆ n, ENNReal.ofReal (regularizedGreenWeight z₀ (ρ n) a)) =
        erealGreenPotentialKernel z₀ a := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z₀‖ := norm_pos_iff.mpr
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz₀).le ha1)
  have hmono : Monotone (fun n ↦ ENNReal.ofReal (regularizedGreenWeight z₀ (ρ n) a)) :=
    fun i j hij ↦ ENNReal.ofReal_le_ofReal <| by
      rw [regularizedGreenWeight_of_lt_one _ ha1, regularizedGreenWeight_of_lt_one _ ha1]
      have hlog_le : Real.log (max (ρ j) ‖z₀ - a‖) ≤ Real.log (max (ρ i) ‖z₀ - a‖) :=
        Real.log_le_log ((hρ_pos j).trans_le (le_max_left _ _))
          (max_le_max_right _ (hρ_anti hij))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hlog_le _) (by positivity)) h1a.le
  refine ⟨hmono, ?_⟩
  by_cases hza : a = z₀
  · subst hza; simp only [erealGreenPotentialKernel, ↓reduceIte]
    by_contra hne_top
    set M : ℝ := (⨆ n, ENNReal.ofReal (regularizedGreenWeight a (ρ n) a)).toReal
    have hle_M : ∀ n, regularizedGreenWeight a (ρ n) a ≤ M := fun n ↦ by
      have h := le_iSup (fun k ↦ ENNReal.ofReal (regularizedGreenWeight a (ρ k) a)) n
      rcases le_or_gt (regularizedGreenWeight a (ρ n) a) 0 with hnp | hp
      · exact hnp.trans ENNReal.toReal_nonneg
      · exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp h
    have htend_top : Tendsto (fun n ↦ regularizedGreenWeight a (ρ n) a) atTop atTop := by
      have hlog_bot : Tendsto (fun n ↦ Real.log (ρ n)) atTop atBot :=
        Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hρ_zero, Eventually.of_forall hρ_pos⟩)
      have hnum_top : Tendsto (fun n ↦ Real.log ‖1 - starRingEnd ℂ a * a‖ - Real.log (ρ n))
          atTop atTop := by
        simpa [sub_eq_add_neg] using
          tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hlog_bot)
      refine (((hnum_top.const_mul_atTop (by positivity : 0 < (2 * Real.pi)⁻¹)).atTop_mul_const
        (inv_pos.mpr h1a)).congr fun n ↦ ?_)
      rw [regularizedGreenWeight_of_lt_one _ ha1, sub_self, norm_zero,
        max_eq_left (hρ_pos n).le, div_eq_mul_inv]
    obtain ⟨n, hn⟩ := (htend_top.eventually_gt_atTop M).exists
    exact hn.not_ge (hle_M n)
  · simp only [erealGreenPotentialKernel, hza, ↓reduceIte]
    apply tendsto_nhds_unique (tendsto_atTop_iSup hmono)
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    obtain ⟨N, hN⟩ := (hρ_zero.eventually
      (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hza))))).exists_forall_of_atTop
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    rw [regularizedGreenWeight_of_lt_one _ ha1, max_eq_right (hN n hn).le,
      TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
      TauCeti.planarNewtonianKernel_def]
    congr 2; ring

end GreenKernelBounds

/-! ### Section 2: Smooth Unit-Disk Green Representation -/

section SmoothGreen

/-- Smooth Green representation on `ball (0 : ℂ) 1`: for every `ψ ∈ C^∞(ℂ)` and `z ∈ ball 0 1`,
`ψ z = diskPoissonIntegral (fun θ ↦ ψ (circleChar θ)) z - ∫ a in ball 0 1, G(a, z) * Δ ψ a`. -/
theorem smooth_green_representation_unitDisk {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ψ z = diskPoissonIntegral (fun θ ↦ ψ (circleChar θ)) z -
      ∫ a in ball (0 : ℂ) 1, TauCeti.planarGreenKernel a z * Δ ψ a := by
  let b : ContDiffBump (0 : ℂ) := ⟨5 / 4, 2, by norm_num, by norm_num⟩
  let f : ℂ → ℝ := fun w ↦ b w * Δ ψ w
  have hf_c2 : ContDiff ℝ 2 f := (b.contDiff (n := 2)).mul (hψ.laplacian (by simp))
  have hf_cs : HasCompactSupport f := b.hasCompactSupport.mul_right
  have hf_supp : ∀ a ∉ ball (0 : ℂ) 2, f a = 0 := fun a ha ↦ by
    have hge : b.rOut ≤ dist a 0 := by
      rw [mem_ball_zero_iff, not_lt] at ha; simpa [b] using ha
    dsimp [f]; rw [b.zero_of_le_dist hge, zero_mul]
  let N : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ f
  have hN_c2 : ContDiff ℝ 2 N := TauCeti.contDiff_planarNewtonianKernel_convolution hf_c2 hf_cs
  have hN_lap : Δ N = -f := TauCeti.laplacian_planarNewtonianKernel_convolution hf_c2 hf_cs
  have hharm : HarmonicOnNhd (ψ + N) (closedBall (0 : ℂ) 1) := fun w hw ↦ by
    have hw_in : w ∈ ball (0 : ℂ) (5 / 4) :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num))
    refine ⟨(hψ.of_le (by simp) |>.contDiffAt).add hN_c2.contDiffAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hw_in] with ζ hζ
    have hb1 : b ζ = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hζ)
    rw [(hψ.of_le (by simp) |>.contDiffAt).laplacian_add hN_c2.contDiffAt, hN_lap]
    simp [f, hb1]
  have hpoiss_sum : (ψ + N) z = diskPoissonIntegral (fun θ ↦ (ψ + N) (circleChar θ)) z := by
    have hc := hharm.circleAverage_poissonKernel_smul hz
    rw [circleAverage_eq_integral_unitCircleMeasure] at hc
    simpa [diskPoissonIntegral_apply, one_mul] using hc.symm
  have hψ_int : Integrable (fun θ ↦ ψ (circleChar θ)) unitCircleMeasure :=
    (hψ.continuous.comp continuous_circleChar).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hN_int : Integrable (fun θ ↦ N (circleChar θ)) unitCircleMeasure :=
    (hN_c2.continuous.comp continuous_circleChar).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoiss_add : diskPoissonIntegral (fun θ ↦ (ψ + N) (circleChar θ)) z =
      diskPoissonIntegral (fun θ ↦ ψ (circleChar θ)) z +
        diskPoissonIntegral (fun θ ↦ N (circleChar θ)) z :=
    diskPoissonIntegral_add hψ_int hN_int hz
  rw [Pi.add_apply, hpoiss_add] at hpoiss_sum
  suffices hdiff : N z - diskPoissonIntegral (fun θ ↦ N (circleChar θ)) z =
      ∫ a in ball (0 : ℂ) 1, TauCeti.planarGreenKernel a z * Δ ψ a by linarith
  have hN_eval : ∀ w : ℂ, N w = ∫ a in ball (0 : ℂ) 2,
      TauCeti.planarNewtonianKernel (w - a) * f a := fun w ↦ by
    dsimp [N]; rw [convolution_lsmul_swap, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    by_cases ha : a ∈ ball (0 : ℂ) 2
    · rw [indicator_of_mem ha]; rfl
    · simp [ha, hf_supp a ha]
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hf_c2.continuous.continuousOn
  set ν₂ : Measure ℂ := volume.restrict (ball (0 : ℂ) 2)
  have hprod_int : Integrable (Function.uncurry fun θ (a : ℂ) ↦
      poissonKernel 0 z (circleChar θ) * (TauCeti.planarNewtonianKernel (circleChar θ - a) * f a))
      (unitCircleMeasure.prod ν₂) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun θ (a : ℂ) ↦
        poissonKernel 0 z (circleChar θ) *
          (TauCeti.planarNewtonianKernel (circleChar θ - a) * f a))
        (unitCircleMeasure.prod ν₂) := by
      have hpk_c := continuous_poissonKernel_circleChar fun hs ↦
        (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs)
      have hK_m : Measurable TauCeti.planarNewtonianKernel := by
        rw [funext TauCeti.planarNewtonianKernel_def]
        exact measurable_const.mul (Real.measurable_log.comp continuous_norm.measurable)
      exact ((hpk_c.comp continuous_fst).measurable.mul
        ((hK_m.comp ((continuous_circleChar.comp continuous_fst).sub
          continuous_snd).measurable).mul
          (hf_c2.continuous.comp continuous_snd).measurable)).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod _ hm.eNorm]
    have hK_ball3 : IntegrableOn TauCeti.planarNewtonianKernel (closedBall (0 : ℂ) 3) volume :=
      TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
        (isCompact_closedBall 0 3)
    set C₀ : ℝ := ((1 + ‖z‖) / (1 - ‖z‖)) * max Mf 0 *
      ∫ w in closedBall (0 : ℂ) 3, ‖TauCeti.planarNewtonianKernel w‖
    refine (lintegral_mono fun θ ↦ ?_).trans_lt
      (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top :
        ∫⁻ _ : AddCircle (1 : ℝ), ENNReal.ofReal C₀ ∂unitCircleMeasure < ⊤)
    have hsub3 : ∀ a ∈ ball (0 : ℂ) 2, circleChar θ - a ∈ closedBall (0 : ℂ) 3 := fun a ha ↦ by
      rw [mem_closedBall_zero_iff]
      calc ‖circleChar θ - a‖ ≤ ‖circleChar θ‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ 1 + 2 := by rw [norm_circleChar]; linarith [mem_ball_zero_iff.mp ha]
        _ = 3 := by norm_num
    have hθ_int : Integrable (fun a ↦ ‖TauCeti.planarNewtonianKernel (circleChar θ - a)‖) ν₂ := by
      have hcomp : IntegrableOn (fun a ↦ TauCeti.planarNewtonianKernel (circleChar θ - a))
          (ball (0 : ℂ) 2) volume := by
        have h1 : Integrable (fun a ↦ (closedBall (0 : ℂ) 3).indicator
            TauCeti.planarNewtonianKernel (circleChar θ - a)) volume :=
          ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr hK_ball3).comp_sub_left
            (circleChar θ)
        exact h1.integrableOn.congr_fun (fun a ha ↦ indicator_of_mem (hsub3 a ha) _)
          measurableSet_ball
      exact hcomp.norm
    have hθ_bound : ∫ a, ‖TauCeti.planarNewtonianKernel (circleChar θ - a)‖ ∂ν₂ ≤
        ∫ w in closedBall (0 : ℂ) 3, ‖TauCeti.planarNewtonianKernel w‖ := by
      rw [← integral_indicator measurableSet_ball,
        ← integral_indicator isClosed_closedBall.measurableSet,
        ← integral_sub_left_eq_self
          (fun w ↦ (closedBall (0 : ℂ) 3).indicator (fun ζ ↦ ‖TauCeti.planarNewtonianKernel ζ‖) w)
          volume (circleChar θ)]
      refine integral_mono
        ((integrable_indicator_iff measurableSet_ball).mpr hθ_int)
        (((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr hK_ball3.norm)
          |>.comp_sub_left (circleChar θ)) fun a ↦ ?_
      by_cases ha : a ∈ ball (0 : ℂ) 2
      · simp only [indicator_of_mem ha, indicator_of_mem (hsub3 a ha), le_rfl]
      · simp only [indicator_of_notMem ha]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    have hdom_a : ∀ a ∈ ball (0 : ℂ) 2,
        ‖poissonKernel 0 z (circleChar θ) *
          (TauCeti.planarNewtonianKernel (circleChar θ - a) * f a)‖ₑ ≤
        ENNReal.ofReal (((1 + ‖z‖) / (1 - ‖z‖)) * max Mf 0 *
          ‖TauCeti.planarNewtonianKernel (circleChar θ - a)‖) := fun a ha ↦ by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_mul, norm_mul,
        Real.norm_of_nonneg (poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hz).le θ)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc poissonKernel 0 z (circleChar θ) *
            (‖TauCeti.planarNewtonianKernel (circleChar θ - a)‖ * ‖f a‖)
          ≤ ((1 + ‖z‖) / (1 - ‖z‖)) *
              (‖TauCeti.planarNewtonianKernel (circleChar θ - a)‖ * max Mf 0) :=
            mul_le_mul (poissonKernel_circleChar_le hz θ)
              (mul_le_mul_of_nonneg_left
                ((hMf a (ball_subset_closedBall ha)).trans (le_max_left _ _)) (norm_nonneg _))
              (by positivity)
              (div_nonneg (by positivity) (sub_pos.mpr (mem_ball_zero_iff.mp hz)).le)
        _ = ((1 + ‖z‖) / (1 - ‖z‖)) * max Mf 0 *
              ‖TauCeti.planarNewtonianKernel (circleChar θ - a)‖ := by ring
    refine (setLIntegral_mono' measurableSet_ball hdom_a).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hθ_int.const_mul _)
      (Eventually.of_forall fun _ ↦ mul_nonneg
        (mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr (mem_ball_zero_iff.mp hz)).le)
          (le_max_right _ _)) (norm_nonneg _)), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hθ_bound
      (mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr (mem_ball_zero_iff.mp hz)).le)
        (le_max_right _ _)))
  have hpoiss_N : diskPoissonIntegral (fun θ ↦ N (circleChar θ)) z =
      ∫ a in ball (0 : ℂ) 2,
        diskPoissonIntegral (fun θ ↦ TauCeti.planarNewtonianKernel (circleChar θ - a)) z * f a := by
    rw [diskPoissonIntegral_apply]
    simp_rw [hN_eval (circleChar _), ← integral_const_mul]
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    simp_rw [← mul_assoc, integral_mul_const, diskPoissonIntegral_apply]
  have hNz_int : IntegrableOn (fun a ↦ TauCeti.planarNewtonianKernel (z - a) * f a)
      (ball (0 : ℂ) 2) volume := by
    simpa [mul_comm] using ((hf_cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      TauCeti.locallyIntegrable_planarNewtonianKernel hf_c2.continuous z).integrable_swap
      |>.integrableOn (s := ball (0 : ℂ) 2))
  have hpoiss_int : IntegrableOn (fun a ↦
      diskPoissonIntegral (fun θ ↦ TauCeti.planarNewtonianKernel (circleChar θ - a)) z * f a)
      (ball (0 : ℂ) 2) volume :=
    hprod_int.integral_prod_right.congr (Eventually.of_forall fun a ↦ by
      dsimp [Function.uncurry]
      simp_rw [← mul_assoc, integral_mul_const, diskPoissonIntegral_apply])
  rw [hN_eval z, hpoiss_N, ← integral_sub hNz_int hpoiss_int]
  have hsphere_null : volume (sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere volume (0 : ℂ) 1
  have hae_eq : (fun a ↦ TauCeti.planarNewtonianKernel (z - a) * f a -
        diskPoissonIntegral (fun θ ↦ TauCeti.planarNewtonianKernel (circleChar θ - a)) z * f a)
      =ᵐ[volume.restrict (ball (0 : ℂ) 2)]
      (ball (0 : ℂ) 1).indicator (fun a ↦ TauCeti.planarGreenKernel a z * Δ ψ a) := by
    have hae_ns : ∀ᵐ a ∂volume.restrict (ball (0 : ℂ) 2), a ∉ sphere (0 : ℂ) 1 := by
      rw [ae_restrict_iff' measurableSet_ball]
      exact (measure_eq_zero_iff_ae_notMem.mp hsphere_null).mono fun a ha _ ↦ ha
    filter_upwards [ae_restrict_mem measurableSet_ball, hae_ns] with a ha2 ha_ns
    rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
    · have ha1 : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      rw [indicator_of_mem ha1]
      have href_harm : HarmonicOnNhd
          (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ a * w))
          (closedBall (0 : ℂ) 1) := fun w hw ↦
        (by fun_prop : AnalyticAt ℂ (fun ζ ↦ 1 - starRingEnd ℂ a * ζ) w)
          |>.harmonicAt_planarNewtonianKernel
          (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (mem_closedBall_zero_iff.mp hw) hlt)
      have href_poiss : diskPoissonIntegral
          (fun θ ↦ TauCeti.planarNewtonianKernel (circleChar θ - a)) z =
          TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ a * z) := by
        have hc := href_harm.circleAverage_poissonKernel_smul hz
        rw [circleAverage_eq_integral_unitCircleMeasure] at hc
        rw [← hc, diskPoissonIntegral_apply]
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        simp only [smul_eq_mul, Pi.mul_apply, Complex.ofReal_one, one_mul]
        have hg0 := TauCeti.planarGreenKernel_eq_zero_of_norm_eq_one (a := a) (norm_circleChar θ)
        rw [TauCeti.planarGreenKernel_def, sub_eq_zero] at hg0
        rw [hg0]
      have hb1 : f a = Δ ψ a := by
        dsimp [f]
        rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by dsimp [b]; linarith)),
          one_mul]
      rw [href_poiss, hb1, TauCeti.planarGreenKernel_def]; ring
    · exact False.elim (ha_ns (mem_sphere_zero_iff_norm.mpr heq))
    · have ha_not : a ∉ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
      rw [indicator_of_notMem ha_not]
      have hnewt_harm : HarmonicOnNhd (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - a))
          (closedBall (0 : ℂ) 1) := fun w hw ↦
        TauCeti.harmonicAt_planarNewtonianKernel_sub fun hwa ↦ by
          rw [hwa] at hw; linarith [mem_closedBall_zero_iff.mp hw]
      have hc := hnewt_harm.circleAverage_poissonKernel_smul hz
      rw [circleAverage_eq_integral_unitCircleMeasure] at hc
      have hpoiss_eq : diskPoissonIntegral
          (fun θ ↦ TauCeti.planarNewtonianKernel (circleChar θ - a)) z =
          TauCeti.planarNewtonianKernel (z - a) := by
        simpa [diskPoissonIntegral_apply, one_mul] using hc
      rw [hpoiss_eq, sub_self]
  rw [integral_congr_ae hae_eq, setIntegral_indicator measurableSet_ball,
    inter_eq_right.mpr (ball_subset_ball (by norm_num))]

end SmoothGreen

end Papers.arxiv_1105_4374
end
