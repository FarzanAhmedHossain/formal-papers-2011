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

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlated Rademacher Central Limit Theorem

This helper module establishes the `2d`-dimensional correlated Rademacher Central Limit Theorem
needed in Section 4.2 of Punyashloka Biswal, *"Hypercontractivity and its applications"*
(`arXiv:1101.2913`, `main.tex:490–493`) to lift discrete hypercube reverse hypercontractivity to
Gaussian space:

* `bitCorrWeight`, `expect_mul_noiseOp_eq_sum_bitCorrWeight`: identifies the discrete Bonami–Beckner
  pairing `𝔼_x[f(x) (T_ρ g)(x)]` with expectation over `ρ`-correlated Rademacher pairs.
* `corrRadLaw`, `corrGaussEucLaw`, `tendsto_integral_corrRadLaw`: proves weak convergence of the
  normalized `2d`-dimensional correlated Rademacher sum law to `correlatedGaussianPi (Fin d) ρ`
  via Lévy's continuity theorem (`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`).
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Filter MeasureTheory ProbabilityTheory Cslib Cslib.BitString
open scoped BigOperators ENNReal NNReal Real Topology BoundedContinuousFunction

/-! ### Elementary Trigonometric Bounds and Exponential Limit -/

private theorem sin_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hanti : AntitoneOn (fun u ↦ Real.sin u - u) (Set.Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (Real.continuous_sin.sub continuous_id).continuousOn
      (Real.differentiable_sin.sub differentiable_id).differentiableOn fun u _ ↦ ?_
    have hd : HasDerivAt (fun v ↦ Real.sin v - v) (Real.cos u - 1) u :=
      (Real.hasDerivAt_sin u).sub (hasDerivAt_id' u)
    rw [hd.deriv]
    linarith [Real.cos_le_one u]
  have hle := hanti (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simpa using hle

private theorem one_sub_sq_div_two_le_cos_clt (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y by
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · simpa [Real.cos_neg] using hnonneg (-x) (by linarith)
  intro y hy
  have hmono : MonotoneOn (fun u ↦ Real.cos u - (1 - u ^ 2 / 2)) (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (Real.continuous_cos.sub (by fun_prop)).continuousOn
      (Real.differentiable_cos.sub (by fun_prop)).differentiableOn fun u hu ↦ ?_
    have hd : HasDerivAt (fun v ↦ Real.cos v - (1 - v ^ 2 / 2)) (-Real.sin u + u) u := by
      have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      convert (Real.hasDerivAt_cos u).sub (hp.const_sub 1) using 1
      ring
    rw [hd.deriv]
    linarith [sin_le_of_nonneg (interior_subset hu).1]
  have hle := hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  simpa using hle

private theorem abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y ∧ Real.sin y ≤ y by
    rcases le_or_gt 0 x with hx | hx
    · obtain ⟨h1, h2⟩ := hnonneg x hx
      rw [abs_of_nonneg hx, abs_le]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hnonneg (-x) (by linarith)
      rw [abs_of_neg hx, Real.sin_neg] at *
      rw [abs_le]
      constructor <;> linarith
  intro y hy
  refine ⟨?_, sin_le_of_nonneg hy⟩
  have hmono : MonotoneOn (fun u ↦ Real.sin u - (u - u ^ 3 / 6)) (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (Real.continuous_sin.sub (by fun_prop)).continuousOn
      (Real.differentiable_sin.sub (by fun_prop)).differentiableOn fun u _ ↦ ?_
    have hd : HasDerivAt (fun v ↦ Real.sin v - (v - v ^ 3 / 6))
        (Real.cos u - (1 - u ^ 2 / 2)) u := by
      have hp := (hasDerivAt_pow 3 u).div_const (6 : ℝ)
      convert (Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).sub hp) using 1
      norm_num
      ring
    rw [hd.deriv]
    linarith [one_sub_sq_div_two_le_cos_clt u]
  have hle := hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  simpa using hle

private theorem abs_cos_sub_one_add_sq_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 by
    have hlow := one_sub_sq_div_two_le_cos_clt x
    have hhi : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
      rcases le_or_gt 0 x with hx | hx
      · exact hnonneg x hx
      · have h := hnonneg (-x) (by linarith)
        have hneg4 : (-x) ^ 4 = x ^ 4 := by ring
        rwa [Real.cos_neg, neg_sq, hneg4] at h
    rw [abs_le]
    constructor <;> linarith
  intro y hy
  have hanti : AntitoneOn (fun u ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24)) (Set.Icc 0 y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
      (Real.continuous_cos.sub (by fun_prop)).continuousOn
      (Real.differentiable_cos.sub (by fun_prop)).differentiableOn fun u hu ↦ ?_
    have hd : HasDerivAt (fun v ↦ Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24))
        (-Real.sin u - (-u + u ^ 3 / 6)) u := by
      have h2 := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      have h4 := (hasDerivAt_pow 4 u).div_const (24 : ℝ)
      convert (Real.hasDerivAt_cos u).sub ((h2.const_sub 1).add h4) using 1
      norm_num
      ring
    rw [hd.deriv]
    have hs := abs_sin_sub_le u
    rw [abs_of_nonneg (interior_subset hu).1, abs_le] at hs
    linarith
  have hle := hanti (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  simpa using hle

private theorem tendsto_pow_of_mul_sub_one {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (u n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ u n ^ (n + 1)) atTop (𝓝 (Real.exp L)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsub0 : Tendsto (fun n : ℕ ↦ u n - 1) atTop (𝓝 0) := by
    have hmul := hu.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hu1 : Tendsto u atTop (𝓝 1) := by
    have h := hsub0.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [sub_add_cancel, zero_add] using h
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < u n := hu1.eventually (Ioi_mem_nhds zero_lt_one)
  have hlog : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.log (u n)) atTop (𝓝 L) := by
    have hlow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (u n - 1) / u n) atTop (𝓝 L) := by
      have h := hu.div hu1 one_ne_zero
      rw [div_one] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu ?_ ?_
    · filter_upwards [hev_pos] with n hn
      have h1 : 1 - (u n)⁻¹ ≤ Real.log (u n) := Real.one_sub_inv_le_log_of_pos hn
      have h2 : (u n - 1) / u n = 1 - (u n)⁻¹ := by field_simp [hn.ne']
      rw [mul_div_assoc, h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · filter_upwards [hev_pos] with n hn
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn) (by positivity)
  have hexp := (Real.continuous_exp.tendsto L).comp hlog
  refine hexp.congr' ?_
  filter_upwards [hev_pos] with n hn
  simp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log hn]

private theorem tendsto_bitCorrCharFun_pow (ρ a b : ℝ) :
    Tendsto (fun m : ℕ ↦
        (Real.cos (a / √((m + 1 : ℕ) : ℝ)) * Real.cos (b / √((m + 1 : ℕ) : ℝ)) -
          ρ * Real.sin (a / √((m + 1 : ℕ) : ℝ)) * Real.sin (b / √((m + 1 : ℕ) : ℝ))) ^ (m + 1))
      atTop (𝓝 (Real.exp (-(a ^ 2 + 2 * ρ * a * b + b ^ 2) / 2))) := by
  apply tendsto_pow_of_mul_sub_one
  set L : ℝ := -(a ^ 2 + 2 * ρ * a * b + b ^ 2) / 2
  have hinv : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  set C : ℝ :=
    (a ^ 4 + b ^ 4) / 24 + (a ^ 2 * b ^ 2) / 4 + (a ^ 2 * b ^ 4 + b ^ 2 * a ^ 4) / 48 +
      (a ^ 4 * b ^ 4) / 576 +
      |ρ| * ((|a| * |b| ^ 3 + |b| * |a| ^ 3) / 6 + |a| ^ 3 * |b| ^ 3 / 36)
  have herr (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
      |(Real.cos (a * h) * Real.cos (b * h) - ρ * Real.sin (a * h) * Real.sin (b * h) - 1) -
          L * h ^ 2| ≤ C * h ^ 4 := by
    set ca := Real.cos (a * h) - (1 - (a * h) ^ 2 / 2)
    set cb := Real.cos (b * h) - (1 - (b * h) ^ 2 / 2)
    set sa := Real.sin (a * h) - a * h
    set sb := Real.sin (b * h) - b * h
    have hca : |ca| ≤ a ^ 4 * h ^ 4 / 24 := by
      have h1 := abs_cos_sub_one_add_sq_le (a * h)
      rwa [show (a * h) ^ 4 = a ^ 4 * h ^ 4 by ring] at h1
    have hcb : |cb| ≤ b ^ 4 * h ^ 4 / 24 := by
      have h1 := abs_cos_sub_one_add_sq_le (b * h)
      rwa [show (b * h) ^ 4 = b ^ 4 * h ^ 4 by ring] at h1
    have hsa : |sa| ≤ |a| ^ 3 * h ^ 3 / 6 := by
      have h1 := abs_sin_sub_le (a * h)
      rwa [abs_mul, abs_of_nonneg hh, mul_pow] at h1
    have hsb : |sb| ≤ |b| ^ 3 * h ^ 3 / 6 := by
      have h1 := abs_sin_sub_le (b * h)
      rwa [abs_mul, abs_of_nonneg hh, mul_pow] at h1
    have hdecomp :
        (Real.cos (a * h) * Real.cos (b * h) - ρ * Real.sin (a * h) * Real.sin (b * h) - 1) -
            L * h ^ 2 =
          ca + cb + (a ^ 2 * b ^ 2 / 4) * h ^ 4 - (a ^ 2 * h ^ 2 / 2) * cb -
            (b ^ 2 * h ^ 2 / 2) * ca + ca * cb -
            ρ * (a * h * sb + b * h * sa + sa * sb) := by
      have hcos_a : Real.cos (a * h) = 1 - (a * h) ^ 2 / 2 + ca := by simp [ca]
      have hcos_b : Real.cos (b * h) = 1 - (b * h) ^ 2 / 2 + cb := by simp [cb]
      have hsin_a : Real.sin (a * h) = a * h + sa := by simp [sa]
      have hsin_b : Real.sin (b * h) = b * h + sb := by simp [sb]
      rw [hcos_a, hcos_b, hsin_a, hsin_b]
      simp only [L]
      ring
    rw [hdecomp]
    have hh2 : h ^ 2 ≤ 1 := by nlinarith
    have hh4 : h ^ 4 ≤ 1 := by nlinarith [sq_nonneg h]
    have h6 : h ^ 6 ≤ h ^ 4 := by nlinarith [pow_nonneg hh 4]
    have h8 : h ^ 8 ≤ h ^ 4 := by nlinarith [pow_nonneg hh 4]
    have htri :
        |ca + cb + (a ^ 2 * b ^ 2 / 4) * h ^ 4 - (a ^ 2 * h ^ 2 / 2) * cb -
            (b ^ 2 * h ^ 2 / 2) * ca + ca * cb -
            ρ * (a * h * sb + b * h * sa + sa * sb)| ≤
          |ca| + |cb| + |(a ^ 2 * b ^ 2 / 4) * h ^ 4| + |(a ^ 2 * h ^ 2 / 2) * cb| +
            |(b ^ 2 * h ^ 2 / 2) * ca| + |ca * cb| +
            |ρ| * (|a * h * sb| + |b * h * sa| + |sa * sb|) := by
      have h1 := abs_sub (ca + cb + (a ^ 2 * b ^ 2 / 4) * h ^ 4 - (a ^ 2 * h ^ 2 / 2) * cb -
        (b ^ 2 * h ^ 2 / 2) * ca + ca * cb) (ρ * (a * h * sb + b * h * sa + sa * sb))
      have h2 := abs_add_le (ca + cb + (a ^ 2 * b ^ 2 / 4) * h ^ 4 - (a ^ 2 * h ^ 2 / 2) * cb -
        (b ^ 2 * h ^ 2 / 2) * ca) (ca * cb)
      have h3 := abs_sub (ca + cb + (a ^ 2 * b ^ 2 / 4) * h ^ 4 - (a ^ 2 * h ^ 2 / 2) * cb)
        ((b ^ 2 * h ^ 2 / 2) * ca)
      have h4 := abs_sub (ca + cb + (a ^ 2 * b ^ 2 / 4) * h ^ 4) ((a ^ 2 * h ^ 2 / 2) * cb)
      have h5 := abs_add_le (ca + cb) ((a ^ 2 * b ^ 2 / 4) * h ^ 4)
      have h6' := abs_add_le ca cb
      have h7 : |ρ * (a * h * sb + b * h * sa + sa * sb)| ≤
          |ρ| * (|a * h * sb| + |b * h * sa| + |sa * sb|) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith [abs_add_le (a * h * sb + b * h * sa) (sa * sb),
          abs_add_le (a * h * sb) (b * h * sa)]
      linarith
    have hb1 : |(a ^ 2 * b ^ 2 / 4) * h ^ 4| = (a ^ 2 * b ^ 2 / 4) * h ^ 4 :=
      abs_of_nonneg (by positivity)
    have hb2 : |(a ^ 2 * h ^ 2 / 2) * cb| ≤ (a ^ 2 * b ^ 4 / 48) * h ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 * h ^ 2 / 2)]
      calc (a ^ 2 * h ^ 2 / 2) * |cb|
          ≤ (a ^ 2 * h ^ 2 / 2) * (b ^ 4 * h ^ 4 / 24) :=
            mul_le_mul_of_nonneg_left hcb (by positivity)
        _ = (a ^ 2 * b ^ 4 / 48) * h ^ 6 := by ring
        _ ≤ (a ^ 2 * b ^ 4 / 48) * h ^ 4 := mul_le_mul_of_nonneg_left h6 (by positivity)
    have hb3 : |(b ^ 2 * h ^ 2 / 2) * ca| ≤ (b ^ 2 * a ^ 4 / 48) * h ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b ^ 2 * h ^ 2 / 2)]
      calc (b ^ 2 * h ^ 2 / 2) * |ca|
          ≤ (b ^ 2 * h ^ 2 / 2) * (a ^ 4 * h ^ 4 / 24) :=
            mul_le_mul_of_nonneg_left hca (by positivity)
        _ = (b ^ 2 * a ^ 4 / 48) * h ^ 6 := by ring
        _ ≤ (b ^ 2 * a ^ 4 / 48) * h ^ 4 := mul_le_mul_of_nonneg_left h6 (by positivity)
    have hb4 : |ca * cb| ≤ (a ^ 4 * b ^ 4 / 576) * h ^ 4 := by
      rw [abs_mul]
      calc |ca| * |cb| ≤ (a ^ 4 * h ^ 4 / 24) * (b ^ 4 * h ^ 4 / 24) :=
            mul_le_mul hca hcb (abs_nonneg _) (by positivity)
        _ = (a ^ 4 * b ^ 4 / 576) * h ^ 8 := by ring
        _ ≤ (a ^ 4 * b ^ 4 / 576) * h ^ 4 := mul_le_mul_of_nonneg_left h8 (by positivity)
    have hb5 : |a * h * sb| ≤ (|a| * |b| ^ 3 / 6) * h ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh]
      calc |a| * h * |sb| ≤ |a| * h * (|b| ^ 3 * h ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left hsb (by positivity)
        _ = (|a| * |b| ^ 3 / 6) * h ^ 4 := by ring
    have hb6 : |b * h * sa| ≤ (|b| * |a| ^ 3 / 6) * h ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh]
      calc |b| * h * |sa| ≤ |b| * h * (|a| ^ 3 * h ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left hsa (by positivity)
        _ = (|b| * |a| ^ 3 / 6) * h ^ 4 := by ring
    have hb7 : |sa * sb| ≤ (|a| ^ 3 * |b| ^ 3 / 36) * h ^ 4 := by
      rw [abs_mul]
      calc |sa| * |sb| ≤ (|a| ^ 3 * h ^ 3 / 6) * (|b| ^ 3 * h ^ 3 / 6) :=
            mul_le_mul hsa hsb (abs_nonneg _) (by positivity)
        _ = (|a| ^ 3 * |b| ^ 3 / 36) * h ^ 6 := by ring
        _ ≤ (|a| ^ 3 * |b| ^ 3 / 36) * h ^ 4 := mul_le_mul_of_nonneg_left h6 (by positivity)
    have hb_rho :
        |ρ| * (|a * h * sb| + |b * h * sa| + |sa * sb|) ≤
          |ρ| * ((|a| * |b| ^ 3 + |b| * |a| ^ 3) / 6 + |a| ^ 3 * |b| ^ 3 / 36) * h ^ 4 := by
      have hs : |a * h * sb| + |b * h * sa| + |sa * sb| ≤
          ((|a| * |b| ^ 3 + |b| * |a| ^ 3) / 6 + |a| ^ 3 * |b| ^ 3 / 36) * h ^ 4 := by linarith
      calc |ρ| * (|a * h * sb| + |b * h * sa| + |sa * sb|)
          ≤ |ρ| * (((|a| * |b| ^ 3 + |b| * |a| ^ 3) / 6 + |a| ^ 3 * |b| ^ 3 / 36) * h ^ 4) :=
            mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = _ := by ring
    calc |ca + cb + (a ^ 2 * b ^ 2 / 4) * h ^ 4 - (a ^ 2 * h ^ 2 / 2) * cb -
            (b ^ 2 * h ^ 2 / 2) * ca + ca * cb -
            ρ * (a * h * sb + b * h * sa + sa * sb)|
        ≤ (a ^ 4 * h ^ 4 / 24) + (b ^ 4 * h ^ 4 / 24) + (a ^ 2 * b ^ 2 / 4) * h ^ 4 +
            (a ^ 2 * b ^ 4 / 48) * h ^ 4 + (b ^ 2 * a ^ 4 / 48) * h ^ 4 +
            (a ^ 4 * b ^ 4 / 576) * h ^ 4 +
            |ρ| * ((|a| * |b| ^ 3 + |b| * |a| ^ 3) / 6 + |a| ^ 3 * |b| ^ 3 / 36) * h ^ 4 := by
          linarith
      _ = C * h ^ 4 := by simp only [C]; ring
  have hlow : Tendsto (fun m : ℕ ↦ L - C * (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hhi : Tendsto (fun m : ℕ ↦ L + C * (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hbounds (m : ℕ) :
      L - C * (((m + 1 : ℕ) : ℝ))⁻¹ ≤
        ((m + 1 : ℕ) : ℝ) *
          (Real.cos (a / √((m + 1 : ℕ) : ℝ)) * Real.cos (b / √((m + 1 : ℕ) : ℝ)) -
            ρ * Real.sin (a / √((m + 1 : ℕ) : ℝ)) * Real.sin (b / √((m + 1 : ℕ) : ℝ)) - 1) ∧
      ((m + 1 : ℕ) : ℝ) *
          (Real.cos (a / √((m + 1 : ℕ) : ℝ)) * Real.cos (b / √((m + 1 : ℕ) : ℝ)) -
            ρ * Real.sin (a / √((m + 1 : ℕ) : ℝ)) * Real.sin (b / √((m + 1 : ℕ) : ℝ)) - 1) ≤
        L + C * (((m + 1 : ℕ) : ℝ))⁻¹ := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    set h : ℝ := (√((m + 1 : ℕ) : ℝ))⁻¹
    have hh0 : 0 ≤ h := by positivity
    have hh1 : h ≤ 1 := by
      simp only [h]
      rw [inv_le_one_iff₀]
      right
      exact Real.one_le_sqrt.mpr (by norm_cast; omega)
    have hh2 : h ^ 2 = (((m + 1 : ℕ) : ℝ))⁻¹ := by
      simp only [h, inv_pow, Real.sq_sqrt hm_pos.le]
    have hh4 : h ^ 4 = (((m + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
      rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hh2]
    have he := herr h hh0 hh1
    rw [abs_le] at he
    have hmul1 := mul_le_mul_of_nonneg_left he.1 hm_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left he.2 hm_pos.le
    have hrew_a : a / √((m + 1 : ℕ) : ℝ) = a * h := div_eq_mul_inv _ _
    have hrew_b : b / √((m + 1 : ℕ) : ℝ) = b * h := div_eq_mul_inv _ _
    rw [hrew_a, hrew_b]
    have h1 : ((m + 1 : ℕ) : ℝ) * (L * h ^ 2) = L := by
      rw [hh2]
      field_simp [hm_pos.ne']
    have h2 : ((m + 1 : ℕ) : ℝ) * (C * h ^ 4) = C * (((m + 1 : ℕ) : ℝ))⁻¹ := by
      rw [hh4]
      field_simp [hm_pos.ne']
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhi
    (fun m ↦ (hbounds m).1) (fun m ↦ (hbounds m).2)

/-! ### `2d`-Dimensional Correlated Rademacher Law and Weak Convergence -/

/-- Single-bit `ρ`-correlated probability weight on `Bool × Bool`. -/
@[expose] noncomputable def bitCorrWeight (ρ : ℝ) (a b : Bool) : ℝ :=
  (1 + ρ * signVal a * signVal b) / 4

public theorem bitCorrWeight_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) (a b : Bool) :
    0 ≤ bitCorrWeight ρ a b := by
  have h := abs_le.mp hρ
  cases a <;> cases b <;> simp only [bitCorrWeight, signVal] <;> norm_num <;> linarith

private theorem sum_bitCorrWeight (ρ : ℝ) :
    ∑ a : Bool, ∑ b : Bool, bitCorrWeight ρ a b = 1 := by
  simp only [Fintype.sum_bool, bitCorrWeight, signVal]
  norm_num
  ring

private theorem sum_bitCorrWeight_exp (ρ a b : ℝ) :
    (∑ x : Bool, ∑ y : Bool,
        (bitCorrWeight ρ x y : ℂ) *
          Complex.exp (((a * signVal x + b * signVal y : ℝ) : ℂ) * Complex.I)) =
      ((Real.cos a * Real.cos b - ρ * Real.sin a * Real.sin b : ℝ) : ℂ) := by
  simp only [Fintype.sum_bool, bitCorrWeight, signVal, ↓reduceIte, Bool.false_eq_true]
  have htrig : Real.cos a * Real.cos b - ρ * Real.sin a * Real.sin b =
      ((1 + ρ) / 2) * Real.cos (a + b) + ((1 - ρ) / 2) * Real.cos (a - b) := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  rw [htrig]
  push_cast
  rw [Complex.cos, Complex.cos]
  have e1 : (((a : ℂ) * -1 + (b : ℂ) * -1) * Complex.I) = -((a : ℂ) + (b : ℂ)) * Complex.I := by
    ring
  have e2 : (((a : ℂ) * -1 + (b : ℂ) * 1) * Complex.I) = -((a : ℂ) - (b : ℂ)) * Complex.I := by
    ring
  have e3 : (((a : ℂ) * 1 + (b : ℂ) * -1) * Complex.I) = ((a : ℂ) - (b : ℂ)) * Complex.I := by
    ring
  have e4 : (((a : ℂ) * 1 + (b : ℂ) * 1) * Complex.I) = ((a : ℂ) + (b : ℂ)) * Complex.I := by
    ring
  rw [e1, e2, e3, e4]
  ring

/-- Bridge between the discrete Bonami–Beckner pairing `𝔼_x[f(x) (T_ρ g)(x)]` and expectation
over the product `bitCorrWeight` distribution on `({-1, 1}^ι)^2`. -/
public theorem expect_mul_noiseOp_eq_sum_bitCorrWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (f g : (ι → Bool) → ℝ) :
    (𝔼 x : ι → Bool, f x * noiseOp ρ g x) =
      ∑ p : (ι → Bool) × (ι → Bool),
        (∏ i : ι, bitCorrWeight ρ (p.1 i) (p.2 i)) * (f p.1 * g p.2) := by
  have hkern (x y : ι → Bool) :
      (∑ S : Finset ι, ρ ^ #S * chi ℝ S x * chi ℝ S y) =
        ∏ i : ι, (1 + ρ * signVal (x i) * signVal (y i)) := by
    have hpt (S : Finset ι) :
        ρ ^ #S * chi ℝ S x * chi ℝ S y = ∏ i ∈ S, (ρ * signVal (x i) * signVal (y i)) := by
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, ← Finset.prod_const,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hpt]
    rw [Finset.prod_one_add]
    rfl
  have h1 :
      (𝔼 x : ι → Bool, f x * noiseOp ρ g x) =
        𝔼 x : ι → Bool, 𝔼 y : ι → Bool,
          (∏ i : ι, (1 + ρ * signVal (x i) * signVal (y i))) * (f x * g y) := by
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [noiseOp_eq_sum]
    simp_rw [fourierCoeff, mul_expect, expect_mul, Finset.mul_sum, mul_expect]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    rw [← hkern x y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  rw [h1, Fintype.sum_prod_type]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [div_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [bitCorrWeight, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have h4 : ((4 : ℝ) ^ Fintype.card ι) = (2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι := by
    rw [← mul_pow]; norm_num
  rw [h4]
  ring

/-- Normalized `d`-dimensional Rademacher sum `x ↦ (j ↦ (∑_k signVal (x (j, k))) / √(m + 1))`. -/
@[expose] noncomputable def radCoord (d m : ℕ) (x : Fin d × Fin (m + 1) → Bool) : Fin d → ℝ :=
  fun j ↦ (∑ k : Fin (m + 1), signVal (x (j, k))) / √((m + 1 : ℕ) : ℝ)

/-- Embedding `((Fin d → ℝ) × (Fin d → ℝ)) → EuclideanSpace ℝ (Fin d × Fin 2)`. -/
@[expose] noncomputable def corrToEuc (d : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    EuclideanSpace ℝ (Fin d × Fin 2) :=
  (EuclideanSpace.equiv (Fin d × Fin 2) ℝ).symm
    fun q : Fin d × Fin 2 ↦ if q.2 = 0 then p.1 q.1 else p.2 q.1

public theorem continuous_corrToEuc (d : ℕ) : Continuous (corrToEuc d) := by
  refine (EuclideanSpace.equiv (Fin d × Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun q ↦ ?_
  by_cases hq : q.2 = 0
  · simp only [hq, ↓reduceIte]
    exact (continuous_apply q.1).comp continuous_fst
  · simp only [hq, ↓reduceIte]
    exact (continuous_apply q.1).comp continuous_snd

/-- Inverse projection `EuclideanSpace ℝ (Fin d × Fin 2) → (Fin d → ℝ) × (Fin d → ℝ)`. -/
@[expose] noncomputable def eucToCorr (d : ℕ) (v : EuclideanSpace ℝ (Fin d × Fin 2)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun j ↦ v (j, 0), fun j ↦ v (j, 1))

public theorem continuous_eucToCorr (d : ℕ) : Continuous (eucToCorr d) :=
  Continuous.prodMk
    (continuous_pi fun j ↦
      (continuous_apply (j, 0)).comp (EuclideanSpace.equiv (Fin d × Fin 2) ℝ).continuous)
    (continuous_pi fun j ↦
      (continuous_apply (j, 1)).comp (EuclideanSpace.equiv (Fin d × Fin 2) ℝ).continuous)

public theorem eucToCorr_corrToEuc (d : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    eucToCorr d (corrToEuc d p) = p := by
  ext j <;> simp [eucToCorr, corrToEuc]

/-- Finite-sample `2d`-dimensional `ρ`-correlated Rademacher sum law on
`EuclideanSpace ℝ (Fin d × Fin 2)`. -/
noncomputable def corrRadLaw (d m : ℕ) (ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d × Fin 2)) :=
  Measure.sum fun p : (Fin d × Fin (m + 1) → Bool) × (Fin d × Fin (m + 1) → Bool) ↦
    ENNReal.ofReal (∏ i : Fin d × Fin (m + 1), bitCorrWeight ρ (p.1 i) (p.2 i)) •
      Measure.dirac (corrToEuc d (radCoord d m p.1, radCoord d m p.2))

private theorem sum_prod_bitCorrWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) :
    (∑ p : (ι → Bool) × (ι → Bool), ∏ i : ι, bitCorrWeight ρ (p.1 i) (p.2 i)) = 1 := by
  let e : (ι → Bool × Bool) ≃ ((ι → Bool) × (ι → Bool)) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun f ↦ by ext i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h1 := (Fintype.sum_equiv e (fun f ↦ ∏ i, bitCorrWeight ρ (f i).1 (f i).2)
    (fun p ↦ ∏ i, bitCorrWeight ρ (p.1 i) (p.2 i)) fun _ ↦ rfl).symm
  rw [h1, (Fintype.prod_sum (fun (_ : ι) (t : Bool × Bool) ↦ bitCorrWeight ρ t.1 t.2)).symm]
  have h2 : (∑ t : Bool × Bool, bitCorrWeight ρ t.1 t.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact sum_bitCorrWeight ρ
  simp_rw [h2, Finset.prod_const_one]

private theorem isProbabilityMeasure_corrRadLaw (d m : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IsProbabilityMeasure (corrRadLaw d m ρ) where
  measure_univ := by
    simp only [corrRadLaw, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ Finset.prod_nonneg fun i _ ↦
      bitCorrWeight_nonneg hρ _ _), sum_prod_bitCorrWeight, ENNReal.ofReal_one]

/-- Exact finite-sum formula for integrals against `corrRadLaw d m ρ`. -/
public theorem integral_corrRadLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (d m : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (φ : EuclideanSpace ℝ (Fin d × Fin 2) → E) :
    ∫ v, φ v ∂(corrRadLaw d m ρ) =
      ∑ p : (Fin d × Fin (m + 1) → Bool) × (Fin d × Fin (m + 1) → Bool),
        (∏ i : Fin d × Fin (m + 1), bitCorrWeight ρ (p.1 i) (p.2 i)) •
          φ (corrToEuc d (radCoord d m p.1, radCoord d m p.2)) := by
  have hint : Integrable φ (corrRadLaw d m ρ) := by
    refine integrable_sum_measure (fun p ↦ ?_) (hasSum_fintype _).summable
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [corrRadLaw, integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ bitCorrWeight_nonneg hρ _ _)]

private theorem charFun_corrRadLaw (d m : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (t : EuclideanSpace ℝ (Fin d × Fin 2)) :
    charFun (corrRadLaw d m ρ) t =
      ∏ j : Fin d,
        (((Real.cos (t (j, 0) / √((m + 1 : ℕ) : ℝ)) * Real.cos (t (j, 1) / √((m + 1 : ℕ) : ℝ)) -
          ρ * Real.sin (t (j, 0) / √((m + 1 : ℕ) : ℝ)) *
            Real.sin (t (j, 1) / √((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (m + 1)) := by
  rw [charFun_apply, integral_corrRadLaw d m hρ]
  have hinner (x y : Fin d × Fin (m + 1) → Bool) :
      inner ℝ (corrToEuc d (radCoord d m x, radCoord d m y)) t =
        ∑ i : Fin d × Fin (m + 1),
          ((t (i.1, 0) / √((m + 1 : ℕ) : ℝ)) * signVal (x i) +
            (t (i.1, 1) / √((m + 1 : ℕ) : ℝ)) * signVal (y i)) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hfin2 (j : Fin d) :
        (∑ b : Fin 2, inner ℝ (corrToEuc d (radCoord d m x, radCoord d m y) (j, b)) (t (j, b))) =
          t (j, 0) * radCoord d m x j + t (j, 1) * radCoord d m y j := by
      rw [Fin.sum_univ_two]
      simp [corrToEuc, mul_comm]
    simp_rw [hfin2]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [radCoord, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hpt (p : (Fin d × Fin (m + 1) → Bool) × (Fin d × Fin (m + 1) → Bool)) :
      (∏ i : Fin d × Fin (m + 1), bitCorrWeight ρ (p.1 i) (p.2 i)) •
          Complex.exp ((inner ℝ (corrToEuc d (radCoord d m p.1, radCoord d m p.2)) t : ℂ) *
            Complex.I) =
        ∏ i : Fin d × Fin (m + 1),
          ((bitCorrWeight ρ (p.1 i) (p.2 i) : ℂ) *
            Complex.exp ((((t (i.1, 0) / √((m + 1 : ℕ) : ℝ)) * signVal (p.1 i) +
              (t (i.1, 1) / √((m + 1 : ℕ) : ℝ)) * signVal (p.2 i) : ℝ) : ℂ) * Complex.I)) := by
    rw [hinner p.1 p.2, Complex.real_smul, Complex.ofReal_prod, Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  let e : (Fin d × Fin (m + 1) → Bool × Bool) ≃
      ((Fin d × Fin (m + 1) → Bool) × (Fin d × Fin (m + 1) → Bool)) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun f ↦ by ext i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq := (Fintype.sum_equiv e
    (fun f ↦ ∏ i : Fin d × Fin (m + 1),
      ((bitCorrWeight ρ (f i).1 (f i).2 : ℂ) *
        Complex.exp ((((t (i.1, 0) / √((m + 1 : ℕ) : ℝ)) * signVal (f i).1 +
          (t (i.1, 1) / √((m + 1 : ℕ) : ℝ)) * signVal (f i).2 : ℝ) : ℂ) * Complex.I)))
    (fun p ↦ ∏ i : Fin d × Fin (m + 1),
      ((bitCorrWeight ρ (p.1 i) (p.2 i) : ℂ) *
        Complex.exp ((((t (i.1, 0) / √((m + 1 : ℕ) : ℝ)) * signVal (p.1 i) +
          (t (i.1, 1) / √((m + 1 : ℕ) : ℝ)) * signVal (p.2 i) : ℝ) : ℂ) * Complex.I)))
    fun _ ↦ rfl).symm
  rw [heq]
  rw [(Fintype.prod_sum (fun (i : Fin d × Fin (m + 1)) (u : Bool × Bool) ↦
    (bitCorrWeight ρ u.1 u.2 : ℂ) *
      Complex.exp ((((t (i.1, 0) / √((m + 1 : ℕ) : ℝ)) * signVal u.1 +
        (t (i.1, 1) / √((m + 1 : ℕ) : ℝ)) * signVal u.2 : ℝ) : ℂ) * Complex.I))).symm]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hfac :
      (∑ u : Bool × Bool, (bitCorrWeight ρ u.1 u.2 : ℂ) *
        Complex.exp ((((t (j, 0) / √((m + 1 : ℕ) : ℝ)) * signVal u.1 +
          (t (j, 1) / √((m + 1 : ℕ) : ℝ)) * signVal u.2 : ℝ) : ℂ) * Complex.I)) =
        ((Real.cos (t (j, 0) / √((m + 1 : ℕ) : ℝ)) * Real.cos (t (j, 1) / √((m + 1 : ℕ) : ℝ)) -
          ρ * Real.sin (t (j, 0) / √((m + 1 : ℕ) : ℝ)) *
            Real.sin (t (j, 1) / √((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type]
    exact sum_bitCorrWeight_exp ρ _ _
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pushforward of `correlatedGaussianPi (Fin d) ρ` to `EuclideanSpace ℝ (Fin d × Fin 2)`. -/
@[expose] noncomputable def corrGaussEucLaw (d : ℕ) (ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d × Fin 2)) :=
  (correlatedGaussianPi (Fin d) ρ).map (corrToEuc d)

/-- Change of variables for integrating a bounded continuous test function against
`corrGaussEucLaw d ρ`. -/
public theorem integral_corrGaussEucLaw (d : ℕ) (ρ : ℝ)
    (φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d × Fin 2)) ℝ) :
    ∫ v, φ v ∂(corrGaussEucLaw d ρ) =
      ∫ p, φ (corrToEuc d p) ∂(correlatedGaussianPi (Fin d) ρ) :=
  integral_map (continuous_corrToEuc d).measurable.aemeasurable φ.continuous.aestronglyMeasurable

private theorem isProbabilityMeasure_corrGaussEucLaw (d : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (corrGaussEucLaw d ρ) :=
  ⟨by rw [corrGaussEucLaw, Measure.map_apply (continuous_corrToEuc d).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

private theorem charFun_corrGaussEucLaw (d : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (t : EuclideanSpace ℝ (Fin d × Fin 2)) :
    charFun (corrGaussEucLaw d ρ) t =
      ∏ j : Fin d,
        Complex.exp
          ((-((t (j, 0) ^ 2 + 2 * ρ * t (j, 0) * t (j, 1) + t (j, 1) ^ 2) / 2 : ℝ) : ℂ)) := by
  have hcomb_cont :
      Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (q.1, fun i ↦ ρ * q.1 i + √(1 - ρ ^ 2) * q.2 i)) := by
    refine continuous_fst.prodMk (continuous_pi fun i ↦ ?_)
    exact (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
      (continuous_const.mul ((continuous_apply i).comp continuous_snd))
  have hcomb_meas := hcomb_cont.measurable
  rw [charFun_apply, corrGaussEucLaw, correlatedGaussianPi_eq_map,
    Measure.map_map (continuous_corrToEuc d).measurable hcomb_meas]
  rw [integral_map ((continuous_corrToEuc d).measurable.comp hcomb_meas).aemeasurable (by fun_prop)]
  have hinner (z g : Fin d → ℝ) :
      inner ℝ (corrToEuc d (z, fun j ↦ ρ * z j + √(1 - ρ ^ 2) * g j)) t =
        (∑ j : Fin d, (t (j, 0) + ρ * t (j, 1)) * z j) +
          ∑ j : Fin d, (√(1 - ρ ^ 2) * t (j, 1)) * g j := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp [corrToEuc]
    ring
  have hpt (q : (Fin d → ℝ) × (Fin d → ℝ)) :
      Complex.exp ((inner ℝ (corrToEuc d (q.1, fun j ↦ ρ * q.1 j + √(1 - ρ ^ 2) * q.2 j)) t : ℂ) *
          Complex.I) =
        (∏ j : Fin d, Complex.exp ((((t (j, 0) + ρ * t (j, 1)) * q.1 j : ℝ) : ℂ) * Complex.I)) *
          ∏ j : Fin d,
            Complex.exp ((((√(1 - ρ ^ 2) * t (j, 1)) * q.2 j : ℝ) : ℂ) * Complex.I) := by
    rw [hinner q.1 q.2, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_sum,
      Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul, Complex.exp_sum, Complex.exp_sum]
  simp_rw [Function.comp_apply, hpt]
  rw [integral_prod_mul
    (f := fun z : Fin d → ℝ ↦
      ∏ j : Fin d, Complex.exp ((((t (j, 0) + ρ * t (j, 1)) * z j : ℝ) : ℂ) * Complex.I))
    (g := fun g : Fin d → ℝ ↦
      ∏ j : Fin d, Complex.exp ((((√(1 - ρ ^ 2) * t (j, 1)) * g j : ℝ) : ℂ) * Complex.I)),
    integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (f := fun j u ↦ Complex.exp ((((t (j, 0) + ρ * t (j, 1)) * u : ℝ) : ℂ) * Complex.I)),
    integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (f := fun j u ↦ Complex.exp ((((√(1 - ρ ^ 2) * t (j, 1)) * u : ℝ) : ℂ) * Complex.I)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hg (a : ℝ) :
      (∫ u : ℝ, Complex.exp (((a * u : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1)) =
        Complex.exp (-(a ^ 2 / 2 : ℝ)) := by
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) a
    rw [charFun_apply_real] at hcf
    simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one, one_mul] at hcf
    convert hcf using 2
    · ext u
      rw [Complex.ofReal_mul]
    · push_cast; ring
  rw [hg, hg, ← Complex.exp_add]
  congr 1
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
  push_cast
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt h1m]
  push_cast
  ring

/-- `2d`-dimensional correlated Rademacher CLT: expectations of any bounded continuous function
under `corrRadLaw d m ρ` converge to its expectation under `corrGaussEucLaw d ρ`. -/
public theorem tendsto_integral_corrRadLaw (d : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (φ : EuclideanSpace ℝ (Fin d × Fin 2) →ᵇ ℝ) :
    Tendsto (fun m : ℕ ↦ ∫ v, φ v ∂(corrRadLaw d m ρ)) atTop
      (𝓝 (∫ v, φ v ∂(corrGaussEucLaw d ρ))) := by
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d × Fin 2)) :=
    fun m ↦ ⟨corrRadLaw d m ρ, isProbabilityMeasure_corrRadLaw d m hρ⟩
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d × Fin 2)) :=
    ⟨corrGaussEucLaw d ρ, isProbabilityMeasure_corrGaussEucLaw d ρ⟩
  have hweak : Tendsto μs atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t ↦ ?_
    simp only [μs, μ₀, ProbabilityMeasure.coe_mk, charFun_corrRadLaw d _ hρ,
      charFun_corrGaussEucLaw d hρ]
    have hprod_lim : ∀ s : Finset (Fin d),
        Tendsto (fun m : ℕ ↦ ∏ j ∈ s,
            (((Real.cos (t (j, 0) / √((m + 1 : ℕ) : ℝ)) *
                Real.cos (t (j, 1) / √((m + 1 : ℕ) : ℝ)) -
              ρ * Real.sin (t (j, 0) / √((m + 1 : ℕ) : ℝ)) *
                Real.sin (t (j, 1) / √((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (m + 1)))
          atTop (𝓝 (∏ j ∈ s,
            Complex.exp
              ((-((t (j, 0) ^ 2 + 2 * ρ * t (j, 0) * t (j, 1) + t (j, 1) ^ 2) / 2 : ℝ) : ℂ)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp_rw [Finset.prod_insert hj]
        refine Tendsto.mul ?_ ih
        have hreal := tendsto_bitCorrCharFun_pow ρ (t (j, 0)) (t (j, 1))
        have hcomp := (Complex.continuous_ofReal.tendsto _).comp hreal
        have hlim_eq :
            ((Real.exp (-(t (j, 0) ^ 2 + 2 * ρ * t (j, 0) * t (j, 1) +
                t (j, 1) ^ 2) / 2) : ℝ) : ℂ) =
              Complex.exp
                ((-((t (j, 0) ^ 2 + 2 * ρ * t (j, 0) * t (j, 1) +
                    t (j, 1) ^ 2) / 2 : ℝ) : ℂ)) := by
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          ring
        rw [← hlim_eq]
        exact hcomp.congr fun m ↦ by simp only [Function.comp_apply, Complex.ofReal_pow]
    exact hprod_lim Finset.univ
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hweak
  exact hweak φ

end Papers.arxiv_1101_2913
