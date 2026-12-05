module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqing Xie, Li-Lian Wang, Xiaodan Zhao, "On
   Exponential Convergence of Gegenbauer Interpolation and Spectral Differentiation",
   arXiv:1109.5509, https://arxiv.org/abs/1109.5509. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Papers.arxiv_1109_5509.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Incomplete Gamma and Shifted Power-Exponential Integral Estimates

Auxiliary analytic estimates used in the proof of Theorem 3.1(i) (`\label{thm3.1}`, proof
display `\label{temp0}`) of Xie, Wang, and Zhao (`arXiv:1109.5509`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1109.5509».summable_shifted_rpow_exp`:
  summability of `j ↦ (c + (j + 1))^p * exp(-α * (j + 1))`.
* `Papers.«arxiv-1109.5509».shifted_rpow_exp_sum_le_integral`:
  integral comparison `∑_{j=0}^∞ (c + j + 1)^p e^{-α(j+1)} ≤ ∫_0^∞ (c + u)^p e^{-α u} du`
  under `p ≤ α (c + 1)`.
* `Papers.«arxiv-1109.5509».shifted_rpow_exp_integral_le`:
  upper bound `∫_0^∞ (m + λ + u)^{λ - 1} ρ^{-2u} du ≤ ⌊λ⌋! (m + λ)^{⌊λ⌋} ρ^2 / (2 ln ρ)^λ`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - `\label{incompleteGamma}` (`eq. (2.12)`), `\label{incompleteGammaP1}` (`eq. (2.13)`), and
    Theorem 3.1(i) (`\label{thm3.1}`, `\label{temp0}`):
    `shifted_rpow_exp_sum_le_integral`, `shifted_rpow_exp_integral_le`.

-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_1109_5509

section AnalyticHelpers

private lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h3 := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h3
  have hprod : 1 ≤ Real.exp x * (1 - x + x ^ 2 / 2) := by
    calc
      1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by nlinarith [sq_nonneg x]
      _ ≤ Real.exp x * (1 - x + x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h3 (by nlinarith [sq_nonneg (x - 1)])
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  exact hprod

private lemma gamma_le_factorial_floor {lam : ℝ} (hlam : 1 < lam) :
    Real.Gamma lam ≤ ((Nat.floor lam)! : ℝ) := by
  set N : ℕ := Nat.floor lam
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hlam.le)
  have hN_le : (N : ℝ) ≤ lam := Nat.floor_le (by linarith)
  have hlt_N1 : lam < (N : ℝ) + 1 := Nat.lt_floor_add_one lam
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set t : ℝ := lam - (N : ℝ)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hconv := Real.convexOn_log_Gamma.2
    (Set.mem_Ioi.mpr hN_pos)
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (N : ℝ) + 1)) h1t ht0 (by ring)
  have hcomb : (1 - t) * (N : ℝ) + t * ((N : ℝ) + 1) = lam := by dsimp [t]; ring
  rw [smul_eq_mul, smul_eq_mul, hcomb] at hconv
  have hΓN : Real.Gamma (N : ℝ) = ((N - 1)! : ℝ) := by
    have h := Real.Gamma_nat_eq_factorial (N - 1)
    rwa [Nat.cast_sub hN1, Nat.cast_one, sub_add_cancel] at h
  have hΓN1 : Real.Gamma ((N : ℝ) + 1) = (N ! : ℝ) := Real.Gamma_nat_eq_factorial N
  have hfac_le : ((N - 1)! : ℝ) ≤ (N ! : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hlogN : Real.log (Real.Gamma (N : ℝ)) ≤ Real.log (N ! : ℝ) := by
    rw [hΓN]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac_le
  have hlogN1 : Real.log (Real.Gamma ((N : ℝ) + 1)) = Real.log (N ! : ℝ) := by rw [hΓN1]
  have hlog_le : Real.log (Real.Gamma lam) ≤ Real.log (N ! : ℝ) := by
    calc
      Real.log (Real.Gamma lam)
          ≤ (1 - t) * Real.log (Real.Gamma (N : ℝ)) +
              t * Real.log (Real.Gamma ((N : ℝ) + 1)) := hconv
      _ ≤ (1 - t) * Real.log (N ! : ℝ) + t * Real.log (N ! : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hlogN h1t) (le_of_eq (by rw [hlogN1]))
      _ = Real.log (N ! : ℝ) := by ring
  exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by linarith))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp hlog_le

private lemma rpow_mul_exp_antitoneOn {p α c : ℝ} (_hp : 0 < p) (hα : 0 < α) (hc : 0 < c)
    (hthresh : p ≤ α * c) :
    AntitoneOn (fun u : ℝ ↦ (c + u) ^ p * Real.exp (-α * u)) (Set.Ici 0) := by
  let f : ℝ → ℝ := fun u ↦ (c + u) ^ p * Real.exp (-α * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt f ((c + u) ^ (p - 1) * Real.exp (-α * u) * (p - α * (c + u))) u := by
    intro u hu
    have hcu : 0 < c + u := by linarith [show (0 : ℝ) ≤ u from hu]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (c + t) ^ p) (p * (c + u) ^ (p - 1)) u := by
      simpa using ((hasDerivAt_const u c).add (hasDerivAt_id u)).rpow_const (Or.inl hcu.ne')
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α * Real.exp (-α * u)) u := by
      have h := ((hasDerivAt_id u).const_mul (-α)).exp
      simpa [mul_comm] using h
    refine (hd1.mul hd2).congr_deriv ?_
    have hrpow : (c + u) ^ p = (c + u) * (c + u) ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hcu, Real.rpow_one]
    rw [hrpow]; ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hu0 : (0 : ℝ) < u := hu
  have hcu : 0 < c + u := by linarith
  have hnonpos : p - α * (c + u) ≤ 0 := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.rpow_nonneg hcu.le _) (Real.exp_pos _).le) hnonpos

private lemma log_one_sub_ge_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    -t - t ^ 2 / 2 - t ^ 3 / 2 ≤ Real.log (1 - t) := by
  let fn : ℝ → ℝ := fun s ↦ Real.log (1 - s) + s + s ^ 2 / 2 + s ^ 3 / 2
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt fn (s ^ 2 * (1 - 3 * s) / (2 * (1 - s))) s := by
    intro s hs
    have hs1 : 1 - s ≠ 0 := by linarith [hs.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - s)) s := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).log hs1)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (((2 : ℕ) * s ^ (2 - 1)) / 2) s :=
      (hasDerivAt_pow 2 s).div_const 2
    have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 2) (((3 : ℕ) * s ^ (3 - 1)) / 2) s :=
      (hasDerivAt_pow 3 s).div_const 2
    have hsum : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 2)
        (-1 / (1 - s) + 1 + ((2 : ℕ) * s ^ (2 - 1)) / 2 + ((3 : ℕ) * s ^ (3 - 1)) / 2) s := by
      convert (((hd1.add (hasDerivAt_id s)).add hd2).add hd3) using 1
      ext x; rfl
    refine hsum.congr_deriv ?_
    norm_num
    field_simp [hs1]
    ring
  have hmono : MonotoneOn fn (Set.Icc (0 : ℝ) (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3))
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs' := interior_subset hs
    have h1s : 0 < 2 * (1 - s) := by linarith [hs'.2]
    exact div_nonneg (mul_nonneg (sq_nonneg s) (by linarith [hs'.2])) h1s.le
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp [fn] at h0
  simp only [sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

private lemma log_one_add_ge_cubic_small {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    t - t ^ 2 / 2 + (1 / 4 : ℝ) * t ^ 3 ≤ Real.log (1 + t) := by
  let fn : ℝ → ℝ := fun s ↦ Real.log (1 + s) - s + s ^ 2 / 2 - (1 / 4 : ℝ) * s ^ 3
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt fn (s ^ 2 * (1 - 3 * s) / (4 * (1 + s))) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).log hs1)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (((2 : ℕ) * s ^ (2 - 1)) / 2) s :=
      (hasDerivAt_pow 2 s).div_const 2
    have hd3 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 3)
        ((1 / 4 : ℝ) * ((3 : ℕ) * s ^ (3 - 1))) s :=
      (hasDerivAt_pow 3 s).const_mul (1 / 4 : ℝ)
    have hsum :
        HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - x + x ^ 2 / 2 - (1 / 4 : ℝ) * x ^ 3)
          (1 / (1 + s) - 1 + ((2 : ℕ) * s ^ (2 - 1)) / 2 -
            (1 / 4 : ℝ) * ((3 : ℕ) * s ^ (3 - 1))) s := by
      convert (((hd1.sub (hasDerivAt_id s)).add hd2).sub hd3) using 1
      ext x; rfl
    refine hsum.congr_deriv ?_
    norm_num
    field_simp [hs1]
    ring
  have hmono : MonotoneOn fn (Set.Icc (0 : ℝ) (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3))
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs' := interior_subset hs
    have h1s : 0 < 4 * (1 + s) := by linarith [hs'.1]
    exact div_nonneg (mul_nonneg (sq_nonneg s) (by linarith [hs'.2])) h1s.le
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp [fn] at h0
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, mul_zero] at h0
  linarith

private lemma log_one_add_le_cubic {t : ℝ} (ht0 : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let fn : ℝ → ℝ := fun s ↦ s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt fn (s ^ 3 / (1 + s)) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [show (0 : ℝ) ≤ s from hs]
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (((2 : ℕ) * s ^ (2 - 1)) / 2) s :=
      (hasDerivAt_pow 2 s).div_const 2
    have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (((3 : ℕ) * s ^ (3 - 1)) / 3) s :=
      (hasDerivAt_pow 3 s).div_const 3
    have hd4 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).log hs1)
    have hsum : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (1 - ((2 : ℕ) * s ^ (2 - 1)) / 2 + ((3 : ℕ) * s ^ (3 - 1)) / 3 - 1 / (1 + s)) s := by
      convert (((hasDerivAt_id s).sub hd2).add hd3).sub hd4 using 1
      ext x; rfl
    refine hsum.congr_deriv ?_
    norm_num
    field_simp [hs1]
    ring
  have hmono : MonotoneOn fn (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs' : 0 ≤ s := interior_subset hs
    exact div_nonneg (pow_nonneg hs' 3) (by linarith)
  have h0 := hmono le_rfl ht0 ht0
  dsimp [fn] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero,
    Real.log_one] at h0
  linarith

private lemma first_two_terms_le_integral_Ioc_two {p α c : ℝ} (hp : 0 < p) (_hα : 0 < α)
    (hc : 2 < c) (hpc : p < c + 1) (hthresh : p ≤ α * (c + 1)) :
    (c + 1) ^ p * Real.exp (-α * 1) + (c + 2) ^ p * Real.exp (-α * 2) ≤
      ∫ u in Set.Ioc (0 : ℝ) 2, (c + u) ^ p * Real.exp (-α * u) := by
  let h : ℝ → ℝ := fun u ↦ (c + u) ^ p * Real.exp (-α * u)
  have hcont : ContinuousOn h (Set.Icc 0 2) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_
    linarith [hu.1]
  have hint01 : IntervalIntegrable h volume 0 1 :=
    (hcont.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc zero_le_one
  have hint12 : IntervalIntegrable h volume 1 2 :=
    (hcont.mono (Set.Icc_subset_Icc_left zero_le_one)).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
  have hc1_pos : 0 < c + 1 := by linarith
  have hc2_pos : 0 < c + 2 := by linarith
  have hh1_pos : 0 < h 1 := mul_pos (Real.rpow_pos_of_pos hc1_pos p) (Real.exp_pos _)
  set s : ℝ := 1 / (c + 1)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt : s < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  set β : ℝ := α - p / (c + 1)
  set η : ℝ := p / (c + 1) ^ 2
  have hβ_nonneg : 0 ≤ β := by
    dsimp [β]
    rw [sub_nonneg, div_le_iff₀ hc1_pos]
    exact hthresh
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt_s : η < s := by
    dsimp [η, s]
    rw [div_lt_div_iff₀ (sq_pos_of_pos hc1_pos) hc1_pos]
    nlinarith
  have hpt01 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      h 1 * (1 + β * (1 - u) - (η / 2) * (1 - u) ^ 2 - (η * s / 2) * (1 - u) ^ 3) ≤ h u := by
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    set t : ℝ := (1 - u) / (c + 1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.2) hc1_pos.le
    have ht1 : t ≤ 1 / 3 := by
      calc
        t ≤ 1 / (c + 1) := div_le_div_of_nonneg_right (by linarith [hu.1]) hc1_pos.le
        _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h1t : 1 - t = (c + u) / (c + 1) := by dsimp [t]; field_simp [hc1_pos.ne']; ring
    have h1t_pos : 0 < 1 - t := by linarith
    have hlog := log_one_sub_ge_cubic ht0 ht1
    have hlin_le :
        β * (1 - u) - (η / 2) * (1 - u) ^ 2 - (η * s / 2) * (1 - u) ^ 3 ≤
          p * Real.log (1 - t) + α * (1 - u) := by
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have halg : p * (-t - t ^ 2 / 2 - t ^ 3 / 2) + α * (1 - u) =
          β * (1 - u) - (η / 2) * (1 - u) ^ 2 - (η * s / 2) * (1 - u) ^ 3 := by
        dsimp [β, η, s, t]; field_simp [hc1_pos.ne']; ring
      linarith
    have hexp_le := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hlin_le)
    have hexp_eq : Real.exp (p * Real.log (1 - t) + α * (1 - u)) = h u / h 1 := by
      rw [Real.exp_add, mul_comm p, Real.exp_mul, Real.exp_log h1t_pos, h1t,
        Real.div_rpow hcu.le hc1_pos.le]
      dsimp [h]
      have hpow1 : (c + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hc1_pos p).ne'
      rw [div_mul_eq_mul_div, div_eq_div_iff hpow1 (by positivity)]
      calc
        (c + u) ^ p * Real.exp (α * (1 - u)) * ((c + 1) ^ p * Real.exp (-α * 1))
            = (c + u) ^ p * (c + 1) ^ p * (Real.exp (α * (1 - u)) * Real.exp (-α * 1)) := by ring
        _ = (c + u) ^ p * (c + 1) ^ p * Real.exp (-α * u) := by
              rw [← Real.exp_add]; congr 2; ring
        _ = (c + u) ^ p * Real.exp (-α * u) * (c + 1) ^ p := by ring
    rw [hexp_eq, le_div_iff₀ hh1_pos] at hexp_le
    linarith [mul_comm (h 1)
      (1 + β * (1 - u) - (η / 2) * (1 - u) ^ 2 - (η * s / 2) * (1 - u) ^ 3)]
  have h01_lb : h 1 * (1 + β / 2 - η / 6 - η * s / 8) ≤ ∫ u in (0 : ℝ)..1, h u := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun x : ℝ ↦ h 1 * (x - β * (1 - x) ^ 2 / 2 + (η / 2) * (1 - x) ^ 3 / 3 +
            (η * s / 2) * (1 - x) ^ 4 / 4))
          (h 1 * (1 + β * (1 - u) - (η / 2) * (1 - u) ^ 2 - (η * s / 2) * (1 - u) ^ 3)) u := by
      intro u _
      have h1u : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ β * (1 - x) ^ 2 / 2)
          (β * ((2 : ℕ) * (1 - u) ^ (2 - 1) * (-1)) / 2) u :=
        (((h1u.pow 2).const_mul β).div_const 2)
      have hd3 : HasDerivAt (fun x : ℝ ↦ (η / 2) * (1 - x) ^ 3 / 3)
          ((η / 2) * ((3 : ℕ) * (1 - u) ^ (3 - 1) * (-1)) / 3) u :=
        (((h1u.pow 3).const_mul (η / 2)).div_const 3)
      have hd4 : HasDerivAt (fun x : ℝ ↦ (η * s / 2) * (1 - x) ^ 4 / 4)
          ((η * s / 2) * ((4 : ℕ) * (1 - u) ^ (4 - 1) * (-1)) / 4) u :=
        (((h1u.pow 4).const_mul (η * s / 2)).div_const 4)
      have hbase :
          HasDerivAt
            (fun x : ℝ ↦ x - β * (1 - x) ^ 2 / 2 + (η / 2) * (1 - x) ^ 3 / 3 +
              (η * s / 2) * (1 - x) ^ 4 / 4)
            (1 - ((2 : ℕ) * (1 - u) ^ (2 - 1) * (-1) * β) / 2 +
              ((3 : ℕ) * (1 - u) ^ (3 - 1) * (-1) * (η / 2)) / 3 +
              ((4 : ℕ) * (1 - u) ^ (4 - 1) * (-1) * (η * s / 2)) / 4) u := by
        convert (((hasDerivAt_id u).sub hd2).add hd3).add hd4 using 1
        · ext x; rfl
        · ring
      refine (hbase.const_mul (h 1)).congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat]; ring
    have hint_poly :
        ∫ u in (0 : ℝ)..1,
          h 1 * (1 + β * (1 - u) - (η / 2) * (1 - u) ^ 2 - (η * s / 2) * (1 - u) ^ 3) =
          h 1 * (1 + β / 2 - η / 6 - η * s / 8) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u : ℝ ↦
          h 1 * (1 + β * (1 - u) - (η / 2) * (1 - u) ^ 2 -
            (η * s / 2) * (1 - u) ^ 3)).intervalIntegrable 0 1)]
      norm_num; ring
    rw [← hint_poly]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun u : ℝ ↦
        h 1 * (1 + β * (1 - u) - (η / 2) * (1 - u) ^ 2 -
          (η * s / 2) * (1 - u) ^ 3)).intervalIntegrable 0 1)
      hint01 hpt01
  have hpt12 : ∀ u ∈ Set.Icc (1 : ℝ) 2,
      h 1 * (1 - β * (u - 1) - (η / 2) * (u - 1) ^ 2 + (η * s / 4) * (u - 1) ^ 3) ≤ h u := by
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    set t : ℝ := (u - 1) / (c + 1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.1) hc1_pos.le
    have ht1 : t ≤ 1 / 3 := by
      calc
        t ≤ 1 / (c + 1) := div_le_div_of_nonneg_right (by linarith [hu.2]) hc1_pos.le
        _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h1t : 1 + t = (c + u) / (c + 1) := by dsimp [t]; field_simp [hc1_pos.ne']; ring
    have h1t_pos : 0 < 1 + t := by linarith
    have hlog := log_one_add_ge_cubic_small ht0 ht1
    have hlin_le :
        -β * (u - 1) - (η / 2) * (u - 1) ^ 2 + (η * s / 4) * (u - 1) ^ 3 ≤
          p * Real.log (1 + t) - α * (u - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have halg : p * (t - t ^ 2 / 2 + (1 / 4 : ℝ) * t ^ 3) - α * (u - 1) =
          -β * (u - 1) - (η / 2) * (u - 1) ^ 2 + (η * s / 4) * (u - 1) ^ 3 := by
        dsimp [β, η, s, t]; field_simp [hc1_pos.ne']; ring
      linarith
    have hexp_le := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hlin_le)
    have hexp_eq : Real.exp (p * Real.log (1 + t) - α * (u - 1)) = h u / h 1 := by
      rw [Real.exp_sub, mul_comm p, Real.exp_mul, Real.exp_log h1t_pos, h1t,
        Real.div_rpow hcu.le hc1_pos.le]
      dsimp [h]
      have hpow1 : (c + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hc1_pos p).ne'
      rw [div_div, div_eq_div_iff (mul_ne_zero hpow1 (Real.exp_ne_zero _)) (by positivity)]
      calc
        (c + u) ^ p * ((c + 1) ^ p * Real.exp (-α * 1))
            = (c + u) ^ p * (c + 1) ^ p * (Real.exp (-α * 1)) := by ring
        _ = (c + u) ^ p * (c + 1) ^ p * (Real.exp (-α * u) * Real.exp (α * (u - 1))) := by
              rw [← Real.exp_add]; congr 2; ring
        _ = (c + u) ^ p * Real.exp (-α * u) * ((c + 1) ^ p * Real.exp (α * (u - 1))) := by ring
    rw [hexp_eq, le_div_iff₀ hh1_pos] at hexp_le
    linarith [mul_comm (h 1)
      (1 - β * (u - 1) - (η / 2) * (u - 1) ^ 2 + (η * s / 4) * (u - 1) ^ 3)]
  have h12_lb : h 1 * (1 - β / 2 - η / 6 + η * s / 16) ≤ ∫ u in (1 : ℝ)..2, h u := by
    have hd : ∀ u ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt
          (fun x : ℝ ↦ h 1 * (x - β * (x - 1) ^ 2 / 2 - (η / 2) * (x - 1) ^ 3 / 3 +
            (η * s / 4) * (x - 1) ^ 4 / 4))
          (h 1 * (1 - β * (u - 1) - (η / 2) * (u - 1) ^ 2 + (η * s / 4) * (u - 1) ^ 3)) u := by
      intro u _
      have hu1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 u :=
        ((hasDerivAt_id u).sub (hasDerivAt_const u (1 : ℝ))).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ β * (x - 1) ^ 2 / 2)
          (β * ((2 : ℕ) * (u - 1) ^ (2 - 1) * 1) / 2) u :=
        (((hu1.pow 2).const_mul β).div_const 2)
      have hd3 : HasDerivAt (fun x : ℝ ↦ (η / 2) * (x - 1) ^ 3 / 3)
          ((η / 2) * ((3 : ℕ) * (u - 1) ^ (3 - 1) * 1) / 3) u :=
        (((hu1.pow 3).const_mul (η / 2)).div_const 3)
      have hd4 : HasDerivAt (fun x : ℝ ↦ (η * s / 4) * (x - 1) ^ 4 / 4)
          ((η * s / 4) * ((4 : ℕ) * (u - 1) ^ (4 - 1) * 1) / 4) u :=
        (((hu1.pow 4).const_mul (η * s / 4)).div_const 4)
      have hbase :
          HasDerivAt
            (fun x : ℝ ↦ x - β * (x - 1) ^ 2 / 2 - (η / 2) * (x - 1) ^ 3 / 3 +
              (η * s / 4) * (x - 1) ^ 4 / 4)
            (1 - ((2 : ℕ) * (u - 1) ^ (2 - 1) * 1 * β) / 2 -
              ((3 : ℕ) * (u - 1) ^ (3 - 1) * 1 * (η / 2)) / 3 +
              ((4 : ℕ) * (u - 1) ^ (4 - 1) * 1 * (η * s / 4)) / 4) u := by
        convert (((hasDerivAt_id u).sub hd2).sub hd3).add hd4 using 1
        · ext x; rfl
        · ring
      refine (hbase.const_mul (h 1)).congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat]; ring
    have hint_poly :
        ∫ u in (1 : ℝ)..2,
          h 1 * (1 - β * (u - 1) - (η / 2) * (u - 1) ^ 2 + (η * s / 4) * (u - 1) ^ 3) =
          h 1 * (1 - β / 2 - η / 6 + η * s / 16) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u : ℝ ↦
          h 1 * (1 - β * (u - 1) - (η / 2) * (u - 1) ^ 2 +
            (η * s / 4) * (u - 1) ^ 3)).intervalIntegrable 1 2)]
      norm_num; ring
    rw [← hint_poly]
    exact intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      ((by fun_prop : Continuous fun u : ℝ ↦
        h 1 * (1 - β * (u - 1) - (η / 2) * (u - 1) ^ 2 +
          (η * s / 4) * (u - 1) ^ 3)).intervalIntegrable 1 2)
      hint12 hpt12
  have h1s : 1 + s = (c + 2) / (c + 1) := by dsimp [s]; field_simp [hc1_pos.ne']; ring
  have h1s_pos : 0 < 1 + s := by linarith
  set z : ℝ := -(p * Real.log (1 + s) - α)
  have hz_ge : (7 / 18) * η ≤ z := by
    have hlog := log_one_add_le_cubic hs_pos.le
    have hmul := mul_le_mul_of_nonneg_left hlog hp.le
    have halg : p * (s - s ^ 2 / 2 + s ^ 3 / 3) - α =
        -β - η / 2 + η * s / 3 := by
      dsimp [β, η, s]; field_simp [hc1_pos.ne']; ring
    have hs3 : η * s / 3 ≤ η / 9 := by nlinarith
    dsimp [z]
    linarith
  have hz_pos : 0 < z := by linarith
  have hh2_eq : h 2 = h 1 * Real.exp (-z) := by
    dsimp [z]
    rw [neg_neg, Real.exp_sub, mul_comm p, Real.exp_mul, Real.exp_log h1s_pos, h1s,
      Real.div_rpow hc2_pos.le hc1_pos.le]
    dsimp [h]
    have hpow1 : (c + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hc1_pos p).ne'
    rw [div_div, mul_div_assoc', eq_div_iff (mul_ne_zero hpow1 (Real.exp_ne_zero _))]
    calc
      (c + 2) ^ p * Real.exp (-α * 2) * ((c + 1) ^ p * Real.exp α)
          = (c + 1) ^ p * (c + 2) ^ p * (Real.exp (-α * 2) * Real.exp α) := by ring
      _ = (c + 1) ^ p * (c + 2) ^ p * Real.exp (-α * 1) := by
            rw [← Real.exp_add]; congr 2; ring
      _ = (c + 1) ^ p * Real.exp (-α * 1) * (c + 2) ^ p := by ring
  have h1z_le : 1 + Real.exp (-z) ≤ 2 - (1 / 3) * η - η * s / 16 := by
    by_cases hz1 : 1 ≤ z
    · have hexp1 : Real.exp (-z) ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg 1] at h3
        have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
          have := inv_anti₀ two_pos h2
          norm_num at this
          exact this
        exact h3.trans hinv
      have hη_bound : η < 1 / 3 := hη_lt_s.trans hs_lt
      nlinarith
    · push Not at hz1
      have hquad := exp_neg_le_one_sub_add_half_sq hz_pos.le
      have hquad_mono : 1 - z + z ^ 2 / 2 ≤ 1 - (7 / 18) * η + ((7 / 18) * η) ^ 2 / 2 := by
        have hsum : (7 / 18) * η + z ≤ 2 := by linarith
        nlinarith [sub_nonneg.mpr hz_ge]
      have hsq_eq : ((7 / 18 : ℝ) * η) ^ 2 = (49 / 324) * η ^ 2 := by ring
      have hη_sq : η ^ 2 ≤ η * s := by nlinarith
      rw [hsq_eq] at hquad_mono
      nlinarith
  change h 1 + h 2 ≤ (∫ u in (0 : ℝ)..1, h u) + ∫ u in (1 : ℝ)..2, h u
  rw [hh2_eq]
  have hsum_int : h 1 * (2 - (1 / 3) * η - η * s / 16) ≤
      (∫ u in (0 : ℝ)..1, h u) + ∫ u in (1 : ℝ)..2, h u := by
    linarith [show h 1 * (1 + β / 2 - η / 6 - η * s / 8) +
      h 1 * (1 - β / 2 - η / 6 + η * s / 16) =
      h 1 * (2 - (1 / 3) * η - η * s / 16) by ring]
  have hmul_z : h 1 + h 1 * Real.exp (-z) ≤ h 1 * (2 - (1 / 3) * η - η * s / 16) := by
    calc
      h 1 + h 1 * Real.exp (-z) = h 1 * (1 + Real.exp (-z)) := by ring
      _ ≤ h 1 * (2 - (1 / 3) * η - η * s / 16) := mul_le_mul_of_nonneg_left h1z_le hh1_pos.le
  exact hmul_z.trans hsum_int

private lemma integrableOn_shifted_rpow_exp {p α c : ℝ} (hp : 0 < p) (hα : 0 < α) (hc : 2 < c) :
    IntegrableOn (fun u : ℝ ↦ (c + u) ^ p * Real.exp (-α * u)) (Set.Ioi (0 : ℝ)) volume := by
  set N : ℕ := Nat.ceil p
  have hpN : p ≤ (N : ℝ) := Nat.le_ceil p
  let F : ℝ → ℝ := fun u ↦
    -((N ! : ℝ) / α ^ (N + 1)) * Real.exp (-α * u) *
      ∑ k ∈ Finset.range (N + 1), (α * (c + u)) ^ k / (k ! : ℝ)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((c + u) ^ N * Real.exp (-α * u)) u := by
    intro u _
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α * Real.exp (-α * u)) u := by
      have h := ((hasDerivAt_id u).const_mul (-α)).exp
      simpa [mul_comm] using h
    have hsum_d :
        HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (N + 1), (α * (c + t)) ^ k / (k ! : ℝ))
          (α * ∑ k ∈ Finset.range N, (α * (c + u)) ^ k / (k ! : ℝ)) u := by
      suffices ∀ n : ℕ,
          HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (α * (c + t)) ^ k / (k ! : ℝ))
            (α * ∑ k ∈ Finset.range n, (α * (c + u)) ^ k / (k ! : ℝ)) u from this N
      intro n
      induction n with
      | zero => simp [hasDerivAt_const]
      | succ M ih =>
        have h1 :
            (fun t : ℝ ↦ ∑ k ∈ Finset.range (M + 1 + 1), (α * (c + t)) ^ k / (k ! : ℝ)) =
            fun t : ℝ ↦ (∑ k ∈ Finset.range (M + 1), (α * (c + t)) ^ k / (k ! : ℝ)) +
              (α * (c + t)) ^ (M + 1) / ((M + 1)! : ℝ) :=
          funext fun t ↦ Finset.sum_range_succ _ (M + 1)
        rw [h1, Finset.sum_range_succ, mul_add]
        have hterm : HasDerivAt (fun t : ℝ ↦ (α * (c + t)) ^ (M + 1) / ((M + 1)! : ℝ))
            (α * ((α * (c + u)) ^ M / (M ! : ℝ))) u := by
          have hlin : HasDerivAt (fun t : ℝ ↦ α * (c + t)) α u := by
            simpa using ((hasDerivAt_const u c).add (hasDerivAt_id u)).const_mul α
          have hp := ((hlin.pow (M + 1))).div_const ((M + 1)! : ℝ)
          refine hp.congr_deriv ?_
          simp only [Nat.add_sub_cancel]
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hm1 : (M : ℝ) + 1 ≠ 0 := by positivity
          have hmf : (M ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero
          field_simp [hm1, hmf]
        exact ih.add hterm
    have hprod := (hexp.mul hsum_d).const_mul (-((N ! : ℝ) / α ^ (N + 1)))
    have hFeq :
        F = fun u : ℝ ↦
          -((N ! : ℝ) / α ^ (N + 1)) * (Real.exp (-α * u) *
            ∑ k ∈ Finset.range (N + 1), (α * (c + u)) ^ k / (k ! : ℝ)) :=
      funext fun u ↦ by dsimp [F]; ring
    rw [hFeq]
    rw [Finset.sum_range_succ] at hprod
    have hNf : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hαN : α ^ N ≠ 0 := pow_ne_zero N hα.ne'
    have hring :
        -((N ! : ℝ) / α ^ (N + 1)) * (-α * Real.exp (-α * u) *
            ((∑ k ∈ Finset.range N, (α * (c + u)) ^ k / (k ! : ℝ)) +
              (α * (c + u)) ^ N / (N ! : ℝ)) +
          Real.exp (-α * u) * (α * ∑ k ∈ Finset.range N, (α * (c + u)) ^ k / (k ! : ℝ))) =
        (c + u) ^ N * Real.exp (-α * u) := by
      rw [mul_pow, pow_succ]
      field_simp [hαN, hα.ne', hNf]
      ring
    exact hprod.congr_deriv hring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hterm_tend (k : ℕ) :
        Tendsto (fun u : ℝ ↦ ((α * (c + u)) ^ k / (k ! : ℝ)) * Real.exp (-α * u))
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ α * (c + u)) atTop atTop :=
        (tendsto_atTop_add_const_left atTop c tendsto_id).const_mul_atTop hα
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1
      have h3 := (h2.const_mul (Real.exp (α * c) / (k ! : ℝ)))
      rw [mul_zero] at h3
      refine h3.congr fun u ↦ ?_
      dsimp [Function.comp]
      rw [show -(α * (c + u)) = -(α * c) + (-α * u) by ring, Real.exp_add, Real.exp_neg]
      field_simp [(Real.exp_pos (α * c)).ne']
    have hsum_tend :
        Tendsto (fun u : ℝ ↦
          ∑ k ∈ Finset.range (N + 1), ((α * (c + u)) ^ k / (k ! : ℝ)) * Real.exp (-α * u))
          atTop (𝓝 0) := by
      suffices ∀ n : ℕ,
          Tendsto (fun u : ℝ ↦
            ∑ k ∈ Finset.range (n + 1),
              ((α * (c + u)) ^ k / (k ! : ℝ)) * Real.exp (-α * u))
            atTop (𝓝 0) from this N
      intro n
      induction n with
      | zero => simpa using hterm_tend 0
      | succ M ih =>
        have h1 :
            (fun u : ℝ ↦
              ∑ k ∈ Finset.range (M + 1 + 1),
                ((α * (c + u)) ^ k / (k ! : ℝ)) * Real.exp (-α * u)) =
            fun u : ℝ ↦
              (∑ k ∈ Finset.range (M + 1),
                ((α * (c + u)) ^ k / (k ! : ℝ)) * Real.exp (-α * u)) +
                ((α * (c + u)) ^ (M + 1) / ((M + 1)! : ℝ)) * Real.exp (-α * u) :=
          funext fun u ↦ Finset.sum_range_succ _ (M + 1)
        rw [h1, show (0 : ℝ) = 0 + 0 by ring]
        exact ih.add (hterm_tend (M + 1))
    have hmul := hsum_tend.const_mul (-((N ! : ℝ) / α ^ (N + 1)))
    rw [mul_zero] at hmul
    refine hmul.congr fun u ↦ ?_
    dsimp [F]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_N : IntegrableOn (fun u : ℝ ↦ (c + u) ^ N * Real.exp (-α * u))
      (Set.Ioi (0 : ℝ)) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (hderiv 0 le_rfl).continuousAt.continuousWithinAt
      (fun u hu ↦ hderiv u (le_of_lt hu))
      (fun u hu ↦ mul_nonneg (pow_nonneg (by linarith [show (0 : ℝ) < u from hu]) N)
        (Real.exp_pos _).le)
      htend
  refine hint_N.mono' ?_ ?_
  · exact ((continuous_const.add continuous_id).rpow_const
      (fun _ ↦ Or.inr hp.le) |>.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hcu1 : 1 ≤ c + u := by linarith [show (0 : ℝ) < u from hu]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) p) (Real.exp_pos _).le),
      ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hcu1 hpN)
      (Real.exp_pos _).le

/-- Summability of `j ↦ (c + (j + 1))^p * exp(-α * (j + 1))` for `0 < p`, `0 < α`, `2 < c`. -/
theorem summable_shifted_rpow_exp {p α c : ℝ} (hp : 0 < p) (hα : 0 < α) (hc : 2 < c) :
    Summable (fun j : ℕ ↦ (c + ((j + 1 : ℕ) : ℝ)) ^ p * Real.exp (-α * ((j + 1 : ℕ) : ℝ))) := by
  let h : ℝ → ℝ := fun u ↦ (c + u) ^ p * Real.exp (-α * u)
  have hnonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ h u := fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [show (0 : ℝ) < u from hu]) p) (Real.exp_pos _).le
  have hint_Ioi : IntegrableOn h (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_shifted_rpow_exp hp hα hc
  have hdisj :
      Pairwise (Function.onFun Disjoint fun j : ℕ ↦ Set.Ioc ((j : ℝ)) ((j + 1 : ℕ) : ℝ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [hxi.2, hxj.1]
    · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [hxj.2, hxi.1]
  have hunion : (⋃ j : ℕ, Set.Ioc ((j : ℝ)) ((j + 1 : ℕ) : ℝ)) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨j, hx1, _⟩
      exact lt_of_le_of_lt (Nat.cast_nonneg j) hx1
    · intro hx0
      refine ⟨Nat.ceil x - 1, ?_, ?_⟩
      · by_cases hx1 : x ≤ 1
        · have : Nat.ceil x = 1 := le_antisymm
            (Nat.ceil_le.mpr (by simpa using hx1))
            (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne')
          rw [this, Nat.sub_self, Nat.cast_zero]
          exact hx0
        · push Not at hx1
          have hc1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
          rw [Nat.cast_sub hc1, Nat.cast_one]
          linarith [Nat.ceil_lt_add_one hx0.le]
      · have hc1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
        rw [Nat.sub_add_cancel hc1]
        exact Nat.le_ceil x
  have hhasSum_int := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj
    (hunion ▸ hint_Ioi)
  have hthresh_large : ∃ J : ℕ, ∀ j ≥ J, p ≤ α * (c + ((j : ℝ))) := by
    obtain ⟨J, hJ⟩ := exists_nat_ge (p / α)
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 : p / α ≤ (j : ℝ) := hJ.trans (Nat.cast_le.mpr hj)
    rw [div_le_iff₀ hα] at h1
    nlinarith
  obtain ⟨J, hJ⟩ := hthresh_large
  rw [← summable_nat_add_iff J]
  have hs := (summable_nat_add_iff J).mpr hhasSum_int.summable
  refine Summable.of_nonneg_of_le (fun j ↦ hnonneg _ (Nat.cast_pos.mpr (by omega)))
    (fun j ↦ ?_) hs
  have hanti := rpow_mul_exp_antitoneOn hp hα (by linarith [Nat.cast_nonneg (α := ℝ) (j + J)])
    (hJ (j + J) (by omega))
  have hle : (((j + J : ℕ) : ℝ)) ≤ ((j + J + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  rw [← intervalIntegral.integral_of_le hle]
  have hpt : ∀ u ∈ Set.Icc (((j + J : ℕ) : ℝ)) ((j + J + 1 : ℕ) : ℝ),
      h ((j + J + 1 : ℕ) : ℝ) ≤ h u := by
    intro u hu
    have ha := hanti (show (0 : ℝ) ≤ u - ((j + J : ℕ) : ℝ) by linarith [hu.1])
      (show (0 : ℝ) ≤ 1 by norm_num)
      (by
        have hcast : ((j + J + 1 : ℕ) : ℝ) = ((j + J : ℕ) : ℝ) + 1 := by push_cast; ring
        linarith [hu.2])
    dsimp only at ha
    have hshift (t : ℝ) :
        (c + ((j + J : ℕ) : ℝ) + (t - ((j + J : ℕ) : ℝ))) ^ p *
            Real.exp (-α * (t - ((j + J : ℕ) : ℝ))) =
          h t * Real.exp (α * ((j + J : ℕ) : ℝ)) := by
      dsimp [h]
      have : c + ((j + J : ℕ) : ℝ) + (t - ((j + J : ℕ) : ℝ)) = c + t := by ring
      rw [this, show -α * (t - ((j + J : ℕ) : ℝ)) = -α * t + α * ((j + J : ℕ) : ℝ) by ring,
        Real.exp_add]
      ring
    have ha1 := hshift ((j + J + 1 : ℕ) : ℝ)
    have hau := hshift u
    rw [show ((j + J + 1 : ℕ) : ℝ) - ((j + J : ℕ) : ℝ) = 1 by push_cast; ring] at ha1
    rw [ha1, hau] at ha
    exact le_of_mul_le_mul_right ha (Real.exp_pos _)
  have hcont_Icc : ContinuousOn h (Set.Icc (((j + J : ℕ) : ℝ)) ((j + J + 1 : ℕ) : ℝ)) :=
    ContinuousOn.mul
      (ContinuousOn.rpow_const (by fun_prop) fun _ hx ↦
        Or.inl (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) (j + J)]))
      (by fun_prop)
  have hc_int := intervalIntegral.integral_mono_on hle intervalIntegrable_const
    (hcont_Icc.intervalIntegrable_of_Icc (μ := volume) hle) hpt
  have hsub1 : (((j + J + 1 : ℕ) : ℝ) - ((j + J : ℕ) : ℝ)) = 1 := by push_cast; ring
  rw [intervalIntegral.integral_const, smul_eq_mul, hsub1, one_mul] at hc_int
  exact hc_int

/-- Series-to-integral bound (Theorem 3.1(i), `\label{temp0}`): for `0 < p`, `0 < α`, `2 < c`,
`p < c + 1`, and `p ≤ α (c + 1)`,
`∑_{j=0}^∞ (c + j + 1)^p e^{-α(j+1)} ≤ ∫_0^∞ (c + u)^p e^{-α u} du`. -/
theorem shifted_rpow_exp_sum_le_integral {p α c : ℝ} (hp : 0 < p) (hα : 0 < α)
    (hc : 2 < c) (hpc : p < c + 1) (hthresh : p ≤ α * (c + 1)) :
    ∑' j : ℕ, (c + ((j + 1 : ℕ) : ℝ)) ^ p * Real.exp (-α * ((j + 1 : ℕ) : ℝ)) ≤
      ∫ u in Set.Ioi (0 : ℝ), (c + u) ^ p * Real.exp (-α * u) := by
  let h : ℝ → ℝ := fun u ↦ (c + u) ^ p * Real.exp (-α * u)
  have hnonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ h u := fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [show (0 : ℝ) < u from hu]) p) (Real.exp_pos _).le
  have hint_Ioi : IntegrableOn h (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_shifted_rpow_exp hp hα hc
  have hdisj :
      Pairwise (Function.onFun Disjoint fun j : ℕ ↦ Set.Ioc ((j : ℝ)) ((j + 1 : ℕ) : ℝ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [hxi.2, hxj.1]
    · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [hxj.2, hxi.1]
  have hunion : (⋃ j : ℕ, Set.Ioc ((j : ℝ)) ((j + 1 : ℕ) : ℝ)) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨j, hx1, _⟩
      exact lt_of_le_of_lt (Nat.cast_nonneg j) hx1
    · intro hx0
      refine ⟨Nat.ceil x - 1, ?_, ?_⟩
      · by_cases hx1 : x ≤ 1
        · have : Nat.ceil x = 1 := le_antisymm
            (Nat.ceil_le.mpr (by simpa using hx1))
            (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne')
          rw [this, Nat.sub_self, Nat.cast_zero]
          exact hx0
        · push Not at hx1
          have hc1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
          rw [Nat.cast_sub hc1, Nat.cast_one]
          linarith [Nat.ceil_lt_add_one hx0.le]
      · have hc1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
        rw [Nat.sub_add_cancel hc1]
        exact Nat.le_ceil x
  have hhasSum_int := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj
    (hunion ▸ hint_Ioi)
  rw [hunion] at hhasSum_int
  have hanti1 : AntitoneOn (fun u : ℝ ↦ ((c + 1) + u) ^ p * Real.exp (-α * u)) (Set.Ici 0) :=
    rpow_mul_exp_antitoneOn hp hα (by linarith) hthresh
  have hterm_le (j : ℕ) :
      h ((j + 2 : ℕ) : ℝ) ≤ ∫ u in Set.Ioc (((j + 1 : ℕ) : ℝ)) ((j + 2 : ℕ) : ℝ), h u := by
    have hle12 : (((j + 1 : ℕ) : ℝ)) ≤ ((j + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rw [← intervalIntegral.integral_of_le hle12]
    have hpt : ∀ u ∈ Set.Icc (((j + 1 : ℕ) : ℝ)) ((j + 2 : ℕ) : ℝ),
        h ((j + 2 : ℕ) : ℝ) ≤ h u := by
      intro u hu
      have ha := hanti1 (show (0 : ℝ) ≤ u - 1 by
          have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega); linarith [hu.1])
        (show (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) - 1 by
          have : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
          linarith)
        (by linarith [hu.2])
      dsimp only at ha
      have hshift (t : ℝ) : (c + 1 + (t - 1)) ^ p * Real.exp (-α * (t - 1)) =
          h t * Real.exp α := by
        dsimp [h]
        have : c + 1 + (t - 1) = c + t := by ring
        rw [this, show -α * (t - 1) = -α * t + α by ring, Real.exp_add]; ring
      rw [hshift, hshift] at ha
      exact le_of_mul_le_mul_right ha (Real.exp_pos α)
    have hcont_Icc : ContinuousOn h (Set.Icc (((j + 1 : ℕ) : ℝ)) ((j + 2 : ℕ) : ℝ)) :=
      ContinuousOn.mul
        (ContinuousOn.rpow_const (by fun_prop) fun _ hx ↦
          Or.inl (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) (j + 1)]))
        (by fun_prop)
    have hc := intervalIntegral.integral_mono_on hle12 intervalIntegrable_const
      (hcont_Icc.intervalIntegrable_of_Icc (μ := volume) hle12) hpt
    have hsub1 : (((j + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) = 1 := by push_cast; ring
    rw [intervalIntegral.integral_const, smul_eq_mul, hsub1, one_mul] at hc
    exact hc
  have hfirst2 : h 1 + h 2 ≤
      (∫ u in Set.Ioc (0 : ℝ) 1, h u) + ∫ u in Set.Ioc (1 : ℝ) 2, h u := by
    have h02 := first_two_terms_le_integral_Ioc_two hp hα hc hpc hthresh
    have hsplit02 : Set.Ioc (0 : ℝ) 2 = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2 :=
      (Set.Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num)).symm
    have hdisj012 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc (1 : ℝ) 2) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    rw [hsplit02, MeasureTheory.setIntegral_union hdisj012 measurableSet_Ioc
      (hint_Ioi.mono_set fun x hx ↦ hx.1)
      (hint_Ioi.mono_set fun x hx ↦ lt_trans zero_lt_one hx.1)] at h02
    exact h02
  have htail_sum :
      Summable (fun j : ℕ ↦ h ((j + 3 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 2).mpr (summable_shifted_rpow_exp hp hα hc)
  have hsplit_lhs :
      (∑' j : ℕ, h ((j + 1 : ℕ) : ℝ)) = h 1 + h 2 + ∑' j : ℕ, h ((j + 3 : ℕ) : ℝ) := by
    have hs2 := summable_shifted_rpow_exp hp hα hc
    have h2 := hs2.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [Nat.zero_add, Nat.cast_one, show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat] at h2
    linarith [show (∑' i : ℕ, h ((i + 2 + 1 : ℕ) : ℝ)) = ∑' j : ℕ, h ((j + 3 : ℕ) : ℝ) from
      tsum_congr fun j ↦ by rw [show j + 2 + 1 = j + 3 by omega]]
  have hsplit_rhs :
      (∫ u in Set.Ioi (0 : ℝ), h u) =
        (∫ u in Set.Ioc (0 : ℝ) 1, h u) + (∫ u in Set.Ioc (1 : ℝ) 2, h u) +
          ∑' j : ℕ, ∫ u in Set.Ioc (((j + 2 : ℕ) : ℝ)) ((j + 3 : ℕ) : ℝ), h u := by
    rw [← hhasSum_int.tsum_eq]
    have h2 := hhasSum_int.summable.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [Nat.cast_zero, Nat.zero_add, Nat.cast_one, show (1 + 1 : ℕ) = 2 by rfl,
      Nat.cast_ofNat] at h2
    rw [← h2]
  rw [hsplit_lhs, hsplit_rhs]
  refine add_le_add hfirst2 ?_
  exact htail_sum.tsum_le_tsum (fun j ↦ hterm_le (j + 1))
    ((summable_nat_add_iff 2).mpr hhasSum_int.summable)

/-- Incomplete Gamma upper bound (Theorem 3.1(i), `\label{temp0}`): for `1 < ρ`, `1 < λ`, and
`1 ≤ m`,
`∫_0^∞ (m + λ + u)^{λ - 1} e^{-(2 ln ρ) u} du ≤ ⌊λ⌋! (m + λ)^{⌊λ⌋} ρ^2 / (2 ln ρ)^λ`. -/
theorem shifted_rpow_exp_integral_le {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : 1 < lam)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Set.Ioi (0 : ℝ), ((m : ℝ) + lam + u) ^ (lam - 1) *
        Real.exp (-(2 * Real.log ρ) * u) ≤
      ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
        (((m : ℝ) + lam) ^ (Nat.floor lam)) * ρ ^ (2 : ℤ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set α : ℝ := 2 * Real.log ρ
  have hα : 0 < α := mul_pos two_pos (Real.log_pos hρ)
  set c : ℝ := (m : ℝ) + lam
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hc2 : 2 < c := by dsimp [c]; linarith
  have hc0 : 0 < c := by linarith
  set p : ℝ := lam - 1
  have hp : 0 < p := by dsimp [p]; linarith
  set N : ℕ := Nat.floor lam
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hlam.le)
  have hpN : p ≤ (N : ℝ) := by
    dsimp [p, N]
    linarith [Nat.lt_floor_add_one lam]
  have hshift_eq :
      (∫ u in Set.Ioi (0 : ℝ), (c + u) ^ p * Real.exp (-α * u)) =
        (Real.exp (α * c) / α ^ lam) *
          ∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ p := by
    have h1 :
        (∫ u in Set.Ioi (0 : ℝ), (c + u) ^ p * Real.exp (-α * u)) =
          ∫ v in Set.Ioi c, v ^ p * Real.exp (-α * (v - c)) := by
      have h_add := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun v : ℝ ↦ (Set.Ioi c).indicator (fun t : ℝ ↦ t ^ p * Real.exp (-α * (t - c))) v) c
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      rw [← h_add]
      congr 1; ext u
      by_cases hu : 0 < u
      · have huc : u + c ∈ Set.Ioi c := by simp; linarith
        simp [Set.mem_Ioi.mpr hu, huc, add_comm]
      · have huc : u + c ∉ Set.Ioi c := by simp; linarith
        simp [hu, huc]
    have h2 :
        (∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ p) =
          α * ∫ v in Set.Ioi c, Real.exp (-(α * v)) * (α * v) ^ p := by
      have hm := MeasureTheory.integral_comp_mul_left_Ioi
        (fun y : ℝ ↦ Real.exp (-y) * y ^ p) c hα
      rw [hm, smul_eq_mul, mul_inv_cancel_left₀ hα.ne']
    rw [h1, h2]
    have h3 :
        (∫ v in Set.Ioi c, v ^ p * Real.exp (-α * (v - c))) =
          (Real.exp (α * c) / α ^ p) *
            ∫ v in Set.Ioi c, Real.exp (-(α * v)) * (α * v) ^ p := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv0 : 0 < v := hc0.trans hv
      rw [Real.mul_rpow hα.le hv0.le,
        show -α * (v - c) = α * c + -(α * v) by ring, Real.exp_add]
      field_simp [(Real.rpow_pos_of_pos hα p).ne']
    rw [h3]
    have hα_lam : α ^ lam = α ^ p * α := by
      dsimp [p]
      conv_lhs => rw [show lam = (lam - 1) + 1 by ring, Real.rpow_add hα, Real.rpow_one]
    rw [hα_lam]
    field_simp [(Real.rpow_pos_of_pos hα p).ne', hα.ne']
  rw [hshift_eq]
  have hρ2 : Real.exp α = ρ ^ (2 : ℤ) := by
    dsimp [α]
    rw [show 2 * Real.log ρ = Real.log ρ * 2 by ring, Real.exp_mul, Real.exp_log hρ0]
    norm_cast
  have hint_gamma_bound :
      (∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ p) ≤
        (N ! : ℝ) * Real.exp (-(α * c)) * c ^ N * ρ ^ (2 : ℤ) := by
    by_cases hac1 : 1 ≤ α * c
    · have hint_N :
          ∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ N =
            (N ! : ℝ) * Real.exp (-(α * c)) *
              ∑ k ∈ Finset.range (N + 1), (α * c) ^ k / (k ! : ℝ) := by
        have hpos : 0 ≤ α * c := by positivity
        rw [← Real.upperIncompleteGamma_nat_add_one N hpos,
          Real.upperIncompleteGamma_eq_integral hpos]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, mul_comm]
      have hdom :
          (∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ p) ≤
            ∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ N := by
        refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun y hy ↦ ?_
        · have hΓ := Real.Gamma_eq_integral (show 0 < lam by linarith)
          have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ p) (Set.Ioi 0) volume := by
            by_contra hnot
            dsimp [p] at hnot
            rw [MeasureTheory.integral_undef hnot] at hΓ
            exact (Real.Gamma_pos_of_pos (by linarith)).ne' hΓ
          exact hint0.mono_set (Set.Ioi_subset_Ioi (by positivity))
        · have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ N) (Set.Ioi 0) volume := by
            have hΓ := Real.Gamma_eq_integral (show 0 < (N : ℝ) + 1 by positivity)
            have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (((N : ℝ) + 1) - 1))
                (Set.Ioi 0) volume := by
              by_contra hnot
              rw [MeasureTheory.integral_undef hnot] at hΓ
              exact (Real.Gamma_pos_of_pos (by positivity)).ne' hΓ
            simpa [Real.rpow_natCast] using hint1
          exact hint0.mono_set (Set.Ioi_subset_Ioi (by positivity))
        · have hy1 : 1 ≤ y := hac1.trans (le_of_lt hy)
          rw [← Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 hpN)
            (Real.exp_pos _).le
      rw [hint_N] at hdom
      have hsum_le :
          (∑ k ∈ Finset.range (N + 1), (α * c) ^ k / (k ! : ℝ)) ≤ c ^ N * Real.exp α := by
        have hterm (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
            (α * c) ^ k / (k ! : ℝ) ≤ c ^ N * (α ^ k / (k ! : ℝ)) := by
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [mul_pow, mul_div_assoc',
            div_le_div_iff_of_pos_right (Nat.cast_pos.mpr k.factorial_pos), mul_comm (c ^ N)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) hkN) (by positivity)
        calc
          (∑ k ∈ Finset.range (N + 1), (α * c) ^ k / (k ! : ℝ))
              ≤ ∑ k ∈ Finset.range (N + 1), c ^ N * (α ^ k / (k ! : ℝ)) :=
                Finset.sum_le_sum hterm
          _ = c ^ N * ∑ k ∈ Finset.range (N + 1), α ^ k / (k ! : ℝ) := by
                rw [Finset.mul_sum]
          _ ≤ c ^ N * Real.exp α :=
                mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hα.le (N + 1)) (by positivity)
      calc
        (∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ p)
            ≤ (N ! : ℝ) * Real.exp (-(α * c)) *
                ∑ k ∈ Finset.range (N + 1), (α * c) ^ k / (k ! : ℝ) := hdom
        _ ≤ (N ! : ℝ) * Real.exp (-(α * c)) * (c ^ N * Real.exp α) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (N ! : ℝ) * Real.exp (-(α * c)) * c ^ N * ρ ^ (2 : ℤ) := by rw [hρ2]; ring
    · push Not at hac1
      have hΓ := Real.Gamma_eq_integral (show 0 < lam by linarith)
      have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ p) (Set.Ioi 0) volume := by
        by_contra hnot
        dsimp [p] at hnot
        rw [MeasureTheory.integral_undef hnot] at hΓ
        exact (Real.Gamma_pos_of_pos (by linarith)).ne' hΓ
      have hle_gamma :
          (∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ p) ≤ Real.Gamma lam := by
        rw [hΓ]
        exact MeasureTheory.setIntegral_mono_set hint0
          ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) p))
          (MeasureTheory.ae_of_all volume fun t ht ↦
            Set.Ioi_subset_Ioi (show (0 : ℝ) ≤ α * c by positivity) ht)
      have hgamma_fac : Real.Gamma lam ≤ (N ! : ℝ) := gamma_le_factorial_floor hlam
      have hexp_c : 1 ≤ Real.exp (-(α * c)) * c ^ N * ρ ^ (2 : ℤ) := by
        rw [← hρ2,
          show Real.exp (-(α * c)) * c ^ N * Real.exp α =
            c ^ N / Real.exp (α * (c - 1)) by
            rw [Real.exp_neg, show α * (c - 1) = α * c - α by ring, Real.exp_sub]
            field_simp [(Real.exp_pos _).ne'],
          one_le_div (Real.exp_pos _)]
        have hhalf : α * (c - 1) / 2 < 1 := by
          have : α * (c - 1) < 1 := by nlinarith
          linarith
        have h1m : 0 < 1 - α * (c - 1) / 2 := by linarith
        have hexp_half : Real.exp (α * (c - 1) / 2) ≤ (1 - α * (c - 1) / 2)⁻¹ := by
          have hlin : 1 - α * (c - 1) / 2 ≤ (Real.exp (α * (c - 1) / 2))⁻¹ := by
            have h1 := Real.add_one_le_exp (-(α * (c - 1) / 2))
            rw [Real.exp_neg] at h1
            linarith
          exact (le_inv_comm₀ h1m (Real.exp_pos _)).mp hlin
        have hfrac : (1 - α * (c - 1) / 2)⁻¹ ≤ 2 * c / (c + 1) := by
          rw [inv_le_comm₀ h1m (by positivity), inv_div, div_le_iff₀ (by positivity)]
          nlinarith
        have hsq_exp : Real.exp (α * (c - 1)) ≤ (2 * c / (c + 1)) ^ 2 := by
          have h1 : Real.exp (α * (c - 1)) = (Real.exp (α * (c - 1) / 2)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [h1]
          exact pow_le_pow_left₀ (Real.exp_pos _).le (hexp_half.trans hfrac) 2
        have hquad_c : (2 * c / (c + 1)) ^ 2 ≤ c := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (c - 1)]
        have hc_pow : c ≤ c ^ N := by
          conv_lhs => rw [← pow_one c]
          exact pow_le_pow_right₀ (by linarith) hN1
        exact hsq_exp.trans (hquad_c.trans hc_pow)
      calc
        (∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ p)
            ≤ (N ! : ℝ) := hle_gamma.trans hgamma_fac
        _ = (N ! : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N ! : ℝ) * (Real.exp (-(α * c)) * c ^ N * ρ ^ (2 : ℤ)) :=
              mul_le_mul_of_nonneg_left hexp_c (by positivity)
        _ = (N ! : ℝ) * Real.exp (-(α * c)) * c ^ N * ρ ^ (2 : ℤ) := by ring
  calc
    (Real.exp (α * c) / α ^ lam) * ∫ y in Set.Ioi (α * c), Real.exp (-y) * y ^ p
        ≤ (Real.exp (α * c) / α ^ lam) *
            ((N ! : ℝ) * Real.exp (-(α * c)) * c ^ N * ρ ^ (2 : ℤ)) :=
          mul_le_mul_of_nonneg_left hint_gamma_bound (by positivity)
    _ = (N ! : ℝ) / α ^ lam * c ^ N * ρ ^ (2 : ℤ) := by
          rw [Real.exp_neg]
          field_simp [(Real.exp_pos (α * c)).ne', (Real.rpow_pos_of_pos hα lam).ne']

end AnalyticHelpers

end Papers.arxiv_1109_5509
