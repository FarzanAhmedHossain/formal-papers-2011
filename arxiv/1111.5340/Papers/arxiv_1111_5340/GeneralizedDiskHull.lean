module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "On the Expected
   Complexity of Random Convex Hulls", arXiv:1111.5340, https://arxiv.org/abs/1111.5340.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_5340.DirectionEfron
public import Papers.arxiv_1111_5340.GeneralizedDiskSector
public import Papers.arxiv_1111_5340.RandomConvexHullDisk

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Complexity of Generalized `𝒟`-Convex Hulls in the Unit Disk (Theorem 3.14)

This module proves **Theorem 3.14** (`theorem:area:x`, `main.tex:1083-1091`): for any closed
nonempty direction set `D` with `directionDensity D ≤ π / 2`, the expected number of vertices of
`dConvexHull D N` for `n` i.i.d. uniform points in `unitDisk` is `O(n^{1/3} + √(n · α(D)))` with
a universal constant independent of `D` and `n`.

## Main results

* `expectedDConvexHullArea_unitDisk_ge`: expected area of `dConvexHull D N` in `unitDisk` is at
  least `π * (1 - C * (n^{-2/3} + √(α(D) / n)))` for a universal constant `C`.
* `theorem_area_x`: **Theorem 3.14** (`theorem:area:x`, `main.tex:1083-1091`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-- Helper for `expectedDConvexHullArea_unitDisk_ge`: radial shrinking factor between ring `w` and
ring `i = w + Δ` when `Δ = ⌈90 μ / m² + 40 α μ / m⌉₊ + 1`. -/
private theorem ringRadius_safe_lt {m μ i Δ : ℕ} {α : ℝ} (hm100 : 100 ≤ m) (hμ_pos : 0 < μ)
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2) (hi_lt : i < μ) (hi_ge : Δ + 1 ≤ i)
    (hΔ_eq : Δ = Nat.ceil (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ)) + 1) :
    let w := i - Δ
    0 < ringRadius μ w ∧
      ringRadius μ i <
        ringRadius μ w * Real.cos (3 * Real.pi / (m : ℝ)) * (1 - 6 * Real.pi * α / (m : ℝ)) := by
  intro w
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hμR : (0 : ℝ) < (μ : ℝ) := by positivity
  have hm100R : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm100
  have hw_lt : w < μ := by omega
  have hRw_pos : 0 < ringRadius μ w := by
    by_contra hle
    have h0 : ringRadius μ w = 0 := le_antisymm (not_lt.mp hle) (ringRadius_nonneg μ w)
    have hsq := ringRadius_sq hμ_pos hw_lt.le
    rw [h0, zero_pow two_ne_zero] at hsq
    have hlt : (w : ℝ) / (μ : ℝ) < 1 := (div_lt_one hμR).mpr (by exact_mod_cast hw_lt)
    linarith
  refine ⟨hRw_pos, ?_⟩
  have hcos_pos : 0 < Real.cos (3 * Real.pi / (m : ℝ)) := by
    refine Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) < 3 * Real.pi / (m : ℝ) by positivity], ?_⟩
    rw [div_lt_div_iff₀ hmR (by positivity)]
    have := mul_le_mul_of_nonneg_left hm100R Real.pi_pos.le
    linarith [Real.pi_pos]
  have hfac_pos : 0 < 1 - 6 * Real.pi * α / (m : ℝ) := by
    rw [sub_pos, div_lt_one hmR]
    have h1 := mul_le_mul_of_nonneg_left hα (show (0 : ℝ) ≤ 6 * Real.pi by positivity)
    have h2 : Real.pi * Real.pi < 16 :=
      (mul_lt_mul Real.pi_lt_four Real.pi_lt_four.le Real.pi_pos (by norm_num)).trans_eq
        (by norm_num)
    linarith
  have hsq_lt : ringRadius μ i ^ 2 <
      (ringRadius μ w * Real.cos (3 * Real.pi / (m : ℝ)) *
        (1 - 6 * Real.pi * α / (m : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, ringRadius_sq hμ_pos hi_lt.le, ringRadius_sq hμ_pos hw_lt.le]
    have hcos_sq : 1 - (3 * Real.pi / (m : ℝ)) ^ 2 ≤ Real.cos (3 * Real.pi / (m : ℝ)) ^ 2 := by
      have hsin : Real.sin (3 * Real.pi / (m : ℝ)) ≤ 3 * Real.pi / (m : ℝ) :=
        Real.sin_le (by positivity)
      have hsin_nn : 0 ≤ Real.sin (3 * Real.pi / (m : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          rw [div_le_iff₀ hmR]
          have := mul_le_mul_of_nonneg_left hm100R Real.pi_pos.le
          linarith [Real.pi_pos])
      have hsin_sq : Real.sin (3 * Real.pi / (m : ℝ)) ^ 2 ≤ (3 * Real.pi / (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hsin_nn hsin 2
      have hsc := Real.sin_sq_add_cos_sq (3 * Real.pi / (m : ℝ))
      linarith
    have hfac_sq : 1 - 12 * Real.pi * α / (m : ℝ) ≤ (1 - 6 * Real.pi * α / (m : ℝ)) ^ 2 := by
      have hsq0 := sq_nonneg (6 * Real.pi * α / (m : ℝ))
      have hexp : (1 - 6 * Real.pi * α / (m : ℝ)) ^ 2 =
          1 - 12 * Real.pi * α / (m : ℝ) + (6 * Real.pi * α / (m : ℝ)) ^ 2 := by ring
      linarith
    have h1w_nn : 0 ≤ 1 - (w : ℝ) / (μ : ℝ) := by
      rw [sub_nonneg, div_le_one hμR]; exact_mod_cast hw_lt.le
    have h9pi : (3 * Real.pi / (m : ℝ)) ^ 2 ≤ 90 / (m : ℝ) ^ 2 := by
      rw [div_pow, mul_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
      linarith
    have h12pi : 12 * Real.pi * α / (m : ℝ) ≤ 40 * α / (m : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hmR.le
      have := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hα0
      linarith
    have hΔ_gt : 90 / (m : ℝ) ^ 2 + 40 * α / (m : ℝ) < (Δ : ℝ) / (μ : ℝ) := by
      have hceil : 90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) < (Δ : ℝ) := by
        rw [hΔ_eq]; push_cast
        linarith [Nat.le_ceil (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ))]
      rw [lt_div_iff₀ hμR]
      have heq : (90 / (m : ℝ) ^ 2 + 40 * α / (m : ℝ)) * (μ : ℝ) =
          90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) := by ring
      linarith
    have hdiff : (i : ℝ) / (μ : ℝ) - (w : ℝ) / (μ : ℝ) = (Δ : ℝ) / (μ : ℝ) := by
      have hw_eq : (w : ℝ) = (i : ℝ) - (Δ : ℝ) := by dsimp only [w]; exact Nat.cast_sub (by omega)
      rw [hw_eq]; field_simp [hμR.ne']; ring
    have hprod1 : (1 - (3 * Real.pi / (m : ℝ)) ^ 2) * (1 - 12 * Real.pi * α / (m : ℝ)) ≥
        1 - (3 * Real.pi / (m : ℝ)) ^ 2 - 12 * Real.pi * α / (m : ℝ) := by
      have hnn : 0 ≤ (3 * Real.pi / (m : ℝ)) ^ 2 * (12 * Real.pi * α / (m : ℝ)) := by positivity
      have hexp : (1 - (3 * Real.pi / (m : ℝ)) ^ 2) * (1 - 12 * Real.pi * α / (m : ℝ)) =
          1 - (3 * Real.pi / (m : ℝ)) ^ 2 - 12 * Real.pi * α / (m : ℝ) +
            (3 * Real.pi / (m : ℝ)) ^ 2 * (12 * Real.pi * α / (m : ℝ)) := by ring
      linarith
    have hprod2 : (1 - (w : ℝ) / (μ : ℝ)) *
        (1 - (3 * Real.pi / (m : ℝ)) ^ 2 - 12 * Real.pi * α / (m : ℝ)) ≥
        (1 - (w : ℝ) / (μ : ℝ)) - (3 * Real.pi / (m : ℝ)) ^ 2 - 12 * Real.pi * α / (m : ℝ) := by
      have hnn : 0 ≤ (w : ℝ) / (μ : ℝ) *
          ((3 * Real.pi / (m : ℝ)) ^ 2 + 12 * Real.pi * α / (m : ℝ)) := by positivity
      have hexp : (1 - (w : ℝ) / (μ : ℝ)) *
          (1 - (3 * Real.pi / (m : ℝ)) ^ 2 - 12 * Real.pi * α / (m : ℝ)) =
          (1 - (w : ℝ) / (μ : ℝ)) - (3 * Real.pi / (m : ℝ)) ^ 2 - 12 * Real.pi * α / (m : ℝ) +
            (w : ℝ) / (μ : ℝ) * ((3 * Real.pi / (m : ℝ)) ^ 2 + 12 * Real.pi * α / (m : ℝ)) := by
        ring
      linarith
    have hfs_nn : 0 ≤ 1 - 12 * Real.pi * α / (m : ℝ) := by
      have : 40 * α / (m : ℝ) ≤ 40 * 2 / 100 := by
        have hα2 : α ≤ 2 := by linarith [Real.pi_lt_d2]
        rw [div_le_div_iff₀ hmR (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hα2 (by norm_num : (0 : ℝ) ≤ 40 * 100)
        have h2 := mul_le_mul_of_nonneg_left hm100R (by norm_num : (0 : ℝ) ≤ 40 * 2)
        linarith
      linarith
    have hmul_cs : (1 - (3 * Real.pi / (m : ℝ)) ^ 2) * (1 - 12 * Real.pi * α / (m : ℝ)) ≤
        Real.cos (3 * Real.pi / (m : ℝ)) ^ 2 * (1 - 6 * Real.pi * α / (m : ℝ)) ^ 2 :=
      mul_le_mul hcos_sq hfac_sq hfs_nn (sq_nonneg _)
    have hstep := mul_le_mul_of_nonneg_left (hprod1.trans hmul_cs) h1w_nn
    linarith
  by_contra hge
  have hsq_ge := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg hRw_pos.le hcos_pos.le) hfac_pos.le) (not_lt.mp hge) 2
  linarith

/-- Helper for `expectedDConvexHullArea_unitDisk_ge`: algebraic bound on the unsafe-sector
area loss `(uCard / m) * (1 - r ^ 2)`. -/
private theorem unsafe_sector_area_term_le {n m uCard : ℕ} {r : ℝ} (hn : 1 ≤ n)
    (hm_pos : 0 < m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr_eq : r = 1 - 40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
    (hm_ge_n13 : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ))
    (hU_card : (uCard : ℝ) ≤ 16 * ((m : ℝ) * (2 * Real.sqrt (1 - r ^ 2)) + 6)) :
    (uCard : ℝ) / (m : ℝ) * (1 - r ^ 2) ≤ 400000 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_nn hn_pos.le
  have h1r2_le : 1 - r ^ 2 ≤ 80 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    have heq : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left (show 1 + r ≤ 2 by linarith) (show 0 ≤ 1 - r by linarith)
    rw [hr_eq] at hmul ⊢; linarith
  have h1r2_nn : 0 ≤ 1 - r ^ 2 := by have := pow_le_pow_left₀ hr0 hr1 2; linarith
  have hUm : (uCard : ℝ) / (m : ℝ) ≤ 32 * Real.sqrt (1 - r ^ 2) + 96 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    calc (uCard : ℝ) ≤ 16 * ((m : ℝ) * (2 * Real.sqrt (1 - r ^ 2)) + 6) := hU_card
      _ = (32 * Real.sqrt (1 - r ^ 2) + 96 / (m : ℝ)) * (m : ℝ) := by field_simp [hmR.ne']; ring
  have hprod_le : (uCard : ℝ) / (m : ℝ) * (1 - r ^ 2) ≤
      32 * (Real.sqrt (1 - r ^ 2) * (1 - r ^ 2)) + 96 / (m : ℝ) * (1 - r ^ 2) := by
    have := mul_le_mul_of_nonneg_right hUm h1r2_nn
    linarith
  have hpart1 : Real.sqrt (1 - r ^ 2) * (1 - r ^ 2) ≤ 9600 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    have h1 : Real.sqrt (1 - r ^ 2) * (1 - r ^ 2) ≤
        Real.sqrt (80 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) *
          (80 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :=
      mul_le_mul (Real.sqrt_le_sqrt h1r2_le) h1r2_le h1r2_nn (Real.sqrt_nonneg _)
    have hpow_eq : Real.sqrt (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) *
        Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) =
        (Real.log (n : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hdiv_nn]
      by_cases h0 : Real.log (n : ℝ) / (n : ℝ) = 0
      · rw [h0]; norm_num
      · rw [← Real.rpow_add (lt_of_le_of_ne hdiv_nn (Ne.symm h0))]; norm_num
    have hrt80 : Real.sqrt 80 * 80 ≤ 800 := by
      have h10 : Real.sqrt 80 ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    calc Real.sqrt (1 - r ^ 2) * (1 - r ^ 2)
        ≤ Real.sqrt (80 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) *
            (80 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := h1
      _ = (Real.sqrt 80 * 80) * (Real.log (n : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 4) := by
          rw [Real.sqrt_mul (by norm_num), ← hpow_eq]; ring
      _ ≤ 800 * (12 * (n : ℝ) ^ (-(2 : ℝ) / 3)) :=
          mul_le_mul hrt80 (log_div_rpow_three_quarters_le hn)
            (Real.rpow_nonneg hdiv_nn _) (by positivity)
      _ = 9600 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by ring
  have hpart2 : 96 / (m : ℝ) * (1 - r ^ 2) ≤ 70000 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hinv_m : 1 / (m : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le,
        div_le_iff₀ hmR]
      have hinv := mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 3)).ne'
      have hmul := mul_le_mul_of_nonneg_right hm_ge_n13
        (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 3)))
      have hsimp : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) *
          ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ = 1 / 2 := by
        rw [mul_assoc, hinv, mul_one]
      linarith
    have hsq_log : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 4 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ 12 * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
        calc Real.log (n : ℝ) / (n : ℝ)
            ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 12) / (n : ℝ) :=
              div_le_div_of_nonneg_right (log_le_twelve_rpow hn) hn_pos.le
          _ = 12 * ((n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one]; ring
          _ = 12 * (n : ℝ) ^ (-(11 : ℝ) / 12) := by rw [← Real.rpow_add hn_pos]; norm_num
      have h2 : 12 * (n : ℝ) ^ (-(11 : ℝ) / 12) ≤ (4 * (n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 3)), ← Real.rpow_mul hn_pos.le]
        have hexp : (n : ℝ) ^ (-(11 : ℝ) / 12) ≤ (n : ℝ) ^ (-(1 : ℝ) / 3 * (2 : ℕ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have hnn := Real.rpow_nonneg hn_pos.le (-(11 : ℝ) / 12)
        have h4sq : (4 : ℝ) ^ 2 = 16 := by norm_num
        linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans h2⟩
    calc 96 / (m : ℝ) * (1 - r ^ 2)
        = 96 * (1 / (m : ℝ)) * (1 - r ^ 2) := by ring
      _ ≤ 96 * (2 * (n : ℝ) ^ (-(1 : ℝ) / 3)) * (80 * (4 * (n : ℝ) ^ (-(1 : ℝ) / 3))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_m (by positivity))
            (h1r2_le.trans (mul_le_mul_of_nonneg_left hsq_log (by positivity)))
            h1r2_nn (by positivity)
      _ = 61440 * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
      _ = 61440 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ 70000 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
          have hnn := Real.rpow_nonneg hn_pos.le (-(2 : ℝ) / 3); linarith
  have hnn : 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg hn_pos.le _
  linarith

/-- Helper for `expectedDConvexHullArea_unitDisk_ge`: tail sum of shifted exponentials over
`Finset.range μ`. -/
private theorem sum_ite_exp_neg_le (μ Δ : ℕ) :
    ∑ k ∈ Finset.range μ, (if Δ + 1 ≤ k then 2 * Real.exp (-((k - Δ : ℕ) : ℝ)) else 1) ≤
      ((Δ + 1 : ℕ) : ℝ) + 2 := by
  rw [Finset.sum_ite]
  have hlow : (∑ _k ∈ (Finset.range μ).filter (fun k ↦ ¬ Δ + 1 ≤ k), (1 : ℝ)) ≤
      ((Δ + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.range μ).filter (fun k ↦ ¬ Δ + 1 ≤ k) ⊆ Finset.range (Δ + 1) := by
      intro k hk; exact Finset.mem_range.mpr (not_le.mp (Finset.mem_filter.mp hk).2)
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hhigh : (∑ k ∈ (Finset.range μ).filter (fun k ↦ Δ + 1 ≤ k),
        2 * Real.exp (-((k - Δ : ℕ) : ℝ))) ≤ 2 := by
    rw [← Finset.mul_sum]
    let S := (Finset.range μ).filter (fun k ↦ Δ + 1 ≤ k)
    have hinj : Set.InjOn (fun k : ℕ ↦ k - (Δ + 1)) (S : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha1 := (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).2
      omega
    have hsub : S.image (fun k ↦ k - (Δ + 1)) ⊆ Finset.range μ := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
      have hk_lt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by omega)
    have hsum_le : ∑ k ∈ S, Real.exp (-((k - Δ : ℕ) : ℝ)) ≤
        ∑ t ∈ Finset.range μ, Real.exp (-((t + 1 : ℕ) : ℝ)) := by
      calc ∑ k ∈ S, Real.exp (-((k - Δ : ℕ) : ℝ))
          = ∑ k ∈ S, Real.exp (-(((k - (Δ + 1)) + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have := (Finset.mem_filter.mp hk).2
            congr 3; omega
        _ = ∑ t ∈ S.image (fun k ↦ k - (Δ + 1)), Real.exp (-((t + 1 : ℕ) : ℝ)) :=
            (Finset.sum_image (f := fun t : ℕ ↦ Real.exp (-((t + 1 : ℕ) : ℝ))) hinj).symm
        _ ≤ ∑ t ∈ Finset.range μ, Real.exp (-((t + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.exp_nonneg _
    linarith [sum_exp_neg_succ_le μ]
  linarith

/-- Helper for `expectedDConvexHullArea_unitDisk_ge`: parameter bounds on `r`, `m`, `μ` when
`n ≥ 10 ^ 9` and `0 ≤ α ≤ π / 2`. -/
private theorem disk_tiling_params_bounds {n : ℕ} {α : ℝ} (hn_big : 1000000000 ≤ n)
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2) :
    let r : ℝ := 1 - 40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    let m : ℕ := max (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 3))) (Nat.floor (Real.sqrt ((n : ℝ) * α)))
    let μ : ℕ := n / m
    (3 / 4 < r ∧ 0 ≤ r ∧ r ≤ 1) ∧
    (100 ≤ m ∧ 0 < m ∧ 0 < μ ∧ m * μ ≤ n) ∧
    ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) ∧
      1 / (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (-(2 : ℝ) / 3) ∧
      α / (m : ℝ) ≤ 2 * Real.sqrt (α / (n : ℝ)) + (n : ℝ) ^ (-(2 : ℝ) / 3) ∧
      1 / (μ : ℝ) ≤ 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ)))) := by
  intro r m μ
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_big : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_nn hn_pos.le
  have hr_gt_34 : 3 / 4 < r := by
    have hlog_le : Real.log (n : ℝ) / (n : ℝ) ≤ 12 / 3200000 := by
      have h1 : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 6) :=
        (log_le_twelve_rpow hn).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity))
      have h2 : (3200000 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := by
        calc (3200000 : ℝ) = ((20 : ℝ) ^ (6 : ℝ)) ^ ((5 : ℝ) / 6) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
              have : (20 : ℝ) ^ (6 : ℝ) = 64000000 := by norm_num
              linarith
      have h3 : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hpos16 : 0 < (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn_pos _
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      calc Real.log (n : ℝ) * 3200000 ≤ (12 * (n : ℝ) ^ ((1 : ℝ) / 6)) * 3200000 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 12 * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((5 : ℝ) / 6)) := by nlinarith
        _ = 12 * (n : ℝ) := by rw [← h3]
    have hsq : (40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdiv_nn]; linarith
    have h40_lt : 40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) < 1 / 4 := by
      nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ) / (n : ℝ))]
    dsimp only [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by
    dsimp only [r]; linarith [Real.sqrt_nonneg (Real.log (n : ℝ) / (n : ℝ))]
  have hm100 : 100 ≤ m := by
    have h1000 : (1000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      calc (1000 : ℝ) = ((1000 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            have : (1000 : ℝ) ^ (3 : ℝ) = 1000000000 := by norm_num
            linarith
    exact le_trans (by omega : 100 ≤ 1000) (le_trans (Nat.le_floor h1000) (le_max_left _ _))
  have hm_le_n500 : m ≤ n / 500 := by
    have hm_leR : (m : ℝ) ≤ (n : ℝ) / 500 := by
      have h1 : (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤ (n : ℝ) / 500 := by
        refine (Nat.floor_le (Real.rpow_nonneg hn_pos.le _)).trans ?_
        have hcube : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) ≤ ((n : ℝ) / 500) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le, show (1 : ℝ) / 3 * 3 = 1 by ring, Real.rpow_one]
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
            le_div_iff₀ (by positivity)]
          have : (n : ℝ) ^ 2 ≥ 1000000000 ^ 2 := by nlinarith
          nlinarith [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
        exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg hn_pos.le _) (by positivity)
          (by norm_num : (0 : ℝ) < 3)).mp hcube
      have h2 : (Nat.floor (Real.sqrt ((n : ℝ) * α)) : ℝ) ≤ (n : ℝ) / 500 := by
        refine (Nat.floor_le (Real.sqrt_nonneg _)).trans ?_
        have hsq : Real.sqrt ((n : ℝ) * α) ^ 2 ≤ ((n : ℝ) / 500) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hn_pos.le hα0)]
          have hα2 : α < 2 := by linarith [Real.pi_lt_d2]
          nlinarith
        nlinarith [Real.sqrt_nonneg ((n : ℝ) * α)]
      dsimp only [m]; rw [Nat.cast_max]; exact max_le h1 h2
    have hmul : (m : ℝ) * 500 ≤ (n : ℝ) := by linarith
    have hmulN : m * 500 ≤ n := by exact_mod_cast hmul
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmulN
  have hm_pos : 0 < m := by omega
  have hμ500 : 500 ≤ μ := by
    dsimp only [μ]
    exact (Nat.le_div_iff_mul_le hm_pos).mpr (by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < 500)).mp hm_le_n500
      linarith)
  have hμ_pos : 0 < μ := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hμR : (0 : ℝ) < (μ : ℝ) := by positivity
  have hmμ_le_n : m * μ ≤ n := Nat.mul_div_le n m
  have hn_le_2mμ : n ≤ 2 * (m * μ) := by
    have hlt : n < m * (μ + 1) := Nat.lt_mul_div_succ n hm_pos
    have h1 : m * (μ + 1) = m * μ + m := by ring
    have h2 : m ≤ m * μ := Nat.le_mul_of_pos_right m hμ_pos
    linarith
  have hm_ge_n13 : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) - 1 < (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 3))]
    have h2 : (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_max_left _ _
    have h1000 : (1000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      calc (1000 : ℝ) = ((1000 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            have : (1000 : ℝ) ^ (3 : ℝ) = 1000000000 := by norm_num
            linarith
    linarith
  have hm_le_sum : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) + Real.sqrt ((n : ℝ) * α) := by
    dsimp only [m]; rw [Nat.cast_max]
    exact max_le ((Nat.floor_le (Real.rpow_nonneg hn_pos.le _)).trans (by
        linarith [Real.sqrt_nonneg ((n : ℝ) * α)]))
      ((Nat.floor_le (Real.sqrt_nonneg _)).trans (by
        linarith [Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 3)]))
  have hinv_m2 : 1 / (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hsq : (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) ^ 2 := by
      have h1 : ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_ge_n13 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hn_pos.le] at h1
      norm_num at h1; linarith
    rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le,
      div_le_iff₀ (by positivity)]
    have hinv : (n : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne'
    have hmul := mul_le_mul_of_nonneg_right hsq
      (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le ((2 : ℝ) / 3)))
    have hsimp : (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = 1 / 4 := by
      rw [mul_assoc, hinv, mul_one]
    linarith
  have hα_div_m : α / (m : ℝ) ≤ 2 * Real.sqrt (α / (n : ℝ)) + (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    by_cases hbig_α : 1 ≤ Real.sqrt ((n : ℝ) * α)
    · have hm_ge_sq : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * α) ≤ (m : ℝ) := by
        have h1 : Real.sqrt ((n : ℝ) * α) - 1 < (Nat.floor (Real.sqrt ((n : ℝ) * α)) : ℝ) := by
          linarith [Nat.lt_floor_add_one (Real.sqrt ((n : ℝ) * α))]
        have h2 : (Nat.floor (Real.sqrt ((n : ℝ) * α)) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast le_max_right _ _
        by_cases h2x : 2 ≤ Real.sqrt ((n : ℝ) * α)
        · linarith
        · have hfl1 : (1 : ℕ) ≤ Nat.floor (Real.sqrt ((n : ℝ) * α)) :=
            Nat.le_floor (by simpa using hbig_α)
          have hfl1R : (1 : ℝ) ≤ (Nat.floor (Real.sqrt ((n : ℝ) * α)) : ℝ) := by exact_mod_cast hfl1
          linarith
      have h1 : α / (m : ℝ) ≤ 2 * Real.sqrt (α / (n : ℝ)) := by
        rw [div_le_iff₀ hmR]
        have h2 : α = Real.sqrt (α / (n : ℝ)) * Real.sqrt ((n : ℝ) * α) := by
          rw [← Real.sqrt_mul (div_nonneg hα0 hn_pos.le),
            show α / (n : ℝ) * ((n : ℝ) * α) = α ^ 2 by field_simp [hn_pos.ne'],
            Real.sqrt_sq hα0]
        calc α = Real.sqrt (α / (n : ℝ)) * Real.sqrt ((n : ℝ) * α) := h2
          _ = 2 * Real.sqrt (α / (n : ℝ)) * ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * α)) := by ring
          _ ≤ 2 * Real.sqrt (α / (n : ℝ)) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hm_ge_sq (by positivity)
      linarith [Real.rpow_nonneg hn_pos.le (-(2 : ℝ) / 3)]
    · have hlt1 : Real.sqrt ((n : ℝ) * α) < 1 := not_le.mp hbig_α
      have hα_le : α ≤ 1 / (n : ℝ) := by
        have hsq : (n : ℝ) * α < 1 := by
          have h1 : Real.sqrt ((n : ℝ) * α) ^ 2 < 1 ^ 2 :=
            pow_lt_pow_left₀ hlt1 (Real.sqrt_nonneg _) (by norm_num)
          rw [Real.sq_sqrt (mul_nonneg hn_pos.le hα0)] at h1
          linarith
        rw [le_div_iff₀ hn_pos]; linarith
      have h1n_le : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h1 : α / (m : ℝ) ≤ α := div_le_self hα0 (by exact_mod_cast (by omega : 1 ≤ m))
      linarith [Real.sqrt_nonneg (α / (n : ℝ))]
  have hinv_μ : 1 / (μ : ℝ) ≤ 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ))) := by
    have hμ_ge : (n : ℝ) / (2 * (m : ℝ)) ≤ (μ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (n : ℝ) ≤ 2 * ((m : ℝ) * (μ : ℝ)) := by exact_mod_cast hn_le_2mμ
      linarith
    have h1 : 1 / (μ : ℝ) ≤ 2 * ((m : ℝ) / (n : ℝ)) := by
      have h1' : 1 / (μ : ℝ) ≤ 2 * (m : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hμR hn_pos]
        have := (div_le_iff₀ (by positivity)).mp hμ_ge
        linarith
      linarith [show 2 * (m : ℝ) / (n : ℝ) = 2 * ((m : ℝ) / (n : ℝ)) by ring]
    have h2 : (m : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ)) := by
      calc (m : ℝ) / (n : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 3) + Real.sqrt ((n : ℝ) * α)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hm_le_sum hn_pos.le
        _ = (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) + Real.sqrt ((n : ℝ) * α) / (n : ℝ) := add_div _ _ _
        _ = (n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ)) := by
            congr 1
            · rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
            · have hsq : Real.sqrt ((n : ℝ) * α) / Real.sqrt ((n : ℝ) ^ 2) =
                  Real.sqrt (((n : ℝ) * α) / (n : ℝ) ^ 2) :=
                (Real.sqrt_div (mul_nonneg hn_pos.le hα0) _).symm
              rw [Real.sqrt_sq hn_pos.le] at hsq
              rw [hsq]; congr 1; field_simp [hn_pos.ne']
    linarith
  exact ⟨⟨hr_gt_34, hr0, hr1⟩, ⟨hm100, hm_pos, hμ_pos, hmμ_le_n⟩,
    ⟨hm_ge_n13, hinv_m2, hα_div_m, hinv_μ⟩⟩

/-- Universal expected-area lower bound for `dConvexHull D` in `unitDisk`:
there exists a universal constant `C > 0` such that for every closed nonempty direction set `D`
with `directionDensity D ≤ π / 2` and every `n ≥ 1`,
`(1 - C * (n^{-2/3} + √(directionDensity D / n))) * π ≤ expectedDConvexHullArea D unitDisk n`. -/
theorem expectedDConvexHullArea_unitDisk_ge :
    ∃ C > (0 : ℝ), ∀ (D : Set Plane), IsDirectionSet D → IsClosed D → D.Nonempty →
      directionDensity D ≤ Real.pi / 2 → ∀ n : ℕ, 1 ≤ n →
        (1 - C * ((n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (directionDensity D / (n : ℝ)))) *
          Real.pi ≤ expectedDConvexHullArea D unitDisk n := by
  refine ⟨10000000, by positivity, fun D hD hclosed hDne hα n hn ↦ ?_⟩
  let α : ℝ := directionDensity D
  have hα0 : 0 ≤ α := directionDensity_nonneg D
  have hα_lt_pi : α < Real.pi := by linarith [Real.pi_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : IsProbabilityMeasure (iidUniformMeasure unitDisk n) :=
    isProbabilityMeasure_iidUniformMeasure volume_unitDisk_ne_zero volume_unitDisk_ne_top n
  -- Small `n < 10 ^ 9`: LHS is nonpositive while expected area is nonnegative
  by_cases hsmall : n < 1000000000
  · have harea_nn : 0 ≤ expectedDConvexHullArea D unitDisk n := by
      rw [expectedDConvexHullArea_eq]
      exact integral_nonneg fun _ ↦ measureReal_nonneg
    have hpow_ge : (1 : ℝ) / 1000000 ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      have hn_le : (n : ℝ) ≤ (1000 : ℝ) ^ (3 : ℕ) := by
        have : n ≤ 1000 ^ 3 := by omega
        exact_mod_cast this
      have h1 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 1000000 := by
        calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((1000 : ℝ) ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) := by
              refine Real.rpow_le_rpow hn_pos.le ?_ (by positivity)
              simpa [Real.rpow_natCast] using hn_le
          _ = (1000 : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
          _ = 1000000 := by norm_num
      rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le]
      exact ((one_div_le_one_div (by positivity) (Real.rpow_pos_of_pos hn_pos _)).mpr h1).trans
        (by rw [one_div])
    have hlhs_le : (1 - 10000000 * ((n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ)))) *
        Real.pi ≤ 0 := by
      have hsq_nn : 0 ≤ Real.sqrt (α / (n : ℝ)) := Real.sqrt_nonneg _
      nlinarith [Real.pi_pos]
    exact hlhs_le.trans harea_nn
  -- Main case: `n ≥ 10 ^ 9`
  have hn_big : 1000000000 ≤ n := not_lt.mp hsmall
  let r : ℝ := 1 - 40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  let m : ℕ := max (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 3))) (Nat.floor (Real.sqrt ((n : ℝ) * α)))
  let μ : ℕ := n / m
  have hparams : (3 / 4 < r ∧ 0 ≤ r ∧ r ≤ 1) ∧
      (100 ≤ m ∧ 0 < m ∧ 0 < μ ∧ m * μ ≤ n) ∧
      ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) ∧
        1 / (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (-(2 : ℝ) / 3) ∧
        α / (m : ℝ) ≤ 2 * Real.sqrt (α / (n : ℝ)) + (n : ℝ) ^ (-(2 : ℝ) / 3) ∧
        1 / (μ : ℝ) ≤ 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ)))) :=
    disk_tiling_params_bounds hn_big hα0 hα
  obtain ⟨⟨hr_gt_34, hr0, hr1⟩, ⟨hm100, hm_pos, hμ_pos, hmμ_le_n⟩,
      ⟨hm_ge_n13, hinv_m2, hα_div_m, hinv_μ⟩⟩ := hparams
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hμR : (0 : ℝ) < (μ : ℝ) := by positivity
  -- Concentric-ring sector tiling (`m` sectors × `μ` equal-area rings)
  let θ : Fin m → ℝ := fun j ↦ 2 * Real.pi * (j.1 : ℝ) / (m : ℝ)
  let sec : Fin m → Set Plane := fun j ↦ annularSector 0 0 1 (θ j) (2 * Real.pi / (m : ℝ))
  let tile : Fin m → Fin μ → Set Plane := fun j i ↦
    annularSector 0 (ringRadius μ (i.1 + 1)) (ringRadius μ i.1) (θ j) (2 * Real.pi / (m : ℝ))
  let band : Fin m → ℕ → Set Plane := fun j w ↦
    annularSector 0 (ringRadius μ w) 1 (θ j) (2 * Real.pi / (m : ℝ))
  let prevJ : Fin m → Fin m := fun j ↦ ⟨(j.1 + m - 1) % m, Nat.mod_lt _ hm_pos⟩
  let nextJ : Fin m → Fin m := fun j ↦ ⟨(j.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
  have hθ2 : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi :=
    div_le_self (by positivity) (by exact_mod_cast hm_pos)
  have htile_area : ∀ j i, volume.real (tile j i) = Real.pi / ((m : ℝ) * (μ : ℝ)) := fun j i ↦ by
    dsimp only [tile]
    rw [volume_real_annularSector 0 (ringRadius_nonneg _ _) (ringRadius_succ_le _ _)
      (by positivity) hθ2, ringRadius_sq hμ_pos i.2.le,
      ringRadius_sq hμ_pos (Nat.succ_le_of_lt i.2)]
    field_simp [hμR.ne', hmR.ne']; push_cast; ring
  have hband_sub : ∀ j w, band j w ⊆ unitDisk := fun j w p hp ↦ by
    rw [mem_unitDisk_iff]; rw [mem_annularSector_iff, dist_zero_right] at hp; exact hp.2.1
  have hband_area : ∀ j w, w ≤ μ → volume.real (unitDisk ∩ band j w) =
      (w : ℝ) * Real.pi / ((m : ℝ) * (μ : ℝ)) := fun j w hw ↦ by
    rw [Set.inter_eq_right.mpr (hband_sub j w)]
    dsimp only [band]
    have hr1' : ringRadius μ w ≤ 1 := by
      have : ringRadius μ w ^ 2 ≤ 1 ^ 2 := by
        rw [ringRadius_sq hμ_pos hw]; linarith [show (0 : ℝ) ≤ (w : ℝ) / (μ : ℝ) by positivity]
      nlinarith [ringRadius_nonneg μ w]
    rw [volume_real_annularSector 0 (ringRadius_nonneg _ _) hr1' (by positivity) hθ2,
      ringRadius_sq hμ_pos hw]
    field_simp [hμR.ne', hmR.ne']; ring
  have hband_prev : ∀ j w, band (prevJ j) w =
      annularSector 0 (ringRadius μ w) 1 (θ j - 2 * Real.pi / (m : ℝ)) (2 * Real.pi / (m : ℝ)) := by
    intro j w; ext p; simp only [band, mem_annularSector_iff, θ, prevJ]
    have hunit : unitDir (2 * Real.pi * (((j.1 + m - 1) % m : ℕ) : ℝ) / (m : ℝ)) =
        unitDir (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - 2 * Real.pi / (m : ℝ)) := by
      by_cases hj0 : j.1 = 0
      · have hmod : (j.1 + m - 1) % m = m - 1 := by
          rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod, hj0]
        have hsub : 2 * Real.pi * (((m - 1 : ℕ) : ℝ)) / (m : ℝ) =
            (2 * Real.pi * (0 : ℝ) / (m : ℝ) - 2 * Real.pi / (m : ℝ)) + 2 * Real.pi := by
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos]; simp
          rw [hm1]; field_simp [hmR.ne']; ring
        rw [hsub, unitDir_add_two_pi]; simp
      · have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
        have hmod : (j.1 + m - 1) % m = j.1 - 1 := by
          have h1 : j.1 + m - 1 = (j.1 - 1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1
        have hj1 : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by rw [Nat.cast_sub hjpos]; simp
        rw [hj1]; field_simp [hmR.ne']
    rw [hunit]
  have hband_next : ∀ j w, band (nextJ j) w =
      annularSector 0 (ringRadius μ w) 1 (θ j + 2 * Real.pi / (m : ℝ)) (2 * Real.pi / (m : ℝ)) := by
    intro j w; ext p; simp only [band, mem_annularSector_iff, θ, nextJ]
    have hunit : unitDir (2 * Real.pi * (((j.1 + 1) % m : ℕ) : ℝ) / (m : ℝ)) =
        unitDir (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ)) := by
      by_cases hj : j.1 + 1 = m
      · have hmod : (j.1 + 1) % m = 0 := by rw [hj, Nat.mod_self]
        rw [hmod]
        have hadd : 2 * Real.pi * (j.1 : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ) =
            2 * Real.pi * (0 : ℝ) / (m : ℝ) + 2 * Real.pi := by
          have hjm : (j.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hj
          rw [← add_div, show 2 * Real.pi * (j.1 : ℝ) + 2 * Real.pi =
              2 * Real.pi * ((j.1 : ℝ) + 1) by ring, hjm, mul_div_cancel_right₀ _ hmR.ne']
          ring
        rw [hadd, unitDir_add_two_pi]; simp
      · have hmod : (j.1 + 1) % m = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; congr 1; push_cast; field_simp [hmR.ne']
    rw [hunit]
  -- Apply Lemma 3.11 (`exists_badEvent_big_disk`) and Lemma 3.13 (`unsafeSet_covered_by_caps`)
  obtain ⟨Ebig, hEbig_meas, hEbig_prob, hEbig_good⟩ := exists_badEvent_big_disk hD hα hn
  obtain ⟨caps, hcaps_card, hcaps_cov, hcaps_bd⟩ := unsafeSet_covered_by_caps hD hα hr0 hr1
  classical
  let U : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
    ∃ c ∈ caps, (sec (prevJ j) ∩ c.toSet).Nonempty ∨ (sec (nextJ j) ∩ c.toSet).Nonempty
  have hU_card : (U.card : ℝ) ≤ 16 * ((m : ℝ) * (2 * Real.sqrt (1 - r ^ 2)) + 6) := by
    let hitCap : DiskCap → Finset (Fin m) := fun c ↦
      Finset.univ.filter fun k : Fin m ↦ (sec k ∩ c.toSet).Nonempty
    have hU_sub : U ⊆ caps.biUnion fun c ↦
        (hitCap c).image nextJ ∪ (hitCap c).image prevJ := by
      intro j hj
      obtain ⟨c, hc, hor⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
      rcases hor with hL | hR
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨prevJ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩, ?_⟩)
        ext; dsimp only [nextJ, prevJ]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j.1 + m - 1 + 1 = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨nextJ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, ?_⟩)
        ext; dsimp only [nextJ, prevJ]
        by_cases h0 : (j.1 + 1) % m = 0
        · have hj_eq : j.1 = m - 1 := by
            rcases eq_or_lt_of_le (show j.1 + 1 ≤ m from j.2) with heq | hlt'
            · omega
            · rw [Nat.mod_eq_of_lt hlt'] at h0; omega
          rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), hj_eq]
        · have hlt' : j.1 + 1 < m := by
            by_contra hge
            have : j.1 + 1 = m := by omega
            rw [this, Nat.mod_self] at h0; exact h0 rfl
          rw [Nat.mod_eq_of_lt hlt', show j.1 + 1 + m - 1 = j.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hcard_one : ∀ c ∈ caps,
        (((hitCap c).image nextJ ∪ (hitCap c).image prevJ).card : ℝ) ≤
          (m : ℝ) * (2 * Real.sqrt (1 - r ^ 2)) + 6 := by
      intro c hc
      have h1 : (((hitCap c).image nextJ ∪ (hitCap c).image prevJ).card : ℝ) ≤
          2 * ((hitCap c).card : ℝ) := by
        have hnat : ((hitCap c).image nextJ ∪ (hitCap c).image prevJ).card ≤
            (hitCap c).card + (hitCap c).card :=
          (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
        have hR' : (((hitCap c).image nextJ ∪ (hitCap c).image prevJ).card : ℝ) ≤
            ((hitCap c).card : ℝ) + ((hitCap c).card : ℝ) := by exact_mod_cast hnat
        linarith
      have hch_lt1 : c.height < 1 := by linarith [(hcaps_bd c hc).1]
      have h2 := card_sectors_inter_cap_le hm_pos c hch_lt1
      have h3 : c.baseLength ≤ 4 * Real.sqrt (1 - r ^ 2) := (hcaps_bd c hc).2
      have h4 : (m : ℝ) * c.baseLength / 4 ≤ (m : ℝ) * Real.sqrt (1 - r ^ 2) := by
        have hm4 := mul_le_mul_of_nonneg_left h3 hmR.le
        linarith
      linarith
    calc (U.card : ℝ) ≤ ((caps.biUnion fun c ↦
            (hitCap c).image nextJ ∪ (hitCap c).image prevJ).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hU_sub
      _ ≤ ∑ c ∈ caps, (((hitCap c).image nextJ ∪ (hitCap c).image prevJ).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ caps, ((m : ℝ) * (2 * Real.sqrt (1 - r ^ 2)) + 6) :=
          Finset.sum_le_sum hcard_one
      _ = (caps.card : ℝ) * ((m : ℝ) * (2 * Real.sqrt (1 - r ^ 2)) + 6) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 16 * ((m : ℝ) * (2 * Real.sqrt (1 - r ^ 2)) + 6) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcaps_card) (by positivity)
  -- Per-tile bad events `E j i` separating unsafe (`j ∈ U`) and safe (`j ∉ U`) sectors
  let Δ : ℕ := Nat.ceil (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ)) + 1
  let E : Fin m → Fin μ → Set (Fin n → Plane) := fun j i ↦
    if j ∈ U then
      if r < ringRadius μ i.1 then Set.univ else ∅
    else if Δ + 1 ≤ i.1 then
      {ω | Set.range ω ∩ band (prevJ j) (i.1 - Δ) = ∅} ∪
      {ω | Set.range ω ∩ band (nextJ j) (i.1 - Δ) = ∅}
    else Set.univ
  have hE_meas : ∀ j i, MeasurableSet (E j i) := fun j i ↦ by
    dsimp only [E]
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · refine MeasurableSet.union ?_ ?_
      · have heq : {ω : Fin n → Plane | Set.range ω ∩ band (prevJ j) (i.1 - Δ) = ∅} =
            Set.univ.pi (fun _ : Fin n ↦ (band (prevJ j) (i.1 - Δ))ᶜ) := by
          ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
        rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ (measurableSet_annularSector _ _ _ _ _).compl
      · have heq : {ω : Fin n → Plane | Set.range ω ∩ band (nextJ j) (i.1 - Δ) = ∅} =
            Set.univ.pi (fun _ : Fin n ↦ (band (nextJ j) (i.1 - Δ))ᶜ) := by
          ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
        rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ (measurableSet_annularSector _ _ _ _ _).compl
    · exact MeasurableSet.univ
  -- Pointwise missing-area upper bound
  have hmiss_pt : ∀ ω : Fin n → Plane, Set.range ω ⊆ unitDisk →
      Real.pi - volume.real (dConvexHull D (Set.range ω)) ≤
        Real.pi * Set.indicator Ebig (fun _ ↦ (1 : ℝ)) ω +
          ∑ j : Fin m, ∑ i : Fin μ,
            (Real.pi / ((m : ℝ) * (μ : ℝ))) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω := by
    intro ω hω
    by_cases hbig : ω ∈ Ebig
    · have hsum_nn : 0 ≤ ∑ j : Fin m, ∑ i : Fin μ,
          (Real.pi / ((m : ℝ) * (μ : ℝ))) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [Set.indicator_of_mem hbig, mul_one]
      linarith [measureReal_nonneg (μ := volume) (s := dConvexHull D (Set.range ω))]
    · rw [Set.indicator_of_notMem hbig, mul_zero, zero_add]
      have hdisk_sub : disk r ⊆ dConvexHull D (Set.range ω) :=
        (hEbig_good ω hbig).trans interior_subset
      have hcov : unitDisk \ dConvexHull D (Set.range ω) ⊆
          ⋃ j : Fin m, ⋃ i : Fin μ, if ω ∈ E j i then tile j i else ∅ := by
        intro x ⟨hxD, hxC⟩
        have hxtile := unitDisk_subset_iUnion_tiles hm_pos hμ_pos hxD
        simp only [mem_iUnion] at hxtile ⊢
        obtain ⟨j, i, hxji⟩ := hxtile
        refine ⟨j, i, ?_⟩
        by_cases hωE : ω ∈ E j i
        · simp only [hωE, ↓reduceIte]; exact hxji
        · exfalso; apply hxC
          dsimp only [E] at hωE
          by_cases hjU : j ∈ U
          · simp only [hjU, ↓reduceIte] at hωE
            have hr_le : ringRadius μ i.1 ≤ r := by
              by_contra hlt; simp [not_le.mp hlt] at hωE
            apply hdisk_sub
            rw [mem_disk_iff]
            rw [mem_annularSector_iff, dist_zero_right] at hxji
            exact hxji.2.1.trans hr_le
          · simp only [hjU, ↓reduceIte] at hωE
            have hi_ge : Δ + 1 ≤ i.1 := by by_contra hlt; simp [hlt] at hωE
            simp only [hi_ge, ↓reduceIte, mem_union, mem_ofPred_eq, not_or] at hωE
            obtain ⟨p', hp'S, hp'B⟩ := Set.nonempty_iff_ne_empty.mpr hωE.1
            obtain ⟨q', hq'S, hq'B⟩ := Set.nonempty_iff_ne_empty.mpr hωE.2
            -- Both `p'` and `q'` are safe relative to `disk r` because `j ∉ U`
            have hsafe_p : IsSafePoint D r p' := by
              by_contra huns
              have hp'D : p' ∈ unitDisk := hband_sub _ _ hp'B
              obtain ⟨c, hc, hp'c⟩ :=
                mem_iUnion₂.mp (hcaps_cov (mem_unsafeSet_iff.mpr ⟨hp'D, huns⟩))
              have hp'_sec : p' ∈ sec (prevJ j) := by
                rw [mem_annularSector_iff] at hp'B ⊢
                exact ⟨dist_nonneg, hp'B.2.1, hp'B.2.2⟩
              exact hjU (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, c, hc, Or.inl ⟨p', hp'_sec, hp'c⟩⟩)
            have hsafe_q : IsSafePoint D r q' := by
              by_contra huns
              have hq'D : q' ∈ unitDisk := hband_sub _ _ hq'B
              obtain ⟨c, hc, hq'c⟩ :=
                mem_iUnion₂.mp (hcaps_cov (mem_unsafeSet_iff.mpr ⟨hq'D, huns⟩))
              have hq'_sec : q' ∈ sec (nextJ j) := by
                rw [mem_annularSector_iff] at hq'B ⊢
                exact ⟨dist_nonneg, hq'B.2.1, hq'B.2.2⟩
              exact hjU (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, c, hc, Or.inr ⟨q', hq'_sec, hq'c⟩⟩)
            have hp_seg : segment ℝ (0 : Plane) p' ⊆ dConvexHull D (Set.range ω) := by
              calc segment ℝ (0 : Plane) p'
                  ⊆ dConvexHull D (disk r ∪ {p'}) := (isSafePoint_iff.mp hsafe_p).2
                _ ⊆ dConvexHull D (dConvexHull D (Set.range ω)) :=
                    dConvexHull_mono D (Set.union_subset hdisk_sub
                      (singleton_subset_iff.mpr (subset_dConvexHull D _ hp'S)))
                _ = dConvexHull D (Set.range ω) := dConvexHull_idem D _
            have hq_seg : segment ℝ (0 : Plane) q' ⊆ dConvexHull D (Set.range ω) := by
              calc segment ℝ (0 : Plane) q'
                  ⊆ dConvexHull D (disk r ∪ {q'}) := (isSafePoint_iff.mp hsafe_q).2
                _ ⊆ dConvexHull D (dConvexHull D (Set.range ω)) :=
                    dConvexHull_mono D (Set.union_subset hdisk_sub
                      (singleton_subset_iff.mpr (subset_dConvexHull D _ hq'S)))
                _ = dConvexHull D (Set.range ω) := dConvexHull_idem D _
            let w : ℕ := i.1 - Δ
            obtain ⟨hRw_pos, hrad_lt⟩ := ringRadius_safe_lt hm100 hμ_pos hα0 hα i.2 hi_ge rfl
            rw [hband_prev] at hp'B
            rw [hband_next] at hq'B
            have hx_sec : x ∈ annularSector 0 0 1 (θ j) (2 * Real.pi / (m : ℝ)) := by
              rw [mem_annularSector_iff] at hxji ⊢
              exact ⟨dist_nonneg, by rw [dist_zero_right]; exact mem_unitDisk_iff.mp hxD, hxji.2.2⟩
            have hx_rad : ‖x‖ < ringRadius μ w * Real.cos (3 * Real.pi / (m : ℝ)) *
                (1 - 6 * Real.pi * α / (m : ℝ)) := by
              rw [mem_annularSector_iff, dist_zero_right] at hxji
              exact hxji.2.1.trans_lt hrad_lt
            exact mem_dConvexHull_sector_safe hD hα hm100 hRw_pos hp'B hq'B hp_seg hq_seg
              hx_sec hx_rad
      have hK_sub : dConvexHull D (Set.range ω) ⊆ unitDisk := by
        have hDsub : D ⊆ allDirections := fun v hv ↦
          mem_allDirections_iff.mpr (norm_eq_one_of_mem_directionSet hD hv)
        have h1 := dConvexHull_mono_directions hD isDirectionSet_allDirections hclosed hDne hDsub
          (Set.range ω)
        rw [dConvexHull_allDirections_eq_closure_convexHull,
          (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range ω)).isClosed.closure_eq] at h1
        exact h1.trans (convexHull_min hω convex_unitDisk)
      have hK_meas : MeasurableSet (dConvexHull D (Set.range ω)) :=
        (isClosed_dConvexHull hD hα_lt_pi (Set.range ω)).measurableSet
      have hdiff_vol : Real.pi - volume.real (dConvexHull D (Set.range ω)) =
          volume.real (unitDisk \ dConvexHull D (Set.range ω)) := by
        rw [← volume_real_unitDisk]
        exact (measureReal_sdiff (μ := volume) hK_sub hK_meas volume_unitDisk_ne_top).symm
      rw [hdiff_vol]
      calc volume.real (unitDisk \ dConvexHull D (Set.range ω))
          ≤ volume.real (⋃ j : Fin m, ⋃ i : Fin μ, if ω ∈ E j i then tile j i else ∅) :=
            measureReal_mono hcov (by
              refine ne_top_of_le_ne_top volume_unitDisk_ne_top (measure_mono ?_)
              intro y hy; simp only [mem_iUnion] at hy
              obtain ⟨j, i, hy'⟩ := hy
              split_ifs at hy' with hωE
              · rw [mem_unitDisk_iff]; rw [mem_annularSector_iff, dist_zero_right] at hy'
                have hr1' : ringRadius μ i.1 ≤ 1 := by
                  have hsq1 : ringRadius μ i.1 ^ 2 ≤ 1 := by
                    rw [ringRadius_sq hμ_pos i.2.le]
                    linarith [show (0 : ℝ) ≤ (i.1 : ℝ) / (μ : ℝ) by positivity]
                  by_contra hgt
                  have := pow_lt_pow_left₀ (not_le.mp hgt) zero_le_one (by norm_num : 2 ≠ 0)
                  linarith
                exact hy'.2.1.trans hr1'
              · exact False.elim hy')
        _ ≤ ∑ j : Fin m, volume.real (⋃ i : Fin μ, if ω ∈ E j i then tile j i else ∅) :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ j : Fin m, ∑ i : Fin μ, volume.real (if ω ∈ E j i then tile j i else ∅) :=
            Finset.sum_le_sum fun j _ ↦ measureReal_iUnion_fintype_le _
        _ = ∑ j : Fin m, ∑ i : Fin μ,
              (Real.pi / ((m : ℝ) * (μ : ℝ))) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with h
            · rw [Set.indicator_of_mem h, mul_one, htile_area j i]
            · rw [Set.indicator_of_notMem h, mul_zero, measureReal_empty]
  -- Integrate the pointwise bound
  have hint_area := integrable_volume_real_dConvexHull hD hclosed hDne hα_lt_pi convex_unitDisk
    measurableSet_unitDisk volume_unitDisk_ne_zero volume_unitDisk_ne_top n
  have hint_lhs : Integrable (fun ω : Fin n → Plane ↦
      Real.pi - volume.real (dConvexHull D (Set.range ω))) (iidUniformMeasure unitDisk n) :=
    (integrable_const Real.pi).sub hint_area
  have hint_Ebig : Integrable (fun ω : Fin n → Plane ↦
      Real.pi * Set.indicator Ebig (fun _ ↦ (1 : ℝ)) ω) (iidUniformMeasure unitDisk n) :=
    (Integrable.indicator (integrable_const (1 : ℝ)) hEbig_meas).const_mul Real.pi
  have hint_E : ∀ j i, Integrable (fun ω : Fin n → Plane ↦
      (Real.pi / ((m : ℝ) * (μ : ℝ))) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure unitDisk n) := fun j i ↦
    (Integrable.indicator (integrable_const (1 : ℝ)) (hE_meas j i)).const_mul _
  have hint_rhs : Integrable (fun ω : Fin n → Plane ↦
      Real.pi * Set.indicator Ebig (fun _ ↦ (1 : ℝ)) ω +
        ∑ j : Fin m, ∑ i : Fin μ,
          (Real.pi / ((m : ℝ) * (μ : ℝ))) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure unitDisk n) :=
    hint_Ebig.add (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_E j i)
  have hint_le : Real.pi - expectedDConvexHullArea D unitDisk n ≤
      Real.pi * (iidUniformMeasure unitDisk n).real Ebig +
        ∑ j : Fin m, ∑ i : Fin μ,
          (Real.pi / ((m : ℝ) * (μ : ℝ))) * (iidUniformMeasure unitDisk n).real (E j i) := by
    have h1 := integral_mono_ae hint_lhs hint_rhs
      ((ae_range_subset_iidUniformMeasure measurableSet_unitDisk volume_unitDisk_ne_zero
        volume_unitDisk_ne_top n).mono hmiss_pt)
    rw [integral_sub (integrable_const Real.pi) hint_area, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, ← expectedDConvexHullArea_eq,
      integral_add hint_Ebig (integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun i _ ↦ hint_E j i),
      integral_const_mul, integral_indicator_const (1 : ℝ) hEbig_meas, smul_eq_mul, mul_one,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_E j i] at h1
    have hsum_eq : ∑ j : Fin m, ∫ ω, ∑ i : Fin μ,
        (Real.pi / ((m : ℝ) * (μ : ℝ))) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω
        ∂(iidUniformMeasure unitDisk n) =
        ∑ j : Fin m, ∑ i : Fin μ,
          (Real.pi / ((m : ℝ) * (μ : ℝ))) * (iidUniformMeasure unitDisk n).real (E j i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun i _ ↦ hint_E j i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hE_meas j i), smul_eq_mul, mul_one]
    rwa [hsum_eq] at h1
  -- Bound safe sectors (`j ∉ U`) and unsafe sectors (`j ∈ U`) separately
  have hsafe_sum : ∀ j : Fin m, j ∉ U →
      ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i) ≤
        90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5 := by
    intro j hjU
    have hterm : ∀ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i) ≤
        if Δ + 1 ≤ i.1 then 2 * Real.exp (-((i.1 - Δ : ℕ) : ℝ)) else 1 := by
      intro i
      dsimp only [E]
      simp only [hjU, ↓reduceIte]
      split_ifs with hi
      · have hw_le : i.1 - Δ ≤ μ := by omega
        have hprob_b : ∀ k : Fin m,
            (iidUniformMeasure unitDisk n).real {ω | Set.range ω ∩ band k (i.1 - Δ) = ∅} ≤
              Real.exp (-((i.1 - Δ : ℕ) : ℝ)) := fun k ↦ by
          rw [iidUniformMeasure_disjoint_range measurableSet_unitDisk
            (measurableSet_annularSector _ _ _ _ _) volume_unitDisk_ne_zero
            volume_unitDisk_ne_top n, hband_area k _ hw_le, volume_real_unitDisk]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hsimp : ((i.1 - Δ : ℕ) : ℝ) * Real.pi / ((m : ℝ) * (μ : ℝ)) / Real.pi =
              ((i.1 - Δ : ℕ) : ℝ) / ((m : ℝ) * (μ : ℝ)) := by field_simp [hpi]
          rw [hsimp]
          have hle1 : ((i.1 - Δ : ℕ) : ℝ) / ((m : ℝ) * (μ : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have h1 : (i.1 - Δ : ℕ) ≤ m * μ := le_trans hw_le (Nat.le_mul_of_pos_left μ hm_pos)
            exact_mod_cast h1
          have h1 := one_sub_pow_le_exp_neg hle1 n
          refine h1.trans (Real.exp_le_exp.mpr ?_)
          have hmμR : (m : ℝ) * (μ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmμ_le_n
          have hdiv_ge : 1 ≤ (n : ℝ) / ((m : ℝ) * (μ : ℝ)) := (one_le_div (by positivity)).mpr hmμR
          have hmul_eq : -((n : ℝ) * (((i.1 - Δ : ℕ) : ℝ) / ((m : ℝ) * (μ : ℝ)))) =
              -((n : ℝ) / ((m : ℝ) * (μ : ℝ)) * ((i.1 - Δ : ℕ) : ℝ)) := by ring
          rw [neg_mul, hmul_eq]
          have hge := mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg (α := ℝ) (i.1 - Δ))
          linarith
        calc (iidUniformMeasure unitDisk n).real
              ({ω | Set.range ω ∩ band (prevJ j) (i.1 - Δ) = ∅} ∪
               {ω | Set.range ω ∩ band (nextJ j) (i.1 - Δ) = ∅})
            ≤ (iidUniformMeasure unitDisk n).real
                {ω | Set.range ω ∩ band (prevJ j) (i.1 - Δ) = ∅} +
              (iidUniformMeasure unitDisk n).real
                {ω | Set.range ω ∩ band (nextJ j) (i.1 - Δ) = ∅} :=
              measureReal_union_le _ _
          _ ≤ Real.exp (-((i.1 - Δ : ℕ) : ℝ)) + Real.exp (-((i.1 - Δ : ℕ) : ℝ)) :=
              add_le_add (hprob_b _) (hprob_b _)
          _ = 2 * Real.exp (-((i.1 - Δ : ℕ) : ℝ)) := by ring
      · rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hsplit := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hfin_eq : ∑ i : Fin μ, (if Δ + 1 ≤ i.1 then 2 * Real.exp (-((i.1 - Δ : ℕ) : ℝ)) else 1) =
        ∑ k ∈ Finset.range μ, (if Δ + 1 ≤ k then 2 * Real.exp (-((k - Δ : ℕ) : ℝ)) else 1) :=
      Fin.sum_univ_eq_sum_range
        (fun k ↦ if Δ + 1 ≤ k then 2 * Real.exp (-((k - Δ : ℕ) : ℝ)) else 1) μ
    rw [hfin_eq] at hsplit
    have hle_two : ∑ k ∈ Finset.range μ,
        (if Δ + 1 ≤ k then 2 * Real.exp (-((k - Δ : ℕ) : ℝ)) else 1) ≤
        ((Δ + 1 : ℕ) : ℝ) + 2 := sum_ite_exp_neg_le μ Δ
    have hΔ_le : ((Δ + 1 : ℕ) : ℝ) ≤
        90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 3 := by
      dsimp only [Δ]; push_cast
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 90 * (μ : ℝ) / (m : ℝ) ^ 2 +
        40 * α * (μ : ℝ) / (m : ℝ) by positivity)
      linarith
    linarith
  have hunsafe_sum : ∀ j : Fin m, j ∈ U →
      ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i) ≤
        (μ : ℝ) * (1 - r ^ 2) + 1 := by
    intro j hjU
    let F : Finset (Fin μ) := Finset.univ.filter fun i : Fin μ ↦ r < ringRadius μ i.1
    have hsum_eq : ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i) = (F.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [E]; simp only [hjU, ↓reduceIte]
      split_ifs
      · rw [measureReal_def, measure_univ, ENNReal.toReal_one]; simp
      · rw [measureReal_empty]
    rw [hsum_eq]
    have hsub : F.image Fin.val ⊆ Finset.range (Nat.floor ((μ : ℝ) * (1 - r ^ 2)) + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hiF, rfl⟩
      have hlt : r < ringRadius μ i.1 := (Finset.mem_filter.mp hiF).2
      have hsq : r ^ 2 < 1 - (i.1 : ℝ) / (μ : ℝ) := by
        rw [← ringRadius_sq hμ_pos i.2.le]
        exact pow_lt_pow_left₀ hlt hr0 (by norm_num)
      have hi_lt : (i.1 : ℝ) < (μ : ℝ) * (1 - r ^ 2) := by
        have : (i.1 : ℝ) / (μ : ℝ) < 1 - r ^ 2 := by linarith
        exact ((div_lt_iff₀ hμR).mp this).trans_eq (mul_comm _ _)
      have hi_lt_fl : (i.1 : ℝ) < ((Nat.floor ((μ : ℝ) * (1 - r ^ 2)) + 1 : ℕ) : ℝ) := by
        push_cast; exact hi_lt.trans (Nat.lt_floor_add_one _)
      exact Finset.mem_range.mpr (by exact_mod_cast hi_lt_fl)
    have hcard_le : F.card ≤ Nat.floor ((μ : ℝ) * (1 - r ^ 2)) + 1 := by
      rw [← Finset.card_image_of_injective F Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcardR : (F.card : ℝ) ≤ (Nat.floor ((μ : ℝ) * (1 - r ^ 2)) : ℝ) + 1 := by
      exact_mod_cast hcard_le
    have hfl_le : (Nat.floor ((μ : ℝ) * (1 - r ^ 2)) : ℝ) ≤ (μ : ℝ) * (1 - r ^ 2) :=
      Nat.floor_le (mul_nonneg hμR.le (by have := pow_le_pow_left₀ hr0 hr1 2; linarith))
    linarith
  -- Combine safe, unsafe, and `Ebig` bounds
  have hU_term1 : (U.card : ℝ) / (m : ℝ) * (1 - r ^ 2) ≤ 400000 * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
    unsafe_sector_area_term_le hn hm_pos hr0 hr1 rfl hm_ge_n13 hU_card
  have hEbig_le : (iidUniformMeasure unitDisk n).real Ebig ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    refine hEbig_prob.trans ?_
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hdouble_sum : ∑ j : Fin m, ∑ i : Fin μ,
      (Real.pi / ((m : ℝ) * (μ : ℝ))) * (iidUniformMeasure unitDisk n).real (E j i) ≤
      Real.pi * (500000 * ((n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ)))) := by
    have hfactor : ∑ j : Fin m, ∑ i : Fin μ,
        (Real.pi / ((m : ℝ) * (μ : ℝ))) * (iidUniformMeasure unitDisk n).real (E j i) =
        (Real.pi / ((m : ℝ) * (μ : ℝ))) *
          ∑ j : Fin m, ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfactor]
    have hinner_sum : ∑ j : Fin m, ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i) ≤
        (m : ℝ) * (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5) +
          (U.card : ℝ) * ((μ : ℝ) * (1 - r ^ 2) + 1) := by
      have hle_j : ∀ j : Fin m, ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i) ≤
          (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5) +
            (if j ∈ U then (μ : ℝ) * (1 - r ^ 2) + 1 else 0) := fun j ↦ by
        split_ifs with hjU
        · linarith [hunsafe_sum j hjU, show (0 : ℝ) ≤ 90 * (μ : ℝ) / (m : ℝ) ^ 2 +
            40 * α * (μ : ℝ) / (m : ℝ) + 5 by positivity]
        · linarith [hsafe_sum j hjU]
      calc ∑ j : Fin m, ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i)
          ≤ ∑ j : Fin m, ((90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5) +
              (if j ∈ U then (μ : ℝ) * (1 - r ^ 2) + 1 else 0)) :=
            Finset.sum_le_sum fun j _ ↦ hle_j j
        _ = (m : ℝ) * (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5) +
              (U.card : ℝ) * ((μ : ℝ) * (1 - r ^ 2) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
    have hdiv_le : ((m : ℝ) * (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5) +
          (U.card : ℝ) * ((μ : ℝ) * (1 - r ^ 2) + 1)) / ((m : ℝ) * (μ : ℝ)) ≤
        500000 * ((n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ))) := by
      have hU_le_m : (U.card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ U).trans (by simp)
      have heq : ((m : ℝ) * (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5) +
            (U.card : ℝ) * ((μ : ℝ) * (1 - r ^ 2) + 1)) / ((m : ℝ) * (μ : ℝ)) =
          90 * (1 / (m : ℝ) ^ 2) + 40 * (α / (m : ℝ)) + 5 * (1 / (μ : ℝ)) +
            (U.card : ℝ) / (m : ℝ) * (1 - r ^ 2) + ((U.card : ℝ) / (m : ℝ)) * (1 / (μ : ℝ)) := by
        field_simp [hmR.ne', hμR.ne']; ring
      rw [heq]
      have hU_div_le : (U.card : ℝ) / (m : ℝ) * (1 / (μ : ℝ)) ≤ 1 / (μ : ℝ) :=
        mul_le_of_le_one_left (by positivity) ((div_le_one hmR).mpr hU_le_m)
      have hnn1 : 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg hn_pos.le _
      have hnn2 : 0 ≤ Real.sqrt (α / (n : ℝ)) := Real.sqrt_nonneg _
      linarith
    calc (Real.pi / ((m : ℝ) * (μ : ℝ))) *
          ∑ j : Fin m, ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i)
        ≤ (Real.pi / ((m : ℝ) * (μ : ℝ))) *
            ((m : ℝ) * (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5) +
              (U.card : ℝ) * ((μ : ℝ) * (1 - r ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hinner_sum (by positivity)
      _ = Real.pi * (((m : ℝ) * (90 * (μ : ℝ) / (m : ℝ) ^ 2 + 40 * α * (μ : ℝ) / (m : ℝ) + 5) +
              (U.card : ℝ) * ((μ : ℝ) * (1 - r ^ 2) + 1)) / ((m : ℝ) * (μ : ℝ))) := by ring
      _ ≤ Real.pi * (500000 * ((n : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hdiv_le Real.pi_pos.le
  have hEbig_pi : Real.pi * (iidUniformMeasure unitDisk n).real Ebig ≤
      Real.pi * (n : ℝ) ^ (-(2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hEbig_le Real.pi_pos.le
  have hnn1 : 0 ≤ Real.pi * (n : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
  have hnn2 : 0 ≤ Real.pi * Real.sqrt (α / (n : ℝ)) := by positivity
  linarith

/-- **Theorem 3.14** (`theorem:area:x`, `main.tex:1083-1091`):
For every closed nonempty direction set `D` with `directionDensity D ≤ π / 2`, the expected number
of vertices of `dConvexHull D N` for `n ≥ 1` points chosen uniformly and independently from
`unitDisk` is `O(n^{1/3} + √(n · directionDensity D))`, with a universal constant independent of
`D` and `n`. -/
theorem theorem_area_x :
    ∃ C > (0 : ℝ), ∀ (D : Set Plane), IsDirectionSet D → IsClosed D → D.Nonempty →
      directionDensity D ≤ Real.pi / 2 → ∀ n : ℕ, 1 ≤ n →
        expectedDConvexHullVertices D unitDisk n ≤
          C * ((n : ℝ) ^ ((1 : ℝ) / 3) + Real.sqrt ((n : ℝ) * directionDensity D)) := by
  obtain ⟨CA, hCA_pos, hCA⟩ := expectedDConvexHullArea_unitDisk_ge
  refine ⟨max 5 (15 * CA), by positivity, fun D hD hclosed hDne hα n hn ↦ ?_⟩
  let α : ℝ := directionDensity D
  have hα0 : 0 ≤ α := directionDensity_nonneg D
  let f : ℕ → ℝ := fun k ↦
    if k = 0 then 1 else CA * ((k : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (k : ℝ)))
  have hf_area : ∀ k : ℕ, (1 - f k) * volume.real unitDisk ≤
      expectedDConvexHullArea D unitDisk k := by
    intro k
    rw [volume_real_unitDisk]
    by_cases hk : k = 0
    · simp only [f, hk, ↓reduceIte, sub_self, zero_mul]
      rw [expectedDConvexHullArea_eq]
      exact integral_nonneg fun _ ↦ measureReal_nonneg
    · simp only [f, hk, ↓reduceIte]
      exact hCA D hD hclosed hDne hα k (Nat.pos_of_ne_zero hk)
  have h39 := lemma_area_to_vertices_ext hD hclosed hDne convex_unitDisk isBounded_unitDisk
    measurableSet_unitDisk (pos_iff_ne_zero.mpr volume_unitDisk_ne_zero) hf_area n
  by_cases hn1 : n = 1
  · rw [hn1] at h39 ⊢
    simp only [f, show (1 : ℕ) / 2 = 0 by rfl, ↓reduceIte, Nat.cast_one, Real.one_rpow,
      one_mul, mul_one] at h39 ⊢
    have hsq_nn : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
    have hmax : (5 : ℝ) ≤ max 5 (15 * CA) := le_max_left _ _
    nlinarith
  have hn2 : 2 ≤ n := by omega
  let k : ℕ := n / 2
  have hk_pos : 0 < k := by dsimp only [k]; omega
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_le_3k : (n : ℝ) ≤ 3 * (k : ℝ) := by
    have : n ≤ 3 * k := by dsimp only [k]; omega
    exact_mod_cast this
  have hfk_eq : f (n / 2) = CA * ((k : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (k : ℝ))) := by
    dsimp only [f, k]
    split_ifs with h0
    · omega
    · rfl
  rw [hfk_eq] at h39
  have hterm1 : (n : ℝ) * (k : ℝ) ^ (-(2 : ℝ) / 3) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (k : ℝ) ^ (-(2 : ℝ) / 3) ≤ ((n : ℝ) / 3) ^ (-(2 : ℝ) / 3) := by
      rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hkR.le,
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    have h2 : ((n : ℝ) / 3) ^ (-(2 : ℝ) / 3) =
        (3 : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [Real.div_rpow hn_pos.le (by positivity), div_eq_mul_inv,
        show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_inv, mul_comm]
    have h3 : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
      calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    calc (n : ℝ) * (k : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ (n : ℝ) * ((3 : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) hn_pos.le
      _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ (-(2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hn_pos.le _)) hn_pos.le
      _ = 3 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by rw [Real.rpow_one]; ring
      _ = 3 * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hterm2 : (n : ℝ) * Real.sqrt (α / (k : ℝ)) ≤ 3 * Real.sqrt ((n : ℝ) * α) := by
    have h1 : α / (k : ℝ) ≤ 3 * α / (n : ℝ) := by
      rw [div_le_div_iff₀ hkR hn_pos]; nlinarith
    calc (n : ℝ) * Real.sqrt (α / (k : ℝ))
        ≤ (n : ℝ) * Real.sqrt (3 * α / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hn_pos.le
      _ = Real.sqrt 3 * Real.sqrt ((n : ℝ) * α) := by
          have hn_sq : (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn_pos.le).symm
          conv_lhs => arg 1; rw [hn_sq]
          rw [← Real.sqrt_mul (sq_nonneg (n : ℝ)), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
          congr 1; field_simp [hn_pos.ne']
      _ ≤ 3 * Real.sqrt ((n : ℝ) * α) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have hsq : Real.sqrt 3 ^ 2 ≤ 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 3]
  have hmax : 15 * CA ≤ max 5 (15 * CA) := le_max_right _ _
  calc expectedDConvexHullVertices D unitDisk n
      ≤ 5 * (n : ℝ) * (CA * ((k : ℝ) ^ (-(2 : ℝ) / 3) + Real.sqrt (α / (k : ℝ)))) := h39
    _ = 5 * CA * ((n : ℝ) * (k : ℝ) ^ (-(2 : ℝ) / 3) + (n : ℝ) * Real.sqrt (α / (k : ℝ))) := by
        ring
    _ ≤ 5 * CA * (3 * (n : ℝ) ^ ((1 : ℝ) / 3) + 3 * Real.sqrt ((n : ℝ) * α)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = 15 * CA * ((n : ℝ) ^ ((1 : ℝ) / 3) + Real.sqrt ((n : ℝ) * α)) := by ring
    _ ≤ max 5 (15 * CA) * ((n : ℝ) ^ ((1 : ℝ) / 3) + Real.sqrt ((n : ℝ) * α)) :=
        mul_le_mul_of_nonneg_right hmax (by positivity)

end Papers.arxiv_1111_5340
