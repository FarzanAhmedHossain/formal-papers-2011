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

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_1109_5509.Defs

import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_1109_5509.AnalyticExpansionNeg
import Papers.arxiv_1109_5509.GegenbauerGaussError
import Papers.arxiv_1109_5509.HermiteContour
import Papers.arxiv_1109_5509.OrthogonalityAndContour

/-!
# Exponential Decay of Legendre Coefficients on Bernstein Ellipses (Remark A.2)

Formalizes Remark A.2 (eqs. `(A.3)–(A.4)`, `ExpConv-arXiv-Sept2011.tex:1335–1355`) of Xie, Wang, and
Zhao
(`arXiv:1109.5509`) under standard Lean axioms: for any function `u` holomorphic on an open
neighborhood of `closure (bernsteinEllipse ρ)` (`ρ > 1`), real-valued on `[-1, 1]`, and bounded by
`M_ρ` on `∂E_ρ`, the Legendre Fourier coefficients satisfy `|û_n^{1/2}| ≤ C(ρ) M_ρ n / ρ^{n+1}`
for all `n ≥ 1`, and `limsup_{n→∞} |û_n^{1/2}|^{1/n} ≤ ρ^{-1}`.

## Main declarations

* `Papers.arxiv_1109_5509.legendreFourierCoeff_le_of_ellipse`:
  Remark A.2 Legendre coefficient bound (`eq. (A.4)` for `n ≥ 1`).
* `Papers.arxiv_1109_5509.limsup_legendreFourierCoeff_rpow_le`:
  corrected Remark A.2 limsup bound (`eq. (A.3)` inequality form).

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Remark A.2 (`eqs. (A.3)–(A.4)`, `ExpConv-arXiv-Sept2011.tex:1335–1355`):
    `legendreFourierCoeff_le_of_ellipse`, `limsup_legendreFourierCoeff_rpow_le`.

## Formalization notes

* In Remark A.2 (`ExpConv-arXiv-Sept2011.tex:1344–1350`), eq. `(A.3)` asserts equality
  `limsup |û_n|^{1/n} = ρ⁻¹`, and eq. `(A.4)` writes `∀ n ≥ 0`; for `u(z) = 1`, `û_n = 0` for `n ≥
  1` while
  `û_0 = 1`, refuting both the strict equality in `(A.3)` and the `n = 0` case of `(A.4)`. The
  universal statements are `limsup |û_n|^{1/n} ≤ ρ⁻¹` and `|û_n| ≤ C(ρ) M_ρ n / ρ^{n+1}` for
  `n ≥ 1`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Nat Real

namespace Papers.arxiv_1109_5509

section LegendreDecayRemarkA2

private lemma gegenbauerNormConst_half (n : ℕ) :
    gegenbauerNormConst (1 / 2) n = 2 / (2 * (n : ℝ) + 1) := by
  rw [← integral_gegenbauerPoly_sq_of_ne_zero (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by norm_num) n]
  have hcongr :
      ∫ t in (-1 : ℝ)..1,
          (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) * ((gegenbauerPoly ℝ (1 / 2) n).eval t) ^ 2 =
        ∫ t in (-1 : ℝ)..1, (1 - t) ^ (0 : ℝ) * (1 + t) ^ (0 : ℝ) *
          ((jacobiPoly ℝ 0 0 n).eval t) ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sub_self, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, one_mul,
      gegenbauerPoly_half_eq_jacobiPoly n]
  rw [hcongr, integral_jacobiPoly_sq (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) n
    (Or.inr (by norm_num))]
  have hΓ : Real.Gamma ((n : ℝ) + 0 + 1) = (n ! : ℝ) := by
    rw [add_zero]; exact Real.Gamma_nat_eq_factorial n
  have hΓ2 : Real.Gamma ((n : ℝ) + 0 + 0 + 1) = (n ! : ℝ) := by
    rw [add_zero, add_zero]; exact Real.Gamma_nat_eq_factorial n
  rw [hΓ, hΓ2]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hden : 2 * (n : ℝ) + 0 + 0 + 1 ≠ 0 := by positivity
  simp only [zero_add, add_zero, Real.rpow_one]
  field_simp [hnf, hden]

private lemma integral_abs_legendre_le (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, |(gegenbauerPoly ℝ (1 / 2) n).eval x| ≤
      Real.sqrt (2 * gegenbauerNormConst (1 / 2) n) := by
  set L : ℝ[X] := gegenbauerPoly ℝ (1 / 2) n
  let I₁ : ℝ := ∫ x in (-1 : ℝ)..1, |L.eval x|
  let I₂ : ℝ := ∫ x in (-1 : ℝ)..1, (L.eval x) ^ 2
  have hL_cont : Continuous (fun x : ℝ ↦ L.eval x) := L.continuous
  have hL_abs_int : IntervalIntegrable (fun x : ℝ ↦ |L.eval x|) volume (-1) 1 :=
    hL_cont.abs.intervalIntegrable (-1) 1
  have hL_sq_int : IntervalIntegrable (fun x : ℝ ↦ (L.eval x) ^ 2) volume (-1) 1 :=
    (hL_cont.pow 2).intervalIntegrable (-1) 1
  have hI₂_eq : I₂ = gegenbauerNormConst (1 / 2) n := by
    dsimp [I₂, L]
    rw [← integral_gegenbauerPoly_sq_of_ne_zero
      (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by norm_num) n]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [sub_self, Real.rpow_zero]
  let t : ℝ := I₁ / 2
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, (t - |L.eval x|) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
  have hexp : ∫ x in (-1 : ℝ)..1, (t - |L.eval x|) ^ 2 =
      2 * t ^ 2 - 2 * t * I₁ + I₂ := by
    have hfun : (fun x : ℝ ↦ (t - |L.eval x|) ^ 2) =
        fun x : ℝ ↦ t ^ 2 - 2 * t * |L.eval x| + (L.eval x) ^ 2 := by
      ext x; ring_nf; rw [sq_abs]
    rw [hfun, intervalIntegral.integral_add
        (intervalIntegrable_const.sub (hL_abs_int.const_mul (2 * t))) hL_sq_int,
      intervalIntegral.integral_sub intervalIntegrable_const (hL_abs_int.const_mul (2 * t)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    norm_num [I₁, I₂]
  rw [hexp] at hnonneg
  have hI₁_sq : I₁ ^ 2 ≤ 2 * I₂ := by
    dsimp [t] at hnonneg
    nlinarith
  rw [hI₂_eq] at hI₁_sq
  exact Real.le_sqrt_of_sq_le hI₁_sq

private lemma intervalIntegrable_mul_legendreWeight {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)) volume (-1) 1 := by
  refine (hf.intervalIntegrable_of_Icc (by norm_num)).congr fun t _ ↦ ?_
  simp [sub_self, Real.rpow_zero]

/-- **Remark A.2 Legendre coefficient decay bound** (eq. `(A.4)` for `n ≥ 1`,
`ExpConv-arXiv-Sept2011.tex:1335–1350`):
for `ρ > 1`, there exists `C(ρ) > 0` such that for any function `u` holomorphic on an open
neighborhood `U ⊇ closure (bernsteinEllipse ρ)`, real-valued on `[-1, 1]`, and bounded by
`‖u z‖ ≤ M_ρ` on `∂E_ρ`, the Legendre Fourier coefficients satisfy
`|û_n^{1/2}| ≤ C(ρ) M_ρ n / ρ^{n+1}` for all `n ≥ 1`. -/
theorem legendreFourierCoeff_le_of_ellipse {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C > 0, ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
      IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
      DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
      0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
      ∀ n : ℕ, 1 ≤ n →
        |gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re)| ≤
          C * M_ρ * ((n : ℝ) / ρ ^ (n + 1)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hδ0 : 0 < bernsteinDist ρ := bernsteinDist_pos hρ
  obtain ⟨c, hc_pos, hc_lim, hinterp⟩ :=
    gegenbauerGaussInterp_error_pos hρ (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨Nc, hNc⟩ := (Metric.tendsto_atTop.mp hc_lim) 1 one_pos
  let cMax : ℝ := Finset.sup' (Finset.range (Nc + 1)) Finset.nonempty_range_add_one c ⊔ 2
  have hc_ub : ∀ m : ℕ, c m ≤ cMax := fun m ↦ by
    by_cases hm : m < Nc + 1
    · exact (Finset.le_sup' c (Finset.mem_range.mpr hm)).trans (le_max_left _ _)
    · have hd := hNc m (by omega)
      rw [Real.dist_eq, abs_lt] at hd
      exact (by linarith [hd.2] : c m ≤ 2).trans (le_max_right _ _)
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let K_interp : ℝ := cMax * (Real.Gamma (1 / 2) * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
    (Real.Gamma (2 * (1 / 2)) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(1 / 2 : ℝ))))
  have hK_interp_pos : 0 < K_interp := by
    have hΓ12 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hΓ1 : 0 < Real.Gamma (2 * (1 / 2)) := Real.Gamma_pos_of_pos (by norm_num)
    dsimp [K_interp]
    positivity
  let C_sup : ℝ := Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (2 * bernsteinDist ρ)
  have hCsup_pos : 0 < C_sup := by dsimp [C_sup]; positivity
  let C₁ : ℝ := 3 / 2 * Real.sqrt (2 * (2 / 3)) * C_sup * ρ ^ 2
  let C₂ : ℝ := 3 / 2 * Real.sqrt 2 * K_interp * ρ ^ 2
  let C : ℝ := C₁ ⊔ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C₂]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn ↦ ?_⟩
  let u_r : ℝ → ℝ := fun t ↦ (u (t : ℂ)).re
  have hu_cont : ContinuousOn u_r (Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hu.continuousOn.comp continuous_ofReal.continuousOn fun t ht ↦
        hρU (subset_closure (ofReal_Icc_subset_bernsteinEllipse hρ ⟨t, ht, rfl⟩)))
  have hnorm_half : gegenbauerNormConst (1 / 2) n = 2 / (2 * (n : ℝ) + 1) :=
    gegenbauerNormConst_half n
  have hnorm_pos : 0 < gegenbauerNormConst (1 / 2) n :=
    gegenbauerNormConst_pos (by norm_num) n
  have hcs := integral_abs_legendre_le n
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h_u_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |u_r t| ≤ C_sup * M_ρ := fun t ht ↦ by
      have h0 := (norm_iteratedDeriv_div_factorial_le_of_ellipse hρ hU hρU hu hM_ρ hu_ub 0 ht)
      have hbd := h0.1.trans h0.2
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hbd
      have hre : |u_r t| ≤ ‖u (t : ℂ)‖ := Complex.abs_re_le_norm (u (t : ℂ))
      exact hre.trans (hbd.trans_eq (by dsimp [C_sup]; ring))
    have hint_f : IntervalIntegrable (fun t : ℝ ↦
        u_r t * (gegenbauerPoly ℝ (1 / 2) 1).eval t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
        volume (-1) 1 :=
      intervalIntegrable_mul_legendreWeight
        (hu_cont.mul (gegenbauerPoly ℝ (1 / 2) 1).continuous.continuousOn)
    have hint_abs : IntervalIntegrable (fun t : ℝ ↦
        (C_sup * M_ρ) * |(gegenbauerPoly ℝ (1 / 2) 1).eval t|) volume (-1) 1 :=
      (gegenbauerPoly ℝ (1 / 2) 1).continuous.abs.intervalIntegrable (-1) 1 |>.const_mul _
    have hint_le : |∫ t in (-1 : ℝ)..1,
        u_r t * (gegenbauerPoly ℝ (1 / 2) 1).eval t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)| ≤
        (C_sup * M_ρ) * Real.sqrt (2 * (2 / 3)) := by
      calc |∫ t in (-1 : ℝ)..1, u_r t * (gegenbauerPoly ℝ (1 / 2) 1).eval t *
              (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)|
          ≤ ∫ t in (-1 : ℝ)..1, |u_r t * (gegenbauerPoly ℝ (1 / 2) 1).eval t *
              (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (-1 : ℝ)..1, (C_sup * M_ρ) * |(gegenbauerPoly ℝ (1 / 2) 1).eval t| := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_f.abs hint_abs fun t ht ↦ ?_
            simp only [sub_self, Real.rpow_zero, mul_one, abs_mul]
            exact mul_le_mul_of_nonneg_right (h_u_bd t ht) (abs_nonneg _)
        _ = (C_sup * M_ρ) * ∫ t in (-1 : ℝ)..1, |(gegenbauerPoly ℝ (1 / 2) 1).eval t| :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (C_sup * M_ρ) * Real.sqrt (2 * (2 / 3)) := by
            refine mul_le_mul_of_nonneg_left (hcs.trans_eq ?_) (by positivity)
            rw [hnorm_half]; norm_num
    rw [gegenbauerFourierCoeff_def, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos), hnorm_half]
    have hnorm_eq1 : (2 / (2 * ((1 : ℕ) : ℝ) + 1))⁻¹ = 3 / 2 := by norm_num
    rw [hnorm_eq1]
    have h1_le : (1 : ℝ) / ρ ^ (1 + 1) = (ρ ^ 2)⁻¹ := by simp [pow_succ]
    calc (3 / 2 : ℝ) * |∫ t in (-1 : ℝ)..1, u_r t * (gegenbauerPoly ℝ (1 / 2) 1).eval t *
            (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)|
        ≤ (3 / 2 : ℝ) * ((C_sup * M_ρ) * Real.sqrt (2 * (2 / 3))) := by gcongr
      _ = C₁ * M_ρ * ((1 : ℝ) / ρ ^ (1 + 1)) := by
          dsimp [C₁]; field_simp [hρ0.ne']
      _ ≤ C * M_ρ * (((1 : ℕ) : ℝ) / ρ ^ (1 + 1)) := by
          push_cast; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hM_ρ) (by positivity)
  · have hn1 : 1 ≤ n - 1 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let P_n : ℝ[X] := gegenbauerGaussInterp (1 / 2) (n - 1) u_r
    have horth := integral_gegenbauerInterp_mul_gegenbauerPoly_eq_zero
      (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by omega : 1 ≤ n) u_r
    have h_diff_bd : ∀ t ∈ Icc (-1 : ℝ) 1,
        |u_r t - P_n.eval t| ≤
          K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1)) := by
      intro t ht
      have h41 := hinterp hU hρU hu hu_real hM_ρ hu_ub (n - 1) hn1 t ht
      have h1 : c (n - 1) * (Real.Gamma (1 / 2) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
            (Real.Gamma (2 * (1 / 2)) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(1 / 2 : ℝ)))) *
            (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1)) ≤
          K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1)) := by
        have hce := hc_ub (n - 1)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc c (n - 1) * (Real.Gamma (1 / 2) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
                (Real.Gamma (2 * (1 / 2)) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(1 / 2 : ℝ))))
            = c (n - 1) * (Real.Gamma (1 / 2) * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
                (Real.Gamma (2 * (1 / 2)) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(1 / 2 : ℝ)))) *
                M_ρ := by ring
          _ ≤ K_interp * M_ρ := by
              refine mul_le_mul_of_nonneg_right ?_ hM_ρ
              dsimp [K_interp]
              have hΓ12 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
              have hΓ1 : 0 < Real.Gamma (2 * (1 / 2)) := Real.Gamma_pos_of_pos (by norm_num)
              exact mul_le_mul_of_nonneg_right hce (by positivity)
      exact h41.trans h1
    have hint_u : IntervalIntegrable (fun t : ℝ ↦
        u_r t * (gegenbauerPoly ℝ (1 / 2) n).eval t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
        volume (-1) 1 :=
      intervalIntegrable_mul_legendreWeight
        (hu_cont.mul (gegenbauerPoly ℝ (1 / 2) n).continuous.continuousOn)
    have hint_P : IntervalIntegrable (fun t : ℝ ↦
        P_n.eval t * (gegenbauerPoly ℝ (1 / 2) n).eval t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
        volume (-1) 1 :=
      intervalIntegrable_mul_legendreWeight
        (P_n.continuous.continuousOn.mul (gegenbauerPoly ℝ (1 / 2) n).continuous.continuousOn)
    have hsub_eq :
        ∫ t in (-1 : ℝ)..1, u_r t * (gegenbauerPoly ℝ (1 / 2) n).eval t *
            (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) =
          ∫ t in (-1 : ℝ)..1, (u_r t - P_n.eval t) * (gegenbauerPoly ℝ (1 / 2) n).eval t *
            (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) := by
      have hsub := intervalIntegral.integral_sub hint_u hint_P
      rw [horth, sub_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    have hint_diff : IntervalIntegrable (fun t : ℝ ↦
        (u_r t - P_n.eval t) * (gegenbauerPoly ℝ (1 / 2) n).eval t *
          (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)) volume (-1) 1 :=
      intervalIntegrable_mul_legendreWeight
        ((hu_cont.sub P_n.continuous.continuousOn).mul
          (gegenbauerPoly ℝ (1 / 2) n).continuous.continuousOn)
    have hint_abs : IntervalIntegrable (fun t : ℝ ↦
        (K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1))) *
          |(gegenbauerPoly ℝ (1 / 2) n).eval t|) volume (-1) 1 :=
      (gegenbauerPoly ℝ (1 / 2) n).continuous.abs.intervalIntegrable (-1) 1 |>.const_mul _
    have hint_le : |∫ t in (-1 : ℝ)..1,
        u_r t * (gegenbauerPoly ℝ (1 / 2) n).eval t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)| ≤
        (K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1))) *
          Real.sqrt (2 * gegenbauerNormConst (1 / 2) n) := by
      rw [hsub_eq]
      calc |∫ t in (-1 : ℝ)..1, (u_r t - P_n.eval t) * (gegenbauerPoly ℝ (1 / 2) n).eval t *
              (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)|
          ≤ ∫ t in (-1 : ℝ)..1, |(u_r t - P_n.eval t) * (gegenbauerPoly ℝ (1 / 2) n).eval t *
              (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (-1 : ℝ)..1,
              (K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1))) *
                |(gegenbauerPoly ℝ (1 / 2) n).eval t| := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_diff.abs hint_abs
              fun t ht ↦ ?_
            simp only [sub_self, Real.rpow_zero, mul_one, abs_mul]
            exact mul_le_mul_of_nonneg_right (h_diff_bd t ht) (abs_nonneg _)
        _ = (K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1))) *
              ∫ t in (-1 : ℝ)..1, |(gegenbauerPoly ℝ (1 / 2) n).eval t| :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ _ := by gcongr
    have hinv_sqrt : (gegenbauerNormConst (1 / 2) n)⁻¹ *
          Real.sqrt (2 * gegenbauerNormConst (1 / 2) n) ≤
        3 / 2 * Real.sqrt 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : Real.sqrt (2 * gegenbauerNormConst (1 / 2) n) =
          Real.sqrt 2 * Real.sqrt (gegenbauerNormConst (1 / 2) n) :=
        Real.sqrt_mul (by norm_num) _
      have hinv : (gegenbauerNormConst (1 / 2) n)⁻¹ *
            Real.sqrt (gegenbauerNormConst (1 / 2) n) =
          Real.sqrt ((gegenbauerNormConst (1 / 2) n)⁻¹) := by
        calc (gegenbauerNormConst (1 / 2) n)⁻¹ * Real.sqrt (gegenbauerNormConst (1 / 2) n)
            = (Real.sqrt (gegenbauerNormConst (1 / 2) n) *
                Real.sqrt (gegenbauerNormConst (1 / 2) n))⁻¹ *
                Real.sqrt (gegenbauerNormConst (1 / 2) n) := by
              rw [Real.mul_self_sqrt hnorm_pos.le]
          _ = (Real.sqrt (gegenbauerNormConst (1 / 2) n))⁻¹ := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hnorm_pos).ne', mul_one]
          _ = Real.sqrt ((gegenbauerNormConst (1 / 2) n)⁻¹) := (Real.sqrt_inv _).symm
      rw [hsq, mul_left_comm, hinv, hnorm_half, inv_div]
      have h2n1 : (2 * (n : ℝ) + 1) / 2 ≤ 9 / 4 * (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      calc Real.sqrt 2 * Real.sqrt ((2 * (n : ℝ) + 1) / 2)
          ≤ Real.sqrt 2 * Real.sqrt (9 / 4 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2n1) (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 * (3 / 2 * Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt (9 / 4 : ℝ) = 3 / 2 by
              rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        _ = 3 / 2 * Real.sqrt 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow (n : ℝ)]; ring
    have hrpow_prod : (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
      calc (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)) (by positivity)
        _ = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
    have hρ_pow : ρ ^ (n + 1) = ρ ^ 2 * ρ ^ (n - 1) := by
      have heq : n + 1 = 2 + (n - 1) := by omega
      rw [heq, pow_add]
    rw [gegenbauerFourierCoeff_def, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
    calc (gegenbauerNormConst (1 / 2) n)⁻¹ *
            |∫ t in (-1 : ℝ)..1, u_r t * (gegenbauerPoly ℝ (1 / 2) n).eval t *
              (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)|
        ≤ (gegenbauerNormConst (1 / 2) n)⁻¹ *
            ((K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1))) *
              Real.sqrt (2 * gegenbauerNormConst (1 / 2) n)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hnorm_pos).le
      _ = ((gegenbauerNormConst (1 / 2) n)⁻¹ * Real.sqrt (2 * gegenbauerNormConst (1 / 2) n)) *
            (K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1))) := by ring
      _ ≤ (3 / 2 * Real.sqrt 2 * (n : ℝ) ^ (1 / 2 : ℝ)) *
            (K_interp * M_ρ * (((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (n - 1))) :=
          mul_le_mul_of_nonneg_right hinv_sqrt (by positivity)
      _ = 3 / 2 * Real.sqrt 2 * K_interp * M_ρ *
            ((((n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) / ρ ^ (n - 1)) := by ring
      _ ≤ 3 / 2 * Real.sqrt 2 * K_interp * M_ρ * ((n : ℝ) / ρ ^ (n - 1)) := by
          gcongr
      _ = C₂ * M_ρ * ((n : ℝ) / ρ ^ (n + 1)) := by
          rw [hρ_pow]; dsimp [C₂]; field_simp [hρ0.ne', (pow_pos hρ0 (n - 1)).ne']
      _ ≤ C * M_ρ * ((n : ℝ) / ρ ^ (n + 1)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hM_ρ) (by positivity)

/-- **Corrected Remark A.2 limsup bound** (eq. `(A.3)`, `ExpConv-arXiv-Sept2011.tex:1335–1346`): for
any function `u`
holomorphic on an open neighborhood of `closure (bernsteinEllipse ρ)` (`ρ > 1`), real-valued on
`[-1, 1]`, and bounded on `∂E_ρ`, the Legendre Fourier coefficients satisfy
`limsup_{n → ∞} |û_n^{1/2}|^{1/n} ≤ ρ^{-1}`. -/
theorem limsup_legendreFourierCoeff_rpow_le {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) {M_ρ : ℝ} (hM_ρ : 0 ≤ M_ρ)
    (hu_ub : ∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) :
    Filter.limsup (fun n : ℕ ↦
        |gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re)| ^ ((n : ℝ)⁻¹)) atTop ≤
      ρ⁻¹ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨C, hC, hbd⟩ := legendreFourierCoeff_le_of_ellipse hρ
  let A : ℝ := max (C * M_ρ / ρ) 1
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlim_A : Tendsto (fun n : ℕ ↦ A ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ A ^ ((n : ℝ)⁻¹)) atTop (𝓝 (A ^ (0 : ℝ))) :=
      Real.continuousAt_const_rpow hA_pos.ne' |>.tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [Real.rpow_zero] using h0
  have hlim_n : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h := tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, one_div] using h
  have hlim_rhs : Tendsto (fun n : ℕ ↦ A ^ ((n : ℝ)⁻¹) * (n : ℝ) ^ ((n : ℝ)⁻¹) * ρ⁻¹)
      atTop (𝓝 ρ⁻¹) := by
    simpa using ((hlim_A.mul hlim_n).mul_const ρ⁻¹)
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  refine Filter.limsup_le_of_le ⟨0, fun a ha ↦ ?_⟩ ?_
  · obtain ⟨k, hk⟩ := (Filter.eventually_map.mp ha).exists
    exact le_trans (by positivity) hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_rhs.eventually (Iio_mem_nhds hb))
  refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hcoef := hbd hU hρU hu hu_real hM_ρ hu_ub n hn1
  have hle_A : C * M_ρ * ((n : ℝ) / ρ ^ (n + 1)) ≤ A * (n : ℝ) * (ρ⁻¹) ^ n := by
    have hcm_le : C * M_ρ / ρ ≤ A := le_max_left _ _
    calc C * M_ρ * ((n : ℝ) / ρ ^ (n + 1))
        = (C * M_ρ / ρ) * (n : ℝ) * (ρ⁻¹) ^ n := by
          rw [pow_succ, inv_pow]; field_simp [hρ0.ne', (pow_pos hρ0 n).ne']
      _ ≤ A * (n : ℝ) * (ρ⁻¹) ^ n := by gcongr
  have hpow :
      |gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re)| ^ ((n : ℝ)⁻¹) ≤
        (A * (n : ℝ) * (ρ⁻¹) ^ n) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_le_rpow (abs_nonneg _) (hcoef.trans hle_A) (by positivity)
  have hrhs_eq :
      (A * (n : ℝ) * (ρ⁻¹) ^ n) ^ ((n : ℝ)⁻¹) =
        A ^ ((n : ℝ)⁻¹) * (n : ℝ) ^ ((n : ℝ)⁻¹) * ρ⁻¹ := by
    rw [Real.mul_rpow (mul_nonneg hA_pos.le hn_pos.le) (by positivity),
      Real.mul_rpow hA_pos.le hn_pos.le,
      ← Real.rpow_natCast ρ⁻¹ n, ← Real.rpow_mul (inv_nonneg.mpr hρ0.le),
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  exact hpow.trans (hrhs_eq ▸ (hN n hnN).le)

end LegendreDecayRemarkA2

end Papers.arxiv_1109_5509
