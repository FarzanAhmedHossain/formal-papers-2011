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

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1109_5509.Defs

/-!
# Hermite's Contour Integral on Bernstein Ellipses and Error Bounds

Formalizes Hermite's contour integral representation on the Bernstein ellipse $\mathcal{E}_\rho$
($\rho > 1$) via the Joukowsky pullback $z = J(w) = (w + w^{-1}) / 2$, along with the resulting
pointwise interpolation and nodal-derivative contour error bounds of Xie, Wang, and Zhao
(`arXiv:1109.5509`):

* `Papers.arxiv_1109_5509.cauchy_integral_bernsteinEllipse`: Cauchy's integral formula on
  $\partial\mathcal{E}_\rho$ parameterized by $w = \rho e^{i\theta}$.
* `Papers.arxiv_1109_5509.integral_poly_div_bernsteinEllipse_eq_zero`: vanishing of the contour
  integral of $P(z) / (Q(z)(z - x_0))$ when $\deg P \le n$ and $\deg Q = n + 1$ has all roots in
  $[-1, 1]$.
* `Papers.arxiv_1109_5509.hermite_ellipse_sub_interp`: Hermite's contour integral for the
  interpolation error $(u - I_n u)(x_0)$ (`eq. (2.19)`).
* `Papers.arxiv_1109_5509.hermite_ellipse_deriv_sub_interp_at_node`: Hermite's contour integral
  for the nodal derivative error $(u - I_n u)'(x_j)$ (`eq. (2.20)`).
* `Papers.arxiv_1109_5509.abs_sub_interp_le_of_ellipse`,
  `Papers.arxiv_1109_5509.abs_deriv_sub_interp_at_node_le_of_ellipse`: general contour error
  bounds for interpolation and nodal spectral differentiation (`eq. (4.3)`, `eq. (4.12)`,
  `eq. (4.20)`, `eq. (4.21)`).

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Eqs. `(2.15), (2.17), (2.18)` (`ExpConv-arXiv-Sept2011.tex:338,364,368`): Bernstein ellipse
    parameterization and
    perimeter/distance bounds.
  - Eq. `(2.19)` (`ExpConv-arXiv-Sept2011.tex:385`): `hermite_ellipse_sub_interp`.
  - Eq. `(2.20)` (`ExpConv-arXiv-Sept2011.tex:392`): `hermite_ellipse_deriv_sub_interp_at_node`.
  - Eqs. `(4.3), (4.12), (4.20), (4.21)` (`ExpConv-arXiv-Sept2011.tex:909,1010,1093,1118`):
    `abs_sub_interp_le_of_ellipse`, `abs_deriv_sub_interp_at_node_le_of_ellipse`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Interval Real

namespace Papers.arxiv_1109_5509

section Helpers

private lemma circleMap_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
  simp [circleMap, hr.ne', Complex.exp_ne_zero]

private lemma deriv_joukowsky_circleMap_eq {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ =
      deriv joukowsky (circleMap 0 ρ θ) * deriv (circleMap 0 ρ) θ := by
  have hd := (differentiableAt_joukowsky (circleMap_ne_zero hρ θ)).hasDerivAt.scomp θ
    (hasDerivAt_circleMap 0 ρ θ)
  rw [show (joukowsky ∘ circleMap 0 ρ) = fun t : ℝ ↦ joukowsky (circleMap 0 ρ t) from rfl] at hd
  rw [hd.deriv, (hasDerivAt_circleMap 0 ρ θ).deriv, smul_eq_mul, mul_comm]

private lemma deriv_joukowsky_circleMap_trig (ρ θ : ℝ) :
    deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ =
      ((bernsteinSemiMajor ρ * (-Real.sin θ) : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.cos θ : ℝ) : ℂ) * I := by
  have hfun : (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) =
      fun t : ℝ ↦ ((bernsteinSemiMajor ρ * Real.cos t : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.sin t : ℝ) : ℂ) * I :=
    funext (joukowsky_circleMap_eq ρ)
  rw [hfun]
  exact ((((Real.hasDerivAt_cos θ).const_mul _).ofReal_comp).add
    ((((Real.hasDerivAt_sin θ).const_mul _).ofReal_comp).mul_const I)).deriv

private lemma exists_gt_bernsteinEllipse_subset {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) :
    ∃ R : ℝ, ρ < R ∧ bernsteinEllipse R ⊆ U := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set a : ℝ := bernsteinSemiMajor ρ
  set b : ℝ := bernsteinSemiMinor ρ
  have ha_pos : 0 < a := zero_lt_one.trans (one_lt_bernsteinSemiMajor hρ)
  have hb_pos : 0 < b := by
    simp only [b, bernsteinSemiMinor_def]; linarith [(inv_lt_one_of_one_lt₀ hρ).trans hρ]
  have coord_le {u v c d : ℝ} (hc : 0 < c) (h : (u / c) ^ 2 + (v / d) ^ 2 < 1) : |u| ≤ c := by
    have hsq : (u / c) ^ 2 ≤ 1 := by linarith [sq_nonneg (v / d)]
    have habs : |u / c| ≤ 1 := by nlinarith [sq_abs (u / c), abs_nonneg (u / c)]
    rwa [abs_div, abs_of_pos hc, div_le_one hc] at habs
  have scale_diff {u c cR : ℝ} (hcR : 0 < cR) (hlt : c < cR) (hu : |u| ≤ cR) :
      |(1 - c / cR) * u| ≤ cR - c := by
    have hnn : 0 ≤ 1 - c / cR := sub_nonneg.mpr ((div_le_one hcR).mpr hlt.le)
    rw [abs_mul, abs_of_nonneg hnn]
    calc (1 - c / cR) * |u| ≤ (1 - c / cR) * cR := mul_le_mul_of_nonneg_left hu hnn
      _ = cR - c := by field_simp [hcR.ne']
  have hE_bdd : bernsteinEllipse ρ ⊆ closedBall (0 : ℂ) (a + b) := by
    intro z hz
    have hlt := (mem_bernsteinEllipse_iff hρ).mp hz
    have hre : |z.re| ≤ a := coord_le ha_pos hlt
    have him : |z.im| ≤ b := coord_le (v := z.re) (d := a) hb_pos (by linarith [hlt])
    rw [mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have hcomp : IsCompact (closure (bernsteinEllipse ρ)) :=
    (isCompact_closedBall (0 : ℂ) (a + b)).of_isClosed_subset isClosed_closure
      (closure_minimal hE_bdd isClosed_closedBall)
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hU hρU
  let R : ℝ := ρ + min 1 (δ / 2)
  have hρR : ρ < R := lt_add_of_pos_right ρ (lt_min one_pos (half_pos hδ))
  have hR1 : 1 < R := hρ.trans hρR
  set aR : ℝ := bernsteinSemiMajor R
  set bR : ℝ := bernsteinSemiMinor R
  have haR_pos : 0 < aR := zero_lt_one.trans (one_lt_bernsteinSemiMajor hR1)
  have hbR_pos : 0 < bR := by
    simp only [bR, bernsteinSemiMinor_def]; linarith [(inv_lt_one_of_one_lt₀ hR1).trans hR1]
  have hinv : R⁻¹ < ρ⁻¹ := inv_strictAnti₀ hρ0 hρR
  have ha_lt : a < aR := by
    simp only [a, aR, bernsteinSemiMajor_def]
    have hprod : 0 < (R - ρ) * (ρ * R - 1) :=
      mul_pos (sub_pos.mpr hρR) (sub_pos.mpr (by nlinarith))
    have hdiff : (R + R⁻¹) / 2 - (ρ + ρ⁻¹) / 2 = (R - ρ) * (ρ * R - 1) / (2 * ρ * R) := by
      field_simp [hρ0.ne', (zero_lt_one.trans hR1).ne']; ring
    have hpos_d : 0 < (R + R⁻¹) / 2 - (ρ + ρ⁻¹) / 2 := by
      rw [hdiff]; exact div_pos hprod (by positivity)
    linarith
  have hb_lt : b < bR := by simp only [b, bR, bernsteinSemiMinor_def]; linarith
  have hab_sum : (aR - a) + (bR - b) = R - ρ := by
    simp only [a, b, aR, bR, bernsteinSemiMajor_def, bernsteinSemiMinor_def]; ring
  refine ⟨R, hρR, fun z hz ↦ hthick ?_⟩
  have hlt := (mem_bernsteinEllipse_iff hR1).mp hz
  let z' : ℂ := ((a / aR * z.re : ℝ) : ℂ) + ((b / bR * z.im : ℝ) : ℂ) * I
  have hz'_mem : z' ∈ bernsteinEllipse ρ := by
    rw [mem_bernsteinEllipse_iff hρ]
    have hre' : z'.re / a = z.re / aR := by
      simp only [z', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      field_simp [ha_pos.ne', haR_pos.ne']
    have him' : z'.im / b = z.im / bR := by
      simp only [z', Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_add]
      field_simp [hb_pos.ne', hbR_pos.ne']; ring
    rwa [hre', him']
  have hdiff_re : |(z - z').re| ≤ aR - a := by
    have h1 : (z - z').re = (1 - a / aR) * z.re := by
      simp only [z', Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; ring
    rw [h1]; exact scale_diff haR_pos ha_lt (coord_le haR_pos hlt)
  have hdiff_im : |(z - z').im| ≤ bR - b := by
    have h1 : (z - z').im = (1 - b / bR) * z.im := by
      simp only [z', Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add]; ring
    rw [h1]
    exact scale_diff hbR_pos hb_lt (coord_le (v := z.re) (d := aR) hbR_pos (by linarith [hlt]))
  refine mem_thickening_iff.mpr ⟨z', subset_closure hz'_mem, ?_⟩
  rw [dist_eq_norm]
  have hRδ : R - ρ ≤ δ / 2 := by dsimp [R]; linarith [min_le_right (1 : ℝ) (δ / 2)]
  linarith [Complex.norm_le_abs_re_add_abs_im (z - z')]

private lemma dist_bernsteinEllipseBoundary_Icc_ge {ρ θ x₀ : ℝ} (hρ : 1 < ρ)
    (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    (ρ + ρ⁻¹ - 2) / 2 ≤ ‖joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)‖ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set a : ℝ := bernsteinSemiMajor ρ
  set b : ℝ := bernsteinSemiMinor ρ
  have ha1 : 1 < a := one_lt_bernsteinSemiMajor hρ
  have ha_sub : a - 1 = (ρ + ρ⁻¹ - 2) / 2 := by simp only [a, bernsteinSemiMajor_def]; ring
  have hconf : a ^ 2 - b ^ 2 = 1 := bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq hρ0.ne'
  let z : ℂ := joukowsky (circleMap 0 ρ θ)
  have hnsq : ‖z - (x₀ : ℂ)‖ ^ 2 = (a * Real.cos θ - x₀) ^ 2 + (b * Real.sin θ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, joukowsky_circleMap_eq, a, b, sq, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im, Complex.add_im,
      Complex.mul_im, zero_add, sub_zero]
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hdiff : ‖z - (x₀ : ℂ)‖ ^ 2 - (a - 1) ^ 2 =
      (Real.cos θ - x₀) ^ 2 + 2 * (a - 1) * (1 - x₀ * Real.cos θ) := by
    linear_combination hnsq - (Real.sin θ ^ 2) * hconf + (a ^ 2 - 1) * htrig
  have hcos_le : x₀ * Real.cos θ ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |x₀| * |Real.cos θ| ≤ 1 * 1 :=
          mul_le_mul (abs_le.mpr hx₀) (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsq_le : (a - 1) ^ 2 ≤ ‖z - (x₀ : ℂ)‖ ^ 2 := by
    have : 0 ≤ (Real.cos θ - x₀) ^ 2 + 2 * (a - 1) * (1 - x₀ * Real.cos θ) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith))
    linarith
  rw [← ha_sub]; nlinarith [norm_nonneg (z - (x₀ : ℂ))]

private lemma integral_norm_deriv_joukowsky_circleMap_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ‖ ≤
      Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) := by
  set a : ℝ := bernsteinSemiMajor ρ
  set b : ℝ := bernsteinSemiMinor ρ
  let f : ℝ → ℝ := fun θ ↦ ‖deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ‖
  have hf_sq (θ : ℝ) : f θ ^ 2 = a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2 := by
    dsimp [f]
    rw [deriv_joukowsky_circleMap_trig, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [a, b, sq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  have hf_cont : Continuous f := by
    have heq : f = fun θ ↦ Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) := by
      ext θ; rw [← hf_sq θ, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]; fun_prop
  have hsin_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
    have hF : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ (t - Real.sin t * Real.cos t) / 2) (Real.sin θ ^ 2) θ := by
      intro θ _
      have hd := ((hasDerivAt_id θ).sub
        ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))).div_const (2 : ℝ)
      exact hd.congr_deriv (by have h1 := Real.sin_sq_add_cos_sq θ; nlinarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi))]
    simp [Real.sin_two_mul]
  have hcos_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
    have hrew : (fun θ : ℝ ↦ Real.cos θ ^ 2) = fun θ : ℝ ↦ (1 : ℝ) - Real.sin θ ^ 2 := by
      ext θ; linarith [Real.sin_sq_add_cos_sq θ]
    rw [hrew, intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun θ : ℝ ↦ Real.sin θ ^ 2) intervalIntegrable_const
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, hsin_int]
    simp; ring
  let I₁ : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ
  let I₂ : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ^ 2
  have hI₂ : I₂ = Real.pi * (ρ ^ 2 + ρ⁻¹ ^ 2) / 2 := by
    dsimp [I₂]; simp_rw [hf_sq]
    rw [intervalIntegral.integral_add (f := fun θ ↦ a ^ 2 * Real.sin θ ^ 2)
        (g := fun θ ↦ b ^ 2 * Real.cos θ ^ 2)
        ((continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hsin_int, hcos_int]
    simp only [a, b, bernsteinSemiMajor_def, bernsteinSemiMinor_def]; ring
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := by positivity
  let t₀ : ℝ := I₁ / L
  have hquad : 0 ≤ L * t₀ ^ 2 - 2 * I₁ * t₀ + I₂ := by
    have h0 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (t₀ - f θ) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ sq_nonneg _
    have hrew : (fun θ ↦ (t₀ - f θ) ^ 2) = fun θ ↦ t₀ ^ 2 - 2 * t₀ * f θ + f θ ^ 2 := by ext θ; ring
    rw [hrew, intervalIntegral.integral_add (f := fun θ ↦ t₀ ^ 2 - 2 * t₀ * f θ)
        (g := fun θ ↦ f θ ^ 2)
        (intervalIntegrable_const.sub ((continuous_const.mul hf_cont).intervalIntegrable _ _))
        ((hf_cont.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun _ : ℝ ↦ t₀ ^ 2)
        (g := fun θ ↦ 2 * t₀ * f θ) intervalIntegrable_const
        ((continuous_const.mul hf_cont).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h0
    simp only [sub_zero, smul_eq_mul] at h0; linarith
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ norm_nonneg _
  have hI₁_sq : I₁ ^ 2 ≤ (Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2)) ^ 2 := by
    have h2 : L * (L * t₀ ^ 2 - 2 * I₁ * t₀ + I₂) = L * I₂ - I₁ ^ 2 := by
      dsimp [t₀]; field_simp [hL.ne']; ring
    have h3 : 0 ≤ L * I₂ - I₁ ^ 2 := h2 ▸ mul_nonneg hL.le hquad
    rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp [L] at h3; rw [hI₂] at h3; linarith
  change I₁ ≤ Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2)
  nlinarith [show 0 ≤ Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) by positivity]

private lemma ofReal_poly_eval (P : ℝ[X]) (t : ℝ) :
    ((P.eval t : ℝ) : ℂ) = (P.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  push_cast; rfl

private lemma poly_map_eq_C_mul_nodalPoly {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1)
    {x : Fin (n + 1) → ℝ} (hx_inj : Function.Injective x) (hx_root : ∀ j, Q.eval (x j) = 0) :
    Q.leadingCoeff ≠ 0 ∧
      ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).eval z = (Q.leadingCoeff : ℂ) * nodalPoly x z := by
  have hQ_ne : Q ≠ 0 := by rintro rfl; simp at hQ_deg
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  let N : ℝ[X] := ∏ j : Fin (n + 1), (X - C (x j))
  have hN_monic : N.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hN_deg : N.natDegree = n + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hdvd : N ∣ Q := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun j _ ↦
      Polynomial.dvd_iff_isRoot.mpr (hx_root j)
    have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (hx_inj.ne hij)
    refine ⟨-C (x i - x j)⁻¹, C (x i - x j)⁻¹, ?_⟩
    change (-C (x i - x j)⁻¹) * (X - C (x i)) + C (x i - x j)⁻¹ * (X - C (x j)) = 1
    rw [show (-C (x i - x j)⁻¹) * (X - C (x i)) + C (x i - x j)⁻¹ * (X - C (x j)) =
      C ((x i - x j)⁻¹ * (x i - x j)) by simp only [map_sub, map_mul]; ring,
      inv_mul_cancel₀ hne, map_one]
  obtain ⟨R, hQR⟩ := hdvd
  have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hQR ▸ hQ_ne)
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hQR
    rw [Polynomial.natDegree_mul hN_monic.ne_zero hR_ne, hN_deg, hQ_deg] at hdeg; omega
  have hR_eq : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
  have hR_coeff : R.coeff 0 = Q.leadingCoeff := by
    have hlc_eq := congrArg Polynomial.leadingCoeff hQR
    rw [Polynomial.leadingCoeff_mul, hN_monic.leadingCoeff, one_mul, hR_eq,
      Polynomial.leadingCoeff_C] at hlc_eq
    exact hlc_eq.symm
  have hQ_eq : Q = C Q.leadingCoeff * N := by nth_rw 1 [hQR]; rw [hR_eq, hR_coeff, mul_comm]
  refine ⟨hlc, fun z ↦ ?_⟩
  nth_rw 1 [hQ_eq]
  rw [Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap, Polynomial.eval_mul,
    Polynomial.eval_C, nodalPoly_def]
  congr 1
  simp only [N, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.coe_algebraMap, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

private lemma lagrange_interpolate_map_eval {n : ℕ} {x : Fin (n + 1) → ℝ} {u : ℂ → ℂ}
    (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0)
    (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (z : ℂ) :
    ((Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).map (algebraMap ℝ ℂ)).eval z =
      banachLagrangeInterpolant x u z := by
  rw [Lagrange.interpolate_apply, banachLagrangeInterpolant_def, Polynomial.map_sum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap, Polynomial.eval_mul,
    Polynomial.eval_C, smul_eq_mul,
    show ((u (x j : ℂ)).re : ℂ) = u (x j : ℂ) from
      Complex.ext rfl ((hu_real (x j) (hx_Icc j)).symm), mul_comm]
  congr 1
  dsimp only [Lagrange.basis]
  simp only [Lagrange.basisDivisor, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_sub, Polynomial.map_X, Complex.coe_algebraMap, ofReal_inv, ofReal_sub,
    Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]

private lemma norm_two_pi_I_inv_mul_integral_ellipse_le {ρ : ℝ} (hρ : 1 < ρ)
    {Q : ℝ[X]} {u : ℂ → ℂ} {m_Q M_ρ c x₀ : ℝ} (hm_Q : 0 < m_Q)
    (hQ_lb : ∀ z ∈ bernsteinEllipseBoundary ρ,
      m_Q ≤ ‖(Q.map (algebraMap ℝ ℂ)).eval z‖)
    (hM_ρ : 0 ≤ M_ρ)
    (hu_ub : ∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ)
    (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    ‖(2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((c : ℂ) / (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
      (u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))) *
      deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ‖ ≤
    (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) * (|c| / m_Q) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hdist_pos : 0 < (ρ + ρ⁻¹ - 2) / 2 := by
    have hb := bernsteinDist_pos hρ; rw [bernsteinDist_def] at hb; linarith
  let K : ℝ := (|c| / m_Q) * (M_ρ / ((ρ + ρ⁻¹ - 2) / 2))
  have hK_nn : 0 ≤ K := by positivity
  have hdJ_cont : Continuous (fun θ : ℝ ↦ ‖deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ‖) := by
    rw [show deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) =
      fun θ : ℝ ↦ ((bernsteinSemiMajor ρ * (-Real.sin θ) : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.cos θ : ℝ) : ℂ) * I from
      funext (deriv_joukowsky_circleMap_trig ρ)]
    fun_prop
  have hbd : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ‖((c : ℂ) / (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
        (u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))) *
        deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ‖ ≤
      K * ‖deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ‖ := by
    intro θ _
    have hzB : joukowsky (circleMap 0 ρ θ) ∈ bernsteinEllipseBoundary ρ :=
      joukowsky_mem_bernsteinEllipseBoundary (by rw [norm_circleMap_zero, abs_of_pos hρ0])
    have hq_le : ‖(c : ℂ) / (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))‖ ≤
        |c| / m_Q := by
      rw [norm_div, norm_real, Real.norm_eq_abs]
      exact div_le_div₀ (abs_nonneg c) le_rfl hm_Q (hQ_lb _ hzB)
    have hu_le : ‖u (joukowsky (circleMap 0 ρ θ)) /
        (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))‖ ≤ M_ρ / ((ρ + ρ⁻¹ - 2) / 2) := by
      rw [norm_div]
      exact div_le_div₀ hM_ρ (hu_ub _ hzB) hdist_pos (dist_bernsteinEllipseBoundary_Icc_ge hρ hx₀)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hq_le hu_le (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Filter.Eventually.of_forall hbd)
    ((continuous_const.mul hdJ_cont).intervalIntegrable 0 (2 * Real.pi))
  rw [intervalIntegral.integral_const_mul] at hint_le
  rw [norm_mul, norm_inv, norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (K * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ‖) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (K * (Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (integral_norm_deriv_joukowsky_circleMap_le hρ0) hK_nn)
          (by positivity)
    _ = (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) * (|c| / m_Q) := by
        dsimp [K]; field_simp [Real.pi_pos.ne', hdist_pos.ne', hm_Q.ne']

private lemma continuousAt_two_pi_I_inv_integral_of_continuousOn {δ : ℝ} (hδ : 0 < δ)
    {z₀ : ℂ} {Φ : ℂ → ℝ → ℂ}
    (hΦ_cont : ContinuousOn (Function.uncurry Φ)
      (closedBall z₀ δ ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :
    ContinuousAt (fun z : ℂ ↦ (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ z θ) z₀ := by
  have hΦ_int (z : ℂ) (hz : z ∈ closedBall z₀ δ) :
      IntervalIntegrable (Φ z) volume 0 (2 * Real.pi) :=
    (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ ↦ ⟨hz, hθ⟩).intervalIntegrable_of_Icc (by positivity)
  have hint_cont : ContinuousAt (fun z ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ z θ) z₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have h2pi : 0 < 2 * Real.pi := by positivity
    obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_closedBall z₀ δ).prod isCompact_Icc).uniformContinuousOn_of_continuous
        hΦ_cont) ((ε / 2) / (2 * Real.pi)) (by positivity)
    refine ⟨min δ η, lt_min hδ hη, fun z hz ↦ ?_⟩
    have hz_cb : z ∈ closedBall z₀ δ :=
      mem_closedBall.mpr (lt_of_lt_of_le hz (min_le_left _ _)).le
    have hz₀_cb : z₀ ∈ closedBall z₀ δ := mem_closedBall_self hδ.le
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hΦ_int z hz_cb) (hΦ_int z₀ hz₀_cb)]
    have hbd : ∀ θ ∈ Ι (0 : ℝ) (2 * Real.pi), ‖Φ z θ - Φ z₀ θ‖ ≤ (ε / 2) / (2 * Real.pi) := by
      intro θ hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have hθ_Icc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self hθ
      have hdist_prod : dist (z, θ) (z₀, θ) < η := by
        rw [Prod.dist_eq, dist_self]; exact max_lt (lt_of_lt_of_le hz (min_le_right _ _)) hη
      have hle := (hη_unif (z, θ) ⟨hz_cb, hθ_Icc⟩ (z₀, θ) ⟨hz₀_cb, hθ_Icc⟩ hdist_prod).le
      rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm] at hle
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_pos h2pi, div_mul_cancel₀ _ h2pi.ne'] at hint_le
    linarith
  exact continuousAt_const.mul hint_cont

private lemma continuousOn_nodalErase_kernel {ρ δ : ℝ} (hρ : 1 < ρ)
    {U : Set ℂ} (hρU : closure (bernsteinEllipse ρ) ⊆ U)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    {n : ℕ} {x : Fin (n + 1) → ℝ} (hx_Icc : ∀ k, x k ∈ Icc (-1 : ℝ) 1)
    (j : Fin (n + 1)) {z₀ : ℂ} (hδ_sub : closedBall z₀ δ ⊆ bernsteinEllipse ρ) :
    ContinuousOn (Function.uncurry fun z θ ↦
      (((∏ i ∈ Finset.univ.erase j, (z - (x i : ℂ))) /
          nodalPoly x (joukowsky (circleMap 0 ρ θ))) *
        (u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - z))) *
      deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ)
      (closedBall z₀ δ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hJ_cont : Continuous (fun θ : ℝ ↦ joukowsky (circleMap 0 ρ θ)) := by
    rw [show (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) =
      fun t : ℝ ↦ ((bernsteinSemiMajor ρ * Real.cos t : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.sin t : ℝ) : ℂ) * I from
      funext (joukowsky_circleMap_eq ρ)]
    fun_prop
  have hdJ_cont : Continuous (deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t))) := by
    rw [show deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) =
      fun θ : ℝ ↦ ((bernsteinSemiMajor ρ * (-Real.sin θ) : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.cos θ : ℝ) : ℂ) * I from
      funext (deriv_joukowsky_circleMap_trig ρ)]
    fun_prop
  have huJ_cont : Continuous (fun θ : ℝ ↦ u (joukowsky (circleMap 0 ρ θ))) :=
    hu.continuousOn.comp_continuous hJ_cont fun θ ↦ hρU
      ((frontier_bernsteinEllipse hρ ▸ frontier_subset_closure)
        (joukowsky_mem_bernsteinEllipseBoundary (by rw [norm_circleMap_zero, abs_of_pos hρ0])))
  have hnodJ_cont : Continuous (fun θ : ℝ ↦ nodalPoly x (joukowsky (circleMap 0 ρ θ))) := by
    simp only [nodalPoly_def]; fun_prop
  have hnodE_cont : Continuous (fun z : ℂ ↦ ∏ i ∈ Finset.univ.erase j, (z - (x i : ℂ))) := by
    fun_prop
  have hnodJ_ne : ∀ p ∈ closedBall z₀ δ ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      nodalPoly x (joukowsky (circleMap 0 ρ p.2)) ≠ 0 := by
    rintro ⟨_, θ⟩ _
    refine nodalPoly_ne_zero_of_forall_ne fun i heq ↦ Set.disjoint_left.mp
      (disjoint_bernsteinEllipseBoundary_ofReal_Icc hρ)
      (joukowsky_mem_bernsteinEllipseBoundary (by rw [norm_circleMap_zero, abs_of_pos hρ0]))
      ⟨x i, hx_Icc i, heq.symm⟩
  have hsub_ne : ∀ p ∈ closedBall z₀ δ ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      joukowsky (circleMap 0 ρ p.2) - p.1 ≠ 0 := by
    rintro ⟨z, θ⟩ ⟨hz, _⟩ heq
    have hzB : joukowsky (circleMap 0 ρ θ) ∈ bernsteinEllipseBoundary ρ :=
      joukowsky_mem_bernsteinEllipseBoundary (by rw [norm_circleMap_zero, abs_of_pos hρ0])
    rw [sub_eq_zero.mp heq] at hzB
    linarith [(mem_bernsteinEllipseBoundary_iff hρ).mp hzB,
      (mem_bernsteinEllipse_iff hρ).mp (hδ_sub hz)]
  simp only [Function.uncurry_def]
  refine (((hnodE_cont.comp continuous_fst).continuousOn.div
      (hnodJ_cont.comp continuous_snd).continuousOn hnodJ_ne).mul
    ((huJ_cont.comp continuous_snd).continuousOn.div
      ((hJ_cont.comp continuous_snd).sub continuous_fst).continuousOn hsub_ne)).mul
    (hdJ_cont.comp continuous_snd).continuousOn

end Helpers

section MainTheorems

/-- **Cauchy's integral formula on the Bernstein ellipse** pulled back via the Joukowsky map
`z = J(ρ e^{iθ})`. -/
theorem cauchy_integral_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (h (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))) *
        deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ = h (x₀ : ℂ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨R, hρR, hRU⟩ := exists_gt_bernsteinEllipse_subset hρ hU hρU
  have hc := two_pi_I_inv_smul_circleIntegral_joukowsky_eq hρ hρR (hh.mono hRU)
    (ofReal_Icc_subset_bernsteinEllipse hρ ⟨x₀, hx₀, rfl⟩)
  rw [smul_eq_mul, circleIntegral] at hc
  convert hc using 2
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_joukowsky_circleMap_eq hρ0 θ, smul_eq_mul]; ring

/-- **Vanishing of polynomial quotient contour integrals** on the Bernstein ellipse when
`deg P ≤ n` and `deg Q = n + 1` has `n + 1` distinct roots in `[-1, 1]`. -/
theorem integral_poly_div_bernsteinEllipse_eq_zero {ρ : ℝ} (hρ : 1 < ρ) {n : ℕ}
    {p Q : ℝ[X]} (hp : p.degree ≤ (n : WithBot ℕ)) (hQ_deg : Q.natDegree = n + 1)
    {x : Fin (n + 1) → ℝ} (hx_inj : Function.Injective x)
    (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (hx_root : ∀ j, Q.eval (x j) = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((p.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ)) /
        ((Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ)) *
          (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)))) *
        deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ = 0 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨hlc, hQ_fac⟩ := poly_map_eq_C_mul_nodalPoly hQ_deg hx_inj hx_root
  let P_ℂ : ℂ[X] := p.map (algebraMap ℝ ℂ)
  let Q_ℂ : ℂ[X] := Q.map (algebraMap ℝ ℂ)
  let g : ℂ → ℂ := fun w ↦
    (P_ℂ.eval (joukowsky w) / (Q_ℂ.eval (joukowsky w) * (joukowsky w - (x₀ : ℂ)))) *
      deriv joukowsky w
  have hg_circle (r : ℝ) (hr : 0 < r) :
      ∮ w in C(0, r), g w = ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (P_ℂ.eval (joukowsky (circleMap 0 r θ)) /
          (Q_ℂ.eval (joukowsky (circleMap 0 r θ)) * (joukowsky (circleMap 0 r θ) - (x₀ : ℂ)))) *
          deriv (fun t : ℝ ↦ joukowsky (circleMap 0 r t)) θ := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_joukowsky_circleMap_eq hr θ, smul_eq_mul]; dsimp [g]; ring
  rw [← hg_circle ρ hρ0]
  have not_Icc {w : ℂ} (hw : 1 < ‖w‖) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
      joukowsky w ≠ (t : ℂ) := fun heq ↦
    Set.disjoint_left.mp (disjoint_bernsteinEllipseBoundary_ofReal_Icc hw)
      (joukowsky_mem_bernsteinEllipseBoundary rfl) ⟨t, ht, heq.symm⟩
  have hg_diff {w : ℂ} (hw : 1 < ‖w‖) : DifferentiableAt ℂ g w := by
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
    have hJ : DifferentiableAt ℂ joukowsky w := differentiableAt_joukowsky hw_ne
    have hdJ : DifferentiableAt ℂ (deriv joukowsky) w := by
      refine (((differentiableAt_const 1).sub ((differentiableAt_id.inv hw_ne).pow 2)).div_const 2
        ).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw_ne] with u hu
      have hdu : HasDerivAt (fun z : ℂ ↦ (z + z⁻¹) / 2) ((1 - u⁻¹ ^ 2) / 2) u := by
        simpa [inv_pow, sub_eq_add_neg] using
          ((hasDerivAt_id' u).add (hasDerivAt_inv hu)).div_const (2 : ℂ)
      rw [show joukowsky = fun z : ℂ ↦ (z + z⁻¹) / 2 from funext joukowsky_def, hdu.deriv]
      simp only [Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id_eq]
    have hQ_ne : Q_ℂ.eval (joukowsky w) ≠ 0 := by
      rw [hQ_fac]
      exact mul_ne_zero (ofReal_ne_zero.mpr hlc)
        (nodalPoly_ne_zero_of_forall_ne fun j ↦ not_Icc hw (hx_Icc j))
    exact ((P_ℂ.differentiableAt.comp w hJ).div
      ((Q_ℂ.differentiableAt.comp w hJ).mul (hJ.sub_const (x₀ : ℂ)))
      (mul_ne_zero hQ_ne (sub_ne_zero.mpr (not_Icc hw hx₀)))).mul hdJ
  have hR_eq (R : ℝ) (hρR : ρ ≤ R) : ∮ w in C(0, ρ), g w = ∮ w in C(0, R), g w := by
    refine (circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hρ0 hρR Set.countable_empty (fun w hw ↦ ?_) (fun w hw ↦ ?_)).symm
    · simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hw
      exact (hg_diff (hρ.trans_le hw.2)).continuousAt.continuousWithinAt
    · simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hw
      exact hg_diff (hρ.trans hw.1.2)
  let C_P : ℝ := ∑ k ∈ Finset.range (n + 1), ‖P_ℂ.coeff k‖
  have hCP_nn : 0 ≤ C_P := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let c_Q : ℝ := ‖(Q.leadingCoeff : ℂ)‖
  have hc_Q : 0 < c_Q := norm_pos_iff.mpr (ofReal_ne_zero.mpr hlc)
  have hP_deg : P_ℂ.natDegree ≤ n :=
    Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_map_le).trans hp)
  have hP_ub {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖P_ℂ.eval z‖ ≤ C_P * ‖z‖ ^ n := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
    calc ‖∑ k ∈ Finset.range (n + 1), P_ℂ.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖P_ℂ.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), ‖P_ℂ.coeff k‖ * ‖z‖ ^ n :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (norm_nonneg _)
      _ = C_P * ‖z‖ ^ n := by rw [← Finset.sum_mul]
  have hQ_lb {z : ℂ} (hz : 2 ≤ ‖z‖) : c_Q * (‖z‖ / 2) ^ (n + 1) ≤ ‖Q_ℂ.eval z‖ := by
    rw [hQ_fac, norm_mul, nodalPoly_def, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ hc_Q.le
    calc (‖z‖ / 2) ^ (n + 1)
        = ∏ _j : Fin (n + 1), (‖z‖ / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin (n + 1), ‖z - (x j : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun j _ ↦ by
            have hxj : ‖(x j : ℂ)‖ ≤ 1 := by
              rw [norm_real, Real.norm_eq_abs]; exact abs_le.mpr (hx_Icc j)
            linarith [norm_sub_norm_le z (x j : ℂ)]
  have hdJ_ub {w : ℂ} (hw : 2 ≤ ‖w‖) : ‖deriv joukowsky w‖ ≤ 1 := by
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdu : HasDerivAt (fun z : ℂ ↦ (z + z⁻¹) / 2) ((1 - w⁻¹ ^ 2) / 2) w := by
      simpa [inv_pow, sub_eq_add_neg] using
        ((hasDerivAt_id' w).add (hasDerivAt_inv hw_ne)).div_const (2 : ℂ)
    rw [show joukowsky = fun z : ℂ ↦ (z + z⁻¹) / 2 from funext joukowsky_def,
      hdu.deriv, norm_div, norm_ofNat]
    have hinv : ‖-(w⁻¹ ^ 2)‖ ≤ 1 := by
      rw [norm_neg, norm_pow, norm_inv]
      exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg w)) (inv_le_one_of_one_le₀ (by linarith))
    have htri : ‖(1 : ℂ) - w⁻¹ ^ 2‖ ≤ 1 + 1 := by
      rw [sub_eq_add_neg]
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    linarith
  let M_const : ℝ := 16 * C_P * 2 ^ (n + 2) / c_Q
  have hM_nn : 0 ≤ M_const := by positivity
  have hnorm_le (R : ℝ) (hR8 : 8 ≤ R) (hρR : ρ ≤ R) :
      ‖∮ w in C(0, ρ), g w‖ ≤ 2 * Real.pi * M_const / R := by
    rw [hR_eq R hρR]
    have hR0 : 0 < R := by linarith
    have hbd (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) : ‖g w‖ ≤ M_const / R ^ 2 := by
      have hnw : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
      have hJz_lb : R / 4 ≤ ‖joukowsky w‖ := by
        rw [joukowsky_def, norm_div, norm_ofNat]
        have hinv : ‖-w⁻¹‖ ≤ 1 := by
          rw [norm_neg, norm_inv, hnw]; exact inv_le_one_of_one_le₀ (by linarith)
        have htri : ‖w‖ - ‖-w⁻¹‖ ≤ ‖w + w⁻¹‖ := by
          simpa only [sub_neg_eq_add] using norm_sub_norm_le w (-w⁻¹)
        linarith
      have hsub_lb : ‖joukowsky w‖ / 2 ≤ ‖joukowsky w - (x₀ : ℂ)‖ := by
        have hx₀n : ‖(x₀ : ℂ)‖ ≤ 1 := by
          rw [norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx₀
        linarith [norm_sub_norm_le (joukowsky w) (x₀ : ℂ)]
      have hden_pos : 0 < c_Q * (‖joukowsky w‖ / 2) ^ (n + 1) * (‖joukowsky w‖ / 2) :=
        mul_pos (mul_pos hc_Q (pow_pos (by linarith) _)) (by linarith)
      have hden_nn : 0 ≤ ‖Q_ℂ.eval (joukowsky w)‖ * ‖joukowsky w - (x₀ : ℂ)‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hg_norm : ‖g w‖ ≤
          (C_P * ‖joukowsky w‖ ^ n) /
            (c_Q * (‖joukowsky w‖ / 2) ^ (n + 1) * (‖joukowsky w‖ / 2)) := by
        dsimp [g]; rw [norm_mul, norm_div, norm_mul]
        calc _ ≤ ‖P_ℂ.eval (joukowsky w)‖ /
                  (‖Q_ℂ.eval (joukowsky w)‖ * ‖joukowsky w - (x₀ : ℂ)‖) * 1 :=
              mul_le_mul_of_nonneg_left (hdJ_ub (by linarith)) (div_nonneg (norm_nonneg _) hden_nn)
          _ = ‖P_ℂ.eval (joukowsky w)‖ /
                (‖Q_ℂ.eval (joukowsky w)‖ * ‖joukowsky w - (x₀ : ℂ)‖) := mul_one _
          _ ≤ _ := div_le_div₀ (mul_nonneg hCP_nn (by positivity)) (hP_ub (by linarith)) hden_pos
                (mul_le_mul (hQ_lb (by linarith)) hsub_lb (by positivity) (by positivity))
      refine hg_norm.trans ?_
      have hJz_ne : ‖joukowsky w‖ ≠ 0 := by linarith
      rw [show (C_P * ‖joukowsky w‖ ^ n) /
              (c_Q * (‖joukowsky w‖ / 2) ^ (n + 1) * (‖joukowsky w‖ / 2)) =
            (C_P * 2 ^ (n + 2)) / (c_Q * ‖joukowsky w‖ ^ 2) by
          rw [div_pow, pow_succ', pow_succ']; field_simp [hc_Q.ne', hJz_ne]; ring]
      dsimp [M_const]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : R ^ 2 ≤ 16 * ‖joukowsky w‖ ^ 2 := by nlinarith
      calc C_P * 2 ^ (n + 2) * (c_Q * R ^ 2)
          ≤ C_P * 2 ^ (n + 2) * (c_Q * (16 * ‖joukowsky w‖ ^ 2)) := by gcongr
        _ = 16 * C_P * 2 ^ (n + 2) * (c_Q * ‖joukowsky w‖ ^ 2) := by ring
    calc ‖∮ w in C(0, R), g w‖ ≤ 2 * Real.pi * R * (M_const / R ^ 2) :=
          circleIntegral.norm_integral_le_of_norm_le_const hR0.le hbd
      _ = 2 * Real.pi * M_const / R := by field_simp [hR0.ne']
  by_contra hne0
  have hpos : 0 < ‖∮ w in C(0, ρ), g w‖ := norm_pos_iff.mpr hne0
  let R : ℝ := max (max ρ 8) (2 * Real.pi * M_const / (‖∮ w in C(0, ρ), g w‖ / 2) + 1)
  have h1 := hnorm_le R (le_trans (le_max_right ρ 8) (le_max_left (max ρ 8) _))
    (le_trans (le_max_left ρ 8) (le_max_left (max ρ 8) _))
  have hR_gt : 2 * Real.pi * M_const / (‖∮ w in C(0, ρ), g w‖ / 2) < R :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hR0 : 0 < R := by
    have : 8 ≤ R := le_trans (le_max_right ρ 8) (le_max_left (max ρ 8) _)
    linarith
  rw [le_div_iff₀ hR0] at h1; rw [div_lt_iff₀ (half_pos hpos)] at hR_gt; nlinarith

/-- **Hermite's contour integral on the Bernstein ellipse** (eq. `(2.19)`,
`ExpConv-arXiv-Sept2011.tex:385`) for
the Lagrange interpolation remainder `(u - I_n u)(x_0)` on `[-1, 1]`. -/
theorem hermite_ellipse_sub_interp {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) {n : ℕ} {Q : ℝ[X]}
    (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ} (hx_inj : Function.Injective x)
    (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (hx_root : ∀ j, Q.eval (x j) = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    ((u (x₀ : ℂ)).re -
      (Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).eval x₀ : ℂ) =
    (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((Q.eval x₀ : ℝ) : ℂ) /
        (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
      (u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))) *
      deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨R, hρR, hRU⟩ := exists_gt_bernsteinEllipse_subset hρ hU hρU
  obtain ⟨hlc, hQ_fac⟩ := poly_map_eq_C_mul_nodalPoly hQ_deg hx_inj hx_root
  have hherm := sub_banachLagrangeInterpolant_eq_circleIntegral hρ hρR (hu.mono hRU)
    hx_inj hx_Icc (ofReal_Icc_subset_bernsteinEllipse hρ ⟨x₀, hx₀, rfl⟩)
  have hux₀ : ((u (x₀ : ℂ)).re : ℂ) = u (x₀ : ℂ) := Complex.ext rfl ((hu_real x₀ hx₀).symm)
  have hpx₀ : (((Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).eval x₀ : ℝ) : ℂ) =
      banachLagrangeInterpolant x u (x₀ : ℂ) := by
    rw [ofReal_poly_eval, lagrange_interpolate_map_eval hu_real hx_Icc (x₀ : ℂ)]
  rw [hux₀, hpx₀, hherm, smul_eq_mul, circleIntegral]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_joukowsky_circleMap_eq hρ0 θ, smul_eq_mul]
  have hQx₀ : ((Q.eval x₀ : ℝ) : ℂ) = (Q.leadingCoeff : ℂ) * nodalPoly x (x₀ : ℂ) := by
    rw [ofReal_poly_eval, hQ_fac]
  rw [hQx₀, hQ_fac _, mul_div_mul_left _ _ (ofReal_ne_zero.mpr hlc)]; ring

/-- **Hermite's contour integral for nodal derivatives** (eq. `(2.20)`,
`ExpConv-arXiv-Sept2011.tex:392`) at
every node `x j` of `Q_{n+1}`. -/
theorem hermite_ellipse_deriv_sub_interp_at_node {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) {n : ℕ} {Q : ℝ[X]}
    (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ} (hx_inj : Function.Injective x)
    (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (hx_root : ∀ j, Q.eval (x j) = 0)
    (j : Fin (n + 1)) :
    (deriv (fun t : ℝ ↦ (u t).re) (x j) -
      (Lagrange.interpolate Finset.univ x (fun k ↦ (u (x k)).re)).derivative.eval (x j) : ℂ) =
    (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((Q.derivative.eval (x j) : ℝ) : ℂ) /
        (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
      (u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - (x j : ℂ))) *
      deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨R, hρR, hRU⟩ := exists_gt_bernsteinEllipse_subset hρ hU hρU
  obtain ⟨hlc, hQ_fac⟩ := poly_map_eq_C_mul_nodalPoly hQ_deg hx_inj hx_root
  let P_ℝ : ℝ[X] := Lagrange.interpolate Finset.univ x (fun k ↦ (u (x k)).re)
  let P_ℂ : ℂ[X] := P_ℝ.map (algebraMap ℝ ℂ)
  let z₀ : ℂ := (x j : ℂ)
  have hz₀_mem : z₀ ∈ bernsteinEllipse ρ :=
    ofReal_Icc_subset_bernsteinEllipse hρ ⟨x j, hx_Icc j, rfl⟩
  have hu_at : HasDerivAt u (deriv u z₀) z₀ :=
    ((hu z₀ (hρU (subset_closure hz₀_mem))).differentiableAt
      (hU.mem_nhds (hρU (subset_closure hz₀_mem)))).hasDerivAt
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) ((1 : ℝ) : ℂ) (x j) :=
    (hasDerivAt_id (x j)).ofReal_comp
  have hu_real_at : HasDerivAt (fun t : ℝ ↦ u (t : ℂ)) (deriv u z₀) (x j) := by
    simpa only [Function.comp_def, ofReal_one, one_smul] using hu_at.scomp (x j) hofReal
  have hu_re_deriv : deriv (fun t : ℝ ↦ (u t).re) (x j) = (deriv u z₀).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x j) hu_real_at).deriv
  have hu_im_deriv : (deriv u z₀).im = 0 := by
    have hd2 : HasDerivAt (fun t : ℝ ↦ (u (t : ℂ)).im) ((deriv u z₀).im) (x j) :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (x j) hu_real_at
    let d : ℝ := if x j ≤ 0 then 1 else -1
    let s : ℕ → ℝ := fun m ↦ x j + d / ((m : ℝ) + 2)
    have hs_mem (m : ℕ) : s m ∈ Icc (-1 : ℝ) 1 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hinv_le : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hm2
      have hinv_pos : 0 < 1 / ((m : ℝ) + 2) := by positivity
      have hxj1 : -1 ≤ x j := (hx_Icc j).1; have hxj2 : x j ≤ 1 := (hx_Icc j).2
      dsimp [s, d]; split_ifs with hle
      · exact ⟨by linarith, by linarith⟩
      · have hgt : 0 < x j := lt_of_not_ge hle
        rw [neg_div]; exact ⟨by linarith, by linarith⟩
    have hs_ne (m : ℕ) : s m ≠ x j := by
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      dsimp [s, d]; split_ifs <;> intro h
      · linarith [div_pos zero_lt_one hm2]
      · linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hm2]
    have hs_tend : Tendsto s atTop (𝓝 (x j)) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        convert h0 using 2 with m; push_cast; ring
      have h2 : Tendsto (fun m : ℕ ↦ d / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, one_mul, mul_zero] using h1.const_mul d
      simpa only [s, add_zero] using tendsto_const_nhds.add h2
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd2).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend
        (Eventually.of_forall hs_ne))
    have hzero : (fun m : ℕ ↦ slope (fun t : ℝ ↦ (u (t : ℂ)).im) (x j) (s m)) = fun _ ↦ 0 := by
      ext m; simp [slope, hu_real (s m) (hs_mem m), hu_real (x j) (hx_Icc j)]
    rw [Function.comp_def, hzero] at hslope
    exact tendsto_nhds_unique hslope tendsto_const_nhds
  let f : ℂ → ℂ := fun z ↦ u z - P_ℂ.eval z
  have hf_deriv : deriv f z₀ =
      ((deriv (fun t : ℝ ↦ (u t).re) (x j) - P_ℝ.derivative.eval (x j) : ℝ) : ℂ) := by
    have hd : HasDerivAt f (deriv u z₀ - P_ℂ.derivative.eval z₀) z₀ := hu_at.sub (P_ℂ.hasDerivAt z₀)
    have hdu_eq : deriv u z₀ = ((deriv (fun t : ℝ ↦ (u t).re) (x j) : ℝ) : ℂ) :=
      Complex.ext (by simp [hu_re_deriv]) (by simp [hu_im_deriv])
    have hdP_eq : P_ℂ.derivative.eval z₀ = ((P_ℝ.derivative.eval (x j) : ℝ) : ℂ) := by
      rw [ofReal_poly_eval, Polynomial.derivative_map]
    rw [hd.deriv, hdu_eq, hdP_eq, Complex.ofReal_sub]
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_bernsteinEllipse hρ).mem_nhds hz₀_mem)
  let nodalErase : ℂ → ℂ := fun z ↦ ∏ i ∈ Finset.univ.erase j, (z - (x i : ℂ))
  let H : ℂ → ℂ := fun z ↦ (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((nodalErase z / nodalPoly x (joukowsky (circleMap 0 ρ θ))) *
      (u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - z))) *
      deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ
  have hf_eq_on : ∀ z ∈ closedBall z₀ δ, f z = (z - z₀) * H z := by
    intro z hz
    have hherm := sub_banachLagrangeInterpolant_eq_circleIntegral hρ hρR (hu.mono hRU)
      hx_inj hx_Icc (hδ_sub hz)
    change u z - P_ℂ.eval z = (z - z₀) * H z
    rw [lagrange_interpolate_map_eval hu_real hx_Icc z, hherm, smul_eq_mul, circleIntegral]
    dsimp [H]; rw [mul_left_comm (z - z₀) (2 * Real.pi * I)⁻¹]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_joukowsky_circleMap_eq hρ0 θ, nodalPoly_def,
      ← Finset.mul_prod_erase Finset.univ (fun i : Fin (n + 1) ↦ z - (x i : ℂ))
        (Finset.mem_univ j)]
    dsimp [nodalErase, z₀]; ring
  have hH_cont : ContinuousAt H z₀ :=
    continuousAt_two_pi_I_inv_integral_of_continuousOn hδ
      (continuousOn_nodalErase_kernel hρ hρU hu hx_Icc j hδ_sub)
  have hf_deriv_H : deriv f z₀ = H z₀ := by
    have hd_prod : HasDerivAt (fun z ↦ (z - z₀) * H z) (H z₀) z₀ := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine (hH_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hne
      simp [slope, inv_mul_cancel_left₀ (sub_ne_zero.mpr hne)]
    exact (hd_prod.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.closedBall_mem_nhds z₀ hδ) hf_eq_on)).deriv
  have hQ_deriv_eq : ((Q.derivative.eval (x j) : ℝ) : ℂ) =
      (Q.leadingCoeff : ℂ) * nodalErase z₀ := by
    let Q_ℂ : ℂ[X] := Q.map (algebraMap ℝ ℂ)
    let N_erase : ℂ[X] := ∏ i ∈ Finset.univ.erase j, (X - C (x i : ℂ))
    have hQ_poly_eq : Q_ℂ = C (Q.leadingCoeff : ℂ) * ((X - C z₀) * N_erase) := by
      refine Polynomial.eq_of_infinite_eval_eq Q_ℂ _ fun hfin ↦ Set.infinite_univ
        (hfin.subset fun z _ ↦ ?_)
      change Q_ℂ.eval z = (C (Q.leadingCoeff : ℂ) * ((X - C z₀) * N_erase)).eval z
      rw [hQ_fac z, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, nodalPoly_def]
      congr 1; simp only [N_erase, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact (Finset.mul_prod_erase Finset.univ (fun i : Fin (n + 1) ↦ z - (x i : ℂ))
        (Finset.mem_univ j)).symm
    have hd_eval : Q_ℂ.derivative.eval z₀ = (Q.leadingCoeff : ℂ) * nodalErase z₀ := by
      rw [hQ_poly_eq, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
        Polynomial.derivative_X_sub_C]
      simp [N_erase, nodalErase, Polynomial.eval_prod]
    rw [ofReal_poly_eval, ← Polynomial.derivative_map, hd_eval]
  rw [← Complex.ofReal_sub, ← hf_deriv, hf_deriv_H]; dsimp [H]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [hQ_deriv_eq, hQ_fac _, mul_div_mul_left _ _ (ofReal_ne_zero.mpr hlc)]

/-- **Pointwise interpolation error bound on the Bernstein ellipse** (eqs. `(4.3)`, `(4.20)`,
`ExpConv-arXiv-Sept2011.tex:909,1093`). -/
theorem abs_sub_interp_le_of_ellipse {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) {n : ℕ} {Q : ℝ[X]}
    (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ} (hx_inj : Function.Injective x)
    (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (hx_root : ∀ j, Q.eval (x j) = 0)
    {m_Q M_ρ : ℝ} (hm_Q : 0 < m_Q)
    (hQ_lb : ∀ z ∈ bernsteinEllipseBoundary ρ, m_Q ≤ ‖(Q.map (algebraMap ℝ ℂ)).eval z‖)
    (hM_ρ : 0 ≤ M_ρ) (hu_ub : ∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    |(u (x₀ : ℂ)).re -
      (Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).eval x₀| ≤
    (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) * (|Q.eval x₀| / m_Q) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    hermite_ellipse_sub_interp hρ hU hρU hu hu_real hQ_deg hx_inj hx_Icc hx_root hx₀]
  exact norm_two_pi_I_inv_mul_integral_ellipse_le hρ hm_Q hQ_lb hM_ρ hu_ub hx₀

/-- **Nodal derivative error bound on the Bernstein ellipse** (eqs. `(4.12)`, `(4.21)`,
`ExpConv-arXiv-Sept2011.tex:1010,1118`). -/
theorem abs_deriv_sub_interp_at_node_le_of_ellipse {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hU : IsOpen U) (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u U) (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0)
    {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ}
    (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1)
    (hx_root : ∀ j, Q.eval (x j) = 0) {m_Q M_ρ : ℝ} (hm_Q : 0 < m_Q)
    (hQ_lb : ∀ z ∈ bernsteinEllipseBoundary ρ, m_Q ≤ ‖(Q.map (algebraMap ℝ ℂ)).eval z‖)
    (hM_ρ : 0 ≤ M_ρ) (hu_ub : ∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ)
    (j : Fin (n + 1)) :
    |deriv (fun t : ℝ ↦ (u t).re) (x j) -
      (Lagrange.interpolate Finset.univ x (fun k ↦ (u (x k)).re)).derivative.eval (x j)| ≤
    (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
      (|Q.derivative.eval (x j)| / m_Q) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    hermite_ellipse_deriv_sub_interp_at_node hρ hU hρU hu hu_real hQ_deg hx_inj hx_Icc hx_root j]
  exact norm_two_pi_I_inv_mul_integral_ellipse_le hρ hm_Q hQ_lb hM_ρ hu_ub (hx_Icc j)

end MainTheorems

end Papers.arxiv_1109_5509
