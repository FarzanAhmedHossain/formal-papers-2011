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

public import Papers.arxiv_1109_5509.EllipseAsymptotics
public import Papers.arxiv_1109_5509.HermiteContour

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Minimum-Modulus Bounds and Shared Polynomial/Contour Helpers on Bernstein Ellipses

Formalizes positive minimum-modulus lower bounds on the Bernstein ellipse boundary `∂E_ρ` for
general nodal polynomials with roots in `[-1, 1]` and for `C_{n+1}^λ`, together with the
shared polynomial factorization, ellipse-thickening, and asymptotic ratio lemmas used across
Section 4 of Xie, Wang, and Zhao (`arXiv:1109.5509`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1109.5509».exists_pos_inf_norm_eval_joukowsky`: strict positivity of
  `inf_{z ∈ ∂E_ρ} ‖Q(z)‖` for any polynomial `Q` of degree `n + 1` with `n + 1` distinct roots in
  `[-1, 1]`.
* `Papers.«arxiv-1109.5509».exists_pos_inf_norm_gegenbauerPoly_ellipse`: minimum-modulus bound on
  `∂E_ρ` for `Q(z) = C_{n+1}^λ(z)` (`λ > -1/2`, `λ ≠ 0`).
* `Papers.«arxiv-1109.5509».gegenbauerMinMod`,
  `Papers.«arxiv-1109.5509».gegenbauerMinMod_spec`,
  `Papers.«arxiv-1109.5509».gegenbauerMinMod_ratio_eventually_ge`: canonical minimum modulus and
  asymptotic ratio lower bound from `(4.6)`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Section 4 (`\label{HermiteSP10}`, `\label{newconse}`, `\label{minCestGL}`):
    `exists_pos_inf_norm_eval_joukowsky`, `exists_pos_inf_norm_gegenbauerPoly_ellipse`,
    `gegenbauerMinMod_ratio_eventually_ge`.

-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Nat Real

namespace Papers.arxiv_1109_5509

section SharedContourHelpers

/-- Real-to-complex polynomial evaluation bridge `((P.eval t : ℝ) : ℂ) = (P.map ℝ→ℂ).eval t`. -/
theorem ofReal_poly_eval (P : ℝ[X]) (t : ℝ) :
    ((P.eval t : ℝ) : ℂ) = (P.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  push_cast; rfl

/-- Real-to-complex bridge for real Lagrange interpolation on nodes in `[-1, 1]`. -/
theorem lagrange_interpolate_map_eval {n : ℕ} {x : Fin (n + 1) → ℝ} {u : ℂ → ℂ}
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

/-- Nodal polynomial factorization `Q(z) = leadingCoeff(Q) * nodalPoly x z` for degree `n + 1`
polynomials with `n + 1` distinct roots `x`. -/
theorem poly_map_eq_C_mul_nodalPoly {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1)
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

/-- Enlarging a closed Bernstein ellipse inside an open neighborhood `U`: there exists `R > ρ`
with `bernsteinEllipse R ⊆ U`. -/
theorem exists_gt_bernsteinEllipse_subset {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) :
    ∃ R : ℝ, ρ < R ∧ bernsteinEllipse R ⊆ U := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set a : ℝ := bernsteinSemiMajor ρ
  set b : ℝ := bernsteinSemiMinor ρ
  have ha_pos : 0 < a := bernsteinSemiMajor_pos hρ0
  have hb_pos : 0 < b := bernsteinSemiMinor_pos hρ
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
  have haR_pos : 0 < aR := bernsteinSemiMajor_pos (zero_lt_one.trans hR1)
  have hbR_pos : 0 < bR := bernsteinSemiMinor_pos hR1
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
  have hab_sum : (aR - a) + (bR - b) = R - ρ := by
    simp only [a, b, aR, bR, bernsteinSemiMajor_def, bernsteinSemiMinor_def]; ring
  have hRδ : R - ρ ≤ δ / 2 := by dsimp [R]; linarith [min_le_right (1 : ℝ) (δ / 2)]
  linarith [Complex.norm_le_abs_re_add_abs_im (z - z')]

/-- Exact natural degree `natDegree (C_k^λ) = k` for `-1/2 < λ` (`λ ≠ 0`). -/
theorem natDegree_gegenbauerPoly_of_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam)
    (hne : lam ≠ 0) (k : ℕ) :
    (gegenbauerPoly ℝ lam k).natDegree = k := by
  refine le_antisymm (natDegree_gegenbauerPoly_le ℝ lam k) (le_natDegree_of_ne_zero ?_)
  rw [coeff_gegenbauerPoly_self_eq]
  exact mul_ne_zero (by positivity) (gegenbauerCoeff_ne_zero hlam hne k)

/-- Nonvanishing of `Real.Gamma lam` for `-1/2 < λ` (`λ ≠ 0`). -/
theorem gamma_ne_zero_of_neg_half_lt {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    Real.Gamma lam ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro h0
    have h1 := Real.Gamma_add_one hne
    have hpos : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [h0, mul_zero] at h1; linarith
  · exact (Real.Gamma_pos_of_pos hgt).ne'

/-- Magnitude identity `|λ| * |Γ(λ)| = Γ(λ + 1)` for `-1/2 < λ` (`λ ≠ 0`). -/
theorem abs_gamma_mul_self_of_neg_half_lt {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    |lam| * |Real.Gamma lam| = Real.Gamma (lam + 1) := by
  rw [← abs_mul, ← Real.Gamma_add_one hne,
    abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]

/-- Asymptotic convergence `min (b n) 1 → 1` when `1 - η ≤ b n` eventually for `η ∈ (0, 1)`. -/
theorem tendsto_min_one_of_eventually_one_sub_le {b : ℕ → ℝ}
    (hb_ev : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, 1 - η ≤ b n) :
    Tendsto (fun n ↦ min (b n) 1) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb_ev η hη0 hη1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : 1 - η ≤ b n := hN n hn
  have h2 : 1 - η ≤ min (b n) 1 := le_min h1 (by linarith)
  have h3 : min (b n) 1 ≤ 1 := min_le_right _ _
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h3), neg_sub]
  linarith [min_le_left (ε / 2) (1 / 2)]

/-- Unshifted endpoint asymptotic `C_n^μ(1) / (n^{2μ - 1} / Γ(2μ)) → 1` for `0 < μ`. -/
theorem tendsto_eval_one_gegenbauerPoly_asymptotic {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun n : ℕ ↦
        (gegenbauerPoly ℝ μ n).eval 1 / ((n : ℝ) ^ (2 * μ - 1) / Real.Gamma (2 * μ)))
      atTop (𝓝 1) := by
  have hlim0 := eval_one_gegenbauerPoly_asymptotic hμ
  have hlim_shift : Tendsto (fun m : ℕ ↦
      (gegenbauerPoly ℝ μ (m + 1)).eval 1 /
        (((m + 1 : ℕ) : ℝ) ^ (2 * μ - 1) / Real.Gamma (2 * μ))) atTop (𝓝 1) := by
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (2 * μ - 1))
        atTop (𝓝 1) := by
      have hb : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ ↦ 1 + (1 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
        have heq : (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) =ᶠ[atTop]
            fun m : ℕ ↦ (1 + (1 : ℝ) / (m : ℝ))⁻¹ := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
          push_cast; field_simp [hm0]
        exact (hinv.inv₀ one_ne_zero).congr' heq.symm |>.trans (by simp)
      simpa using hb.rpow_const (Or.inl one_ne_zero)
    have hmul : Tendsto (fun m : ℕ ↦
        ((gegenbauerPoly ℝ μ (m + 1)).eval 1 / ((m : ℝ) ^ (2 * μ - 1) / Real.Gamma (2 * μ))) *
          ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (2 * μ - 1)) atTop (𝓝 1) := by
      simpa using hlim0.mul hratio
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hΓ : Real.Gamma (2 * μ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [Real.div_rpow hm_pos.le hm1_pos.le]
    field_simp [(Real.rpow_pos_of_pos hm_pos _).ne',
      (Real.rpow_pos_of_pos hm1_pos _).ne', hΓ]
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_shift

/-- Derivative of the Joukowsky map composed with `circleMap 0 ρ`. -/
theorem deriv_joukowsky_circleMap_eq {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ =
      deriv joukowsky (circleMap 0 ρ θ) * deriv (circleMap 0 ρ) θ := by
  have hcm0 : circleMap 0 ρ θ ≠ 0 := by simp [circleMap, hρ.ne', Complex.exp_ne_zero]
  have hd := (differentiableAt_joukowsky hcm0).hasDerivAt.scomp θ (hasDerivAt_circleMap 0 ρ θ)
  rw [show (joukowsky ∘ circleMap 0 ρ) = fun t : ℝ ↦ joukowsky (circleMap 0 ρ t) from rfl] at hd
  rw [hd.deriv, (hasDerivAt_circleMap 0 ρ θ).deriv, smul_eq_mul, mul_comm]

/-- Continuity of `θ ↦ joukowsky (circleMap 0 ρ θ)`. -/
theorem continuous_joukowsky_circleMap (ρ : ℝ) :
    Continuous (fun θ : ℝ ↦ joukowsky (circleMap 0 ρ θ)) := by
  have heq : (fun θ : ℝ ↦ joukowsky (circleMap 0 ρ θ)) = fun θ ↦
      ((bernsteinSemiMajor ρ * Real.cos θ : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.sin θ : ℝ) : ℂ) * I :=
    funext (joukowsky_circleMap_eq ρ)
  rw [heq]; fun_prop

/-- Continuity of `deriv (fun s ↦ joukowsky (circleMap 0 ρ s))`. -/
theorem continuous_deriv_joukowsky_circleMap (ρ : ℝ) :
    Continuous (deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s))) := by
  have heq : deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) = fun θ ↦
      ((bernsteinSemiMajor ρ * (-Real.sin θ) : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.cos θ : ℝ) : ℂ) * I := by
    ext θ
    have hfun : (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) = fun s ↦
        ((bernsteinSemiMajor ρ * Real.cos s : ℝ) : ℂ) +
          ((bernsteinSemiMinor ρ * Real.sin s : ℝ) : ℂ) * I :=
      funext (joukowsky_circleMap_eq ρ)
    rw [hfun]
    exact ((((Real.hasDerivAt_cos θ).const_mul _).ofReal_comp).add
      ((((Real.hasDerivAt_sin θ).const_mul _).ofReal_comp).mul_const I)).deriv
  rw [heq]; fun_prop

end SharedContourHelpers

section MinimumModulus

/-- Strict positivity and infimum characterization of `‖Q(z)‖` on the Bernstein ellipse boundary
`∂E_ρ` for any `Q : ℝ[X]` of degree `n + 1` with `n + 1` distinct roots in `[-1, 1]`. -/
theorem exists_pos_inf_norm_eval_joukowsky {ρ : ℝ} (hρ : 1 < ρ) {n : ℕ} {Q : ℝ[X]}
    (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ} (hx_inj : Function.Injective x)
    (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (hx_root : ∀ j, Q.eval (x j) = 0) :
    ∃ m_Q > 0,
      (∀ z ∈ bernsteinEllipseBoundary ρ, m_Q ≤ ‖(Q.map (algebraMap ℝ ℂ)).eval z‖) ∧
      m_Q = sInf ((fun w : ℂ ↦ ‖(Q.map (algebraMap ℝ ℂ)).eval (joukowsky w)‖) ''
        sphere (0 : ℂ) ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨hlc, hQ_fac⟩ := poly_map_eq_C_mul_nodalPoly hQ_deg hx_inj hx_root
  let S : Set ℝ :=
    (fun w : ℂ ↦ ‖(Q.map (algebraMap ℝ ℂ)).eval (joukowsky w)‖) '' sphere (0 : ℂ) ρ
  let m_Q : ℝ := sInf S
  have hS_ne : S.Nonempty :=
    ⟨_, ⟨(ρ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [abs_of_pos hρ0]), rfl⟩⟩
  have hc_pos : 0 < |Q.leadingCoeff| * (bernsteinDist ρ) ^ (n + 1) :=
    mul_pos (abs_pos.mpr hlc) (pow_pos (bernsteinDist_pos hρ) _)
  have hS_lb : ∀ y ∈ S, |Q.leadingCoeff| * (bernsteinDist ρ) ^ (n + 1) ≤ y := by
    rintro y ⟨w, hw, rfl⟩
    have hnw : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
    dsimp only
    rw [hQ_fac, norm_mul, Complex.norm_real, Real.norm_eq_abs, nodalPoly_def, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc (bernsteinDist ρ) ^ (n + 1)
        = ∏ _j : Fin (n + 1), bernsteinDist ρ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin (n + 1), ‖joukowsky w - (x j : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (bernsteinDist_pos hρ).le) fun j _ ↦
            norm_joukowsky_sub_ge_bernsteinDist hρ hnw (hx_Icc j)
  have hm_Q_pos : 0 < m_Q := lt_of_lt_of_le hc_pos (le_csInf hS_ne hS_lb)
  have hm_Q_lb : ∀ z ∈ bernsteinEllipseBoundary ρ, m_Q ≤ ‖(Q.map (algebraMap ℝ ℂ)).eval z‖ := by
    intro z hz
    obtain ⟨w, hnw, rfl⟩ := mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
    exact csInf_le ⟨0, by rintro y ⟨u, _, rfl⟩; exact norm_nonneg _⟩
      ⟨w, mem_sphere_zero_iff_norm.mpr hnw, rfl⟩
  exact ⟨m_Q, hm_Q_pos, hm_Q_lb, rfl⟩

/-- Minimum-modulus lower bound on `∂E_ρ` for `Q(z) = C_{n+1}^λ(z)` (`λ > -1/2`, `λ ≠ 0`). -/
theorem exists_pos_inf_norm_gegenbauerPoly_ellipse {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (n : ℕ) :
    ∃ m_Q > 0,
      (∀ z ∈ bernsteinEllipseBoundary ρ,
        m_Q ≤ ‖((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval z‖) ∧
      m_Q = sInf ((fun w : ℂ ↦
        ‖((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval (joukowsky w)‖) ''
          sphere (0 : ℂ) ρ) :=
  exists_pos_inf_norm_eval_joukowsky hρ
    (natDegree_gegenbauerPoly_of_ne_zero hlam hne (n + 1))
    (injective_gegenbauerGaussNodes hlam n) (gegenbauerGaussNodes_mem_Icc hlam n)
    (eval_gegenbauerPoly_gegenbauerGaussNodes hlam n)

/-- Infimum modulus `min_{z ∈ ∂E_ρ} ‖C_{n+1}^λ(z)‖` along the Bernstein ellipse boundary `∂E_ρ`. -/
@[expose] noncomputable def gegenbauerMinMod (ρ lam : ℝ) (n : ℕ) : ℝ :=
  sInf ((fun w : ℂ ↦
    ‖((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval (joukowsky w)‖) ''
      sphere (0 : ℂ) ρ)

/-- Definitional expansion of `gegenbauerMinMod`. -/
theorem gegenbauerMinMod_def (ρ lam : ℝ) (n : ℕ) :
    gegenbauerMinMod ρ lam n =
      sInf ((fun w : ℂ ↦
        ‖((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval (joukowsky w)‖) ''
          sphere (0 : ℂ) ρ) :=
  rfl

/-- Strict positivity and boundary lower-bound property of `gegenbauerMinMod`. -/
theorem gegenbauerMinMod_spec {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : -1 / 2 < lam)
    (hne : lam ≠ 0) (n : ℕ) :
    0 < gegenbauerMinMod ρ lam n ∧
      ∀ z ∈ bernsteinEllipseBoundary ρ,
        gegenbauerMinMod ρ lam n ≤
          ‖((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval z‖ := by
  obtain ⟨m, hm_pos, hm_lb, hm_eq⟩ := exists_pos_inf_norm_gegenbauerPoly_ellipse hρ hlam hne n
  rw [gegenbauerMinMod_def, ← hm_eq]; exact ⟨hm_pos, hm_lb⟩

/-- Asymptotic ratio lower bound for `gegenbauerMinMod ρ lam n` from `(4.6)`. -/
theorem gegenbauerMinMod_ratio_eventually_ge {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n : ℕ in atTop,
      1 - η ≤ gegenbauerMinMod ρ lam n /
        ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam| *
          (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ (-lam) else (1 - ρ⁻¹ ^ 2) ^ (-lam))) := by
  intro η hη0 hη1
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1mr : 0 < 1 - ρ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hρ0.le]
  have hΓ_pos : 0 < |Real.Gamma lam| := abs_pos.mpr (gamma_ne_zero_of_neg_half_lt hlam hne)
  obtain ⟨N, hN⟩ := norm_eval_gegenbauerPoly_joukowsky_ge hρ hlam hne hη0 hη1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hn)
  have hB_pos : 0 < if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ (-lam) else (1 - ρ⁻¹ ^ 2) ^ (-lam) := by
    split_ifs <;> positivity
  have href_pos : 0 < (n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam| *
      (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ (-lam) else (1 - ρ⁻¹ ^ 2) ^ (-lam)) := by positivity
  rw [le_div_iff₀ href_pos, gegenbauerMinMod_def]
  refine le_csInf ⟨_, ⟨(ρ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [abs_of_pos hρ0]), rfl⟩⟩ ?_
  rintro y ⟨w, hw, rfl⟩
  dsimp only
  simpa only [mul_assoc] using hN n (le_of_max_le_left hn) w (mem_sphere_zero_iff_norm.mp hw)

end MinimumModulus

end Papers.arxiv_1109_5509
