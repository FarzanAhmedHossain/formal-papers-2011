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

public import Papers.arxiv_1109_5509.EllipseMinimumModulus

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiated Hermite Contour Integrals and Higher-Order Derivative Bounds

Formalizes the differentiated Hermite contour integral representation (eq. `(4.14)`,
`ExpConv-arXiv-Sept2011.tex:1030–1032`) and the general `k`-th order derivative error estimate on
`[-1, 1]` for any
nodal polynomial `Q` of degree `n + 1` with `n + 1` distinct roots in `[-1, 1]` (used in Remarks
4.2 and 4.3 of Xie, Wang, and Zhao, `arXiv:1109.5509`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.hermite_ellipse_deriv_sub_interp`: differentiated Hermite contour
  integral representation for `(u - I_n u)'(x₀)` on `[-1, 1]` (`eq. (4.14)`).
* `Papers.arxiv_1109_5509.abs_iteratedDeriv_sub_interp_le_of_ellipse`: general `k`-th order
  derivative error bound on `[-1, 1]` for arbitrary nodal polynomials `Q`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Eq. `(4.14)` (`ExpConv-arXiv-Sept2011.tex:1030–1032`): `hermite_ellipse_deriv_sub_interp`.
  - Remarks 4.2 and 4.3 (`ExpConv-arXiv-Sept2011.tex:1029–1049,1150–1152`):
    `abs_iteratedDeriv_sub_interp_le_of_ellipse`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped ContDiff Interval Nat Real

namespace Papers.arxiv_1109_5509

section GeneralHigherDeriv

private noncomputable def ellipseErrInt (ρ : ℝ) (Q : ℝ[X]) (u : ℂ → ℂ) (P : ℝ[X]) (r : ℕ)
    (t : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((P.eval t : ℝ) : ℂ) *
      ((u (joukowsky (circleMap 0 ρ θ)) /
          (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
        deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ) *
      (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ r

private lemma ofReal_Ioo_subset_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {t : ℝ}
    (ht : t ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    (t : ℂ) ∈ bernsteinEllipse ρ := by
  have ha : bernsteinSemiMajor ρ = 1 + bernsteinDist ρ := by
    rw [bernsteinSemiMajor_def, bernsteinDist_def]; ring
  have ha_pos : 0 < bernsteinSemiMajor ρ := bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have hδ : 0 < bernsteinDist ρ := bernsteinDist_pos hρ
  have ht_abs : |t| < bernsteinSemiMajor ρ := by
    rw [abs_lt, ha]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [mem_bernsteinEllipse_iff hρ]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  have h1 : |t / bernsteinSemiMajor ρ| < 1 := by
    rwa [abs_div, abs_of_pos ha_pos, div_lt_one ha_pos]
  nlinarith [sq_abs (t / bernsteinSemiMajor ρ), abs_nonneg (t / bernsteinSemiMajor ρ)]

private lemma dist_joukowsky_Ioo_ge {ρ θ t : ℝ} (hρ : 1 < ρ)
    (ht : t ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    bernsteinDist ρ / 2 ≤ ‖joukowsky (circleMap 0 ρ θ) - (t : ℂ)‖ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw : ‖circleMap 0 ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ0]
  set p : ℝ := max (-1) (min 1 t)
  have hp_Icc : p ∈ Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have htp : |t - p| ≤ bernsteinDist ρ / 2 := by
    dsimp [p]
    rcases le_or_gt t (-1) with h1 | h1
    · rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1, abs_of_nonpos (by linarith)]
      linarith [ht.1]
    · rcases le_or_gt t 1 with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1.le, sub_self, abs_zero]
        exact (half_pos (bernsteinDist_pos hρ)).le
      · rw [min_eq_left h2.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          abs_of_pos (sub_pos.mpr h2)]
        linarith [ht.2]
  have hdist := norm_joukowsky_sub_ge_bernsteinDist hρ hw hp_Icc
  have htri : ‖joukowsky (circleMap 0 ρ θ) - (p : ℂ)‖ - ‖(t : ℂ) - (p : ℂ)‖ ≤
      ‖joukowsky (circleMap 0 ρ θ) - (t : ℂ)‖ := by
    simpa [sub_sub_sub_cancel_right] using
      norm_sub_norm_le (joukowsky (circleMap 0 ρ θ) - (p : ℂ)) ((t : ℂ) - (p : ℂ))
  have htp_c : ‖(t : ℂ) - (p : ℂ)‖ = |t - p| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

private lemma hermite_ellipse_err_eq_Ioo {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) {n : ℕ} {Q : ℝ[X]}
    (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ} (hx_inj : Function.Injective x)
    (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (hx_root : ∀ j, Q.eval (x j) = 0)
    {t : ℝ} (ht : t ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    u (t : ℂ) - (((Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).eval t : ℝ) : ℂ) =
      ellipseErrInt ρ Q u Q 1 t := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨R, hρR, hRU⟩ := exists_gt_bernsteinEllipse_subset hρ hU hρU
  obtain ⟨hlc, hQ_fac⟩ := poly_map_eq_C_mul_nodalPoly hQ_deg hx_inj hx_root
  have hherm := sub_banachLagrangeInterpolant_eq_circleIntegral hρ hρR (hu.mono hRU)
    hx_inj hx_Icc (ofReal_Ioo_subset_bernsteinEllipse hρ ht)
  have hpx : (((Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).eval t : ℝ) : ℂ) =
      banachLagrangeInterpolant x u (t : ℂ) := by
    rw [ofReal_poly_eval, lagrange_interpolate_map_eval hu_real hx_Icc (t : ℂ)]
  rw [hpx, hherm, smul_eq_mul, circleIntegral, ellipseErrInt]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_joukowsky_circleMap_eq hρ0 θ, smul_eq_mul, pow_one]
  have hQt : ((Q.eval t : ℝ) : ℂ) = (Q.leadingCoeff : ℂ) * nodalPoly x (t : ℂ) := by
    rw [ofReal_poly_eval, hQ_fac]
  have hlc_c : (Q.leadingCoeff : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlc
  rw [hQt, hQ_fac _]
  rw [show (Q.leadingCoeff : ℂ) * nodalPoly x (t : ℂ) *
      (u (joukowsky (circleMap 0 ρ θ)) /
        ((Q.leadingCoeff : ℂ) * nodalPoly x (joukowsky (circleMap 0 ρ θ))) *
        (deriv joukowsky (circleMap 0 ρ θ) * deriv (circleMap 0 ρ) θ)) *
      (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ =
      ((Q.leadingCoeff : ℂ) * (nodalPoly x (t : ℂ) * u (joukowsky (circleMap 0 ρ θ)))) /
        ((Q.leadingCoeff : ℂ) * nodalPoly x (joukowsky (circleMap 0 ρ θ))) *
        (deriv joukowsky (circleMap 0 ρ θ) * deriv (circleMap 0 ρ) θ) *
        (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ by ring,
    mul_div_mul_left _ _ hlc_c]
  ring

private lemma continuous_ellipse_weight {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ}
    (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1)
    (hx_root : ∀ j, Q.eval (x j) = 0) :
    Continuous (fun θ : ℝ ↦
      (u (joukowsky (circleMap 0 ρ θ)) /
        (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
        deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨hlc, hQ_fac⟩ := poly_map_eq_C_mul_nodalPoly hQ_deg hx_inj hx_root
  have hJ := continuous_joukowsky_circleMap ρ
  have hdJ := continuous_deriv_joukowsky_circleMap ρ
  have huJ : Continuous (fun θ : ℝ ↦ u (joukowsky (circleMap 0 ρ θ))) :=
    hu.continuousOn.comp_continuous hJ fun θ ↦ hρU
      ((frontier_bernsteinEllipse hρ ▸ frontier_subset_closure)
        (joukowsky_mem_bernsteinEllipseBoundary (by rw [norm_circleMap_zero, abs_of_pos hρ0])))
  have hQ_ne : ∀ θ : ℝ, (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ)) ≠ 0 := by
    intro θ
    rw [hQ_fac]
    refine mul_ne_zero (ofReal_ne_zero.mpr hlc) (nodalPoly_ne_zero_of_forall_ne fun j heq ↦ ?_)
    exact Set.disjoint_left.mp (disjoint_bernsteinEllipseBoundary_ofReal_Icc hρ)
      (joukowsky_mem_bernsteinEllipseBoundary (by rw [norm_circleMap_zero, abs_of_pos hρ0]))
      ⟨x j, hx_Icc j, heq.symm⟩
  have hQ_cont : Continuous (fun θ : ℝ ↦
      (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) :=
    (Q.map (algebraMap ℝ ℂ)).differentiable.continuous.comp hJ
  exact (huJ.div hQ_cont hQ_ne).mul hdJ

private lemma hasDerivAt_ellipseErrInt {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ}
    (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1)
    (hx_root : ∀ j, Q.eval (x j) = 0) (P : ℝ[X]) (r : ℕ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    HasDerivAt (ellipseErrInt ρ Q u P r)
      (ellipseErrInt ρ Q u P.derivative r t₀ + (r : ℂ) * ellipseErrInt ρ Q u P (r + 1) t₀)
      t₀ := by
  set s : Set ℝ := Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)
  set K₀ : Set ℝ := Icc (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)
  let psi : ℝ → ℂ := fun θ ↦
    (u (joukowsky (circleMap 0 ρ θ)) /
      (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
      deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ
  have hpsi_cont : Continuous psi :=
    continuous_ellipse_weight hρ hρU hu hQ_deg hx_inj hx_Icc hx_root
  have hJ_cont : Continuous (fun θ : ℝ ↦ joukowsky (circleMap 0 ρ θ)) :=
    continuous_joukowsky_circleMap ρ
  let F : ℝ → ℝ → ℂ := fun t θ ↦
    ((P.eval t : ℝ) : ℂ) * psi θ * (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ r
  let F' : ℝ → ℝ → ℂ := fun t θ ↦
    ((P.derivative.eval t : ℝ) : ℂ) * psi θ * (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ r +
      (r : ℂ) * (((P.eval t : ℝ) : ℂ) * psi θ * (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ (r + 1))
  have hs_nhds : s ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hJ_ne : ∀ t ∈ s, ∀ θ : ℝ, joukowsky (circleMap 0 ρ θ) - (t : ℂ) ≠ 0 := fun t ht θ ↦ by
    have h1 := dist_joukowsky_Ioo_ge (θ := θ) hρ ht
    have h2 : 0 < bernsteinDist ρ / 2 := half_pos (bernsteinDist_pos hρ)
    exact norm_pos_iff.mp (h2.trans_le h1)
  have hF_cont : ∀ t ∈ s, Continuous (F t) := fun t ht ↦ by
    refine Continuous.mul (continuous_const.mul hpsi_cont) ?_
    exact ((hJ_cont.sub continuous_const).inv₀ (hJ_ne t ht)).pow r
  have hF'_cont : Continuous (F' t₀) := by
    have h1 : Continuous (fun θ ↦ ((P.derivative.eval t₀ : ℝ) : ℂ) * psi θ *
        (joukowsky (circleMap 0 ρ θ) - (t₀ : ℂ))⁻¹ ^ r) :=
      (continuous_const.mul hpsi_cont).mul
        (((hJ_cont.sub continuous_const).inv₀ (hJ_ne t₀ ht₀)).pow r)
    have h2 : Continuous (fun θ ↦ (r : ℂ) * (((P.eval t₀ : ℝ) : ℂ) * psi θ *
        (joukowsky (circleMap 0 ρ θ) - (t₀ : ℂ))⁻¹ ^ (r + 1))) :=
      continuous_const.mul ((continuous_const.mul hpsi_cont).mul
        (((hJ_cont.sub continuous_const).inv₀ (hJ_ne t₀ ht₀)).pow (r + 1)))
    exact h1.add h2
  obtain ⟨Bpsi, hBpsi⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hpsi_cont.continuousOn : ContinuousOn psi (Icc 0 (2 * Real.pi)))
  obtain ⟨BP, hBP⟩ :=
    (isCompact_Icc : IsCompact K₀).exists_bound_of_continuousOn
      P.differentiable.continuous.continuousOn
  obtain ⟨BP', hBP'⟩ :=
    (isCompact_Icc : IsCompact K₀).exists_bound_of_continuousOn
      P.derivative.differentiable.continuous.continuousOn
  have hBpsi_nn : 0 ≤ Bpsi := (norm_nonneg (psi 0)).trans (hBpsi 0 ⟨le_rfl, by positivity⟩)
  have hBP_nn : 0 ≤ BP := by
    have h0 : (0 : ℝ) ∈ K₀ :=
      ⟨by linarith [bernsteinDist_pos hρ], by linarith [bernsteinDist_pos hρ]⟩
    exact (norm_nonneg (P.eval 0)).trans (hBP 0 h0)
  have hBP'_nn : 0 ≤ BP' := by
    have h0 : (0 : ℝ) ∈ K₀ :=
      ⟨by linarith [bernsteinDist_pos hρ], by linarith [bernsteinDist_pos hρ]⟩
    exact (norm_nonneg (P.derivative.eval 0)).trans (hBP' 0 h0)
  set d₀ : ℝ := (bernsteinDist ρ / 2)⁻¹
  have hd₀_nn : 0 ≤ d₀ := (inv_pos.mpr (half_pos (bernsteinDist_pos hρ))).le
  let B : ℝ := BP' * Bpsi * d₀ ^ r + (r : ℝ) * (BP * Bpsi * d₀ ^ (r + 1))
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) → ∀ t ∈ s, ‖F' t θ‖ ≤ B := by
    refine Eventually.of_forall fun θ hθ t ht ↦ ?_
    rw [uIoc_of_le (by positivity)] at hθ
    have ht_K₀ : t ∈ K₀ := Ioo_subset_Icc_self ht
    have hP_le : ‖((P.eval t : ℝ) : ℂ)‖ ≤ BP := by
      simpa only [Complex.norm_real] using hBP t ht_K₀
    have hP'_le : ‖((P.derivative.eval t : ℝ) : ℂ)‖ ≤ BP' := by
      simpa only [Complex.norm_real] using hBP' t ht_K₀
    have hpsi_le : ‖psi θ‖ ≤ Bpsi := hBpsi θ (Ioc_subset_Icc_self hθ)
    have hinv_le : ‖(joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹‖ ≤ d₀ := by
      rw [norm_inv]
      exact inv_anti₀ (half_pos (bernsteinDist_pos hρ)) (dist_joukowsky_Ioo_ge hρ ht)
    have hpow1 : ‖(joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ r‖ ≤ d₀ ^ r := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hinv_le r
    have hpow2 : ‖(joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ (r + 1)‖ ≤ d₀ ^ (r + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hinv_le (r + 1)
    dsimp [F']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hP'_le hpsi_le (norm_nonneg _) hBP'_nn) hpow1 (norm_nonneg _)
        (mul_nonneg hBP'_nn hBpsi_nn)
    · rw [norm_mul, _root_.norm_natCast, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hP_le hpsi_le (norm_nonneg _) hBP_nn) hpow2 (norm_nonneg _)
          (mul_nonneg hBP_nn hBpsi_nn)) (Nat.cast_nonneg r)
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) → ∀ t ∈ s,
      HasDerivAt (fun x : ℝ ↦ F x θ) (F' t θ) t := by
    refine Eventually.of_forall fun θ _ t ht ↦ ?_
    have hdP : HasDerivAt (fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ))
        ((P.derivative.eval t : ℝ) : ℂ) t := (P.hasDerivAt t).ofReal_comp
    have hdg_base : HasDerivAt (fun x : ℝ ↦ joukowsky (circleMap 0 ρ θ) - (x : ℂ)) (-1) t := by
      have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      simpa using (hasDerivAt_const t (joukowsky (circleMap 0 ρ θ))).fun_sub hid
    have hdg : HasDerivAt (fun x : ℝ ↦ (joukowsky (circleMap 0 ρ θ) - (x : ℂ))⁻¹)
        ((joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ 2) t := by
      have hi := hdg_base.inv (hJ_ne t ht θ)
      convert hi using 1
      rw [inv_pow]; ring
    have hd_pow : HasDerivAt (fun x : ℝ ↦ (joukowsky (circleMap 0 ρ θ) - (x : ℂ))⁻¹ ^ r)
        ((r : ℂ) * (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ (r + 1)) t := by
      have hp := hdg.pow r
      convert hp using 1
      rcases r with _ | r'
      · simp
      · simp [pow_succ]; ring
    have hmul := (hdP.mul_const (psi θ)).mul hd_pow
    convert hmul using 1
    dsimp [F']; ring
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (eventually_of_mem hs_nhds fun t ht ↦ (hF_cont t ht).aestronglyMeasurable)
    ((hF_cont t₀ ht₀).intervalIntegrable 0 (2 * Real.pi))
    hF'_cont.aestronglyMeasurable h_bound intervalIntegrable_const h_diff).2
  have hF'_int1 : IntervalIntegrable (fun θ ↦ ((P.derivative.eval t₀ : ℝ) : ℂ) * psi θ *
      (joukowsky (circleMap 0 ρ θ) - (t₀ : ℂ))⁻¹ ^ r) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul hpsi_cont).mul
      (((hJ_cont.sub continuous_const).inv₀ (hJ_ne t₀ ht₀)).pow r)).intervalIntegrable 0
      (2 * Real.pi)
  have hF'_int2 : IntervalIntegrable (fun θ ↦ (r : ℂ) * (((P.eval t₀ : ℝ) : ℂ) * psi θ *
      (joukowsky (circleMap 0 ρ θ) - (t₀ : ℂ))⁻¹ ^ (r + 1))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_const.mul hpsi_cont).mul
      (((hJ_cont.sub continuous_const).inv₀ (hJ_ne t₀ ht₀)).pow (r + 1)))).intervalIntegrable
      0 (2 * Real.pi)
  have hconst := hmain.const_mul (2 * Real.pi * I)⁻¹
  refine hconst.congr_deriv ?_
  dsimp [ellipseErrInt, F']
  rw [intervalIntegral.integral_add hF'_int1 hF'_int2, intervalIntegral.integral_const_mul,
    mul_add, mul_left_comm (2 * Real.pi * I)⁻¹ (r : ℂ)]

private lemma hasDerivAt_ellipseErrInt_re {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ}
    (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1)
    (hx_root : ∀ j, Q.eval (x j) = 0) (P : ℝ[X]) (r : ℕ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    HasDerivAt (fun t : ℝ ↦ (ellipseErrInt ρ Q u P r t).re)
      ((ellipseErrInt ρ Q u P.derivative r t₀).re +
        (r : ℝ) * (ellipseErrInt ρ Q u P (r + 1) t₀).re)
      t₀ := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_ellipseErrInt hρ hρU hu hQ_deg hx_inj hx_Icc hx_root P r ht₀)
  exact hd.congr_deriv (by simp)

private lemma contDiffOn_ellipseErrInt_re {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ}
    (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1)
    (hx_root : ∀ j, Q.eval (x j) = 0) (k : ℕ) (P : ℝ[X]) (r : ℕ) :
    ContDiffOn ℝ k (fun t : ℝ ↦ (ellipseErrInt ρ Q u P r t).re)
      (Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) := by
  set s : Set ℝ := Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)
  induction k generalizing P r with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht ↦ (hasDerivAt_ellipseErrInt_re hρ hρU hu hQ_deg hx_inj hx_Icc hx_root P r
      ht).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hasDerivAt_ellipseErrInt_re hρ hρU hu hQ_deg hx_inj hx_Icc hx_root P r
      ht).differentiableAt.differentiableWithinAt, fun hω ↦ absurd hω (by simp), ?_⟩
    refine ((ih P.derivative r).add
      (contDiffOn_const (c := (r : ℝ)).mul (ih P (r + 1)))).congr fun t ht ↦ ?_
    exact (hasDerivAt_ellipseErrInt_re hρ hρU hu hQ_deg hx_inj hx_Icc hx_root P r ht).deriv

private lemma iteratedDeriv_ellipseErrInt_re_eq {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ}
    (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1)
    (hx_root : ∀ j, Q.eval (x j) = 0) (k : ℕ) (P : ℝ[X]) (r : ℕ) (hr : 1 ≤ r) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    iteratedDeriv k (fun t : ℝ ↦ (ellipseErrInt ρ Q u P r t).re) x₀ =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (∏ i ∈ Finset.range (k - j), ((r : ℝ) + (i : ℝ))) *
          (ellipseErrInt ρ Q u (Polynomial.derivative^[j] P) (r + (k - j)) x₀).re := by
  induction k generalizing P r with
  | zero => simp
  | succ k ih =>
    have hs_nhds : Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2) ∈ 𝓝 x₀ :=
      isOpen_Ioo.mem_nhds hx₀
    have hderiv_ev : deriv (fun t : ℝ ↦ (ellipseErrInt ρ Q u P r t).re) =ᶠ[𝓝 x₀]
        fun t : ℝ ↦ (ellipseErrInt ρ Q u P.derivative r t).re +
          (r : ℝ) * (ellipseErrInt ρ Q u P (r + 1) t).re := by
      filter_upwards [hs_nhds] with t ht
      exact (hasDerivAt_ellipseErrInt_re hρ hρU hu hQ_deg hx_inj hx_Icc hx_root P r ht).deriv
    have hcd1 : ContDiffAt ℝ k (fun t : ℝ ↦ (ellipseErrInt ρ Q u P.derivative r t).re) x₀ :=
      (contDiffOn_ellipseErrInt_re hρ hρU hu hQ_deg hx_inj hx_Icc hx_root k P.derivative
        r).contDiffAt hs_nhds
    have hcd2 : ContDiffAt ℝ k (fun t : ℝ ↦ (r : ℝ) * (ellipseErrInt ρ Q u P (r + 1) t).re) x₀ :=
      contDiffAt_const.mul
        ((contDiffOn_ellipseErrInt_re hρ hρU hu hQ_deg hx_inj hx_Icc hx_root k P
          (r + 1)).contDiffAt hs_nhds)
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k, iteratedDeriv_fun_add hcd1 hcd2,
      iteratedDeriv_const_mul_field, ih P.derivative r hr, ih P (r + 1) (by omega), Finset.mul_sum]
    have hshift :
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (∏ i ∈ Finset.range (k - j), ((r : ℝ) + (i : ℝ))) *
            (ellipseErrInt ρ Q u (Polynomial.derivative^[j + 1] P) (r + (k - j)) x₀).re =
        ∑ j ∈ Finset.range (k + 2),
          (if j = 0 then 0 else
            (Nat.choose k (j - 1) : ℝ) *
              (∏ i ∈ Finset.range (k + 1 - j), ((r : ℝ) + (i : ℝ))) *
              (ellipseErrInt ρ Q u (Polynomial.derivative^[j] P) (r + (k + 1 - j)) x₀).re) := by
      rw [Finset.sum_range_succ' _ (k + 1)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Function.iterate_succ_apply']
    have heq1 :
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (∏ i ∈ Finset.range (k - j), ((r : ℝ) + (i : ℝ))) *
            (ellipseErrInt ρ Q u (Polynomial.derivative^[j] P.derivative) (r + (k - j)) x₀).re =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (∏ i ∈ Finset.range (k - j), ((r : ℝ) + (i : ℝ))) *
            (ellipseErrInt ρ Q u (Polynomial.derivative^[j + 1] P) (r + (k - j)) x₀).re := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Function.iterate_succ_apply]
    have hmul_prod : ∀ m : ℕ,
        (r : ℝ) * ∏ i ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) + (i : ℝ)) =
          ∏ i ∈ Finset.range (m + 1), ((r : ℝ) + (i : ℝ)) := fun m ↦ by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, add_zero]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; push_cast; ring
    have heq2 :
        (∑ j ∈ Finset.range (k + 1),
          (r : ℝ) * ((Nat.choose k j : ℝ) *
            (∏ i ∈ Finset.range (k - j), (((r + 1 : ℕ) : ℝ) + (i : ℝ))) *
            (ellipseErrInt ρ Q u (Polynomial.derivative^[j] P) ((r + 1) + (k - j)) x₀).re)) =
        ∑ j ∈ Finset.range (k + 2),
          (if j = k + 1 then 0 else
            (Nat.choose k j : ℝ) * (∏ i ∈ Finset.range (k + 1 - j), ((r : ℝ) + (i : ℝ))) *
              (ellipseErrInt ρ Q u (Polynomial.derivative^[j] P) (r + (k + 1 - j)) x₀).re) := by
      rw [Finset.sum_range_succ _ (k + 1)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      simp only [hjk.ne, ↓reduceIte]
      rw [show k + 1 - j = (k - j) + 1 by omega,
        show r + 1 + (k - j) = r + (k - j + 1) by omega]
      have hprod := hmul_prod (k - j)
      linear_combination (Nat.choose k j : ℝ) *
        (ellipseErrInt ρ Q u (Polynomial.derivative^[j] P) (r + (k - j + 1)) x₀).re * hprod
    rw [heq1, hshift, heq2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases eq_or_ne j (k + 1) with rfl | hjk
      · simp
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
          hjk, Nat.choose_succ_succ', Nat.cast_add]
        ring

private lemma prod_one_add_eq_factorial (m : ℕ) :
    (∏ i ∈ Finset.range m, ((1 : ℝ) + (i : ℝ))) = (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

private lemma norm_ellipseErrInt_le {ρ : ℝ} (hρ : 1 < ρ) {Q : ℝ[X]}
    {u : ℂ → ℂ} {m_Q M_ρ : ℝ} (hm_Q : 0 < m_Q)
    (hQ_lb : ∀ z ∈ bernsteinEllipseBoundary ρ, m_Q ≤ ‖(Q.map (algebraMap ℝ ℂ)).eval z‖)
    (hM_ρ : 0 ≤ M_ρ) (hu_ub : ∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ)
    (P : ℝ[X]) {s' : ℕ} (_hs' : 1 ≤ s') {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    ‖ellipseErrInt ρ Q u P s' x₀‖ ≤
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / m_Q) *
        (|P.eval x₀| / (bernsteinDist ρ) ^ s') := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hdist_pos : 0 < bernsteinDist ρ := bernsteinDist_pos hρ
  have hdJ_cont : Continuous (fun θ : ℝ ↦
      ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) :=
    (continuous_deriv_joukowsky_circleMap ρ).norm
  let K : ℝ := |P.eval x₀| * (M_ρ / m_Q) / (bernsteinDist ρ) ^ s'
  have hK_nn : 0 ≤ K := by positivity
  have hbd : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ‖((P.eval x₀ : ℝ) : ℂ) *
          ((u (joukowsky (circleMap 0 ρ θ)) /
              (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
            deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ) *
          (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))⁻¹ ^ s'‖ ≤
        K * ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖ := by
    intro θ _
    have hnw : ‖circleMap 0 ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ0]
    have hzB : joukowsky (circleMap 0 ρ θ) ∈ bernsteinEllipseBoundary ρ :=
      joukowsky_mem_bernsteinEllipseBoundary hnw
    have huQ : ‖u (joukowsky (circleMap 0 ρ θ)) /
        (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))‖ ≤ M_ρ / m_Q := by
      rw [norm_div]
      exact div_le_div₀ hM_ρ (hu_ub _ hzB) hm_Q (hQ_lb _ hzB)
    have hsub : ‖(joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))⁻¹ ^ s'‖ ≤
        (bernsteinDist ρ)⁻¹ ^ s' := by
      rw [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hdist_pos (norm_joukowsky_sub_ge_bernsteinDist hρ hnw hx₀)) s'
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left huQ (abs_nonneg (P.eval x₀)))
      hsub (norm_nonneg _) (mul_nonneg (abs_nonneg (P.eval x₀)) (by positivity))
    calc |P.eval x₀| *
          (‖u (joukowsky (circleMap 0 ρ θ)) /
              (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))‖ *
            ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) *
          ‖(joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))⁻¹ ^ s'‖
        = (|P.eval x₀| *
            ‖u (joukowsky (circleMap 0 ρ θ)) /
              (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))‖ *
            ‖(joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))⁻¹ ^ s'‖) *
            ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖ := by ring
      _ ≤ (|P.eval x₀| * (M_ρ / m_Q) * (bernsteinDist ρ)⁻¹ ^ s') *
            ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖ :=
          mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      _ = K * ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖ := by
          dsimp [K]; rw [inv_pow]; ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Filter.Eventually.of_forall hbd)
    ((continuous_const.mul hdJ_cont).intervalIntegrable 0 (2 * Real.pi))
  rw [intervalIntegral.integral_const_mul] at hint_le
  dsimp [ellipseErrInt]
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
  have hper := bernsteinPerimeter_le hρ
  rw [bernsteinPerimeterBound_def] at hper
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (K * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (K * (Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hper hK_nn) (by positivity)
    _ = (1 / 2 : ℝ) * ((M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / m_Q) *
          (|P.eval x₀| / (bernsteinDist ρ) ^ s')) := by
        dsimp [K]; field_simp [Real.pi_pos.ne', hm_Q.ne', (pow_pos hdist_pos s').ne']
    _ ≤ (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / m_Q) * (|P.eval x₀| / (bernsteinDist ρ) ^ s') := by
        have hnonneg : 0 ≤ (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / m_Q) *
            (|P.eval x₀| / (bernsteinDist ρ) ^ s') := by positivity
        linarith

/-- **Differentiated Hermite contour integral** (eq. `(4.14)`, `ExpConv-arXiv-Sept2011.tex:1030`)
for any
nodal polynomial `Q` of degree `n + 1` with `n + 1` distinct roots in `[-1, 1]`. -/
theorem hermite_ellipse_deriv_sub_interp {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) {n : ℕ} {Q : ℝ[X]}
    (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ} (hx_inj : Function.Injective x)
    (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (hx_root : ∀ j, Q.eval (x j) = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    (deriv (fun t : ℝ ↦ (u t).re) x₀ -
      (Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).derivative.eval x₀ : ℂ) =
    (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((Q.derivative.eval x₀ : ℝ) : ℂ) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)) +
        ((Q.eval x₀ : ℝ) : ℂ) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)) ^ 2) *
        (u (joukowsky (circleMap 0 ρ θ)) /
          (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
        deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ := by
  let P_ℝ : ℝ[X] := Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)
  let s : Set ℝ := Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)
  have hx₀_s : x₀ ∈ s := ⟨by linarith [hx₀.1, bernsteinDist_pos hρ],
    by linarith [hx₀.2, bernsteinDist_pos hρ]⟩
  have hs_nhds : s ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds hx₀_s
  have h_eq : ∀ t ∈ s, u (t : ℂ) - ((P_ℝ.eval t : ℝ) : ℂ) = ellipseErrInt ρ Q u Q 1 t :=
    fun t ht ↦ hermite_ellipse_err_eq_Ioo hρ hU hρU hu hu_real hQ_deg hx_inj hx_Icc hx_root ht
  have hd_err := hasDerivAt_ellipseErrInt hρ hρU hu hQ_deg hx_inj hx_Icc hx_root Q 1 hx₀_s
  have h_ev : (fun t : ℝ ↦ u (t : ℂ) - ((P_ℝ.eval t : ℝ) : ℂ)) =ᶠ[𝓝 x₀]
      ellipseErrInt ρ Q u Q 1 :=
    Filter.eventuallyEq_of_mem hs_nhds h_eq
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ u (t : ℂ) - ((P_ℝ.eval t : ℝ) : ℂ))
      (ellipseErrInt ρ Q u Q.derivative 1 x₀ + (1 : ℂ) * ellipseErrInt ρ Q u Q 2 x₀) x₀ := by
    simpa only [Nat.cast_one] using hd_err.congr_of_eventuallyEq h_ev
  have hu_at : HasDerivAt u (deriv u (x₀ : ℂ)) (x₀ : ℂ) := by
    have hz : (x₀ : ℂ) ∈ U :=
      hρU (subset_closure (ofReal_Icc_subset_bernsteinEllipse hρ ⟨x₀, hx₀, rfl⟩))
    exact ((hu _ hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hu_real_at : HasDerivAt (fun t : ℝ ↦ u (t : ℂ)) (deriv u (x₀ : ℂ)) x₀ := by
    simpa only [Function.comp_def, ofReal_one, one_smul] using
      hu_at.scomp x₀ ((hasDerivAt_id x₀).ofReal_comp)
  have hu_re_at : HasDerivAt (fun t : ℝ ↦ (u (t : ℂ)).re) (deriv u (x₀ : ℂ)).re x₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ hu_real_at
  have hdiff_sub : HasDerivAt (fun t : ℝ ↦ (u (t : ℂ)).re - P_ℝ.eval t)
      (deriv (fun t : ℝ ↦ (u t).re) x₀ - P_ℝ.derivative.eval x₀) x₀ := by
    rw [hu_re_at.deriv]
    exact hu_re_at.sub (P_ℝ.hasDerivAt x₀)
  have hd_re : HasDerivAt (fun t : ℝ ↦ (u (t : ℂ)).re - P_ℝ.eval t)
      ((ellipseErrInt ρ Q u Q.derivative 1 x₀ + (1 : ℂ) * ellipseErrInt ρ Q u Q 2 x₀).re) x₀ := by
    simpa only [Function.comp_def, Complex.sub_re, Complex.ofReal_re, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ hd_lhs
  have hre_eq : (deriv (fun t : ℝ ↦ (u t).re) x₀ - P_ℝ.derivative.eval x₀) =
      (ellipseErrInt ρ Q u Q.derivative 1 x₀ + (1 : ℂ) * ellipseErrInt ρ Q u Q 2 x₀).re :=
    hdiff_sub.unique hd_re
  have him_eq : (ellipseErrInt ρ Q u Q.derivative 1 x₀ + (1 : ℂ) * ellipseErrInt ρ Q u Q 2 x₀).im =
      0 := by
    have hd_im : HasDerivAt (fun t : ℝ ↦ (u (t : ℂ) - ((P_ℝ.eval t : ℝ) : ℂ)).im)
        (ellipseErrInt ρ Q u Q.derivative 1 x₀ + (1 : ℂ) * ellipseErrInt ρ Q u Q 2 x₀).im x₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x₀ hd_lhs
    let d : ℝ := if x₀ ≤ 0 then 1 else -1
    let seq : ℕ → ℝ := fun m ↦ x₀ + d / ((m : ℝ) + 2)
    have hseq_mem (m : ℕ) : seq m ∈ Icc (-1 : ℝ) 1 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hinv_le : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hm2
      have hinv_pos : 0 < 1 / ((m : ℝ) + 2) := by positivity
      dsimp [seq, d]; split_ifs with hle
      · exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
      · have hgt : 0 < x₀ := lt_of_not_ge hle
        rw [neg_div]; exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    have hseq_ne (m : ℕ) : seq m ≠ x₀ := by
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      dsimp [seq, d]; split_ifs <;> intro h
      · linarith [div_pos zero_lt_one hm2]
      · linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hm2]
    have hseq_tend : Tendsto seq atTop (𝓝 x₀) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        convert h0 using 2 with m; push_cast; ring
      have h2 : Tendsto (fun m : ℕ ↦ d / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, one_mul, mul_zero] using h1.const_mul d
      simpa only [seq, add_zero] using tendsto_const_nhds.add h2
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd_im).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
        (Eventually.of_forall hseq_ne))
    have hzero : (fun m : ℕ ↦ slope (fun t : ℝ ↦ (u (t : ℂ) - ((P_ℝ.eval t : ℝ) : ℂ)).im)
        x₀ (seq m)) = fun _ ↦ 0 := by
      ext m; simp [slope, hu_real (seq m) (hseq_mem m), hu_real x₀ hx₀]
    rw [Function.comp_def, hzero] at hslope
    exact tendsto_nhds_unique hslope tendsto_const_nhds
  have hcx : (deriv (fun t : ℝ ↦ (u t).re) x₀ - P_ℝ.derivative.eval x₀ : ℂ) =
      ellipseErrInt ρ Q u Q.derivative 1 x₀ + (1 : ℂ) * ellipseErrInt ρ Q u Q 2 x₀ :=
    Complex.ext (by simp [hre_eq]) (by simpa [one_mul] using him_eq.symm)
  rw [hcx]
  have hφ_cont := continuous_ellipse_weight hρ hρU hu hQ_deg hx_inj hx_Icc hx_root
  have hJ_cont := continuous_joukowsky_circleMap ρ
  have hJ_ne : ∀ θ : ℝ, joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ) ≠ 0 := fun θ ↦ by
    have h1 := dist_joukowsky_Ioo_ge (θ := θ) hρ hx₀_s
    have h2 : 0 < bernsteinDist ρ / 2 := half_pos (bernsteinDist_pos hρ)
    exact norm_pos_iff.mp (h2.trans_le h1)
  have hint1 : IntervalIntegrable (fun θ ↦ ((Q.derivative.eval x₀ : ℝ) : ℂ) *
      ((u (joukowsky (circleMap 0 ρ θ)) /
        (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
        deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ) *
      (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))⁻¹ ^ 1) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul hφ_cont).mul
      (((hJ_cont.sub continuous_const).inv₀ hJ_ne).pow 1)).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun θ ↦ ((Q.eval x₀ : ℝ) : ℂ) *
      ((u (joukowsky (circleMap 0 ρ θ)) /
        (Q.map (algebraMap ℝ ℂ)).eval (joukowsky (circleMap 0 ρ θ))) *
        deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ) *
      (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))⁻¹ ^ 2) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul hφ_cont).mul
      (((hJ_cont.sub continuous_const).inv₀ hJ_ne).pow 2)).intervalIntegrable 0 (2 * Real.pi)
  dsimp [ellipseErrInt]
  rw [one_mul, ← mul_add, ← intervalIntegral.integral_add hint1 hint2]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [pow_one, inv_pow]; ring

/-- **General higher-order derivative error bound on `[-1, 1]`** via Hermite's contour integral
for any nodal polynomial `Q` of degree `n + 1` with `n + 1` distinct roots in `[-1, 1]`. -/
theorem abs_iteratedDeriv_sub_interp_le_of_ellipse {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hU : IsOpen U) (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u U) (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0)
    {n : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree = n + 1) {x : Fin (n + 1) → ℝ}
    (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Icc (-1 : ℝ) 1)
    (hx_root : ∀ j, Q.eval (x j) = 0) {m_Q M_ρ : ℝ} (hm_Q : 0 < m_Q)
    (hQ_lb : ∀ z ∈ bernsteinEllipseBoundary ρ, m_Q ≤ ‖(Q.map (algebraMap ℝ ℂ)).eval z‖)
    (hM_ρ : 0 ≤ M_ρ) (hu_ub : ∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ)
    (k : ℕ) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    |iteratedDeriv k (fun t : ℝ ↦ (u (t : ℂ)).re -
        (Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).eval t) x₀| ≤
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / m_Q) *
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
            |(Polynomial.derivative^[j] Q).eval x₀| / (bernsteinDist ρ) ^ (k - j + 1) := by
  let s : Set ℝ := Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)
  have hx₀_s : x₀ ∈ s := ⟨by linarith [hx₀.1, bernsteinDist_pos hρ],
    by linarith [hx₀.2, bernsteinDist_pos hρ]⟩
  have h_ev : (fun t : ℝ ↦ (u (t : ℂ)).re -
      (Lagrange.interpolate Finset.univ x (fun j ↦ (u (x j)).re)).eval t) =ᶠ[𝓝 x₀]
      fun t : ℝ ↦ (ellipseErrInt ρ Q u Q 1 t).re := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_s] with t ht
    have heq := congrArg Complex.re
      (hermite_ellipse_err_eq_Ioo hρ hU hρU hu hu_real hQ_deg hx_inj hx_Icc hx_root ht)
    simpa only [Complex.sub_re, Complex.ofReal_re] using heq
  rw [h_ev.iteratedDeriv_eq k,
    iteratedDeriv_ellipseErrInt_re_eq hρ hρU hu hQ_deg hx_inj hx_Icc hx_root k Q 1 le_rfl hx₀_s]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Nat.cast_one]
  rw [prod_one_add_eq_factorial, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  have hterm := (Complex.abs_re_le_norm _).trans (norm_ellipseErrInt_le hρ hm_Q hQ_lb hM_ρ hu_ub
    (Polynomial.derivative^[j] Q) (show 1 ≤ 1 + (k - j) by omega) hx₀)
  have hrew : 1 + (k - j) = k - j + 1 := by omega
  rw [hrew] at hterm ⊢
  calc (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
        |(ellipseErrInt ρ Q u (Polynomial.derivative^[j] Q) (k - j + 1) x₀).re|
      ≤ (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
          ((M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / m_Q) *
            (|(Polynomial.derivative^[j] Q).eval x₀| / (bernsteinDist ρ) ^ (k - j + 1))) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / m_Q) *
          ((Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
            |(Polynomial.derivative^[j] Q).eval x₀| / (bernsteinDist ρ) ^ (k - j + 1)) := by ring

end GeneralHigherDeriv

end Papers.arxiv_1109_5509
