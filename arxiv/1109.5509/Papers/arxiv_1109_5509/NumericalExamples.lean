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

public import Papers.arxiv_1109_5509.GaussLobattoError
public import Papers.arxiv_1109_5509.GegenbauerGaussError
public import Papers.arxiv_1109_5509.LegendreDecay
public import Papers.arxiv_1109_5509.OrthogonalityAndContour

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 4.4 Examples and Errata Counterexamples

Formalizes the analytic test functions and exact Bernstein ellipse domains/bounds of Section 4.4
(Examples 1 and 2, `\label{test1}`, `\label{achoos}`, `\label{test2}`, equations `(4.26)–(4.28)`)
of Xie, Wang, and Zhao (`arXiv:1109.5509`), instantiating Theorems 4.1, 4.2, and 4.3, together with
explicit compiling counterexamples for the mathematical discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-1109.5509».example1Fun`, `Papers.«arxiv-1109.5509».example2Fun`:
  Section 4.4 test functions `(z^2 + 1)⁻¹` (`(4.26)`) and `((z^2 + 1)^2)⁻¹` (`(4.28)`).
* `Papers.«arxiv-1109.5509».bernsteinSemiMinor_lt_one_iff`,
  `Papers.«arxiv-1109.5509».closure_bernsteinEllipse_subset_compl_sq_add_one`:
  analyticity ellipse condition `1 < ρ < 1 + √2` (`(4.27)` `\label{achoos}`).
* `Papers.«arxiv-1109.5509».norm_example1Fun_le_on_boundary`,
  `Papers.«arxiv-1109.5509».norm_example2Fun_le_on_boundary`:
  sharp boundary maximum-modulus bounds on `∂E_ρ`.
* `Papers.«arxiv-1109.5509».example1_gegenbauerGaussInterp_deriv_error`,
  `Papers.«arxiv-1109.5509».example1_gegenbauerGaussLobattoInterp_deriv_error`,
  `Papers.«arxiv-1109.5509».example2_gegenbauerGaussInterp_deriv_error`,
  `Papers.«arxiv-1109.5509».example2_gegenbauerGaussLobattoInterp_deriv_error`:
  instantiations of Theorems 4.2 and 4.3(b) for Examples 1 and 2.
* `Papers.«arxiv-1109.5509».erratum_eq_3_25_counterexample`,
  `Papers.«arxiv-1109.5509».erratum_eq_4_23_counterexample`,
  `Papers.«arxiv-1109.5509».erratum_remark_A2_constant_counterexample`,
  `Papers.«arxiv-1109.5509».erratum_propadd1_neg_param_obstruction`:
  compiling genuine-carrier counterexamples for `README.md#formalization-notes`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - `\label{test1}`, `\label{achoos}`, `\label{test2}` (`eqs. (4.26)–(4.28)`): Section 4.4.
  - `\label{cnlamdaz}` (`eq. (3.25)`), `\label{HermiteSPGGL4}` (`eq. (4.23)`),
    `\label{propadd1}`, `\label{bestiim}`, `\label{bestiimaa}` (`eqs. (A.3)–(A.4)`):
    errata counterexamples.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Nat Real

namespace Papers.arxiv_1109_5509

section NumericalExamples

/-- Section 4.4 Example 1 (`\label{test1}`, eq. `(4.26)`): `u(z) = (z ^ 2 + 1)⁻¹`. -/
@[expose] def example1Fun (z : ℂ) : ℂ :=
  (z ^ 2 + 1)⁻¹

/-- Definitional expansion of `example1Fun`. -/
theorem example1Fun_def (z : ℂ) : example1Fun z = (z ^ 2 + 1)⁻¹ :=
  rfl

/-- Real-axis values of `example1Fun` are real. -/
@[simp]
theorem example1Fun_ofReal_im (t : ℝ) : (example1Fun (t : ℂ)).im = 0 := by
  have h : example1Fun (t : ℂ) = (((t ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by
    simp [example1Fun_def]
  rw [h, Complex.ofReal_im]

/-- Real part of `example1Fun` along the real axis. -/
@[simp]
theorem example1Fun_ofReal_re (t : ℝ) : (example1Fun (t : ℂ)).re = (t ^ 2 + 1)⁻¹ := by
  have h : example1Fun (t : ℂ) = (((t ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by
    simp [example1Fun_def]
  rw [h, Complex.ofReal_re]

/-- Section 4.4 Example 2 (`\label{test2}`, eq. `(4.28)`): `u(z) = ((z ^ 2 + 1) ^ 2)⁻¹`. -/
@[expose] def example2Fun (z : ℂ) : ℂ :=
  ((z ^ 2 + 1) ^ 2)⁻¹

/-- Definitional expansion of `example2Fun`. -/
theorem example2Fun_def (z : ℂ) : example2Fun z = ((z ^ 2 + 1) ^ 2)⁻¹ :=
  rfl

/-- Real-axis values of `example2Fun` are real. -/
@[simp]
theorem example2Fun_ofReal_im (t : ℝ) : (example2Fun (t : ℂ)).im = 0 := by
  have h : example2Fun (t : ℂ) = ((((t ^ 2 + 1) ^ 2)⁻¹ : ℝ) : ℂ) := by
    simp [example2Fun_def]
  rw [h, Complex.ofReal_im]

/-- Real part of `example2Fun` along the real axis. -/
@[simp]
theorem example2Fun_ofReal_re (t : ℝ) : (example2Fun (t : ℂ)).re = ((t ^ 2 + 1) ^ 2)⁻¹ := by
  have h : example2Fun (t : ℂ) = ((((t ^ 2 + 1) ^ 2)⁻¹ : ℝ) : ℂ) := by
    simp [example2Fun_def]
  rw [h, Complex.ofReal_re]

/-- Openness of the pole-complement domain `{z : ℂ | z ^ 2 + 1 ≠ 0}`. -/
theorem isOpen_compl_sq_add_one : IsOpen {z : ℂ | z ^ 2 + 1 ≠ 0} :=
  isClosed_singleton.preimage (continuous_pow 2 |>.add continuous_const) |>.isOpen_compl

/-- Holomorphy of `example1Fun` on `{z : ℂ | z ^ 2 + 1 ≠ 0}`. -/
theorem differentiableOn_example1Fun :
    DifferentiableOn ℂ example1Fun {z : ℂ | z ^ 2 + 1 ≠ 0} := by
  change DifferentiableOn ℂ (fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) {z : ℂ | z ^ 2 + 1 ≠ 0}
  exact ((differentiable_pow 2).add_const 1).differentiableOn.inv fun _ hz ↦ hz

/-- Holomorphy of `example2Fun` on `{z : ℂ | z ^ 2 + 1 ≠ 0}`. -/
theorem differentiableOn_example2Fun :
    DifferentiableOn ℂ example2Fun {z : ℂ | z ^ 2 + 1 ≠ 0} := by
  change DifferentiableOn ℂ (fun z : ℂ ↦ ((z ^ 2 + 1) ^ 2)⁻¹) {z : ℂ | z ^ 2 + 1 ≠ 0}
  refine (((differentiable_pow 2).add_const 1).pow 2).differentiableOn.inv fun z hz ↦ ?_
  exact pow_ne_zero 2 hz

/-- Admissible ellipse radius criterion (`\label{achoos}`, eq. `(4.27)`):
for `1 < ρ`, the minor semi-axis `(ρ - ρ⁻¹) / 2` satisfies `b < 1 ↔ ρ < 1 + √2`. -/
theorem bernsteinSemiMinor_lt_one_iff {ρ : ℝ} (hρ : 1 < ρ) :
    bernsteinSemiMinor ρ < 1 ↔ ρ < 1 + Real.sqrt 2 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [bernsteinSemiMinor_def]
  constructor
  · intro hb
    have hmul : ρ ^ 2 - 2 * ρ - 1 < 0 := by
      have h1 := mul_lt_mul_of_pos_right hb (by positivity : 0 < 2 * ρ)
      have h2 : (ρ - ρ⁻¹) / 2 * (2 * ρ) = ρ ^ 2 - 1 := by field_simp [hρ0.ne']
      linarith
    have hsq : (ρ - 1) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt zero_le_two]
      linarith
    have hlt := abs_lt_of_sq_lt_sq' hsq hsq2.le
    linarith [hlt.2]
  · intro hlt
    have hdiff : ρ - 1 < Real.sqrt 2 := by linarith
    have hsq : (ρ - 1) ^ 2 < 2 := by
      calc (ρ - 1) ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith) hdiff
        _ = 2 := Real.sq_sqrt zero_le_two
    have hmul : (ρ - ρ⁻¹) / 2 * (2 * ρ) < 1 * (2 * ρ) := by
      have h2 : (ρ - ρ⁻¹) / 2 * (2 * ρ) = ρ ^ 2 - 1 := by field_simp [hρ0.ne']
      linarith
    exact lt_of_mul_lt_mul_right hmul (by positivity : 0 ≤ 2 * ρ)

private lemma bernsteinSemiMinor_bounds {ρ : ℝ} (hρ : 1 < ρ) (hρ2 : ρ < 1 + Real.sqrt 2) :
    0 < bernsteinSemiMinor ρ ∧ bernsteinSemiMinor ρ < 1 ∧ 0 < 1 - (bernsteinSemiMinor ρ) ^ 2 := by
  have hb_pos : 0 < bernsteinSemiMinor ρ := by
    rw [bernsteinSemiMinor_def]; linarith [(inv_lt_one_of_one_lt₀ hρ).trans hρ]
  have hb_lt : bernsteinSemiMinor ρ < 1 := (bernsteinSemiMinor_lt_one_iff hρ).mpr hρ2
  exact ⟨hb_pos, hb_lt, by nlinarith⟩

/-- For `1 < ρ < 1 + √2`, the closed Bernstein ellipse `closure (bernsteinEllipse ρ)` avoids
the poles `±i` of `example1Fun` and `example2Fun`. -/
theorem closure_bernsteinEllipse_subset_compl_sq_add_one {ρ : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) :
    closure (bernsteinEllipse ρ) ⊆ {z : ℂ | z ^ 2 + 1 ≠ 0} := by
  set a : ℝ := bernsteinSemiMajor ρ
  set b : ℝ := bernsteinSemiMinor ρ
  obtain ⟨hb_pos, hb_lt, _⟩ := bernsteinSemiMinor_bounds hρ hρ2
  let S : Set ℂ := {z : ℂ | (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1}
  have hS_closed : IsClosed S :=
    isClosed_Iic.preimage (((Complex.continuous_re.div_const a).pow 2).add
      ((Complex.continuous_im.div_const b).pow 2))
  have hE_sub : bernsteinEllipse ρ ⊆ S := fun z hz ↦ ((mem_bernsteinEllipse_iff hρ).mp hz).le
  intro z hz h0
  have hzS : z ∈ S := closure_minimal hE_sub hS_closed hz
  have him_sq : (z.im / b) ^ 2 ≤ 1 := by
    have : 0 ≤ (z.re / a) ^ 2 := sq_nonneg _
    dsimp [S] at hzS
    linarith
  have him_le : |z.im| ≤ b := by
    have habs : |z.im / b| ≤ 1 := by nlinarith [sq_abs (z.im / b), abs_nonneg (z.im / b)]
    rwa [abs_div, abs_of_pos hb_pos, div_le_one hb_pos] at habs
  have hroots : z = I ∨ z = -I := by
    have hfac : (z - I) * (z + I) = 0 := by
      have hsq : z ^ 2 - I ^ 2 = 0 := by rw [Complex.I_sq]; linear_combination h0
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact Or.inl (sub_eq_zero.mp hm)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
  rcases hroots with rfl | rfl <;> simp only [Complex.I_im, Complex.neg_im, abs_neg,
    abs_one] at him_le <;> linarith

/-- Exact maximum modulus bound `‖(z^2 + 1)⁻¹‖ ≤ (1 - b^2)⁻¹` on `∂E_ρ` for
`1 < ρ < 1 + √2`. -/
theorem norm_example1Fun_le_on_boundary {ρ : ℝ} (hρ : 1 < ρ) (hρ2 : ρ < 1 + Real.sqrt 2)
    {z : ℂ} (hz : z ∈ bernsteinEllipseBoundary ρ) :
    ‖example1Fun z‖ ≤ (1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹ := by
  set a : ℝ := bernsteinSemiMajor ρ
  set b : ℝ := bernsteinSemiMinor ρ
  obtain ⟨_, _, h1mb⟩ := bernsteinSemiMinor_bounds hρ hρ2
  obtain ⟨w, hw, rfl⟩ := mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
  set θ : ℝ := w.arg
  have hw_eq : circleMap 0 ρ θ = w := by
    rw [circleMap_zero, ← hw]
    exact Complex.norm_mul_exp_arg_mul_I w
  rw [← hw_eq]
  have hj := joukowsky_circleMap_eq ρ θ
  have hre_z : (joukowsky (circleMap 0 ρ θ)).re = a * Real.cos θ := by
    rw [hj]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    rfl
  have him_z : (joukowsky (circleMap 0 ρ θ)).im = b * Real.sin θ := by
    rw [hj]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    rfl
  have hre_sq : (joukowsky (circleMap 0 ρ θ) ^ 2 + 1).re =
      (a ^ 2 + b ^ 2) * (Real.cos θ) ^ 2 + (1 - b ^ 2) := by
    rw [Complex.add_re, Complex.one_re, sq, Complex.mul_re, hre_z, him_z]
    calc a * Real.cos θ * (a * Real.cos θ) - b * Real.sin θ * (b * Real.sin θ) + 1
        = a ^ 2 * Real.cos θ ^ 2 - b ^ 2 * Real.sin θ ^ 2 + 1 := by ring
      _ = a ^ 2 * Real.cos θ ^ 2 - b ^ 2 * (1 - Real.cos θ ^ 2) + 1 := by rw [Real.sin_sq]
      _ = (a ^ 2 + b ^ 2) * Real.cos θ ^ 2 + (1 - b ^ 2) := by ring
  have hre_ge : 1 - b ^ 2 ≤ (joukowsky (circleMap 0 ρ θ) ^ 2 + 1).re := by
    rw [hre_sq]
    have hnonneg : 0 ≤ (a ^ 2 + b ^ 2) * (Real.cos θ) ^ 2 := by positivity
    linarith
  have hnorm_ge : 1 - b ^ 2 ≤ ‖joukowsky (circleMap 0 ρ θ) ^ 2 + 1‖ :=
    hre_ge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  rw [example1Fun_def, norm_inv]
  exact inv_anti₀ h1mb hnorm_ge

/-- The boundary maximum modulus `M_ρ = (1 - b^2)⁻¹` of `example1Fun` is attained at
`z₀ = J(ρ e^{i π/2}) = i b ∈ ∂E_ρ`. -/
theorem norm_example1Fun_eq_on_boundary_imag_axis {ρ : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) :
    let z₀ : ℂ := joukowsky (circleMap 0 ρ (Real.pi / 2))
    z₀ ∈ bernsteinEllipseBoundary ρ ∧
      ‖example1Fun z₀‖ = (1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set b : ℝ := bernsteinSemiMinor ρ
  obtain ⟨_, _, h1mb⟩ := bernsteinSemiMinor_bounds hρ hρ2
  have hj : joukowsky (circleMap 0 ρ (Real.pi / 2)) = (b : ℂ) * I := by
    rw [joukowsky_circleMap_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [b]
  refine ⟨joukowsky_mem_bernsteinEllipseBoundary (by simp [norm_circleMap_zero, abs_of_pos hρ0]),
    ?_⟩
  rw [example1Fun_def, hj, mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow,
    show (-(b ^ 2 : ℝ) : ℂ) + 1 = ((1 - b ^ 2 : ℝ) : ℂ) by push_cast; ring,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg h1mb.le]

/-- Exact maximum modulus bound `‖((z^2 + 1)^2)⁻¹‖ ≤ ((1 - b^2)⁻¹)^2` on `∂E_ρ` for
`1 < ρ < 1 + √2`. -/
theorem norm_example2Fun_le_on_boundary {ρ : ℝ} (hρ : 1 < ρ) (hρ2 : ρ < 1 + Real.sqrt 2)
    {z : ℂ} (hz : z ∈ bernsteinEllipseBoundary ρ) :
    ‖example2Fun z‖ ≤ ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 := by
  have h1 := norm_example1Fun_le_on_boundary hρ hρ2 hz
  rw [example2Fun_def, norm_inv, norm_pow, ← inv_pow]
  rw [example1Fun_def, norm_inv] at h1
  exact pow_le_pow_left₀ (by positivity) h1 2

/-- The boundary maximum modulus `M_ρ = ((1 - b^2)⁻¹)^2` of `example2Fun` is attained at
`z₀ = J(ρ e^{i π/2}) = i b ∈ ∂E_ρ`. -/
theorem norm_example2Fun_eq_on_boundary_imag_axis {ρ : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) :
    let z₀ : ℂ := joukowsky (circleMap 0 ρ (Real.pi / 2))
    z₀ ∈ bernsteinEllipseBoundary ρ ∧
      ‖example2Fun z₀‖ = ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 := by
  obtain ⟨hz₀, heq⟩ := norm_example1Fun_eq_on_boundary_imag_axis hρ hρ2
  refine ⟨hz₀, ?_⟩
  rw [example2Fun_def, norm_inv, norm_pow, ← inv_pow]
  rw [example1Fun_def, norm_inv] at heq
  rw [heq]

private lemma one_sub_bernsteinSemiMinor_sq_inv_nonneg {ρ : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) :
    0 ≤ (1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹ :=
  inv_nonneg.mpr (bernsteinSemiMinor_bounds hρ hρ2).2.2.le

/-- **Example 1 (`\label{test1}`) Gegenbauer–Gauss interpolation bound** (Theorem 4.1(i)):
for `1 < ρ < 1 + √2` and `0 < λ`, the interpolation error for `u(x) = (x^2 + 1)⁻¹` decays with
`M_ρ = (1 - (bernsteinSemiMinor ρ)^2)⁻¹`. -/
theorem example1_gegenbauerGaussInterp_error_pos {ρ lam : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) (hlam : 0 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
        |(x ^ 2 + 1)⁻¹ - (gegenbauerGaussInterp lam n (fun t ↦ (t ^ 2 + 1)⁻¹)).eval x| ≤
          c n * (Real.Gamma lam * (1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹ *
              Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
            ((n : ℝ) ^ lam / ρ ^ n) := by
  obtain ⟨c, hc_pos, hc_lim, hbd⟩ := gegenbauerGaussInterp_error_pos hρ hlam
  have hM_nn := one_sub_bernsteinSemiMinor_sq_inv_nonneg hρ hρ2
  refine ⟨c, hc_pos, hc_lim, fun n hn x hx ↦ ?_⟩
  have h1 := hbd isOpen_compl_sq_add_one (closure_bernsteinEllipse_subset_compl_sq_add_one hρ hρ2)
    differentiableOn_example1Fun (fun t _ ↦ example1Fun_ofReal_im t) hM_nn
    (fun z hz ↦ norm_example1Fun_le_on_boundary hρ hρ2 hz) n hn x hx
  simpa only [example1Fun_ofReal_re] using h1

/-- **Example 1 (`\label{test1}`) Gegenbauer–Gauss nodal spectral differentiation bound**
(Theorem 4.2): for `1 < ρ < 1 + √2` and `-1/2 < λ` (`λ ≠ 0`), nodal derivative errors for
`u(x) = (x^2 + 1)⁻¹` satisfy `(4.10)` with `M_ρ = (1 - (bernsteinSemiMinor ρ)^2)⁻¹`. -/
theorem example1_gegenbauerGaussInterp_deriv_error {ρ lam : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
        |deriv (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) (gegenbauerGaussNodes lam n j) -
          (gegenbauerGaussInterp lam n (fun t ↦ (t ^ 2 + 1)⁻¹)).derivative.eval
            (gegenbauerGaussNodes lam n j)| ≤
          c n * (2 * Real.Gamma (lam + 1) * (1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹ *
              Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
            (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
            ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
  obtain ⟨c, hc_pos, hc_lim, hbd⟩ := gegenbauerGaussInterp_deriv_at_node_error hρ hlam hne
  have hM_nn := one_sub_bernsteinSemiMinor_sq_inv_nonneg hρ hρ2
  refine ⟨c, hc_pos, hc_lim, fun n hn j ↦ ?_⟩
  have h1 := hbd isOpen_compl_sq_add_one (closure_bernsteinEllipse_subset_compl_sq_add_one hρ hρ2)
    differentiableOn_example1Fun (fun t _ ↦ example1Fun_ofReal_im t) hM_nn
    (fun z hz ↦ norm_example1Fun_le_on_boundary hρ hρ2 hz) n hn j
  simpa only [example1Fun_ofReal_re] using h1

/-- **Example 1 (`\label{test1}`) Gegenbauer–Gauss–Lobatto nodal spectral differentiation bound**
(Theorem 4.3(b)): for `1 < ρ < 1 + √2` and `-1/2 < λ`, nodal derivative errors for
`u(x) = (x^2 + 1)⁻¹` satisfy `(4.18)` with `M_ρ = (1 - (bernsteinSemiMinor ρ)^2)⁻¹`. -/
theorem example1_gegenbauerGaussLobattoInterp_deriv_error {ρ lam : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) (hlam : -1 / 2 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
        |deriv (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) (gegenbauerGaussLobattoNodes lam n j) -
          (gegenbauerGaussLobattoInterp lam n (fun t ↦ (t ^ 2 + 1)⁻¹)).derivative.eval
            (gegenbauerGaussLobattoNodes lam n j)| ≤
          c n * (8 * (1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) *
              (1 + ρ⁻¹ ^ 2) ^ (lam + 1) / ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) *
              (Real.Gamma (lam + 2) / Real.Gamma (2 * lam + 4))) *
            ((n : ℝ) ^ (lam + 3) / ρ ^ n) := by
  obtain ⟨c, hc_pos, hc_lim, hbd⟩ := gegenbauerGaussLobattoInterp_deriv_at_node_error hρ hlam
  have hM_nn := one_sub_bernsteinSemiMinor_sq_inv_nonneg hρ hρ2
  refine ⟨c, hc_pos, hc_lim, fun n hn j ↦ ?_⟩
  have h1 := hbd isOpen_compl_sq_add_one (closure_bernsteinEllipse_subset_compl_sq_add_one hρ hρ2)
    differentiableOn_example1Fun (fun t _ ↦ example1Fun_ofReal_im t) hM_nn
    (fun z hz ↦ norm_example1Fun_le_on_boundary hρ hρ2 hz) n hn j
  simpa only [example1Fun_ofReal_re] using h1

/-- **Example 1 (`\label{test1}`) sharp Gegenbauer–Gauss–Lobatto spectral differentiation bound**
(`O(n^{λ + 2} / ρ^n)`): reflects the shared `n^{λ + 2} / ρ^n` decay rate across both GG and GGL
methods observed in Figure 4.1(a)–(b). -/
theorem example1_gegenbauerGaussLobattoInterp_deriv_error_sharp {ρ lam : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) (hlam : -1 / 2 < lam) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
      |deriv (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) (gegenbauerGaussLobattoNodes lam n j) -
        (gegenbauerGaussLobattoInterp lam n (fun t ↦ (t ^ 2 + 1)⁻¹)).derivative.eval
          (gegenbauerGaussLobattoNodes lam n j)| ≤
        C * (1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹ * ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
  obtain ⟨C, hC, hbd⟩ := gegenbauerGaussLobattoInterp_deriv_at_node_error_sharp hρ hlam
  have hM_nn := one_sub_bernsteinSemiMinor_sq_inv_nonneg hρ hρ2
  refine ⟨C, hC, fun n hn j ↦ ?_⟩
  have h1 := hbd isOpen_compl_sq_add_one (closure_bernsteinEllipse_subset_compl_sq_add_one hρ hρ2)
    differentiableOn_example1Fun (fun t _ ↦ example1Fun_ofReal_im t) hM_nn
    (fun z hz ↦ norm_example1Fun_le_on_boundary hρ hρ2 hz) n hn j
  simpa only [example1Fun_ofReal_re] using h1

/-- **Example 2 (`\label{test2}`) Gegenbauer–Gauss interpolation bound** (Theorem 4.1(i)):
for `1 < ρ < 1 + √2` and `0 < λ`, the interpolation error for `u(x) = ((x^2 + 1)^2)⁻¹` decays
with exponential rate `ρ^{-n}` and `M_ρ = ((1 - (bernsteinSemiMinor ρ)^2)⁻¹)^2`. -/
theorem example2_gegenbauerGaussInterp_error_pos {ρ lam : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) (hlam : 0 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
        |((x ^ 2 + 1) ^ 2)⁻¹ -
            (gegenbauerGaussInterp lam n (fun t ↦ ((t ^ 2 + 1) ^ 2)⁻¹)).eval x| ≤
          c n * (Real.Gamma lam * ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 *
              Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
            ((n : ℝ) ^ lam / ρ ^ n) := by
  obtain ⟨c, hc_pos, hc_lim, hbd⟩ := gegenbauerGaussInterp_error_pos hρ hlam
  have hM_nn : 0 ≤ ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 := sq_nonneg _
  refine ⟨c, hc_pos, hc_lim, fun n hn x hx ↦ ?_⟩
  have h1 := hbd isOpen_compl_sq_add_one (closure_bernsteinEllipse_subset_compl_sq_add_one hρ hρ2)
    differentiableOn_example2Fun (fun t _ ↦ example2Fun_ofReal_im t) hM_nn
    (fun z hz ↦ norm_example2Fun_le_on_boundary hρ hρ2 hz) n hn x hx
  simpa only [example2Fun_ofReal_re] using h1

/-- **Example 2 (`\label{test2}`) Gegenbauer–Gauss nodal spectral differentiation bound**
(Theorem 4.2): for `1 < ρ < 1 + √2` and `-1/2 < λ` (`λ ≠ 0`), nodal derivative errors for
`u(x) = ((x^2 + 1)^2)⁻¹` decay at the same exponential rate `n^{λ + 2} / ρ^n` as Example 1. -/
theorem example2_gegenbauerGaussInterp_deriv_error {ρ lam : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
        |deriv (fun t : ℝ ↦ ((t ^ 2 + 1) ^ 2)⁻¹) (gegenbauerGaussNodes lam n j) -
          (gegenbauerGaussInterp lam n (fun t ↦ ((t ^ 2 + 1) ^ 2)⁻¹)).derivative.eval
            (gegenbauerGaussNodes lam n j)| ≤
          c n * (2 * Real.Gamma (lam + 1) * ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 *
              Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
            (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
            ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
  obtain ⟨c, hc_pos, hc_lim, hbd⟩ := gegenbauerGaussInterp_deriv_at_node_error hρ hlam hne
  have hM_nn : 0 ≤ ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 := sq_nonneg _
  refine ⟨c, hc_pos, hc_lim, fun n hn j ↦ ?_⟩
  have h1 := hbd isOpen_compl_sq_add_one (closure_bernsteinEllipse_subset_compl_sq_add_one hρ hρ2)
    differentiableOn_example2Fun (fun t _ ↦ example2Fun_ofReal_im t) hM_nn
    (fun z hz ↦ norm_example2Fun_le_on_boundary hρ hρ2 hz) n hn j
  simpa only [example2Fun_ofReal_re] using h1

/-- **Example 2 (`\label{test2}`) Gegenbauer–Gauss–Lobatto nodal spectral differentiation bound**
(Theorem 4.3(b)): for `1 < ρ < 1 + √2` and `-1/2 < λ`, nodal derivative errors for
`u(x) = ((x^2 + 1)^2)⁻¹` satisfy `(4.18)` with `M_ρ = ((1 - (bernsteinSemiMinor ρ)^2)⁻¹)^2`. -/
theorem example2_gegenbauerGaussLobattoInterp_deriv_error {ρ lam : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) (hlam : -1 / 2 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
        |deriv (fun t : ℝ ↦ ((t ^ 2 + 1) ^ 2)⁻¹) (gegenbauerGaussLobattoNodes lam n j) -
          (gegenbauerGaussLobattoInterp lam n
              (fun t ↦ ((t ^ 2 + 1) ^ 2)⁻¹)).derivative.eval
            (gegenbauerGaussLobattoNodes lam n j)| ≤
          c n * (8 * ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) *
              (1 + ρ⁻¹ ^ 2) ^ (lam + 1) / ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) *
              (Real.Gamma (lam + 2) / Real.Gamma (2 * lam + 4))) *
            ((n : ℝ) ^ (lam + 3) / ρ ^ n) := by
  obtain ⟨c, hc_pos, hc_lim, hbd⟩ := gegenbauerGaussLobattoInterp_deriv_at_node_error hρ hlam
  have hM_nn : 0 ≤ ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 := sq_nonneg _
  refine ⟨c, hc_pos, hc_lim, fun n hn j ↦ ?_⟩
  have h1 := hbd isOpen_compl_sq_add_one (closure_bernsteinEllipse_subset_compl_sq_add_one hρ hρ2)
    differentiableOn_example2Fun (fun t _ ↦ example2Fun_ofReal_im t) hM_nn
    (fun z hz ↦ norm_example2Fun_le_on_boundary hρ hρ2 hz) n hn j
  simpa only [example2Fun_ofReal_re] using h1

/-- **Example 2 (`\label{test2}`) sharp Gegenbauer–Gauss–Lobatto spectral differentiation bound**
(`O(n^{λ + 2} / ρ^n)`). -/
theorem example2_gegenbauerGaussLobattoInterp_deriv_error_sharp {ρ lam : ℝ} (hρ : 1 < ρ)
    (hρ2 : ρ < 1 + Real.sqrt 2) (hlam : -1 / 2 < lam) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
      |deriv (fun t : ℝ ↦ ((t ^ 2 + 1) ^ 2)⁻¹) (gegenbauerGaussLobattoNodes lam n j) -
        (gegenbauerGaussLobattoInterp lam n
            (fun t ↦ ((t ^ 2 + 1) ^ 2)⁻¹)).derivative.eval
          (gegenbauerGaussLobattoNodes lam n j)| ≤
        C * ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 * ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
  obtain ⟨C, hC, hbd⟩ := gegenbauerGaussLobattoInterp_deriv_at_node_error_sharp hρ hlam
  have hM_nn : 0 ≤ ((1 - (bernsteinSemiMinor ρ) ^ 2)⁻¹) ^ 2 := sq_nonneg _
  refine ⟨C, hC, fun n hn j ↦ ?_⟩
  have h1 := hbd isOpen_compl_sq_add_one (closure_bernsteinEllipse_subset_compl_sq_add_one hρ hρ2)
    differentiableOn_example2Fun (fun t _ ↦ example2Fun_ofReal_im t) hM_nn
    (fun z hz ↦ norm_example2Fun_le_on_boundary hρ hρ2 hz) n hn j
  simpa only [example2Fun_ofReal_re] using h1

end NumericalExamples

section ErrataCounterexamples

/-- **Counterexample to Eq. `(3.25)` (`\label{cnlamdaz}`)** as printed on line 721 of
`ExpConv-arXiv-Sept2011.tex`: at `λ = 1` and `w = 2` (`‖w‖ = 2 > 1`, `z = J(2) ∈ ∂E_2`), the
ratio `C_n^1(z) / g_n^1` diverges in norm like `(2/3) 2^{n+1}` rather than converging to
`(1 - w^{-2})^{-1} = 4/3`. (The repaired convergent form dividing by `g_n^λ w^n` is proved in
`tendsto_eval_gegenbauerPoly_joukowsky_div`.) -/
theorem erratum_eq_3_25_counterexample :
    ¬ Tendsto (fun n : ℕ ↦
        (((gegenbauerPoly ℝ 1 n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky (2 : ℂ))) /
          (gegenbauerCoeff 1 n : ℂ))
      atTop (𝓝 ((1 - (2 : ℂ)⁻¹ ^ 2) ^ (-(1 : ℂ)))) := by
  intro hlim
  have hnorm : Tendsto (fun n : ℕ ↦
      ‖(((gegenbauerPoly ℝ 1 n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky (2 : ℂ))) /
          (gegenbauerCoeff 1 n : ℂ)‖)
      atTop (𝓝 ‖(1 - (2 : ℂ)⁻¹ ^ 2) ^ (-(1 : ℂ))‖) :=
    hlim.norm
  have hdiv : Tendsto (fun n : ℕ ↦
      ‖(((gegenbauerPoly ℝ 1 n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky (2 : ℂ))) /
          (gegenbauerCoeff 1 n : ℂ)‖)
      atTop atTop := by
    have hlb : ∀ n : ℕ, (2 : ℝ) ^ n ≤
        ‖(((gegenbauerPoly ℝ 1 n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky (2 : ℂ))) /
            (gegenbauerCoeff 1 n : ℂ)‖ := by
      intro n
      rw [gegenbauerCoeff_one_param, Complex.ofReal_one, div_one]
      have hj := (eval_gegenbauerPoly_one_joukowsky n (w := (2 : ℂ)) (by norm_num)).1
      rw [Polynomial.map_gegenbauerPoly]
      simp only [Complex.coe_algebraMap, Complex.ofReal_one] at hj ⊢
      rw [hj, norm_mul, norm_pow, Complex.norm_ofNat]
      have hsum_cast : (∑ k ∈ range (n + 1), (2 : ℂ) ^ (-(2 * (k : ℤ)))) =
          ((∑ k ∈ range (n + 1), (2 : ℝ) ^ (-(2 * (k : ℤ))) : ℝ) : ℂ) := by
        push_cast; rfl
      have hsum_ge : (1 : ℝ) ≤ ∑ k ∈ range (n + 1), (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
        have hk0 : 0 ∈ range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        have hsing := Finset.single_le_sum (f := fun k : ℕ ↦ (2 : ℝ) ^ (-(2 * (k : ℤ))))
          (fun _ _ ↦ by positivity) hk0
        simpa using hsing
      rw [hsum_cast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) hsum_ge
    exact tendsto_atTop_mono hlb (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact not_tendsto_atTop_of_tendsto_nhds hnorm hdiv

/-- **Counterexample to Eq. `(4.23)` (`\label{HermiteSPGGL4}`)** on lines 1141–1145 of
`ExpConv-arXiv-Sept2011.tex`: at `λ = 1/2` (and in fact for every `λ > -1/2`),
`max_{|x|≤1} |[(1 - x^2) C_{n-1}^{λ+1}(x)]'|` grows at most as `O(n^{2λ + 2})`, so its ratio to
`(2(λ + 1) / Γ(2λ + 4)) n^{2λ + 3}` converges to `0` rather than `1`. -/
theorem erratum_eq_4_23_counterexample :
    ¬ Tendsto (fun n : ℕ ↦
        sSup ((fun t : ℝ ↦ |(gegenbauerLobattoNodal (1 / 2) n).derivative.eval t|) ''
            Icc (-1 : ℝ) 1) /
          ((2 * ((1 / 2 : ℝ) + 1) / Real.Gamma (2 * (1 / 2 : ℝ) + 4)) *
            (n : ℝ) ^ (2 * (1 / 2 : ℝ) + 3)))
      atTop (𝓝 1) := by
  intro h1
  have h0 := tendsto_sSup_abs_derivative_gegenbauerLobattoNodal_div_zero
    (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at heq

/-- **Counterexample to Remark A.2 eqs. `(A.3)` & `(A.4)` (`\label{bestiim}`, `\label{bestiimaa}`)**
on lines 1344–1350 of `ExpConv-arXiv-Sept2011.tex`: for any `ρ > 1`, the constant function
`u(z) = 1` satisfies every analyticity, real-valuedness, and bound hypothesis on `closure E_ρ`,
yet `|û_0^{1/2}| = 1` (refuting `(A.4)` at `n = 0` for every constant `C`) and `û_n^{1/2} = 0` for
all `n ≥ 1`, giving `limsup_{n→∞} |û_n^{1/2}|^{1/n} = 0 ≠ ρ⁻¹` (refuting strict equality in
`(A.3)`). -/
theorem erratum_remark_A2_constant_counterexample {ρ : ℝ} (hρ : 1 < ρ) :
    let u : ℂ → ℂ := fun _ ↦ 1
    IsOpen (Set.univ : Set ℂ) ∧ closure (bernsteinEllipse ρ) ⊆ Set.univ ∧
      DifferentiableOn ℂ u Set.univ ∧ (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) ∧
      (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ 1) ∧
      gegenbauerFourierCoeff (1 / 2) 0 (fun t ↦ (u t).re) = 1 ∧
      (∀ C : ℝ, ¬ |gegenbauerFourierCoeff (1 / 2) 0 (fun t ↦ (u t).re)| ≤
        C * ((0 : ℕ) : ℝ) / ρ ^ (0 + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re) = 0) ∧
      Filter.limsup (fun n : ℕ ↦
          |gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re)| ^ ((n : ℝ)⁻¹)) atTop = 0 ∧
      Filter.limsup (fun n : ℕ ↦
          |gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re)| ^ ((n : ℝ)⁻¹)) atTop ≠ ρ⁻¹ := by
  intro u
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hnorm0 : gegenbauerNormConst (1 / 2) 0 = 2 := by
    rw [← integral_gegenbauerPoly_sq_of_ne_zero (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
      (by norm_num) 0]
    have hcongr :
        ∫ t in (-1 : ℝ)..1,
            (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) * ((gegenbauerPoly ℝ (1 / 2) 0).eval t) ^ 2 =
          ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [sub_self, Real.rpow_zero]
    rw [hcongr, intervalIntegral.integral_const]
    norm_num
  have hcoef0 : gegenbauerFourierCoeff (1 / 2) 0 (fun t ↦ (u t).re) = 1 := by
    rw [gegenbauerFourierCoeff_def, hnorm0]
    have hcongr :
        ∫ t in (-1 : ℝ)..1,
            (u (t : ℂ)).re * (gegenbauerPoly ℝ (1 / 2) 0).eval t *
              (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) =
          ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [u, sub_self, Real.rpow_zero]
    rw [hcongr, intervalIntegral.integral_const]
    norm_num
  have hcoef_n : ∀ n : ℕ, 1 ≤ n → gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re) = 0 := by
    intro n hn
    rw [gegenbauerFourierCoeff_def]
    have hcongr :
        ∫ t in (-1 : ℝ)..1,
            (u (t : ℂ)).re * (gegenbauerPoly ℝ (1 / 2) n).eval t *
              (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) =
          ∫ t in (-1 : ℝ)..1,
            (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) *
              (gegenbauerPoly ℝ (1 / 2) 0).eval t * (gegenbauerPoly ℝ (1 / 2) n).eval t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [u, Complex.one_re, gegenbauerPoly_zero, eval_one, one_mul]
      ring
    rw [hcongr, integral_gegenbauerPoly_mul_eq_zero (by norm_num : (0 : ℝ) < 1 / 2)
      (by omega : 0 ≠ n), mul_zero]
  have hlim_zero :
      Filter.limsup (fun n : ℕ ↦
          |gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re)| ^ ((n : ℝ)⁻¹)) atTop = 0 := by
    have hev :
        (fun n : ℕ ↦
            |gegenbauerFourierCoeff (1 / 2) n (fun t ↦ (u t).re)| ^ ((n : ℝ)⁻¹)) =ᶠ[atTop]
          (fun _ : ℕ ↦ (0 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [hcoef_n n hn, abs_zero, Real.zero_rpow hn0]
    exact (tendsto_const_nhds.congr' hev.symm).limsup_eq
  refine ⟨isOpen_univ, subset_univ _, differentiableOn_const 1, fun _ _ ↦ Complex.one_im,
    fun _ _ ↦ by simp [u], hcoef0, ?_, hcoef_n, hlim_zero, ?_⟩
  · intro C hle
    rw [hcoef0] at hle
    norm_num at hle
  · rw [hlim_zero]
    exact (inv_pos.mpr hρ0).ne'.symm

/-- **Obstruction in the proof of Proposition A.1 (`\label{propadd1}`, line 1302)** for
`-1/2 < λ < 0`: the quoted Gottlieb–Shu intermediate bound contains `√λ` and `Γ(2λ)`, where
`λ < 0` admits no real square root and `Γ(2λ) < 0`, so the bound is invalid as a positive real
upper bound (repaired via analytic continuation in `gegenbauer_expansion_error_of_deriv_bound_neg`,
which proves Proposition A.1 unconditionally for `-1/2 < λ < 0`). -/
theorem erratum_propadd1_neg_param_obstruction {lam : ℝ} (hlam1 : -1 / 2 < lam)
    (hlam2 : lam < 0) :
    (¬ ∃ s : ℝ, s ^ 2 = lam) ∧ Real.Gamma (2 * lam) < 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    linarith [sq_nonneg s]
  · have hadd : Real.Gamma (2 * lam + 1) = (2 * lam) * Real.Gamma (2 * lam) :=
      Real.Gamma_add_one (by linarith)
    have hpos : 0 < Real.Gamma (2 * lam + 1) := Real.Gamma_pos_of_pos (by linarith)
    nlinarith

end ErrataCounterexamples

end Papers.arxiv_1109_5509
