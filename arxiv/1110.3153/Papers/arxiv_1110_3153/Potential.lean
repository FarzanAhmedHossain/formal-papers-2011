module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer M. Ikhdair, "Approximated l-states
   of the Manning-Rosen potential by Nikiforov-Uvarov method", arXiv:1110.3153 (v1),
   https://arxiv.org/abs/1110.3153v1, DOI: https://doi.org/10.5402/2012/201525. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1110_3153.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Analytic Properties of the Manning–Rosen Potential and Greene–Aldrich Approximation

Analytic properties of the Manning–Rosen potential, its critical point, derivatives, extrema,
domain positivity condition, and the Greene–Aldrich centrifugal approximation error for
Sameer M. Ikhdair, "Approximated $l$-states of the Manning-Rosen potential by Nikiforov-Uvarov
method" (`arXiv:1110.3153v1`), inside `namespace Papers.arxiv_1110_3153`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Potential rewrite & symmetry: `manningRosenPotential_eq_prefactor_mul_CD`,
  `manningRosenPotential_eq_CD_counterexample`, `manningRosenPotential_one_sub_alpha`.
* Derivatives, critical point & extrema: `hasDerivAt_manningRosenPotential`,
  `deriv_manningRosenPotential_at_criticalPoint`, `manningRosenPotential_at_criticalPoint`,
  `hasDerivAt_deriv_manningRosenPotential_at_criticalPoint`, `manningRosenCriticalPoint_pos`,
  `manningRosenSecondDeriv_pos`, `manningRosenPotential_ge_minValue`,
  `manningRosenPotential_eq_minValue_iff`, `half_add_alpha_mul_sub_one_pos_iff`.
* Discrepancy counterexamples: `manningRosenSecondDeriv_ne_lit_at_unit`,
  `manningRosenMinValue_unit_ne_lit`, `manningRosenCriticalPoint_neg_of_alpha_three_fourths`,
  `manningRosenSecondDeriv_neg_of_alpha_three_fourths`,
  `deriv_deriv_manningRosenPotential_neg_of_alpha_three_fourths`,
  `deriv_manningRosenPotential_pos_of_alpha_three_fourths`.
* Greene–Aldrich error: `expAnsatzBasis_two_eq_greeneAldrichInvSq_add`,
  `isBigO_greeneAldrichInvSq_sub_inv_sq_shift`, `tendsto_greeneAldrichInvSq_sub_inv_sq_origin`,
  `exists_uniform_bound_greeneAldrichInvSq_sub_inv_sq`.

## Source correspondence

* `mr-rev.tex` (`arXiv:1110.3153v1`):
  - Section 1, Eqs. (1)–(2): `manningRosenPotential_eq_prefactor_mul_CD`,
    `manningRosenPotential_eq_CD_counterexample` (Formalization Note 1: omitted
    `hbar^2 / (2 μ b^2)`).
  - Section 1, symmetry `α ↔ 1 - α`: `manningRosenPotential_one_sub_alpha`.
  - Section 1, `r₀`, `V(r₀)`, `2 α > 1 + √(1 - 2 A)`, and Eq. (3) second derivative:
    `hasDerivAt_manningRosenPotential`, `deriv_manningRosenPotential_at_criticalPoint`,
    `manningRosenPotential_at_criticalPoint`,
    `hasDerivAt_deriv_manningRosenPotential_at_criticalPoint`, `manningRosenCriticalPoint_pos`,
    `manningRosenPotential_ge_minValue`, `half_add_alpha_mul_sub_one_pos_iff`, and Formalization
    Note 2 (`manningRosenSecondDeriv_ne_lit_at_unit`, `manningRosenMinValue_unit_ne_lit`,
    `manningRosenCriticalPoint_neg_of_alpha_three_fourths`,
    `manningRosenSecondDeriv_neg_of_alpha_three_fourths`).
  - Section 3 Eq. (13), Section 6 lines 612–615, Fig. 2:
    `expAnsatzBasis_two_eq_greeneAldrichInvSq_add`, `isBigO_greeneAldrichInvSq_sub_inv_sq_shift`,
    `tendsto_greeneAldrichInvSq_sub_inv_sq_origin`,
    `exists_uniform_bound_greeneAldrichInvSq_sub_inv_sq`.

## Formalization notes

See `Papers/arxiv_1110_3153/README.md` (`## Formalization Notes`, items 1–2) for the source
discrepancies and repairs formalized in this module.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_1110_3153

/-! ### 1. Alternative Exponential Form and `α ↔ 1 - α` Symmetry -/

section AlgebraicProperties

private lemma one_sub_exp_neg_div_ne_zero {b r : ℝ} (hb : b ≠ 0) (hr : r ≠ 0) :
    1 - Real.exp (-r / b) ≠ 0 := by
  have harg : -r / b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hr) hb
  intro h
  exact harg (Real.exp_injective (by simpa [Real.exp_zero] using (sub_eq_zero.mp h).symm))

private lemma exp_neg_two_mul_div (b r : ℝ) :
    Real.exp (-2 * r / b) = Real.exp (-r / b) ^ 2 := by
  rw [show -2 * r / b = (-r / b) + (-r / b) by ring, Real.exp_add, sq]

/-- Rewrites the Manning–Rosen potential in the alternative exponential form with the physical
prefactor `hbar^2 / (2 * μ * b^2)` and parameters `C = A`, `D = -A - α * (α - 1)`. -/
theorem manningRosenPotential_eq_prefactor_mul_CD (hbar μ b α A r : ℝ)
    (hb : b ≠ 0) (hr : r ≠ 0) :
    manningRosenPotential hbar μ b α A r =
      (hbar ^ 2 / (2 * μ * b ^ 2)) * manningRosenPotentialCD b A (-A - α * (α - 1)) r := by
  rw [manningRosenPotential_def, manningRosenPotentialCD_def, exp_neg_two_mul_div]
  have hden := one_sub_exp_neg_div_ne_zero hb hr
  congr 1; field_simp [hden]; ring

/-- Counterexample showing that the unscaled alternative form differs from the Manning–Rosen
potential when the physical prefactor `hbar^2 / (2 * μ * b^2)` is omitted. -/
theorem manningRosenPotential_eq_CD_counterexample :
    manningRosenPotential 1 1 1 1 2 1 ≠ manningRosenPotentialCD 1 2 (-2) 1 := by
  rw [manningRosenPotential_eq_prefactor_mul_CD 1 1 1 1 2 1 one_ne_zero one_ne_zero]
  norm_num only
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hcd_neg : manningRosenPotentialCD 1 2 (-2) 1 < 0 := by
    rw [manningRosenPotentialCD_def, show (-2 : ℝ) * 1 / 1 = (-1) + (-1) by ring, Real.exp_add,
      show (-1 : ℝ) / 1 = -1 by ring,
      show -(2 * Real.exp (-1) + -2 * (Real.exp (-1) * Real.exp (-1))) =
        -2 * Real.exp (-1) * (1 - Real.exp (-1)) by ring]
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos (sub_pos.mpr he_lt))
  linarith

/-- Invariance of the Manning–Rosen potential under the parameter reflection `α ↦ 1 - α`. -/
theorem manningRosenPotential_one_sub_alpha (hbar μ b α A r : ℝ) :
    manningRosenPotential hbar μ b (1 - α) A r = manningRosenPotential hbar μ b α A r := by
  simp only [manningRosenPotential_def]; ring

end AlgebraicProperties

/-! ### 2. Derivatives, Critical Point, Extrema, and Discrepancy Counterexamples -/

section DerivativesAndExtrema

private lemma hasDerivAt_mrReduced (α A : ℝ) {u : ℝ} (hu : 1 - u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ α * (α - 1) * x ^ 2 / (1 - x) ^ 2 - A * x / (1 - x))
      (((A + 2 * α * (α - 1)) * u - A) / (1 - u) ^ 3) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - u) ^ 1 * (-1)) u := h1.pow 2
  have hnum1 : HasDerivAt (fun x : ℝ ↦ α * (α - 1) * x ^ 2)
      (α * (α - 1) * (2 * u ^ 1)) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_mul (α * (α - 1))
  have hnum2 : HasDerivAt (fun x : ℝ ↦ A * x) A u := by
    simpa using (hasDerivAt_id u).const_mul A
  refine ((hnum1.div h2 (pow_ne_zero 2 hu)).sub (hnum2.div h1 hu)).congr_deriv ?_
  field_simp [hu]; ring

private lemma hasDerivAt_exp_neg_div {b : ℝ} (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x / b)) (-b⁻¹ * Real.exp (-r / b)) r := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / b) (-b⁻¹) r := by
    rw [show (fun x : ℝ ↦ -x / b) = fun x : ℝ ↦ (-b⁻¹) * x by ext x; ring]
    simpa using (hasDerivAt_id r).const_mul (-b⁻¹)
  simpa [mul_comm] using hlin.exp

/-- First derivative of the Manning–Rosen potential at any nonzero radial coordinate `r ≠ 0`
when `b ≠ 0`. -/
theorem hasDerivAt_manningRosenPotential (hbar μ b α A : ℝ) {r : ℝ}
    (hb : b ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (manningRosenPotential hbar μ b α A)
      ((hbar ^ 2 / (2 * μ * b ^ 3)) *
        (Real.exp (-r / b) * (A - (A + 2 * α * (α - 1)) * Real.exp (-r / b)) /
          (1 - Real.exp (-r / b)) ^ 3)) r := by
  have hfun : manningRosenPotential hbar μ b α A =
      fun x : ℝ ↦ (hbar ^ 2 / (2 * μ * b ^ 2)) *
        (α * (α - 1) * Real.exp (-x / b) ^ 2 / (1 - Real.exp (-x / b)) ^ 2 -
          A * Real.exp (-x / b) / (1 - Real.exp (-x / b))) := by
    ext x; rw [manningRosenPotential_def, exp_neg_two_mul_div]
  rw [hfun]
  have hu := one_sub_exp_neg_div_ne_zero hb hr
  have hcomp := (hasDerivAt_mrReduced α A hu).comp r (hasDerivAt_exp_neg_div r)
  refine (hcomp.const_mul (hbar ^ 2 / (2 * μ * b ^ 2))).congr_deriv ?_
  have hdiv : hbar ^ 2 / (2 * μ * b ^ 3) = hbar ^ 2 / (2 * μ * b ^ 2) * b⁻¹ := by
    rw [show b ^ 3 = b ^ 2 * b by ring, ← mul_assoc (2 * μ), div_mul_eq_div_div, div_eq_mul_inv]
  rw [hdiv, mul_assoc (hbar ^ 2 / (2 * μ * b ^ 2))]
  exact congrArg (hbar ^ 2 / (2 * μ * b ^ 2) * ·) (by field_simp [hb, hu]; ring)

private lemma add_two_alpha_ne_zero {α A : ℝ}
    (hA : A ≠ 0) (hpos : 0 < 1 + 2 * α * (α - 1) / A) :
    A + 2 * α * (α - 1) ≠ 0 := by
  rw [show A + 2 * α * (α - 1) = A * (1 + 2 * α * (α - 1) / A) by field_simp [hA]]
  exact mul_ne_zero hA hpos.ne'

private lemma manningRosenCriticalPoint_ne_zero {b α A : ℝ}
    (hb : b ≠ 0) (hα : α * (α - 1) ≠ 0) (hA : A ≠ 0)
    (hpos : 0 < 1 + 2 * α * (α - 1) / A) :
    manningRosenCriticalPoint b α A ≠ 0 := by
  rw [manningRosenCriticalPoint_def]
  have hne1 : 1 + 2 * α * (α - 1) / A ≠ 1 := by
    intro h
    have hq : 2 * α * (α - 1) / A = 0 := by linarith
    rw [mul_assoc] at hq
    exact div_ne_zero (mul_ne_zero two_ne_zero hα) hA hq
  exact mul_ne_zero hb (Real.log_ne_zero_of_pos_of_ne_one hpos hne1)

private lemma exp_neg_criticalPoint_div {b α A : ℝ}
    (hb : b ≠ 0) (hA : A ≠ 0) (hpos : 0 < 1 + 2 * α * (α - 1) / A) :
    Real.exp (-manningRosenCriticalPoint b α A / b) = A / (A + 2 * α * (α - 1)) := by
  rw [manningRosenCriticalPoint_def,
    show -(b * Real.log (1 + 2 * α * (α - 1) / A)) / b =
      -Real.log (1 + 2 * α * (α - 1) / A) by field_simp [hb],
    Real.exp_neg, Real.exp_log hpos]
  have hS := add_two_alpha_ne_zero hA hpos
  field_simp [hA, hS]

private lemma one_sub_exp_neg_criticalPoint_div {b α A : ℝ}
    (hb : b ≠ 0) (hA : A ≠ 0) (hpos : 0 < 1 + 2 * α * (α - 1) / A) :
    1 - Real.exp (-manningRosenCriticalPoint b α A / b) =
      2 * α * (α - 1) / (A + 2 * α * (α - 1)) := by
  rw [exp_neg_criticalPoint_div hb hA hpos]
  have hS := add_two_alpha_ne_zero hA hpos
  field_simp [hS]; ring

/-- The first derivative of the Manning–Rosen potential vanishes at
`manningRosenCriticalPoint`. -/
theorem deriv_manningRosenPotential_at_criticalPoint (hbar μ b α A : ℝ)
    (hb : b ≠ 0) (hα : α * (α - 1) ≠ 0) (hA : A ≠ 0)
    (hpos : 0 < 1 + 2 * α * (α - 1) / A) :
    deriv (manningRosenPotential hbar μ b α A) (manningRosenCriticalPoint b α A) = 0 := by
  have hr₀ := manningRosenCriticalPoint_ne_zero hb hα hA hpos
  rw [(hasDerivAt_manningRosenPotential hbar μ b α A hb hr₀).deriv,
    exp_neg_criticalPoint_div hb hA hpos]
  have hS := add_two_alpha_ne_zero hA hpos
  simp [show A - (A + 2 * α * (α - 1)) * (A / (A + 2 * α * (α - 1))) = 0 by
    field_simp [hS]; ring]

/-- Exact value of the Manning–Rosen potential at the critical point `r₀`:
`V(r₀) = -hbar^2 * A^2 / (8 * μ * b^2 * α * (α - 1))`. -/
theorem manningRosenPotential_at_criticalPoint (hbar μ b α A : ℝ)
    (hb : b ≠ 0) (hα : α * (α - 1) ≠ 0) (hA : A ≠ 0)
    (hpos : 0 < 1 + 2 * α * (α - 1) / A) :
    manningRosenPotential hbar μ b α A (manningRosenCriticalPoint b α A) =
      manningRosenMinValue hbar μ b α A := by
  rw [manningRosenPotential_def, manningRosenMinValue_def, exp_neg_two_mul_div,
    one_sub_exp_neg_criticalPoint_div hb hA hpos, exp_neg_criticalPoint_div hb hA hpos]
  have hS := add_two_alpha_ne_zero hA hpos
  set S := A + 2 * α * (α - 1)
  have hα₀ : α ≠ 0 := left_ne_zero_of_mul hα
  have hα₁ : α - 1 ≠ 0 := right_ne_zero_of_mul hα
  have hcore : α * (α - 1) * (A / S) ^ 2 / (2 * α * (α - 1) / S) ^ 2 -
      A * (A / S) / (2 * α * (α - 1) / S) = -(A ^ 2 / (4 * α * (α - 1))) := by
    field_simp [hα₀, hα₁, hS]; ring
  rw [hcore, mul_neg, div_mul_div_comm]; congr 1; ring

private lemma hasDerivAt_mrFirstDerivReduced (α A : ℝ) {u₀ : ℝ}
    (hu : 1 - u₀ ≠ 0) (hroot : (A + 2 * α * (α - 1)) * u₀ = A) :
    HasDerivAt
      (fun u : ℝ ↦ u * (A - (A + 2 * α * (α - 1)) * u) / (1 - u) ^ 3)
      (-A / (1 - u₀) ^ 3) u₀ := by
  have hnum : HasDerivAt (fun u : ℝ ↦ u * (A - (A + 2 * α * (α - 1)) * u))
      (A - (A + 2 * α * (α - 1)) * (2 * u₀ ^ 1)) u₀ := by
    rw [show (fun u : ℝ ↦ u * (A - (A + 2 * α * (α - 1)) * u)) =
      fun u : ℝ ↦ A * u - (A + 2 * α * (α - 1)) * u ^ 2 by ext u; ring]
    have ha : HasDerivAt (fun u : ℝ ↦ A * u) A u₀ := by
      simpa using (hasDerivAt_id u₀).const_mul A
    have hb : HasDerivAt (fun u : ℝ ↦ (A + 2 * α * (α - 1)) * u ^ 2)
        ((A + 2 * α * (α - 1)) * (2 * u₀ ^ 1)) u₀ := by
      simpa using ((hasDerivAt_id u₀).pow 2).const_mul (A + 2 * α * (α - 1))
    exact ha.sub hb
  have hden : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 3) (3 * (1 - u₀) ^ 2 * (-1)) u₀ :=
    ((hasDerivAt_id u₀).const_sub 1).pow 3
  refine (hnum.div hden (pow_ne_zero 3 hu)).congr_deriv ?_
  have hnum_at : u₀ * (A - (A + 2 * α * (α - 1)) * u₀) = 0 := by
    rw [hroot, sub_self, mul_zero]
  rw [hnum_at, zero_mul, sub_zero, pow_one,
    show (A + 2 * α * (α - 1)) * (2 * u₀) = 2 * ((A + 2 * α * (α - 1)) * u₀) by ring, hroot]
  field_simp [hu]; ring

/-- Second derivative of the Manning–Rosen potential at the critical point `r₀`, equal to
`manningRosenSecondDeriv hbar μ b α A` (with denominator `16 * μ * b^4 * α^3 * (α - 1)^3`). -/
theorem hasDerivAt_deriv_manningRosenPotential_at_criticalPoint (hbar μ b α A : ℝ)
    (hb : b ≠ 0) (hα : α * (α - 1) ≠ 0) (hA : A ≠ 0)
    (hpos : 0 < 1 + 2 * α * (α - 1) / A) :
    HasDerivAt (deriv (manningRosenPotential hbar μ b α A))
      (manningRosenSecondDeriv hbar μ b α A) (manningRosenCriticalPoint b α A) := by
  let r₀ := manningRosenCriticalPoint b α A
  have hr₀ := manningRosenCriticalPoint_ne_zero hb hα hA hpos
  let dV : ℝ → ℝ := fun r ↦ (hbar ^ 2 / (2 * μ * b ^ 3)) *
    (Real.exp (-r / b) * (A - (A + 2 * α * (α - 1)) * Real.exp (-r / b)) /
      (1 - Real.exp (-r / b)) ^ 3)
  have hev : deriv (manningRosenPotential hbar μ b α A) =ᶠ[𝓝 r₀] dV := by
    filter_upwards [compl_singleton_mem_nhds hr₀] with r hr
    exact (hasDerivAt_manningRosenPotential hbar μ b α A hb hr).deriv
  have hu := one_sub_exp_neg_div_ne_zero hb hr₀
  have hS := add_two_alpha_ne_zero hA hpos
  have hexp0 := exp_neg_criticalPoint_div hb hA hpos
  have hroot : (A + 2 * α * (α - 1)) * Real.exp (-r₀ / b) = A := by
    rw [hexp0]; field_simp [hS]
  have hdV : HasDerivAt dV (manningRosenSecondDeriv hbar μ b α A) r₀ := by
    have hcomp := (hasDerivAt_mrFirstDerivReduced α A hu hroot).comp r₀
      (hasDerivAt_exp_neg_div r₀)
    refine (hcomp.const_mul (hbar ^ 2 / (2 * μ * b ^ 3))).congr_deriv ?_
    rw [manningRosenSecondDeriv_def, one_sub_exp_neg_criticalPoint_div hb hA hpos, hexp0]
    have hα₀ : α ≠ 0 := left_ne_zero_of_mul hα
    have hα₁ : α - 1 ≠ 0 := right_ne_zero_of_mul hα
    have hcore : -A / (2 * α * (α - 1) / (A + 2 * α * (α - 1))) ^ 3 *
        (-b⁻¹ * (A / (A + 2 * α * (α - 1)))) =
        A ^ 2 * (A + 2 * α * (α - 1)) ^ 2 / (8 * b * α ^ 3 * (α - 1) ^ 3) := by
      field_simp [hb, hα₀, hα₁, hS]; ring
    rw [hcore, div_mul_div_comm]; congr 1 <;> ring
  exact hdV.congr_of_eventuallyEq hev

/-- Positivity of the critical radius `r₀ > 0` when `0 < b`, `0 < α * (α - 1)`, and `0 < A`. -/
theorem manningRosenCriticalPoint_pos {b α A : ℝ}
    (hb : 0 < b) (hα : 0 < α * (α - 1)) (hA : 0 < A) :
    0 < manningRosenCriticalPoint b α A := by
  rw [manningRosenCriticalPoint_def]
  have h2α : 0 < 2 * α * (α - 1) := by rw [mul_assoc]; exact mul_pos two_pos hα
  exact mul_pos hb (Real.log_pos (by linarith [div_pos h2α hA]))

/-- Strict positivity of the second derivative `manningRosenSecondDeriv` at the critical point
under physical positivity assumptions. -/
theorem manningRosenSecondDeriv_pos {hbar μ b α A : ℝ}
    (hhbar : hbar ≠ 0) (hμ : 0 < μ) (hb : b ≠ 0) (hα : 0 < α * (α - 1)) (hA : 0 < A) :
    0 < manningRosenSecondDeriv hbar μ b α A := by
  rw [manningRosenSecondDeriv_def]
  have h2α : 0 < 2 * α * (α - 1) := by rw [mul_assoc]; exact mul_pos two_pos hα
  have hS : A + 2 * α * (α - 1) ≠ 0 := by linarith
  have hnum : 0 < hbar ^ 2 * A ^ 2 * (A + 2 * α * (α - 1)) ^ 2 := by positivity
  have hden : 0 < 16 * μ * b ^ 4 * α ^ 3 * (α - 1) ^ 3 := by
    rw [show 16 * μ * b ^ 4 * α ^ 3 * (α - 1) ^ 3 =
      (16 * μ * b ^ 4) * (α * (α - 1)) ^ 3 by ring]
    exact mul_pos (by positivity) (pow_pos hα 3)
  exact div_pos hnum hden

private lemma manningRosenPotential_sub_minValue (hbar μ b α A r : ℝ)
    (hμ : μ ≠ 0) (hb : b ≠ 0) (hα : α * (α - 1) ≠ 0) (hr : r ≠ 0) :
    manningRosenPotential hbar μ b α A r - manningRosenMinValue hbar μ b α A =
      (hbar ^ 2 * (α * (α - 1)) / (2 * μ * b ^ 2)) *
        (Real.exp (-r / b) / (1 - Real.exp (-r / b)) - A / (2 * α * (α - 1))) ^ 2 := by
  rw [manningRosenPotential_def, manningRosenMinValue_def, exp_neg_two_mul_div]
  set u := Real.exp (-r / b)
  have hu : 1 - u ≠ 0 := one_sub_exp_neg_div_ne_zero hb hr
  have hα₀ : α ≠ 0 := left_ne_zero_of_mul hα
  have hα₁ : α - 1 ≠ 0 := right_ne_zero_of_mul hα
  field_simp [hμ, hb, hα₀, hα₁, hu]; ring

/-- Global lower bound on `(0, ∞)`: the Manning–Rosen potential is everywhere at least
`manningRosenMinValue` when `0 < μ`, `0 < b`, and `0 < α * (α - 1)`. -/
theorem manningRosenPotential_ge_minValue {hbar μ b α A r : ℝ}
    (hμ : 0 < μ) (hb : 0 < b) (hα : 0 < α * (α - 1)) (hr : 0 < r) :
    manningRosenMinValue hbar μ b α A ≤ manningRosenPotential hbar μ b α A r := by
  rw [← sub_nonneg,
    manningRosenPotential_sub_minValue hbar μ b α A r hμ.ne' hb.ne' hα.ne' hr.ne']
  exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg hbar) hα.le) (by positivity))
    (sq_nonneg _)

/-- Characterization of equality at the global minimum on `(0, ∞)`. -/
theorem manningRosenPotential_eq_minValue_iff {hbar μ b α A r : ℝ}
    (hhbar : 0 < hbar) (hμ : 0 < μ) (hb : 0 < b) (hα : 0 < α * (α - 1))
    (hA : 0 < A) (hr : 0 < r) :
    manningRosenPotential hbar μ b α A r = manningRosenMinValue hbar μ b α A ↔
      r = manningRosenCriticalPoint b α A := by
  rw [← sub_eq_zero,
    manningRosenPotential_sub_minValue hbar μ b α A r hμ.ne' hb.ne' hα.ne' hr.ne']
  have hpre : hbar ^ 2 * (α * (α - 1)) / (2 * μ * b ^ 2) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hpre, sq_eq_zero_iff, sub_eq_zero]
  have hu := one_sub_exp_neg_div_ne_zero hb.ne' hr.ne'
  have h2α : 0 < 2 * α * (α - 1) := by rw [mul_assoc]; exact mul_pos two_pos hα
  have hS_pos : 0 < A + 2 * α * (α - 1) := by linarith
  have hpos : 0 < 1 + 2 * α * (α - 1) / A := by linarith [div_pos h2α hA]
  constructor
  · intro hw
    rw [div_eq_div_iff hu h2α.ne'] at hw
    have hexp : Real.exp (-r / b) = A / (A + 2 * α * (α - 1)) :=
      eq_div_of_mul_eq hS_pos.ne' (by linarith)
    have harg := Real.exp_injective
      (hexp.trans (exp_neg_criticalPoint_div hb.ne' hA.ne' hpos).symm)
    field_simp [hb.ne'] at harg; linarith
  · intro hr_eq
    subst hr_eq
    rw [one_sub_exp_neg_criticalPoint_div hb.ne' hA.ne' hpos,
      exp_neg_criticalPoint_div hb.ne' hA.ne' hpos]
    field_simp [hS_pos.ne', left_ne_zero_of_mul hα.ne', right_ne_zero_of_mul hα.ne']

/-- Equivalence of the domain positivity condition `A / 2 + α * (α - 1) > 0` with
`2 * α > 1 + Real.sqrt (1 - 2 * A)` when `2 * A ≤ 1` and `1 / 2 < α`. -/
theorem half_add_alpha_mul_sub_one_pos_iff {α A : ℝ} (hA : 2 * A ≤ 1) (hα : 1 / 2 < α) :
    0 < A / 2 + α * (α - 1) ↔ 1 + Real.sqrt (1 - 2 * A) < 2 * α := by
  rw [show A / 2 + α * (α - 1) = ((2 * α - 1) ^ 2 - (1 - 2 * A)) / 4 by ring]
  have hdiv : 0 < ((2 * α - 1) ^ 2 - (1 - 2 * A)) / 4 ↔
      (Real.sqrt (1 - 2 * A)) ^ 2 < (2 * α - 1) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; constructor <;> intro h <;> linarith
  rw [hdiv, sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith)]
  constructor <;> intro h <;> linarith

/-- Counterexample showing that the literal second-derivative formula differs from the actual
second derivative of the Manning–Rosen potential at the critical point even in unit parameters. -/
theorem manningRosenSecondDeriv_ne_lit_at_unit :
    deriv (deriv (manningRosenPotential 1 1 1 2 1)) (manningRosenCriticalPoint 1 2 1) ≠
      manningRosenSecondDerivLit 1 2 1 := by
  have hd := hasDerivAt_deriv_manningRosenPotential_at_criticalPoint 1 1 1 2 1
    one_ne_zero (by norm_num) one_ne_zero (by norm_num)
  rw [hd.deriv, manningRosenSecondDeriv_def, manningRosenSecondDerivLit_def]; norm_num

/-- Counterexample showing that the unit-mass critical value formula `-α / (16 * b^2 * (α - 1))`
disagrees with the actual potential value `V(r₀)` under the local conditions `α = 3 / 4` and
`3 / 8 < A` (verified at `hbar = μ = b = 1, α = 3 / 4, A = 1`, where `2 / 3 ≠ 3 / 16`). -/
theorem manningRosenMinValue_unit_ne_lit :
    (3 / 8 : ℝ) < 1 ∧
      manningRosenPotential 1 1 1 (3 / 4) 1 (manningRosenCriticalPoint 1 (3 / 4) 1) = 2 / 3 ∧
      -((3 / 4 : ℝ) / (16 * (1 : ℝ) ^ 2 * (3 / 4 - 1))) = 3 / 16 ∧
      manningRosenPotential 1 1 1 (3 / 4) 1 (manningRosenCriticalPoint 1 (3 / 4) 1) ≠
        -((3 / 4 : ℝ) / (16 * (1 : ℝ) ^ 2 * (3 / 4 - 1))) := by
  have hval : manningRosenPotential 1 1 1 (3 / 4) 1
      (manningRosenCriticalPoint 1 (3 / 4) 1) = 2 / 3 := by
    rw [manningRosenPotential_at_criticalPoint 1 1 1 (3 / 4) 1
      one_ne_zero (by norm_num) one_ne_zero (by norm_num), manningRosenMinValue_def]
    norm_num
  refine ⟨by norm_num, hval, by norm_num, ?_⟩
  rw [hval]; norm_num

private lemma log_arg_pos_three_fourths {A : ℝ} (hA : 3 / 8 < A) :
    0 < 1 + 2 * ((3 : ℝ) / 4) * ((3 : ℝ) / 4 - 1) / A := by
  rw [show 1 + 2 * ((3 : ℝ) / 4) * ((3 : ℝ) / 4 - 1) / A = (A - 3 / 8) / A by
    field_simp [show A ≠ 0 by linarith]; ring]
  exact div_pos (by linarith) (by linarith)

/-- For `α = 3 / 4`, `0 < b`, and `3 / 8 < A`, the critical point `r₀` is strictly negative,
so it lies outside the radial domain `(0, ∞)`. -/
theorem manningRosenCriticalPoint_neg_of_alpha_three_fourths {b A : ℝ}
    (hb : 0 < b) (hA : 3 / 8 < A) :
    manningRosenCriticalPoint b (3 / 4) A < 0 := by
  rw [manningRosenCriticalPoint_def]
  have hlt : 1 + 2 * ((3 : ℝ) / 4) * ((3 : ℝ) / 4 - 1) / A < 1 := by
    rw [show 1 + 2 * ((3 : ℝ) / 4) * ((3 : ℝ) / 4 - 1) / A = 1 - 3 / (8 * A) by
      field_simp [show A ≠ 0 by linarith]; ring]
    linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by linarith : 0 < 8 * A)]
  exact mul_neg_of_pos_of_neg hb (Real.log_neg (log_arg_pos_three_fourths hA) hlt)

/-- For `α = 3 / 4`, `hbar ≠ 0`, `0 < μ`, `0 < b`, and `3 / 8 < A`, the second-derivative
formula `manningRosenSecondDeriv` is strictly negative (so `r₀` is a local maximum, not a
minimum). -/
theorem manningRosenSecondDeriv_neg_of_alpha_three_fourths {hbar μ b A : ℝ}
    (hhbar : hbar ≠ 0) (hμ : 0 < μ) (hb : 0 < b) (hA : 3 / 8 < A) :
    manningRosenSecondDeriv hbar μ b (3 / 4) A < 0 := by
  rw [manningRosenSecondDeriv_def]
  have hnum : 0 < hbar ^ 2 * A ^ 2 * (A + 2 * ((3 : ℝ) / 4) * ((3 : ℝ) / 4 - 1)) ^ 2 := by
    rw [show A + 2 * ((3 : ℝ) / 4) * ((3 : ℝ) / 4 - 1) = A - 3 / 8 by ring]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hhbar) (sq_pos_of_pos (by linarith)))
      (sq_pos_of_pos (by linarith))
  have hden : 16 * μ * b ^ 4 * ((3 : ℝ) / 4) ^ 3 * ((3 : ℝ) / 4 - 1) ^ 3 < 0 := by
    rw [show 16 * μ * b ^ 4 * ((3 : ℝ) / 4) ^ 3 * ((3 : ℝ) / 4 - 1) ^ 3 =
      -(27 / 256) * μ * b ^ 4 by ring]
    nlinarith [pow_pos hb 4]
  exact div_neg_of_pos_of_neg hnum hden

/-- For `α = 3 / 4`, `hbar ≠ 0`, `0 < μ`, `0 < b`, and `3 / 8 < A`, the actual second
derivative of `manningRosenPotential` at `r₀` is strictly negative. -/
theorem deriv_deriv_manningRosenPotential_neg_of_alpha_three_fourths {hbar μ b A : ℝ}
    (hhbar : hbar ≠ 0) (hμ : 0 < μ) (hb : 0 < b) (hA : 3 / 8 < A) :
    deriv (deriv (manningRosenPotential hbar μ b (3 / 4) A))
      (manningRosenCriticalPoint b (3 / 4) A) < 0 := by
  have hd := hasDerivAt_deriv_manningRosenPotential_at_criticalPoint hbar μ b (3 / 4) A
    hb.ne' (by norm_num) (by linarith) (log_arg_pos_three_fourths hA)
  rw [hd.deriv]
  exact manningRosenSecondDeriv_neg_of_alpha_three_fourths hhbar hμ hb hA

/-- For `α = 3 / 4`, `hbar ≠ 0`, `0 < μ`, `0 < b`, and `3 / 8 < A`, the Manning–Rosen potential
has strictly positive derivative everywhere on `(0, ∞)`, so it has no critical point on
`(0, ∞)`. -/
theorem deriv_manningRosenPotential_pos_of_alpha_three_fourths {hbar μ b A r : ℝ}
    (hhbar : hbar ≠ 0) (hμ : 0 < μ) (hb : 0 < b) (hA : 3 / 8 < A) (hr : 0 < r) :
    0 < deriv (manningRosenPotential hbar μ b (3 / 4) A) r := by
  rw [(hasDerivAt_manningRosenPotential hbar μ b (3 / 4) A hb.ne' hr.ne').deriv]
  have he_lt : Real.exp (-r / b) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb)
  have hlin : 0 < A - (A + 2 * ((3 : ℝ) / 4) * ((3 : ℝ) / 4 - 1)) * Real.exp (-r / b) := by
    rw [show A - (A + 2 * ((3 : ℝ) / 4) * ((3 : ℝ) / 4 - 1)) * Real.exp (-r / b) =
      A * (1 - Real.exp (-r / b)) + 3 / 8 * Real.exp (-r / b) by ring]
    exact add_pos (mul_pos (by linarith) (sub_pos.mpr he_lt)) (by positivity)
  have hpre : 0 < hbar ^ 2 / (2 * μ * b ^ 3) := div_pos (sq_pos_of_ne_zero hhbar) (by positivity)
  exact mul_pos hpre
    (div_pos (mul_pos (Real.exp_pos _) hlin) (pow_pos (sub_pos.mpr he_lt) 3))

end DerivativesAndExtrema

/-! ### 3. Greene–Aldrich Centrifugal Approximation Error and Constant Shift -/

section GreeneAldrichError

/-- Relates the second exponential ansatz basis function `Real.expAnsatzBasis 2 b⁻¹ r` to the
Greene–Aldrich centrifugal term `greeneAldrichInvSq b r` shifted by `(b⁻¹)^2 / 12`. -/
theorem expAnsatzBasis_two_eq_greeneAldrichInvSq_add {b r : ℝ} (hb : b ≠ 0) (hr : r ≠ 0) :
    Real.expAnsatzBasis 2 b⁻¹ r = greeneAldrichInvSq b r + (b⁻¹) ^ 2 / 12 := by
  rw [Real.expAnsatzBasis_def, Real.expAnsatzPoly_two, Real.hulthenVar_apply,
    greeneAldrichInvSq_def]
  have hexp_neg : Real.exp (-r / b) = (Real.exp (b⁻¹ * r))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have harg : b⁻¹ * r ≠ 0 := mul_ne_zero (inv_ne_zero hb) hr
  have he_ne_zero : Real.exp (b⁻¹ * r) ≠ 0 := (Real.exp_pos _).ne'
  have he_ne_one : Real.exp (b⁻¹ * r) ≠ 1 :=
    fun h ↦ harg (Real.exp_injective (by simpa [Real.exp_zero] using h))
  have he1 : Real.exp (b⁻¹ * r) - 1 ≠ 0 := sub_ne_zero.mpr he_ne_one
  have he2 : 1 - (Real.exp (b⁻¹ * r))⁻¹ ≠ 0 := fun h ↦
    he_ne_one (by simpa using congrArg Inv.inv (show (Real.exp (b⁻¹ * r))⁻¹ = 1 by linarith))
  rw [hexp_neg]
  field_simp [hb, he_ne_zero, he1, he2]; ring

private lemma tendsto_const_mul_nhdsWithin_ne_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun r : ℝ ↦ c * r) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,
    Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ mul_ne_zero hc hr⟩
  have h : Tendsto (fun r : ℝ ↦ c * r) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto
  rw [mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Exact `O(r^2)` origin error of the shifted Greene–Aldrich centrifugal approximation
`greeneAldrichInvSq b r - r⁻² + (12 * b^2)⁻¹` as `r → 0`. -/
theorem isBigO_greeneAldrichInvSq_sub_inv_sq_shift {b : ℝ} (hb : b ≠ 0) :
    (fun r : ℝ ↦ greeneAldrichInvSq b r - (r ^ 2)⁻¹ + (12 * b ^ 2)⁻¹) =O[𝓝[≠] 0]
      (fun r : ℝ ↦ r ^ 2) := by
  have hcomp := Real.isBigO_expAnsatzPoly_two.comp_tendsto
    (tendsto_const_mul_nhdsWithin_ne_zero (inv_ne_zero hb))
  have hpow : (fun r : ℝ ↦ (b⁻¹ * r) ^ 2) =O[𝓝[≠] 0] (fun r : ℝ ↦ r ^ 2) := by
    refine IsBigO.of_bound ((b⁻¹) ^ 2) (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq, abs_sq]
  have hmul := ((hcomp.trans hpow).const_mul_left ((b⁻¹) ^ 2))
  refine hmul.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only [Function.comp_def]
  rw [← Real.expAnsatzBasis_sub_inv_pow_eq 2 (inv_ne_zero hb),
    expAnsatzBasis_two_eq_greeneAldrichInvSq_add hb (Set.mem_compl_singleton_iff.mp hr),
    show (b⁻¹) ^ 2 / 12 = (12 * b ^ 2)⁻¹ by field_simp [hb]]
  ring

/-- Origin limit showing that `greeneAldrichInvSq b r - r⁻²` converges to the constant shift
`-(12 * b^2)⁻¹` as `r → 0`. -/
theorem tendsto_greeneAldrichInvSq_sub_inv_sq_origin {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun r : ℝ ↦ greeneAldrichInvSq b r - (r ^ 2)⁻¹) (𝓝[≠] 0)
      (𝓝 (-(12 * b ^ 2)⁻¹)) := by
  have hp : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hzero := (isBigO_greeneAldrichInvSq_sub_inv_sq_shift hb).trans_tendsto hp
  have h1 : Tendsto (fun r : ℝ ↦ greeneAldrichInvSq b r - (r ^ 2)⁻¹)
      (𝓝[≠] 0) (𝓝 (0 - (12 * b ^ 2)⁻¹)) :=
    (hzero.sub_const ((12 * b ^ 2)⁻¹)).congr fun r ↦ by ring
  rwa [zero_sub] at h1

/-- Global uniform `L^∞((0, ∞))` bound for the Greene–Aldrich centrifugal approximation error:
there exists `C ≥ 0` such that `|greeneAldrichInvSq b r - r⁻²| ≤ C / b^2` for all
`b > 0` and `r > 0`. -/
theorem exists_uniform_bound_greeneAldrichInvSq_sub_inv_sq :
    ∃ C ≥ 0, ∀ b > 0, ∀ r > 0, |greeneAldrichInvSq b r - (r ^ 2)⁻¹| ≤ C / b ^ 2 := by
  obtain ⟨C₀, hC₀, hbound⟩ := Real.exists_uniform_bound_expAnsatzBasis (k := 2)
    (by norm_num) (by norm_num)
  refine ⟨C₀ + 1 / 12, by positivity, fun b hb r hr ↦ ?_⟩
  rw [show greeneAldrichInvSq b r - (r ^ 2)⁻¹ =
    (Real.expAnsatzBasis 2 b⁻¹ r - (r ^ 2)⁻¹) - (b⁻¹) ^ 2 / 12 by
    rw [expAnsatzBasis_two_eq_greeneAldrichInvSq_add hb.ne' hr.ne']; ring]
  have htail : |(b⁻¹) ^ 2 / 12| = (b⁻¹) ^ 2 / 12 := abs_of_nonneg (by positivity)
  have hcalc : C₀ * (b⁻¹) ^ 2 + (b⁻¹) ^ 2 / 12 = (C₀ + 1 / 12) / b ^ 2 := by field_simp [hb.ne']
  linarith [abs_sub (Real.expAnsatzBasis 2 b⁻¹ r - (r ^ 2)⁻¹) ((b⁻¹) ^ 2 / 12),
    hbound b⁻¹ (inv_pos.mpr hb) r hr]

end GreeneAldrichError

end Papers.arxiv_1110_3153
