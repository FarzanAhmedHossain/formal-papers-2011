module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Durán, Giovani L. Vasconcelos,
   "Interface growth in the channel geometry and tripolar Loewner evolutions", arXiv:1107.1915
   (v1), https://arxiv.org/abs/1107.1915, DOI: https://doi.org/10.1103/PhysRevE.84.051602.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1107_1915.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.UpperHalfPlane.Cpow

/-!
# Exact Stationary Two-Finger Fixed Points and Implicit Integral of Motion

Formalization of the two-finger driving ODE specialization, existence, uniqueness, symmetry, and
linear stability of the stationary driving fixed point `(ã₁⁰, ã₂⁰)`, rational partial-fraction
decomposition, and exact implicit integral of motion from Section II.B of M. A. Durán and
G. L. Vasconcelos, *Interface growth in the channel geometry and tripolar Loewner evolutions*,
`arXiv:1107.1915v1` (Phys. Rev. E **84**, 051602, 2011), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1107.1915».twoFingerDrivingField1_eq_tripolarUHPMultiDrivingField`,
  `Papers.«arxiv-1107.1915».twoFingerDrivingField2_eq_tripolarUHPMultiDrivingField`:
  specialization of the multifinger tripolar driving system to two fingers.
* `Papers.«arxiv-1107.1915».twoFingerStationary_bounds`,
  `Papers.«arxiv-1107.1915».twoFingerStationary_sq_and_prod`,
  `Papers.«arxiv-1107.1915».twoFingerStationary_isFixedPoint`,
  `Papers.«arxiv-1107.1915».twoFingerStationary_unique`,
  `Papers.«arxiv-1107.1915».twoFingerStationary_symmetric`:
  existence, interior containment in `(-1, 0) × (0, 1)`, uniqueness, and equal-weight symmetry
  of the stationary two-finger driving fixed point `(ã₁⁰, ã₂⁰)`.
* `Papers.«arxiv-1107.1915».twoFingerDrivingJacobian`,
  `Papers.«arxiv-1107.1915».hasDerivAt_twoFingerDrivingFields`,
  `Papers.«arxiv-1107.1915».hasFDerivAt_twoFingerDrivingFields`,
  `Papers.«arxiv-1107.1915».twoFingerDrivingJacobian_trace_neg`,
  `Papers.«arxiv-1107.1915».twoFingerDrivingJacobian_det_pos`:
  Jacobian matrix at `(ã₁⁰, ã₂⁰)`, partial and Fréchet derivative verification against
  `(twoFingerDrivingField1, twoFingerDrivingField2)`, and negative trace / positive determinant.
* `Papers.«arxiv-1107.1915».tripolarUHPMultiFingerField_two_eq_twoFingerLoewnerField`,
  `Papers.«arxiv-1107.1915».twoFingerZeroPoint_mem_Ioo`,
  `Papers.«arxiv-1107.1915».twoFingerAlpha3_eq_ratio`,
  `Papers.«arxiv-1107.1915».twoFingerAlpha_pos`,
  `Papers.«arxiv-1107.1915».twoFingerAlpha_partial_fractions`:
  rational two-finger Loewner vector field, critical zero ordering, exponent positivity, and
  partial-fraction decomposition.
* `Papers.«arxiv-1107.1915».hasDerivAt_twoFingerImplicitLHS`,
  `Papers.«arxiv-1107.1915».hasDerivAt_twoFingerImplicitLHS_mul_exp`,
  `Papers.«arxiv-1107.1915».twoFingerImplicitLHS_eq_exp_on_Icc`:
  differentiation along upper-half-plane trajectories and exact implicit integral of motion.
* `Papers.«arxiv-1107.1915».errata_twoFinger_tilde_half_counterexample`:
  counterexample to the printed tilde on `\tilde{a}_{1,2}^0 = ∓1/2` at `preprint_pre.tex:200`.

## Source correspondence

In `preprint_pre.tex` (`arXiv:1107.1915v1`, Section II.B,
lines 180–222):

* `\label{eq:h2}`, `\label{eq:h3}` (`preprint_pre.tex:187-194`):
  `twoFingerDrivingField1_eq_tripolarUHPMultiDrivingField`,
  `twoFingerDrivingField2_eq_tripolarUHPMultiDrivingField`.
* `\label{eq:h6}` and symmetric case (`preprint_pre.tex:196-200`):
  `twoFingerStationary_bounds`, `twoFingerStationary_sq_and_prod`,
  `twoFingerStationary_isFixedPoint`, `twoFingerStationary_unique`,
  `twoFingerStationary_symmetric`, `errata_twoFinger_tilde_half_counterexample`.
* Fixed-point linear stability (`preprint_pre.tex:250`):
  `twoFingerDrivingJacobian`, `hasDerivAt_twoFingerDrivingFields`,
  `hasFDerivAt_twoFingerDrivingFields`, `twoFingerDrivingJacobian_trace_neg`,
  `twoFingerDrivingJacobian_det_pos`.
* `\label{eq:h8}` (`preprint_pre.tex:203-221`):
  `tripolarUHPMultiFingerField_two_eq_twoFingerLoewnerField`, `twoFingerZeroPoint_mem_Ioo`,
  `twoFingerAlpha3_eq_ratio`, `twoFingerAlpha_pos`, `twoFingerAlpha_partial_fractions`.
* `\label{eq:h9}` (`preprint_pre.tex:208-212`):
  `hasDerivAt_twoFingerImplicitLHS`, `hasDerivAt_twoFingerImplicitLHS_mul_exp`,
  `twoFingerImplicitLHS_eq_exp_on_Icc`.

## Formalization notes

In `preprint_pre.tex:200`, the symmetric `d₁ = d₂ = 1 / 2` solution prints `\tilde{a}_1^0 = -1/2`
and `\tilde{a}_2^0 = 1/2` instead of `a_1^0 = -1/2, a_2^0 = 1/2` (whereas Eq. (17) yields
`\tilde{a}_{1,2}^0 = ∓√(1/2)` and `(2/π) arcsin(\tilde{a}_{1,2}^0) = ∓1/2`). Witnessed by
`errata_twoFinger_tilde_half_counterexample`; see `Papers/arxiv-1107.1915/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1107_1915

open Complex Filter Set Topology
open scoped Real Matrix

/-! ### Section 1: Two-Finger Driving System and Stationary Fixed Point -/

/-- Specialization of the first multifinger tripolar driving velocity (`i = 0`) to two fingers
with weights `![d1, d2]` and positions `![a1, a2]`. -/
theorem twoFingerDrivingField1_eq_tripolarUHPMultiDrivingField (d1 d2 a1 a2 : ℝ) :
    twoFingerDrivingField1 d1 d2 a1 a2 =
      tripolarUHPMultiDrivingField ![d1, d2] ![a1, a2] 0 := by
  rw [twoFingerDrivingField1_apply, tripolarUHPMultiDrivingField_apply]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Specialization of the second multifinger tripolar driving velocity (`i = 1`) to two fingers
with weights `![d1, d2]` and positions `![a1, a2]`. -/
theorem twoFingerDrivingField2_eq_tripolarUHPMultiDrivingField (d1 d2 a1 a2 : ℝ) :
    twoFingerDrivingField2 d1 d2 a1 a2 =
      tripolarUHPMultiDrivingField ![d1, d2] ![a1, a2] 1 := by
  rw [twoFingerDrivingField2_apply, tripolarUHPMultiDrivingField_apply]
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [herase, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma twoFingerStationary_radicand_bounds {d1 d2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1) :
    0 < 2 * d2 ^ 2 * (1 + d1) / (1 + d2) ∧ 2 * d2 ^ 2 * (1 + d1) / (1 + d2) < 1 := by
  have h1d1 : 0 < 1 + d1 := by linarith
  have h1d2 : 0 < 1 + d2 := by linarith
  refine ⟨div_pos (by positivity) h1d2, ?_⟩
  rw [div_lt_one h1d2]
  have hid : 1 + d2 - 2 * d2 ^ 2 * (1 + d1) = d1 * (d1 ^ 2 + 4 * d1 * d2 + d2 ^ 2) := by
    linear_combination -((d1 + d2) ^ 2 + (d1 + d2) + 1) * hsum -
      d2 * (d1 + d2 + 1) * hsum + 2 * d2 ^ 2 * hsum
  have hpos : 0 < d1 * (d1 ^ 2 + 4 * d1 * d2 + d2 ^ 2) := by positivity
  linarith

/-- For positive growth weights `d1, d2 > 0` with `d1 + d2 = 1`, the stationary driving points
satisfy `-1 < ã₁⁰ < 0 < ã₂⁰ < 1`. -/
theorem twoFingerStationary_bounds {d1 d2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1) :
    -1 < twoFingerStationaryLeft d1 d2 ∧ twoFingerStationaryLeft d1 d2 < 0 ∧
      0 < twoFingerStationaryRight d1 d2 ∧ twoFingerStationaryRight d1 d2 < 1 := by
  have hL := twoFingerStationary_radicand_bounds hd1 hd2 hsum
  have hR := twoFingerStationary_radicand_bounds hd2 hd1 (by linarith)
  rw [twoFingerStationaryLeft_apply, twoFingerStationaryRight_apply]
  have hsqrtL_pos : 0 < Real.sqrt (2 * d2 ^ 2 * (1 + d1) / (1 + d2)) :=
    Real.sqrt_pos.mpr hL.1
  have hsqrtL_lt : Real.sqrt (2 * d2 ^ 2 * (1 + d1) / (1 + d2)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (le_of_lt hL.1) hL.2
  have hsqrtR_pos : 0 < Real.sqrt (2 * d1 ^ 2 * (1 + d2) / (1 + d1)) :=
    Real.sqrt_pos.mpr hR.1
  have hsqrtR_lt : Real.sqrt (2 * d1 ^ 2 * (1 + d2) / (1 + d1)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (le_of_lt hR.1) hR.2
  exact ⟨by linarith, by linarith, hsqrtR_pos, hsqrtR_lt⟩

/-- Squares and product identities for the stationary two-finger driving points. -/
theorem twoFingerStationary_sq_and_prod {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) :
    twoFingerStationaryLeft d1 d2 ^ 2 = 2 * d2 ^ 2 * (1 + d1) / (1 + d2) ∧
      twoFingerStationaryRight d1 d2 ^ 2 = 2 * d1 ^ 2 * (1 + d2) / (1 + d1) ∧
      twoFingerStationaryLeft d1 d2 * twoFingerStationaryRight d1 d2 = -2 * d1 * d2 := by
  have h1d1 : 0 < 1 + d1 := by linarith
  have h1d2 : 0 < 1 + d2 := by linarith
  have hnnL : 0 ≤ 2 * d2 ^ 2 * (1 + d1) / (1 + d2) := by positivity
  have hnnR : 0 ≤ 2 * d1 ^ 2 * (1 + d2) / (1 + d1) := by positivity
  rw [twoFingerStationaryLeft_apply, twoFingerStationaryRight_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_sq, Real.sq_sqrt hnnL]
  · rw [Real.sq_sqrt hnnR]
  · have hprod :
        Real.sqrt (2 * d2 ^ 2 * (1 + d1) / (1 + d2)) *
          Real.sqrt (2 * d1 ^ 2 * (1 + d2) / (1 + d1)) = 2 * d1 * d2 := by
      rw [← Real.sqrt_mul hnnL]
      have harg :
          (2 * d2 ^ 2 * (1 + d1) / (1 + d2)) * (2 * d1 ^ 2 * (1 + d2) / (1 + d1)) =
            (2 * d1 * d2) ^ 2 := by
        field_simp [ne_of_gt h1d1, ne_of_gt h1d2]
      rw [harg, Real.sqrt_sq (by positivity)]
    linarith

/-- The stationary pair `(ã₁⁰, ã₂⁰)` annihilates both two-finger driving velocities when
`d1, d2 > 0` and `d1 + d2 = 1`. -/
theorem twoFingerStationary_isFixedPoint {d1 d2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1) :
    twoFingerDrivingField1 d1 d2
        (twoFingerStationaryLeft d1 d2) (twoFingerStationaryRight d1 d2) = 0 ∧
      twoFingerDrivingField2 d1 d2
        (twoFingerStationaryLeft d1 d2) (twoFingerStationaryRight d1 d2) = 0 := by
  have hb := twoFingerStationary_bounds hd1 hd2 hsum
  have hsp := twoFingerStationary_sq_and_prod hd1 hd2
  set a1 := twoFingerStationaryLeft d1 d2
  set a2 := twoFingerStationaryRight d1 d2
  have hdiff1 : a1 - a2 ≠ 0 := by linarith [hb.2.1, hb.2.2.1]
  have hdiff2 : a2 - a1 ≠ 0 := by linarith [hb.2.1, hb.2.2.1]
  have h1d1 : 1 + d1 ≠ 0 := by linarith
  have h1d2 : 1 + d2 ≠ 0 := by linarith
  rw [twoFingerDrivingField1_apply, twoFingerDrivingField2_apply]
  refine ⟨?_, ?_⟩
  · have hzero : d1 * a1 - 2 * d2 * (1 - a1 ^ 2) / (a1 - a2) = 0 := by
      rw [sub_eq_zero, eq_div_iff hdiff1]
      have h1 : d1 * a1 * (a1 - a2) = d1 * a1 ^ 2 - d1 * (a1 * a2) := by ring
      rw [h1, hsp.1, hsp.2.2]
      field_simp [h1d2]
      linear_combination
        (2 * d2 * (d1 + 2 * d2 + 2 * d1 * d2 + 1) + (1 - 4 * d2 ^ 2) * (d1 + 1)) * hsum
    rw [hzero, mul_zero]
  · have hzero : d2 * a2 - 2 * d1 * (1 - a2 ^ 2) / (a2 - a1) = 0 := by
      rw [sub_eq_zero, eq_div_iff hdiff2]
      have h1 : d2 * a2 * (a2 - a1) = d2 * a2 ^ 2 - d2 * (a1 * a2) := by ring
      rw [h1, hsp.2.1, hsp.2.2]
      field_simp [h1d1]
      linear_combination
        (2 * d1 * (d2 + 2 * d1 + 2 * d1 * d2 + 1) + (1 - 4 * d1 ^ 2) * (d2 + 1)) * hsum
    rw [hzero, mul_zero]

/-- `(ã₁⁰, ã₂⁰)` is the unique fixed point of the two-finger driving system in
`(-1, 0) × (0, 1)`. -/
theorem twoFingerStationary_unique {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1)
    (ha1 : a1 ∈ Ioo (-1 : ℝ) 0) (ha2 : a2 ∈ Ioo (0 : ℝ) 1) :
    (twoFingerDrivingField1 d1 d2 a1 a2 = 0 ∧ twoFingerDrivingField2 d1 d2 a1 a2 = 0) ↔
      (a1 = twoFingerStationaryLeft d1 d2 ∧ a2 = twoFingerStationaryRight d1 d2) := by
  refine ⟨fun hfp ↦ ?_, fun heq ↦ heq.1 ▸ heq.2 ▸ twoFingerStationary_isFixedPoint hd1 hd2 hsum⟩
  have hpi : -(π ^ 2 / 8) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hdiff1 : a1 - a2 ≠ 0 := by linarith [ha1.2, ha2.1]
  have hdiff2 : a2 - a1 ≠ 0 := by linarith [ha1.2, ha2.1]
  have h1d1 : 1 + d1 ≠ 0 := by linarith
  have h1d2 : 1 + d2 ≠ 0 := by linarith
  rw [twoFingerDrivingField1_apply, twoFingerDrivingField2_apply] at hfp
  have heq1 : d1 * a1 * (a1 - a2) = 2 * d2 * (1 - a1 ^ 2) := by
    have h0 : d1 * a1 - 2 * d2 * (1 - a1 ^ 2) / (a1 - a2) = 0 :=
      (mul_eq_zero.mp hfp.1).resolve_left hpi
    exact (eq_div_iff hdiff1).mp (sub_eq_zero.mp h0)
  have heq2 : d2 * a2 * (a2 - a1) = 2 * d1 * (1 - a2 ^ 2) := by
    have h0 : d2 * a2 - 2 * d1 * (1 - a2 ^ 2) / (a2 - a1) = 0 :=
      (mul_eq_zero.mp hfp.2).resolve_left hpi
    exact (eq_div_iff hdiff2).mp (sub_eq_zero.mp h0)
  set P := -(a1 * a2)
  have hP_pos : 0 < P := neg_pos.mpr (mul_neg_of_neg_of_pos ha1.2 ha2.1)
  have ha1_sq : a1 ^ 2 = (2 * d2 - d1 * P) / (1 + d2) := by
    rw [eq_div_iff h1d2]
    dsimp [P]
    linear_combination heq1 - a1 ^ 2 * hsum
  have ha2_sq : a2 ^ 2 = (2 * d1 - d2 * P) / (1 + d1) := by
    rw [eq_div_iff h1d1]
    dsimp [P]
    linear_combination heq2 - a2 ^ 2 * hsum
  have hP_quad : (P - 2 * d1 * d2) * (P + 1) = 0 := by
    have hP2 : P ^ 2 = a1 ^ 2 * a2 ^ 2 := by dsimp [P]; ring
    rw [ha1_sq, ha2_sq] at hP2
    have hclear : P ^ 2 * ((1 + d2) * (1 + d1)) = (2 * d2 - d1 * P) * (2 * d1 - d2 * P) := by
      rw [hP2]
      field_simp [h1d1, h1d2]
    have hpoly : 2 * ((P - 2 * d1 * d2) * (P + 1)) = 0 := by
      linear_combination hclear - (P ^ 2 + 2 * P * (d1 + d2 + 1)) * hsum
    exact (mul_eq_zero.mp hpoly).resolve_left two_ne_zero
  have hP_val : P = 2 * d1 * d2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hP_quad).resolve_right (by linarith))
  have ha1_exact : a1 ^ 2 = 2 * d2 ^ 2 * (1 + d1) / (1 + d2) := by
    rw [ha1_sq, hP_val]
    congr 1
    linear_combination -2 * d2 * (d1 + 1) * hsum
  have ha2_exact : a2 ^ 2 = 2 * d1 ^ 2 * (1 + d2) / (1 + d1) := by
    rw [ha2_sq, hP_val]
    congr 1
    linear_combination -2 * d1 * (d2 + 1) * hsum
  refine ⟨?_, ?_⟩
  · rw [twoFingerStationaryLeft_apply]
    have hsq : Real.sqrt (a1 ^ 2) = Real.sqrt (2 * d2 ^ 2 * (1 + d1) / (1 + d2)) :=
      congr_arg Real.sqrt ha1_exact
    rw [Real.sqrt_sq_eq_abs, abs_of_neg ha1.2] at hsq
    linarith
  · rw [twoFingerStationaryRight_apply]
    have hsq : Real.sqrt (a2 ^ 2) = Real.sqrt (2 * d1 ^ 2 * (1 + d2) / (1 + d1)) :=
      congr_arg Real.sqrt ha2_exact
    rw [Real.sqrt_sq_eq_abs, abs_of_pos ha2.1] at hsq
    exact hsq

/-- Symmetric equal-weight specialization `d1 = d2 = 1 / 2`: the upper-half-plane fixed points are
`∓√(1 / 2)` while the channel positions `(2 / π) arcsin ã_i⁰` and asymptotic vertical axes
`x_{1,2}` are `∓1 / 2` (the centerlines of the two half-channels `(-1, 0)` and `(0, 1)`). -/
theorem twoFingerStationary_symmetric :
    twoFingerStationaryLeft (1 / 2) (1 / 2) = -Real.sqrt (1 / 2) ∧
      twoFingerStationaryRight (1 / 2) (1 / 2) = Real.sqrt (1 / 2) ∧
      2 / π * Real.arcsin (twoFingerStationaryLeft (1 / 2) (1 / 2)) = -1 / 2 ∧
      2 / π * Real.arcsin (twoFingerStationaryRight (1 / 2) (1 / 2)) = 1 / 2 ∧
      twoFingerAsymptoticX1 (1 / 2) (1 / 2)
        (twoFingerStationaryLeft (1 / 2) (1 / 2)) (twoFingerStationaryRight (1 / 2) (1 / 2)) =
        -1 / 2 ∧
      twoFingerAsymptoticX2 (1 / 2) (1 / 2)
        (twoFingerStationaryLeft (1 / 2) (1 / 2)) (twoFingerStationaryRight (1 / 2) (1 / 2)) =
        1 / 2 := by
  have hL : twoFingerStationaryLeft (1 / 2) (1 / 2) = -Real.sqrt (1 / 2) := by
    rw [twoFingerStationaryLeft_apply]; norm_num
  have hR : twoFingerStationaryRight (1 / 2) (1 / 2) = Real.sqrt (1 / 2) := by
    rw [twoFingerStationaryRight_apply]; norm_num
  have hsqrt_eq : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have harcsinR : Real.arcsin (Real.sqrt (1 / 2)) = π / 4 := by
    rw [hsqrt_eq, ← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  have harcsinL : Real.arcsin (-Real.sqrt (1 / 2)) = -(π / 4) := by
    rw [Real.arcsin_neg, harcsinR]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hc : twoFingerZeroPoint (1 / 2) (1 / 2) (-Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) = 0 := by
    rw [twoFingerZeroPoint_apply]; ring
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ha1 : twoFingerAlpha1 (1 / 2) (1 / 2) (-Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) = 1 / 2 := by
    rw [twoFingerAlpha1_apply, hc]
    calc (1 + -Real.sqrt (1 / 2)) * (1 + Real.sqrt (1 / 2)) / (1 + 0)
        = 1 - Real.sqrt (1 / 2) ^ 2 := by ring
      _ = 1 / 2 := by linarith
  have ha2 : twoFingerAlpha2 (1 / 2) (1 / 2) (-Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) = 1 / 2 := by
    rw [twoFingerAlpha2_apply, hc]
    calc (1 - -Real.sqrt (1 / 2)) * (1 - Real.sqrt (1 / 2)) / (1 - 0)
        = 1 - Real.sqrt (1 / 2) ^ 2 := by ring
      _ = 1 / 2 := by linarith
  refine ⟨hL, hR, ?_, ?_, ?_, ?_⟩
  · rw [hL, harcsinL]; field_simp [hpi]; norm_num
  · rw [hR, harcsinR]; field_simp [hpi]; norm_num
  · rw [hL, hR, twoFingerAsymptoticX1_apply, twoFingerAlpha3_apply, ha1, ha2]; norm_num
  · rw [hL, hR, twoFingerAsymptoticX2_apply, twoFingerAlpha3_apply, ha1, ha2]; norm_num

/-- Counterexample to the printed tilde slip `\tilde{a}_{1,2}^0 = ∓ 1/2` at `preprint_pre.tex:200`
for `d₁ = d₂ = 1 / 2`: the true stationary UHP coordinates are `∓√(1 / 2)` (whereas `∓ 1 / 2`
are the channel coordinates), and `(ã₁, ã₂) = (-1 / 2, 1 / 2)` is not a stationary point of the
driving ODE (`\label{eq:h2}`–`\label{eq:h3}`). -/
theorem errata_twoFinger_tilde_half_counterexample :
    twoFingerStationaryLeft (1 / 2) (1 / 2) ≠ -(1 / 2) ∧
      twoFingerStationaryRight (1 / 2) (1 / 2) ≠ 1 / 2 ∧
      twoFingerDrivingField1 (1 / 2) (1 / 2) (-(1 / 2)) (1 / 2) ≠ 0 := by
  have hsym := twoFingerStationary_symmetric
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsym.1]
    intro hEq
    have hpos : Real.sqrt (1 / 2) = 1 / 2 := by linarith
    have h2 : Real.sqrt (1 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [hpos]
    linarith
  · rw [hsym.2.1]
    intro hEq
    have h2 : Real.sqrt (1 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [hEq]
    linarith
  · rw [twoFingerDrivingField1_apply]
    have hpi : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    intro hEq
    apply hpi
    linarith

/-- Jacobian matrix of the two-finger driving vector field
`(twoFingerDrivingField1 d1 d2, twoFingerDrivingField2 d1 d2)` with respect to `(ã₁, ã₂)`. -/
noncomputable def twoFingerDrivingJacobian (d1 d2 a1 a2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then
        -(π ^ 2 / 8) * (d1 + 2 * d2 * (2 * a1 * (a1 - a2) + (1 - a1 ^ 2)) / (a1 - a2) ^ 2)
      else
        -(π ^ 2 / 8) * (-2 * d2 * (1 - a1 ^ 2) / (a1 - a2) ^ 2)
    else
      if j = 0 then
        -(π ^ 2 / 8) * (-2 * d1 * (1 - a2 ^ 2) / (a2 - a1) ^ 2)
      else
        -(π ^ 2 / 8) * (d2 + 2 * d1 * (2 * a2 * (a2 - a1) + (1 - a2 ^ 2)) / (a2 - a1) ^ 2)

theorem twoFingerDrivingJacobian_apply (d1 d2 a1 a2 : ℝ) (i j : Fin 2) :
    twoFingerDrivingJacobian d1 d2 a1 a2 i j =
      if i = 0 then
        if j = 0 then
          -(π ^ 2 / 8) * (d1 + 2 * d2 * (2 * a1 * (a1 - a2) + (1 - a1 ^ 2)) / (a1 - a2) ^ 2)
        else
          -(π ^ 2 / 8) * (-2 * d2 * (1 - a1 ^ 2) / (a1 - a2) ^ 2)
      else
        if j = 0 then
          -(π ^ 2 / 8) * (-2 * d1 * (1 - a2 ^ 2) / (a2 - a1) ^ 2)
        else
          -(π ^ 2 / 8) * (d2 + 2 * d1 * (2 * a2 * (a2 - a1) + (1 - a2 ^ 2)) / (a2 - a1) ^ 2) := by
  rw [twoFingerDrivingJacobian, Matrix.of_apply]

@[simp]
theorem twoFingerDrivingJacobian_zero_zero (d1 d2 a1 a2 : ℝ) :
    twoFingerDrivingJacobian d1 d2 a1 a2 0 0 =
      -(π ^ 2 / 8) * (d1 + 2 * d2 * (2 * a1 * (a1 - a2) + (1 - a1 ^ 2)) / (a1 - a2) ^ 2) := by
  simp [twoFingerDrivingJacobian_apply]

@[simp]
theorem twoFingerDrivingJacobian_zero_one (d1 d2 a1 a2 : ℝ) :
    twoFingerDrivingJacobian d1 d2 a1 a2 0 1 =
      -(π ^ 2 / 8) * (-2 * d2 * (1 - a1 ^ 2) / (a1 - a2) ^ 2) := by
  simp [twoFingerDrivingJacobian_apply]

@[simp]
theorem twoFingerDrivingJacobian_one_zero (d1 d2 a1 a2 : ℝ) :
    twoFingerDrivingJacobian d1 d2 a1 a2 1 0 =
      -(π ^ 2 / 8) * (-2 * d1 * (1 - a2 ^ 2) / (a2 - a1) ^ 2) := by
  simp [twoFingerDrivingJacobian_apply]

@[simp]
theorem twoFingerDrivingJacobian_one_one (d1 d2 a1 a2 : ℝ) :
    twoFingerDrivingJacobian d1 d2 a1 a2 1 1 =
      -(π ^ 2 / 8) * (d2 + 2 * d1 * (2 * a2 * (a2 - a1) + (1 - a2 ^ 2)) / (a2 - a1) ^ 2) := by
  simp [twoFingerDrivingJacobian_apply]

/-- Total Fréchet derivative of the two-finger driving vector field
`x ↦ ![twoFingerDrivingField1 d1 d2 (x 0) (x 1), twoFingerDrivingField2 d1 d2 (x 0) (x 1)]`
at any point `(a1, a2)` with `a1 ≠ a2`, showing that it equals the linear map of
`twoFingerDrivingJacobian d1 d2 a1 a2`. -/
theorem hasFDerivAt_twoFingerDrivingFields {d1 d2 a1 a2 : ℝ} (hne : a1 ≠ a2) :
    HasFDerivAt
      (fun x : Fin 2 → ℝ ↦
        ![twoFingerDrivingField1 d1 d2 (x 0) (x 1),
          twoFingerDrivingField2 d1 d2 (x 0) (x 1)])
      (Matrix.toLin' (twoFingerDrivingJacobian d1 d2 a1 a2)).toContinuousLinearMap
      ![a1, a2] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 ![a1, a2] := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 ![a1, a2] := p1.hasFDerivAt
  have h12 : a1 - a2 ≠ 0 := sub_ne_zero.mpr hne
  have h21 : a2 - a1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdiff12 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 - x 1) (p0 - p1) ![a1, a2] :=
    hp0.fun_sub hp1
  have hdiff21 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 - x 0) (p1 - p0) ![a1, a2] :=
    hp1.fun_sub hp0
  have hnum1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ 1 - x 0 ^ 2)
      (-((2 * a1) • p0)) ![a1, a2] := by
    have hsq := hp0.pow 2
    simpa [pow_one, mul_comm, smul_smul] using
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) ![a1, a2]).fun_sub hsq
  have hnum2 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ 1 - x 1 ^ 2)
      (-((2 * a2) • p1)) ![a1, a2] := by
    have hsq := hp1.pow 2
    simpa [pow_one, mul_comm, smul_smul] using
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) ![a1, a2]).fun_sub hsq
  have hinv12 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 0 - x 1)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((a1 - a2) ^ 2)⁻¹)).comp (p0 - p1)) ![a1, a2] :=
    (hasFDerivAt_inv (x := a1 - a2) h12).comp ![a1, a2] hdiff12
  have hinv21 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 1 - x 0)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((a2 - a1) ^ 2)⁻¹)).comp (p1 - p0)) ![a1, a2] :=
    (hasFDerivAt_inv (x := a2 - a1) h21).comp ![a1, a2] hdiff21
  have hq1 := (hnum1.fun_mul hinv12).const_mul (2 * d2)
  have hq2 := (hnum2.fun_mul hinv21).const_mul (2 * d1)
  have hf1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ twoFingerDrivingField1 d1 d2 (x 0) (x 1))
      ((twoFingerDrivingJacobian d1 d2 a1 a2 0 0) • p0 +
        (twoFingerDrivingJacobian d1 d2 a1 a2 0 1) • p1) ![a1, a2] := by
    have hraw := ((hp0.const_mul d1).fun_sub hq1).const_mul (-(π ^ 2 / 8))
    convert hraw using 1
    · ext x; simp [twoFingerDrivingField1_apply, div_eq_mul_inv]; ring
    · ext v
      simp only [add_apply, smul_apply, sub_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.proj_apply, p0, p1, twoFingerDrivingJacobian_zero_zero,
        twoFingerDrivingJacobian_zero_one, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [h12]
      ring
  have hf2 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ twoFingerDrivingField2 d1 d2 (x 0) (x 1))
      ((twoFingerDrivingJacobian d1 d2 a1 a2 1 0) • p0 +
        (twoFingerDrivingJacobian d1 d2 a1 a2 1 1) • p1) ![a1, a2] := by
    have hraw := ((hp1.const_mul d2).fun_sub hq2).const_mul (-(π ^ 2 / 8))
    convert hraw using 1
    · ext x; simp [twoFingerDrivingField2_apply, div_eq_mul_inv]; ring
    · ext v
      simp only [add_apply, smul_apply, sub_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.proj_apply, p0, p1, twoFingerDrivingJacobian_one_zero,
        twoFingerDrivingJacobian_one_one, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [h21]
      ring
  have hpi : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then twoFingerDrivingField1 d1 d2 (x 0) (x 1)
        else twoFingerDrivingField2 d1 d2 (x 0) (x 1))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        (twoFingerDrivingJacobian d1 d2 a1 a2 i 0) • p0 +
          (twoFingerDrivingJacobian d1 d2 a1 a2 i 1) • p1)
      ![a1, a2] := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf1
    · simpa using hf2
  convert hpi using 1
  · ext x i
    fin_cases i <;> rfl
  · ext v i
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p0, p1]

/-- Componentwise partial derivatives of `twoFingerDrivingField1` and `twoFingerDrivingField2`
at `(a1, a2)` with `a1 ≠ a2`, matching the entries of `twoFingerDrivingJacobian d1 d2 a1 a2`. -/
theorem hasDerivAt_twoFingerDrivingFields {d1 d2 a1 a2 : ℝ} (hne : a1 ≠ a2) :
    HasDerivAt (fun x1 ↦ twoFingerDrivingField1 d1 d2 x1 a2)
        (twoFingerDrivingJacobian d1 d2 a1 a2 0 0) a1 ∧
      HasDerivAt (fun x2 ↦ twoFingerDrivingField1 d1 d2 a1 x2)
        (twoFingerDrivingJacobian d1 d2 a1 a2 0 1) a2 ∧
      HasDerivAt (fun x1 ↦ twoFingerDrivingField2 d1 d2 x1 a2)
        (twoFingerDrivingJacobian d1 d2 a1 a2 1 0) a1 ∧
      HasDerivAt (fun x2 ↦ twoFingerDrivingField2 d1 d2 a1 x2)
        (twoFingerDrivingJacobian d1 d2 a1 a2 1 1) a2 := by
  have hF := hasFDerivAt_twoFingerDrivingFields (d1 := d1) (d2 := d2) hne
  have hslice1 : HasDerivAt (fun t : ℝ ↦ ![t, a2]) ![1, 0] a1 := by
    have hp : HasDerivAt (fun t : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then t else a2)
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) a1 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · convert hasDerivAt_id a1 <;> rfl
      · convert hasDerivAt_const a1 a2 <;> rfl
    convert hp using 1
    · ext t i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
  have hslice2 : HasDerivAt (fun t : ℝ ↦ ![a1, t]) ![0, 1] a2 := by
    have hp : HasDerivAt (fun t : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then a1 else t)
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) a2 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · convert hasDerivAt_const a2 a1 <;> rfl
      · convert hasDerivAt_id a2 <;> rfl
    convert hp using 1
    · ext t i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
  have hc1 := hF.comp_hasDerivAt a1 hslice1
  have hc2 := hF.comp_hasDerivAt a2 hslice2
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      |>.comp_hasDerivAt a1 hc1 using 1
    · ext t; rfl
    · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      |>.comp_hasDerivAt a2 hc2 using 1
    · ext t; rfl
    · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      |>.comp_hasDerivAt a1 hc1 using 1
    · ext t; rfl
    · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      |>.comp_hasDerivAt a2 hc2 using 1
    · ext t; rfl
    · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Linear stability of the stationary fixed point: the Jacobian at `(ã₁⁰, ã₂⁰)` has strictly
negative trace (and negative diagonal entries, positive off-diagonal entries). -/
theorem twoFingerDrivingJacobian_trace_neg {d1 d2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1) :
    let a1 := twoFingerStationaryLeft d1 d2
    let a2 := twoFingerStationaryRight d1 d2
    let J := twoFingerDrivingJacobian d1 d2 a1 a2
    J 0 0 < 0 ∧ J 1 1 < 0 ∧ 0 < J 0 1 ∧ 0 < J 1 0 ∧ Matrix.trace J < 0 := by
  intro a1 a2 J
  have hb := twoFingerStationary_bounds hd1 hd2 hsum
  have hfp := twoFingerStationary_isFixedPoint hd1 hd2 hsum
  have hpi : -(π ^ 2 / 8) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hdiff1 : a1 - a2 ≠ 0 := by linarith [hb.2.1, hb.2.2.1]
  have hdiff2 : a2 - a1 ≠ 0 := by linarith [hb.2.1, hb.2.2.1]
  rw [twoFingerDrivingField1_apply, twoFingerDrivingField2_apply] at hfp
  have heq1 : 2 * d2 * (1 - a1 ^ 2) = d1 * a1 * (a1 - a2) := by
    have h0 : d1 * a1 - 2 * d2 * (1 - a1 ^ 2) / (a1 - a2) = 0 :=
      (mul_eq_zero.mp hfp.1).resolve_left hpi
    exact (div_eq_iff hdiff1).mp (by linarith)
  have heq2 : 2 * d1 * (1 - a2 ^ 2) = d2 * a2 * (a2 - a1) := by
    have h0 : d2 * a2 - 2 * d1 * (1 - a2 ^ 2) / (a2 - a1) = 0 :=
      (mul_eq_zero.mp hfp.2).resolve_left hpi
    exact (div_eq_iff hdiff2).mp (by linarith)
  have hJ00 : J 0 0 =
      -(π ^ 2 / 8) * ((a1 - a2) * ((2 * d1 + 4 * d2) * a1 - d1 * a2) / (a1 - a2) ^ 2) := by
    dsimp [J]
    rw [twoFingerDrivingJacobian_zero_zero]
    congr 1
    field_simp [hdiff1]
    linear_combination heq1
  have hJ11 : J 1 1 =
      -(π ^ 2 / 8) * ((a2 - a1) * ((2 * d2 + 4 * d1) * a2 - d2 * a1) / (a2 - a1) ^ 2) := by
    dsimp [J]
    rw [twoFingerDrivingJacobian_one_one]
    congr 1
    field_simp [hdiff2]
    linear_combination heq2
  have hJ01 : J 0 1 = (π ^ 2 / 8) * (d1 * a1 * (a1 - a2) / (a1 - a2) ^ 2) := by
    dsimp [J]
    rw [twoFingerDrivingJacobian_zero_one]
    have h1 : 2 * d2 * (1 - a1 ^ 2) = d1 * a1 * (a1 - a2) := heq1
    calc -(π ^ 2 / 8) * (-2 * d2 * (1 - a1 ^ 2) / (a1 - a2) ^ 2)
        = (π ^ 2 / 8) * ((2 * d2 * (1 - a1 ^ 2)) / (a1 - a2) ^ 2) := by ring
      _ = (π ^ 2 / 8) * (d1 * a1 * (a1 - a2) / (a1 - a2) ^ 2) := by rw [h1]
  have hJ10 : J 1 0 = (π ^ 2 / 8) * (d2 * a2 * (a2 - a1) / (a2 - a1) ^ 2) := by
    dsimp [J]
    rw [twoFingerDrivingJacobian_one_zero]
    have h2 : 2 * d1 * (1 - a2 ^ 2) = d2 * a2 * (a2 - a1) := heq2
    calc -(π ^ 2 / 8) * (-2 * d1 * (1 - a2 ^ 2) / (a2 - a1) ^ 2)
        = (π ^ 2 / 8) * ((2 * d1 * (1 - a2 ^ 2)) / (a2 - a1) ^ 2) := by ring
      _ = (π ^ 2 / 8) * (d2 * a2 * (a2 - a1) / (a2 - a1) ^ 2) := by rw [h2]
  have h00_neg : J 0 0 < 0 := by
    rw [hJ00]
    have hnum : 0 < (a1 - a2) * ((2 * d1 + 4 * d2) * a1 - d1 * a2) :=
      mul_pos_of_neg_of_neg (by linarith [hb.2.1, hb.2.2.1])
        (by nlinarith [hb.2.1, hb.2.2.1])
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
      (div_pos hnum (sq_pos_of_ne_zero hdiff1))
  have h11_neg : J 1 1 < 0 := by
    rw [hJ11]
    have hnum : 0 < (a2 - a1) * ((2 * d2 + 4 * d1) * a2 - d2 * a1) :=
      mul_pos (by linarith [hb.2.1, hb.2.2.1]) (by nlinarith [hb.2.1, hb.2.2.1])
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
      (div_pos hnum (sq_pos_of_ne_zero hdiff2))
  have h01_pos : 0 < J 0 1 := by
    rw [hJ01]
    have hnum : 0 < d1 * a1 * (a1 - a2) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hd1 hb.2.1) (by linarith [hb.2.1, hb.2.2.1])
    exact mul_pos (by positivity) (div_pos hnum (sq_pos_of_ne_zero hdiff1))
  have h10_pos : 0 < J 1 0 := by
    rw [hJ10]
    have hnum : 0 < d2 * a2 * (a2 - a1) :=
      mul_pos (mul_pos hd2 hb.2.2.1) (by linarith [hb.2.1, hb.2.2.1])
    exact mul_pos (by positivity) (div_pos hnum (sq_pos_of_ne_zero hdiff2))
  have htr : Matrix.trace J = J 0 0 + J 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  exact ⟨h00_neg, h11_neg, h01_pos, h10_pos, by linarith⟩

/-- Linear stability of the stationary fixed point: the Jacobian at `(ã₁⁰, ã₂⁰)` has strictly
positive determinant (together with `Matrix.trace J < 0`, guaranteeing eigenvalues with strictly
negative real parts). -/
theorem twoFingerDrivingJacobian_det_pos {d1 d2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1) :
    0 < Matrix.det (twoFingerDrivingJacobian d1 d2
      (twoFingerStationaryLeft d1 d2) (twoFingerStationaryRight d1 d2)) := by
  have hb := twoFingerStationary_bounds hd1 hd2 hsum
  have hfp := twoFingerStationary_isFixedPoint hd1 hd2 hsum
  have hsp := twoFingerStationary_sq_and_prod hd1 hd2
  set a1 := twoFingerStationaryLeft d1 d2
  set a2 := twoFingerStationaryRight d1 d2
  have hpi : -(π ^ 2 / 8) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hdiff : a1 - a2 ≠ 0 := by linarith [hb.2.1, hb.2.2.1]
  have h1d1 : 1 + d1 ≠ 0 := by linarith
  have h1d2 : 1 + d2 ≠ 0 := by linarith
  rw [twoFingerDrivingField1_apply, twoFingerDrivingField2_apply] at hfp
  have heq1 : 2 * d2 * (1 - a1 ^ 2) = d1 * a1 * (a1 - a2) := by
    have h0 : d1 * a1 - 2 * d2 * (1 - a1 ^ 2) / (a1 - a2) = 0 :=
      (mul_eq_zero.mp hfp.1).resolve_left hpi
    exact (div_eq_iff hdiff).mp (by linarith)
  have heq2 : 2 * d1 * (1 - a2 ^ 2) = d2 * a2 * (a2 - a1) := by
    have h0 : d2 * a2 - 2 * d1 * (1 - a2 ^ 2) / (a2 - a1) = 0 :=
      (mul_eq_zero.mp hfp.2).resolve_left hpi
    exact (div_eq_iff (by linarith)).mp (by linarith)
  have hdet_eq :
      Matrix.det (twoFingerDrivingJacobian d1 d2 a1 a2) =
        ((π ^ 2 / 8) ^ 2 / (a1 - a2) ^ 2) *
          (8 * d1 * d2 * (1 + d1) * (1 + d2) + 4 * d2 ^ 3 * (1 + d1) +
            4 * d1 ^ 3 * (1 + d2)) := by
    rw [Matrix.det_fin_two, twoFingerDrivingJacobian_zero_zero,
      twoFingerDrivingJacobian_one_one, twoFingerDrivingJacobian_zero_one,
      twoFingerDrivingJacobian_one_zero]
    have hsq_diff : (a2 - a1) ^ 2 = (a1 - a2) ^ 2 := by ring
    rw [hsq_diff]
    have hpoly :
        (d1 * (a1 - a2) ^ 2 + 2 * d2 * (2 * a1 * (a1 - a2) + (1 - a1 ^ 2))) *
            (d2 * (a1 - a2) ^ 2 + 2 * d1 * (2 * a2 * (a2 - a1) + (1 - a2 ^ 2))) -
          (-2 * d2 * (1 - a1 ^ 2)) * (-2 * d1 * (1 - a2 ^ 2)) =
        (a1 - a2) ^ 2 *
          (8 * d1 * d2 * (1 + d1) * (1 + d2) + 4 * d2 ^ 3 * (1 + d1) +
            4 * d1 ^ 3 * (1 + d2)) := by
      have ha1_sub : (1 + d2) * a1 ^ 2 = 2 * d2 ^ 2 * (1 + d1) := by
        rw [hsp.1]; field_simp [h1d2]
      have ha2_sub : (1 + d1) * a2 ^ 2 = 2 * d1 ^ 2 * (1 + d2) := by
        rw [hsp.2.1]; field_simp [h1d1]
      have hsub12 :
          (d1 * (a1 - a2) ^ 2 + 2 * d2 * (2 * a1 * (a1 - a2) + (1 - a1 ^ 2))) *
              (d2 * (a1 - a2) ^ 2 + 2 * d1 * (2 * a2 * (a2 - a1) + (1 - a2 ^ 2))) -
            (-2 * d2 * (1 - a1 ^ 2)) * (-2 * d1 * (1 - a2 ^ 2)) =
          (d1 * (a1 - a2) ^ 2 + 2 * d2 * (2 * a1 * (a1 - a2)) + d1 * a1 * (a1 - a2)) *
              (d2 * (a1 - a2) ^ 2 + 2 * d1 * (2 * a2 * (a2 - a1)) + d2 * a2 * (a2 - a1)) -
            -(d1 * a1 * (a1 - a2)) * -(d2 * a2 * (a2 - a1)) := by
        linear_combination
          (d2 * (a1 - a2) ^ 2 + 4 * d1 * a2 * (a2 - a1)) * heq1 +
          (d1 * (a1 - a2) ^ 2 + 4 * d2 * a1 * (a1 - a2)) * heq2
      rw [hsub12]
      have hfac :
          (d1 * (a1 - a2) ^ 2 + 2 * d2 * (2 * a1 * (a1 - a2)) + d1 * a1 * (a1 - a2)) *
              (d2 * (a1 - a2) ^ 2 + 2 * d1 * (2 * a2 * (a2 - a1)) + d2 * a2 * (a2 - a1)) -
            -(d1 * a1 * (a1 - a2)) * -(d2 * a2 * (a2 - a1)) =
          (a1 - a2) ^ 2 *
            ((2 * d1 + 4 * d2) * d2 * a1 ^ 2 + (2 * d2 + 4 * d1) * d1 * a2 ^ 2 -
              (8 * d1 ^ 2 + 20 * d1 * d2 + 8 * d2 ^ 2) * (a1 * a2)) := by
        ring
      rw [hfac, hsp.2.2]
      congr 1
      linear_combination 2 * d2 * ha1_sub + 2 * d1 * ha2_sub +
        2 * d2 * a1 ^ 2 * hsum + 2 * d1 * a2 ^ 2 * hsum +
        8 * d1 * d2 * (2 * (d1 + d2) + 1) * hsum
    calc -(π ^ 2 / 8) * (d1 + 2 * d2 * (2 * a1 * (a1 - a2) + (1 - a1 ^ 2)) / (a1 - a2) ^ 2) *
            (-(π ^ 2 / 8) *
              (d2 + 2 * d1 * (2 * a2 * (a2 - a1) + (1 - a2 ^ 2)) / (a1 - a2) ^ 2)) -
          -(π ^ 2 / 8) * (-2 * d2 * (1 - a1 ^ 2) / (a1 - a2) ^ 2) *
            (-(π ^ 2 / 8) * (-2 * d1 * (1 - a2 ^ 2) / (a1 - a2) ^ 2))
        = ((π ^ 2 / 8) ^ 2 / (a1 - a2) ^ 4) *
            ((d1 * (a1 - a2) ^ 2 + 2 * d2 * (2 * a1 * (a1 - a2) + (1 - a1 ^ 2))) *
              (d2 * (a1 - a2) ^ 2 + 2 * d1 * (2 * a2 * (a2 - a1) + (1 - a2 ^ 2))) -
              (-2 * d2 * (1 - a1 ^ 2)) * (-2 * d1 * (1 - a2 ^ 2))) := by
          field_simp [hdiff]
      _ = ((π ^ 2 / 8) ^ 2 / (a1 - a2) ^ 4) *
            ((a1 - a2) ^ 2 *
              (8 * d1 * d2 * (1 + d1) * (1 + d2) + 4 * d2 ^ 3 * (1 + d1) +
                4 * d1 ^ 3 * (1 + d2))) := by
          rw [hpoly]
      _ = ((π ^ 2 / 8) ^ 2 / (a1 - a2) ^ 2) *
            (8 * d1 * d2 * (1 + d1) * (1 + d2) + 4 * d2 ^ 3 * (1 + d1) +
              4 * d1 ^ 3 * (1 + d2)) := by
          field_simp [hdiff]
  rw [hdet_eq]
  have hpos1 : 0 < (π ^ 2 / 8) ^ 2 / (a1 - a2) ^ 2 :=
    div_pos (by positivity) (sq_pos_of_ne_zero hdiff)
  have hpos2 :
      0 < 8 * d1 * d2 * (1 + d1) * (1 + d2) + 4 * d2 ^ 3 * (1 + d1) +
        4 * d1 ^ 3 * (1 + d2) := by
    positivity
  exact mul_pos hpos1 hpos2

/-! ### Section 2: Rational Two-Finger Loewner Field and Partial Fractions -/

/-- When `d1 + d2 = 1`, the two-finger multifinger Loewner vector field simplifies to the
rational form `twoFingerLoewnerField d1 d2 a1 a2 w`. -/
theorem tripolarUHPMultiFingerField_two_eq_twoFingerLoewnerField {d1 d2 a1 a2 : ℝ}
    (hsum : d1 + d2 = 1) {w : ℂ} (hw1 : w ≠ (a1 : ℂ)) (hw2 : w ≠ (a2 : ℂ)) :
    tripolarUHPMultiFingerField ![d1, d2] ![a1, a2] w =
      twoFingerLoewnerField d1 d2 a1 a2 w := by
  rw [tripolarUHPMultiFingerField_apply, twoFingerLoewnerField_apply, twoFingerZeroPoint_apply]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ofReal_add, ofReal_mul]
  have h1 : w - (a1 : ℂ) ≠ 0 := sub_ne_zero.mpr hw1
  have h2 : w - (a2 : ℂ) ≠ 0 := sub_ne_zero.mpr hw2
  have hsumC : (d1 : ℂ) + (d2 : ℂ) = 1 := by exact_mod_cast hsum
  field_simp [h1, h2]
  linear_combination (1 - w ^ 2) * w * hsumC

/-- For `d1, d2 > 0` with `d1 + d2 = 1` and `a1 < a2`, the critical zero `c = d1 * a2 + d2 * a1`
lies strictly between `a1` and `a2`. -/
theorem twoFingerZeroPoint_mem_Ioo {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1) (ha : a1 < a2) :
    a1 < twoFingerZeroPoint d1 d2 a1 a2 ∧ twoFingerZeroPoint d1 d2 a1 a2 < a2 := by
  rw [twoFingerZeroPoint_apply]
  refine ⟨?_, ?_⟩
  · have h1 : d1 * a2 + d2 * a1 - a1 = d1 * (a2 - a1) := by linear_combination a1 * hsum
    have : 0 < d1 * (a2 - a1) := mul_pos hd1 (sub_pos.mpr ha)
    linarith
  · have h2 : a2 - (d1 * a2 + d2 * a1) = d2 * (a2 - a1) := by linear_combination -a2 * hsum
    have : 0 < d2 * (a2 - a1) := mul_pos hd2 (sub_pos.mpr ha)
    linarith

/-- Closed-form expression `α₃ = 2 d₁ d₂ (ã₂ - ã₁)² / (1 - c²)` for the third partial-fraction
exponent when `d1 + d2 = 1`. -/
theorem twoFingerAlpha3_eq_ratio {d1 d2 a1 a2 : ℝ} (hsum : d1 + d2 = 1)
    (hc_lo : -1 < twoFingerZeroPoint d1 d2 a1 a2)
    (hc_hi : twoFingerZeroPoint d1 d2 a1 a2 < 1) :
    twoFingerAlpha3 d1 d2 a1 a2 =
      2 * d1 * d2 * (a2 - a1) ^ 2 / (1 - twoFingerZeroPoint d1 d2 a1 a2 ^ 2) := by
  set c := twoFingerZeroPoint d1 d2 a1 a2
  have h1pc : 1 + c ≠ 0 := by linarith
  have h1mc : 1 - c ≠ 0 := by linarith
  rw [twoFingerAlpha3_apply, twoFingerAlpha1_apply, twoFingerAlpha2_apply]
  change 2 - (1 + a1) * (1 + a2) / (1 + c) - (1 - a1) * (1 - a2) / (1 - c) =
    2 * d1 * d2 * (a2 - a1) ^ 2 / (1 - c ^ 2)
  have hc_def : c = d1 * a2 + d2 * a1 := twoFingerZeroPoint_apply d1 d2 a1 a2
  rw [show 1 - c ^ 2 = (1 + c) * (1 - c) by ring]
  field_simp [h1pc, h1mc]
  linear_combination 2 * (a1 * a2 - d1 * a2 ^ 2 - d2 * a1 ^ 2) * hsum +
    2 * (a1 + a2 - c - d1 * a2 - d2 * a1) * hc_def

/-- Positivity of all three partial-fraction exponents `α₁, α₂, α₃ > 0` for
`-1 < a1 < a2 < 1` and `d1, d2 > 0` with `d1 + d2 = 1`. -/
theorem twoFingerAlpha_pos {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1)
    (ha1 : -1 < a1) (ha : a1 < a2) (ha2 : a2 < 1) :
    0 < twoFingerAlpha1 d1 d2 a1 a2 ∧ 0 < twoFingerAlpha2 d1 d2 a1 a2 ∧
      0 < twoFingerAlpha3 d1 d2 a1 a2 := by
  have hc := twoFingerZeroPoint_mem_Ioo hd1 hd2 hsum ha
  have hc_lo : -1 < twoFingerZeroPoint d1 d2 a1 a2 := lt_trans ha1 hc.1
  have hc_hi : twoFingerZeroPoint d1 d2 a1 a2 < 1 := lt_trans hc.2 ha2
  refine ⟨?_, ?_, ?_⟩
  · rw [twoFingerAlpha1_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · rw [twoFingerAlpha2_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · rw [twoFingerAlpha3_eq_ratio hsum hc_lo hc_hi]
    have hden : 0 < 1 - twoFingerZeroPoint d1 d2 a1 a2 ^ 2 := by nlinarith
    exact div_pos (mul_pos (by positivity) (sq_pos_of_pos (sub_pos.mpr ha))) hden

/-- Partial-fraction identity for the reciprocal of the rational two-finger Loewner field. -/
theorem twoFingerAlpha_partial_fractions {d1 d2 a1 a2 : ℝ}
    (hc_lo : -1 < twoFingerZeroPoint d1 d2 a1 a2)
    (hc_hi : twoFingerZeroPoint d1 d2 a1 a2 < 1)
    {w : ℂ} (hwm1 : w ≠ -1) (hwp1 : w ≠ 1)
    (hwc : w ≠ (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) :
    (twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (w + 1) +
        (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) / (w - 1) +
        (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) / (w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) =
      2 * ((w - (a1 : ℂ)) * (w - (a2 : ℂ))) /
        ((w ^ 2 - 1) * (w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) := by
  set c := twoFingerZeroPoint d1 d2 a1 a2
  have hc_eq : twoFingerZeroPoint d1 d2 a1 a2 = c := rfl
  have h1pc : (1 + (c : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + c ≠ 0 by linarith)
  have h1mc : (1 - (c : ℂ)) ≠ 0 := by exact_mod_cast (show 1 - c ≠ 0 by linarith)
  have hwp : w + 1 ≠ 0 := by
    intro h0; apply hwm1; linear_combination h0
  have hwm : w - 1 ≠ 0 := sub_ne_zero.mpr hwp1
  have hwc' : w - (c : ℂ) ≠ 0 := sub_ne_zero.mpr hwc
  rw [twoFingerAlpha3_apply, twoFingerAlpha1_apply, twoFingerAlpha2_apply, hc_eq,
    show w ^ 2 - 1 = (w + 1) * (w - 1) by ring]
  simp only [ofReal_sub, ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_one]
  field_simp [h1pc, h1mc, hwp, hwm, hwc']
  ring

/-! ### Section 3: Exact Implicit Integral of Motion -/

private lemma upperHalfPlane_ratio_mem_slitPlane {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (r : ℝ) :
    (w - (r : ℂ)) / (z - (r : ℂ)) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : ((w - (r : ℂ)) / (z - (r : ℂ))).im = 0
  · left
    set u := (w - (r : ℂ)) / (z - (r : ℂ))
    have hzr_ne : z - (r : ℂ) ≠ 0 := by
      intro h0
      have : (z - (r : ℂ)).im = 0 := by rw [h0, zero_im]
      simp at this
      linarith
    have hu_eq : w - (r : ℂ) = u * (z - (r : ℂ)) := (div_eq_iff hzr_ne).mp rfl
    have him_w : w.im = u.re * z.im := by
      have h := congr_arg im hu_eq
      simpa only [sub_im, ofReal_im, sub_zero, mul_im, him, zero_mul, add_zero] using h
    by_contra hle
    push Not at hle
    have : u.re * z.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hz)
    linarith
  · exact Or.inr him

private lemma hasDerivAt_ratio_cpow {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (r α : ℝ) :
    HasDerivAt (fun ζ : ℂ ↦ ((ζ - (r : ℂ)) / (z - (r : ℂ))) ^ (α : ℂ))
      (((w - (r : ℂ)) / (z - (r : ℂ))) ^ (α : ℂ) * ((α : ℂ) / (w - (r : ℂ)))) w := by
  have hslit : (w - (r : ℂ)) / (z - (r : ℂ)) ∈ slitPlane :=
    upperHalfPlane_ratio_mem_slitPlane hz hw r
  have hne : (w - (r : ℂ)) / (z - (r : ℂ)) ≠ 0 := slitPlane_ne_zero hslit
  have hwr_ne : w - (r : ℂ) ≠ 0 := by
    intro h0
    have : (w - (r : ℂ)).im = 0 := by rw [h0, zero_im]
    simp at this
    linarith
  have hzr_ne : z - (r : ℂ) ≠ 0 := by
    intro h0
    have : (z - (r : ℂ)).im = 0 := by rw [h0, zero_im]
    simp at this
    linarith
  have hd_inner : HasDerivAt (fun ζ : ℂ ↦ (ζ - (r : ℂ)) / (z - (r : ℂ)))
      (1 / (z - (r : ℂ))) w := by
    have hsub : HasDerivAt (fun ζ : ℂ ↦ ζ - (r : ℂ)) 1 w :=
      (hasDerivAt_id w).sub_const (r : ℂ)
    exact hsub.div_const (z - (r : ℂ))
  have hd_pow := hd_inner.cpow_const (c := (α : ℂ)) hslit
  convert hd_pow using 1
  rw [cpow_sub _ _ hne, cpow_one]
  field_simp [hne, hwr_ne, hzr_ne]

/-- Complex derivative of `twoFingerImplicitLHS d1 d2 a1 a2 z` with respect to `w` in the upper
half-plane. -/
theorem hasDerivAt_twoFingerImplicitLHS {d1 d2 a1 a2 : ℝ} {z w : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (twoFingerImplicitLHS d1 d2 a1 a2 z)
      (twoFingerImplicitLHS d1 d2 a1 a2 z w *
        ((twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (w + 1) +
          (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) / (w - 1) +
          (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) / (w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))))
      w := by
  change 0 < z.im at hz
  change 0 < w.im at hw
  have hd1 := hasDerivAt_ratio_cpow hz hw (-1) (twoFingerAlpha1 d1 d2 a1 a2)
  have hd2 := hasDerivAt_ratio_cpow hz hw 1 (twoFingerAlpha2 d1 d2 a1 a2)
  have hd3 := hasDerivAt_ratio_cpow hz hw
    (twoFingerZeroPoint d1 d2 a1 a2) (twoFingerAlpha3 d1 d2 a1 a2)
  have hd1' : HasDerivAt (fun ζ : ℂ ↦ ((ζ + 1) / (z + 1)) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ))
      (((w + 1) / (z + 1)) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ) *
        ((twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (w + 1))) w := by
    have hfun : (fun ζ : ℂ ↦ ((ζ - ((-1 : ℝ) : ℂ)) / (z - ((-1 : ℝ) : ℂ))) ^
        (twoFingerAlpha1 d1 d2 a1 a2 : ℂ)) =
        (fun ζ : ℂ ↦ ((ζ + 1) / (z + 1)) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ)) := by
      ext ζ; push_cast; congr 1; ring
    have hval :
        ((w - ((-1 : ℝ) : ℂ)) / (z - ((-1 : ℝ) : ℂ))) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ) *
          ((twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (w - ((-1 : ℝ) : ℂ))) =
        ((w + 1) / (z + 1)) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ) *
          ((twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (w + 1)) := by
      push_cast; congr 1
      · congr 1; ring
      · congr 1; ring
    rwa [hfun, hval] at hd1
  have hd2' : HasDerivAt (fun ζ : ℂ ↦ ((ζ - 1) / (z - 1)) ^ (twoFingerAlpha2 d1 d2 a1 a2 : ℂ))
      (((w - 1) / (z - 1)) ^ (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) *
        ((twoFingerAlpha2 d1 d2 a1 a2 : ℂ) / (w - 1))) w := by
    push_cast at hd2
    exact hd2
  have hd3' : HasDerivAt
      (fun ζ : ℂ ↦ ((ζ - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
        (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) ^ (twoFingerAlpha3 d1 d2 a1 a2 : ℂ))
      (((w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
        (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) ^ (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) *
        ((twoFingerAlpha3 d1 d2 a1 a2 : ℂ) / (w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)))) w :=
    hd3
  have hd123 := (hd1'.mul hd2').mul hd3'
  have hfun :
      (((fun ζ : ℂ ↦ ((ζ + 1) / (z + 1)) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ)) *
          fun ζ : ℂ ↦ ((ζ - 1) / (z - 1)) ^ (twoFingerAlpha2 d1 d2 a1 a2 : ℂ)) *
        fun ζ : ℂ ↦
          ((ζ - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
            (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) ^ (twoFingerAlpha3 d1 d2 a1 a2 : ℂ)) =
      twoFingerImplicitLHS d1 d2 a1 a2 z := by
    ext ζ
    simp only [Pi.mul_apply, twoFingerImplicitLHS_apply]
  rw [hfun] at hd123
  convert hd123 using 1
  simp only [twoFingerImplicitLHS_apply, Pi.mul_apply]
  ring

/-- Along any differentiable trajectory `g : ℝ → ℂ` in the upper half-plane solving the two-finger
Loewner ODE `g'(t) = twoFingerLoewnerField d1 d2 a1 a2 (g t)`, the product
`twoFingerImplicitLHS d1 d2 a1 a2 z (g t) * exp((π² / 2) t)` has zero derivative. -/
theorem hasDerivAt_twoFingerImplicitLHS_mul_exp {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1)
    (ha1 : -1 < a1) (ha : a1 < a2) (ha2 : a2 < 1)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℝ → ℂ} {t : ℝ} (hgt : g t ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hg : HasDerivAt g (twoFingerLoewnerField d1 d2 a1 a2 (g t)) t) :
    HasDerivAt
      (fun s : ℝ ↦ twoFingerImplicitLHS d1 d2 a1 a2 z (g s) *
        exp ((π ^ 2 / 2 : ℂ) * (s : ℂ)))
      0 t := by
  have hc := twoFingerZeroPoint_mem_Ioo hd1 hd2 hsum ha
  have hc_lo : -1 < twoFingerZeroPoint d1 d2 a1 a2 := lt_trans ha1 hc.1
  have hc_hi : twoFingerZeroPoint d1 d2 a1 a2 < 1 := lt_trans hc.2 ha2
  have him_gt : 0 < (g t).im := hgt
  have h_not_real : ∀ r : ℝ, g t ≠ (r : ℂ) := by
    intro r h0
    have : (g t).im = 0 := by rw [h0, ofReal_im]
    linarith
  have hwm1 : g t ≠ -1 := by exact_mod_cast h_not_real (-1)
  have hwp1 : g t ≠ 1 := by exact_mod_cast h_not_real 1
  have hwc : g t ≠ (twoFingerZeroPoint d1 d2 a1 a2 : ℂ) :=
    h_not_real (twoFingerZeroPoint d1 d2 a1 a2)
  have hwa1 : g t ≠ (a1 : ℂ) := h_not_real a1
  have hwa2 : g t ≠ (a2 : ℂ) := h_not_real a2
  have hcomp := (hasDerivAt_twoFingerImplicitLHS (d1 := d1) (d2 := d2) (a1 := a1) (a2 := a2)
    hz hgt).comp t hg
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ (π ^ 2 / 2 : ℂ) * (s : ℂ)) (π ^ 2 / 2 : ℂ) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (π ^ 2 / 2 : ℂ)
  have hexp := hexp_arg.cexp
  have hmul : HasDerivAt
      (fun s : ℝ ↦ twoFingerImplicitLHS d1 d2 a1 a2 z (g s) *
        exp ((π ^ 2 / 2 : ℂ) * (s : ℂ)))
      (twoFingerImplicitLHS d1 d2 a1 a2 z (g t) *
          ((twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (g t + 1) +
            (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) / (g t - 1) +
            (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) / (g t - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) *
        twoFingerLoewnerField d1 d2 a1 a2 (g t) * exp ((π ^ 2 / 2 : ℂ) * (t : ℂ)) +
      twoFingerImplicitLHS d1 d2 a1 a2 z (g t) *
        (exp ((π ^ 2 / 2 : ℂ) * (t : ℂ)) * (π ^ 2 / 2 : ℂ))) t :=
    hcomp.mul hexp
  have hpf := twoFingerAlpha_partial_fractions (d1 := d1) (d2 := d2) (a1 := a1) (a2 := a2)
    hc_lo hc_hi hwm1 hwp1 hwc
  have hcancel :
      ((twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (g t + 1) +
          (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) / (g t - 1) +
          (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) / (g t - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) *
        twoFingerLoewnerField d1 d2 a1 a2 (g t) = -(π ^ 2 / 2 : ℂ) := by
    rw [hpf, twoFingerLoewnerField_apply]
    have h1 : g t - (a1 : ℂ) ≠ 0 := sub_ne_zero.mpr hwa1
    have h2 : g t - (a2 : ℂ) ≠ 0 := sub_ne_zero.mpr hwa2
    have hwc' : g t - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ) ≠ 0 := sub_ne_zero.mpr hwc
    have hw2 : g t ^ 2 - 1 ≠ 0 := by
      have : g t ^ 2 - 1 = (g t + 1) * (g t - 1) := by ring
      rw [this]
      exact mul_ne_zero (by intro h0; apply hwm1; linear_combination h0) (sub_ne_zero.mpr hwp1)
    push_cast
    field_simp [h1, h2, hwc', hw2]
    ring
  convert hmul using 1
  calc (0 : ℂ) = twoFingerImplicitLHS d1 d2 a1 a2 z (g t) *
        exp ((π ^ 2 / 2 : ℂ) * (t : ℂ)) * (-(π ^ 2 / 2 : ℂ) + (π ^ 2 / 2 : ℂ)) := by ring
    _ = twoFingerImplicitLHS d1 d2 a1 a2 z (g t) *
        exp ((π ^ 2 / 2 : ℂ) * (t : ℂ)) *
        (((twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (g t + 1) +
            (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) / (g t - 1) +
            (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) / (g t - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) *
          twoFingerLoewnerField d1 d2 a1 a2 (g t) + (π ^ 2 / 2 : ℂ)) := by rw [hcancel]
    _ = twoFingerImplicitLHS d1 d2 a1 a2 z (g t) *
        ((twoFingerAlpha1 d1 d2 a1 a2 : ℂ) / (g t + 1) +
          (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) / (g t - 1) +
          (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) / (g t - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) *
        twoFingerLoewnerField d1 d2 a1 a2 (g t) * exp ((π ^ 2 / 2 : ℂ) * (t : ℂ)) +
        twoFingerImplicitLHS d1 d2 a1 a2 z (g t) *
        (exp ((π ^ 2 / 2 : ℂ) * (t : ℂ)) * (π ^ 2 / 2 : ℂ)) := by ring

/-- Exact implicit solution of the stationary two-finger Loewner ODE: if `g 0 = z ∈ ℍ` and `g`
solves the two-finger Loewner equation in `ℍ` on `[0, t]`, then
`twoFingerImplicitLHS d1 d2 a1 a2 z (g t) = exp(-(π² / 2) t)`. -/
theorem twoFingerImplicitLHS_eq_exp_on_Icc {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1)
    (ha1 : -1 < a1) (ha : a1 < a2) (ha2 : a2 < 1)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) (hg0 : g 0 = z)
    (hg : ∀ s ∈ Icc (0 : ℝ) t, g s ∈ UpperHalfPlane.upperHalfPlaneSet ∧
      HasDerivAt g (twoFingerLoewnerField d1 d2 a1 a2 (g s)) s) :
    twoFingerImplicitLHS d1 d2 a1 a2 z (g t) = exp (-((π ^ 2 / 2 : ℂ) * (t : ℂ))) := by
  set F : ℝ → ℂ := fun s : ℝ ↦
    twoFingerImplicitLHS d1 d2 a1 a2 z (g s) * exp ((π ^ 2 / 2 : ℂ) * (s : ℂ))
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt F 0 s := fun s hs ↦
    hasDerivAt_twoFingerImplicitLHS_mul_exp hd1 hd2 hsum ha1 ha ha2 hz (hg s hs).1 (hg s hs).2
  have hconst : F t = F 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · refine (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
        ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
      have hfd : HasFDerivWithinAt F (0 : ℝ →L[ℝ] ℂ) (Icc (0 : ℝ) t) s := by
        simpa using (hderiv s hs).hasFDerivAt.hasFDerivWithinAt
      exact hfd.fderivWithin (uniqueDiffOn_Icc ht_pos s hs)
  have hz_im : 0 < z.im := hz
  have h_not_real : ∀ r : ℝ, z ≠ (r : ℂ) := by
    intro r h0
    have : z.im = 0 := by rw [h0, ofReal_im]
    linarith
  have hF0 : F 0 = 1 := by
    dsimp [F]
    rw [hg0, twoFingerImplicitLHS_apply]
    have h1 : z + 1 ≠ 0 := by
      intro h0; apply h_not_real (-1); push_cast; linear_combination h0
    have h2 : z - 1 ≠ 0 := by
      have := h_not_real 1; push_cast at this; exact sub_ne_zero.mpr this
    have h3 : z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (h_not_real _)
    rw [div_self h1, div_self h2, div_self h3, one_cpow, one_cpow, one_cpow]
    simp
  rw [hF0] at hconst
  dsimp [F] at hconst
  calc twoFingerImplicitLHS d1 d2 a1 a2 z (g t)
      = (twoFingerImplicitLHS d1 d2 a1 a2 z (g t) * exp ((π ^ 2 / 2 : ℂ) * (t : ℂ))) *
          exp (-((π ^ 2 / 2 : ℂ) * (t : ℂ))) := by
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    _ = exp (-((π ^ 2 / 2 : ℂ) * (t : ℂ))) := by rw [hconst, one_mul]

end Papers.arxiv_1107_1915
