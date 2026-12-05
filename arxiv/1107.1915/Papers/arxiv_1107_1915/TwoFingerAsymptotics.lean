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

public import Papers.arxiv_1107_1915.TwoFingerStationary

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Two-Finger Tip Trajectory Limits, High-Ordinate Asymptotics, and Benchmark

Formalization of the boundary modulus limits at the driving points `ã₁, ã₂`, asymptotic vertical
finger axes `x_{1,2} = (α₁ - α₂ ∓ α₃) / 2`, asymptotic vertical speed `π / 2`, and the
asymmetric benchmark `d₁ = 2 / 3, d₂ = 1 / 3` from Section II.B of M. A. Durán and
G. L. Vasconcelos, *Interface growth in the channel geometry and tripolar Loewner evolutions*,
`arXiv:1107.1915v1` (Phys. Rev. E **84**, 051602, 2011), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1107.1915».norm_twoFingerImplicitLHS_tendsto_tip1`,
  `Papers.«arxiv-1107.1915».norm_twoFingerImplicitLHS_tendsto_tip2`:
  boundary modulus limits at the driving points `w → ã₁, ã₂` from the upper half-plane.
* `Papers.«arxiv-1107.1915».twoFingerAsymptoticX_bounds`,
  `Papers.«arxiv-1107.1915».tendsto_twoFingerTip1_asymptotics`,
  `Papers.«arxiv-1107.1915».tendsto_twoFingerTip2_asymptotics`:
  strict ordering `-1 < x₁ < x₂ < 1` and high-ordinate convergence of tip trajectories to the
  vertical axes `x_{1,2} = (α₁ - α₂ ∓ α₃) / 2` with asymptotic vertical velocity `π / 2`.
* `Papers.«arxiv-1107.1915».twoFingerBenchmark_twoThirds_oneThird`:
  exact algebraic values and four-decimal enclosures for `d₁ = 2 / 3, d₂ = 1 / 3`.

## Source correspondence

In `preprint_pre.tex` (`arXiv:1107.1915v1`, Section II.B,
lines 225–261):

* `\label{eq:t1}`, `\label{eq:t2}` (`preprint_pre.tex:226-236`):
  `norm_twoFingerImplicitLHS_tendsto_tip1`, `norm_twoFingerImplicitLHS_tendsto_tip2`.
* `\label{eq:f16}` (`preprint_pre.tex:239-247`):
  `twoFingerAsymptoticX_bounds`, `tendsto_twoFingerTip1_asymptotics`,
  `tendsto_twoFingerTip2_asymptotics`.
* Numerical benchmark (`preprint_pre.tex:249-250`):
  `twoFingerBenchmark_twoThirds_oneThird`.

## Formalization notes

No source discrepancies in this section; see `Papers/arxiv-1107.1915/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1107_1915

open Complex Filter Set Topology
open scoped Real

/-! ### Section 1: Tip Trajectory Boundary Limits and High-Ordinate Asymptotics -/

private lemma norm_twoFingerImplicitLHS_eq {d1 d2 a1 a2 : ℝ} {z w : ℂ} :
    ‖twoFingerImplicitLHS d1 d2 a1 a2 z w‖ =
      ‖(w + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
        ‖(w - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
        ‖(w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
          (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^ twoFingerAlpha3 d1 d2 a1 a2 := by
  rw [twoFingerImplicitLHS_apply, norm_mul, norm_mul,
    norm_cpow_real, norm_cpow_real, norm_cpow_real]

/-- Boundary modulus limit at the first driving point `w → ã₁` from the upper half-plane,
recovering the modulus form of the first tip trajectory equation. -/
theorem norm_twoFingerImplicitLHS_tendsto_tip1 {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1)
    (ha1 : -1 < a1) (ha : a1 < a2) (ha2 : a2 < 1)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Tendsto (fun w : ℂ ↦ ‖twoFingerImplicitLHS d1 d2 a1 a2 z w‖)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (a1 : ℂ))
      (𝓝 (‖((a1 : ℂ) + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
        ‖((a1 : ℂ) - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
        ‖((d1 * (a1 - a2) : ℝ) : ℂ) / (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^
          twoFingerAlpha3 d1 d2 a1 a2)) := by
  have hcont : ContinuousAt
      (fun w : ℂ ↦
        ‖(w + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
          ‖(w - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
          ‖(w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
            (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^ twoFingerAlpha3 d1 d2 a1 a2)
      (a1 : ℂ) := by
    have hc := twoFingerZeroPoint_mem_Ioo hd1 hd2 hsum ha
    have hne1 : ((a1 : ℂ) + 1) / (z + 1) ≠ 0 := by
      apply div_ne_zero
      · exact_mod_cast (show a1 + 1 ≠ 0 by linarith)
      · intro h0; have : z.im = 0 := by simpa using congr_arg im h0
        linarith [show 0 < z.im from hz]
    have hne2 : ((a1 : ℂ) - 1) / (z - 1) ≠ 0 := by
      apply div_ne_zero
      · exact_mod_cast (show a1 - 1 ≠ 0 by linarith)
      · intro h0; have : z.im = 0 := by simpa using congr_arg im h0
        linarith [show 0 < z.im from hz]
    have hne3 : ((a1 : ℂ) - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
        (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) ≠ 0 := by
      apply div_ne_zero
      · exact_mod_cast (show a1 - twoFingerZeroPoint d1 d2 a1 a2 ≠ 0 by linarith [hc.1])
      · intro h0; have : z.im = 0 := by simpa using congr_arg im h0
        linarith [show 0 < z.im from hz]
    have f1 : ContinuousAt (fun w : ℂ ↦ ‖(w + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2)
        (a1 : ℂ) :=
      (((continuous_id.add continuous_const).div_const _).norm.continuousAt).rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hne1))
    have f2 : ContinuousAt (fun w : ℂ ↦ ‖(w - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2)
        (a1 : ℂ) :=
      (((continuous_id.sub continuous_const).div_const _).norm.continuousAt).rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hne2))
    have f3 : ContinuousAt
        (fun w : ℂ ↦ ‖(w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
          (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^ twoFingerAlpha3 d1 d2 a1 a2)
        (a1 : ℂ) :=
      (((continuous_id.sub continuous_const).div_const _).norm.continuousAt).rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hne3))
    exact (f1.mul f2).mul f3
  have ha1_sub_c : (a1 : ℂ) - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ) =
      ((d1 * (a1 - a2) : ℝ) : ℂ) := by
    rw [twoFingerZeroPoint_apply]
    have hreal : a1 - (d1 * a2 + d2 * a1) = d1 * (a1 - a2) := by
      linear_combination -a1 * hsum
    exact_mod_cast hreal
  have hlim : Tendsto
      (fun w : ℂ ↦
        ‖(w + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
          ‖(w - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
          ‖(w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
            (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^ twoFingerAlpha3 d1 d2 a1 a2)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (a1 : ℂ))
      (𝓝 (‖((a1 : ℂ) + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
        ‖((a1 : ℂ) - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
        ‖((d1 * (a1 - a2) : ℝ) : ℂ) / (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^
          twoFingerAlpha3 d1 d2 a1 a2)) := by
    rw [← ha1_sub_c]
    exact hcont.continuousWithinAt
  exact hlim.congr' (eventuallyEq_nhdsWithin_of_eqOn fun _ _ ↦ norm_twoFingerImplicitLHS_eq.symm)

/-- Boundary modulus limit at the second driving point `w → ã₂` from the upper half-plane,
recovering the modulus form of the second tip trajectory equation. -/
theorem norm_twoFingerImplicitLHS_tendsto_tip2 {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1)
    (ha1 : -1 < a1) (ha : a1 < a2) (ha2 : a2 < 1)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Tendsto (fun w : ℂ ↦ ‖twoFingerImplicitLHS d1 d2 a1 a2 z w‖)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (a2 : ℂ))
      (𝓝 (‖((a2 : ℂ) + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
        ‖((a2 : ℂ) - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
        ‖((d2 * (a2 - a1) : ℝ) : ℂ) / (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^
          twoFingerAlpha3 d1 d2 a1 a2)) := by
  have hcont : ContinuousAt
      (fun w : ℂ ↦
        ‖(w + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
          ‖(w - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
          ‖(w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
            (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^ twoFingerAlpha3 d1 d2 a1 a2)
      (a2 : ℂ) := by
    have hc := twoFingerZeroPoint_mem_Ioo hd1 hd2 hsum ha
    have hne1 : ((a2 : ℂ) + 1) / (z + 1) ≠ 0 := by
      apply div_ne_zero
      · exact_mod_cast (show a2 + 1 ≠ 0 by linarith)
      · intro h0; have : z.im = 0 := by simpa using congr_arg im h0
        linarith [show 0 < z.im from hz]
    have hne2 : ((a2 : ℂ) - 1) / (z - 1) ≠ 0 := by
      apply div_ne_zero
      · exact_mod_cast (show a2 - 1 ≠ 0 by linarith)
      · intro h0; have : z.im = 0 := by simpa using congr_arg im h0
        linarith [show 0 < z.im from hz]
    have hne3 : ((a2 : ℂ) - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
        (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) ≠ 0 := by
      apply div_ne_zero
      · exact_mod_cast (show a2 - twoFingerZeroPoint d1 d2 a1 a2 ≠ 0 by linarith [hc.2])
      · intro h0; have : z.im = 0 := by simpa using congr_arg im h0
        linarith [show 0 < z.im from hz]
    have f1 : ContinuousAt (fun w : ℂ ↦ ‖(w + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2)
        (a2 : ℂ) :=
      (((continuous_id.add continuous_const).div_const _).norm.continuousAt).rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hne1))
    have f2 : ContinuousAt (fun w : ℂ ↦ ‖(w - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2)
        (a2 : ℂ) :=
      (((continuous_id.sub continuous_const).div_const _).norm.continuousAt).rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hne2))
    have f3 : ContinuousAt
        (fun w : ℂ ↦ ‖(w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
          (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^ twoFingerAlpha3 d1 d2 a1 a2)
        (a2 : ℂ) :=
      (((continuous_id.sub continuous_const).div_const _).norm.continuousAt).rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hne3))
    exact (f1.mul f2).mul f3
  have ha2_sub_c : (a2 : ℂ) - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ) =
      ((d2 * (a2 - a1) : ℝ) : ℂ) := by
    rw [twoFingerZeroPoint_apply]
    have hreal : a2 - (d1 * a2 + d2 * a1) = d2 * (a2 - a1) := by
      linear_combination -a2 * hsum
    exact_mod_cast hreal
  have hlim : Tendsto
      (fun w : ℂ ↦
        ‖(w + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
          ‖(w - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
          ‖(w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
            (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^ twoFingerAlpha3 d1 d2 a1 a2)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (a2 : ℂ))
      (𝓝 (‖((a2 : ℂ) + 1) / (z + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
        ‖((a2 : ℂ) - 1) / (z - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
        ‖((d2 * (a2 - a1) : ℝ) : ℂ) / (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))‖ ^
          twoFingerAlpha3 d1 d2 a1 a2)) := by
    rw [← ha2_sub_c]
    exact hcont.continuousWithinAt
  exact hlim.congr' (eventuallyEq_nhdsWithin_of_eqOn fun _ _ ↦ norm_twoFingerImplicitLHS_eq.symm)

/-- Strict ordering `-1 < x₁ < x₂ < 1` of the asymptotic vertical finger axes. -/
theorem twoFingerAsymptoticX_bounds {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 = 1)
    (ha1 : -1 < a1) (ha : a1 < a2) (ha2 : a2 < 1) :
    -1 < twoFingerAsymptoticX1 d1 d2 a1 a2 ∧
      twoFingerAsymptoticX1 d1 d2 a1 a2 < twoFingerAsymptoticX2 d1 d2 a1 a2 ∧
      twoFingerAsymptoticX2 d1 d2 a1 a2 < 1 := by
  have ha_pos := twoFingerAlpha_pos hd1 hd2 hsum ha1 ha ha2
  have ha3 := twoFingerAlpha3_apply d1 d2 a1 a2
  rw [twoFingerAsymptoticX1_apply, twoFingerAsymptoticX2_apply, twoFingerAlpha3_apply]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [ha_pos.1, ha_pos.2.1, ha_pos.2.2, ha3]

private lemma halfChannel_shift_scaled_bound (z : ℂ) (r : ℝ) :
    ‖(Real.exp (-(π / 2 * z.im)) : ℂ) *
        (Complex.halfChannelToUpperHalfPlane z - (r : ℂ)) *
        exp (-(((π / 2 * (1 - z.re) : ℝ) : ℂ) * I)) - (1 / 2 : ℂ)‖ ≤
      (1 / 2) * Real.exp (-(π * z.im)) + |r| * Real.exp (-(π / 2 * z.im)) := by
  set x := z.re
  set y := z.im
  have hz_eq : z = (x : ℂ) + (y : ℂ) * I := (re_add_im z).symm
  have hsin : Complex.halfChannelToUpperHalfPlane z =
      (exp (-I * (π / 2 : ℂ) * (x : ℂ)) * exp ((π / 2 * y : ℝ) : ℂ) -
        exp (I * (π / 2 : ℂ) * (x : ℂ)) * exp ((-(π / 2 * y) : ℝ) : ℂ)) * I / 2 := by
    rw [hz_eq, halfChannelToUpperHalfPlane_apply, sin]
    have h1 : -((π / 2 : ℂ) * ((x : ℂ) + (y : ℂ) * I)) * I =
        -I * (π / 2 : ℂ) * (x : ℂ) + ((π / 2 * y : ℝ) : ℂ) := by
      push_cast
      calc -((π : ℂ) / 2 * ((x : ℂ) + (y : ℂ) * I)) * I
          = -I * ((π : ℂ) / 2) * (x : ℂ) - (π : ℂ) / 2 * (y : ℂ) * (I * I) := by ring
        _ = -I * ((π : ℂ) / 2) * (x : ℂ) + (π : ℂ) / 2 * (y : ℂ) := by simp
    have h2 : ((π / 2 : ℂ) * ((x : ℂ) + (y : ℂ) * I)) * I =
        I * (π / 2 : ℂ) * (x : ℂ) + ((-(π / 2 * y) : ℝ) : ℂ) := by
      push_cast
      calc ((π : ℂ) / 2 * ((x : ℂ) + (y : ℂ) * I)) * I
          = I * ((π : ℂ) / 2) * (x : ℂ) + (π : ℂ) / 2 * (y : ℂ) * (I * I) := by ring
        _ = I * ((π : ℂ) / 2) * (x : ℂ) + -((π : ℂ) / 2 * (y : ℂ)) := by simp
    rw [h1, h2, exp_add, exp_add]
  have hphase :
      exp (-I * (π / 2 : ℂ) * (x : ℂ)) * I *
        exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) = 1 := by
    have hI_exp : I = exp ((π / 2 : ℂ) * I) := by
      rw [exp_mul_I]; simp
    calc exp (-I * (π / 2 : ℂ) * (x : ℂ)) * I *
            exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I))
        = exp (-I * (π / 2 : ℂ) * (x : ℂ)) * exp ((π / 2 : ℂ) * I) *
            exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) := by
          conv_lhs => lhs; rhs; rw [hI_exp]
      _ = exp (-I * (π / 2 : ℂ) * (x : ℂ) + (π / 2 : ℂ) * I +
            -(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) := by
          rw [← exp_add, ← exp_add]
      _ = 1 := by
          have hzero : -I * (π / 2 : ℂ) * (x : ℂ) + (π / 2 : ℂ) * I +
              -(((π / 2 * (1 - x) : ℝ) : ℂ) * I) = 0 := by
            push_cast; ring
          rw [hzero, exp_zero]
  have hcancel1 : exp ((-(π / 2 * y) : ℝ) : ℂ) * exp ((π / 2 * y : ℝ) : ℂ) = 1 := by
    rw [← exp_add]; push_cast; simp
  have hcancel2 : exp ((-(π / 2 * y) : ℝ) : ℂ) * exp ((-(π / 2 * y) : ℝ) : ℂ) =
      exp ((-(π * y) : ℝ) : ℂ) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have hdiff :
      (Real.exp (-(π / 2 * y)) : ℂ) *
          (Complex.halfChannelToUpperHalfPlane z - (r : ℂ)) *
          exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) - (1 / 2 : ℂ) =
        -(exp (I * (π / 2 : ℂ) * (x : ℂ)) * exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) *
            (I / 2) * exp ((-(π * y) : ℝ) : ℂ)) -
          (r : ℂ) * exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) *
            exp ((-(π / 2 * y) : ℝ) : ℂ) := by
    rw [hsin, ofReal_exp]
    have hexpand :
        exp ((-(π / 2 * y) : ℝ) : ℂ) *
            ((exp (-I * (π / 2 : ℂ) * (x : ℂ)) * exp ((π / 2 * y : ℝ) : ℂ) -
              exp (I * (π / 2 : ℂ) * (x : ℂ)) * exp ((-(π / 2 * y) : ℝ) : ℂ)) * I / 2 -
              (r : ℂ)) *
            exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) =
          (exp (-I * (π / 2 : ℂ) * (x : ℂ)) * I *
              exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I))) *
            (exp ((-(π / 2 * y) : ℝ) : ℂ) * exp ((π / 2 * y : ℝ) : ℂ)) / 2 -
          exp (I * (π / 2 : ℂ) * (x : ℂ)) * exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) *
            (I / 2) * (exp ((-(π / 2 * y) : ℝ) : ℂ) * exp ((-(π / 2 * y) : ℝ) : ℂ)) -
          (r : ℂ) * exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) *
            exp ((-(π / 2 * y) : ℝ) : ℂ) := by
      ring
    rw [hexpand, hphase, hcancel1, hcancel2]
    ring
  rw [hdiff]
  have hn1 : ‖exp (I * (π / 2 : ℂ) * (x : ℂ))‖ = 1 := by
    rw [show I * (π / 2 : ℂ) * (x : ℂ) = ((π / 2 * x : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hn2 : ‖exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I))‖ = 1 := by
    rw [show -(((π / 2 * (1 - x) : ℝ) : ℂ) * I) = ((-(π / 2 * (1 - x)) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hnI : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
  calc ‖-(exp (I * (π / 2 : ℂ) * (x : ℂ)) * exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) *
            (I / 2) * exp ((-(π * y) : ℝ) : ℂ)) -
          (r : ℂ) * exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) *
            exp ((-(π / 2 * y) : ℝ) : ℂ)‖
      ≤ ‖-(exp (I * (π / 2 : ℂ) * (x : ℂ)) * exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) *
            (I / 2) * exp ((-(π * y) : ℝ) : ℂ))‖ +
          ‖(r : ℂ) * exp (-(((π / 2 * (1 - x) : ℝ) : ℂ) * I)) *
            exp ((-(π / 2 * y) : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ = (1 / 2) * Real.exp (-(π * y)) + |r| * Real.exp (-(π / 2 * y)) := by
        rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hn1, hn2, hnI,
          ← ofReal_exp, ← ofReal_exp, norm_real, norm_real, norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        ring

private lemma tendsto_halfChannel_shift_log_and_arg {γ : ℝ → ℂ}
    (hγ : ∀ᶠ t in atTop, γ t ∈ Complex.halfChannel)
    (hy : Tendsto (fun t ↦ (γ t).im) atTop atTop) (r : ℝ) :
    Tendsto (fun t ↦
        Real.log ‖Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)‖ -
          (π / 2 * (γ t).im - Real.log 2))
      atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        (Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)).arg -
          π / 2 * (1 - (γ t).re))
      atTop (𝓝 0) := by
  set u : ℝ → ℂ := fun t ↦
    (Real.exp (-(π / 2 * (γ t).im)) : ℂ) *
      (Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)) *
      exp (-(((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I))
  have hu_tendsto : Tendsto u atTop (𝓝 (1 / 2 : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim1 : Tendsto (fun t ↦ (1 / 2) * Real.exp (-(π * (γ t).im))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop Real.pi_pos hy))).const_mul (1 / 2 : ℝ)
    have hlim2 : Tendsto (fun t ↦ |r| * Real.exp (-(π / 2 * (γ t).im))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop (by positivity : 0 < π / 2) hy))).const_mul |r|
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ halfChannel_shift_scaled_bound (γ t) r) ?_
    simpa using hlim1.add hlim2
  have hu_norm : Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (continuous_norm.tendsto (1 / 2 : ℂ)).comp hu_tendsto
    have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rwa [hn] at h
  have hlog_tendsto : Tendsto (fun t ↦
      Real.log ‖Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)‖ -
        (π / 2 * (γ t).im - Real.log 2))
      atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hu_norm
    have hev : ∀ᶠ t in atTop,
        Real.log ‖u t‖ - Real.log (1 / 2) =
          Real.log ‖Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)‖ -
            (π / 2 * (γ t).im - Real.log 2) := by
      filter_upwards [hu_norm.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht
      have hn_u : ‖u t‖ =
          Real.exp (-(π / 2 * (γ t).im)) *
            ‖Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)‖ := by
        dsimp [u]
        rw [norm_mul, norm_mul,
          show -(((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) =
            ((-(π / 2 * (1 - (γ t).re)) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
      have hnorm_pos : 0 < ‖Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)‖ := by
        rw [hn_u] at ht
        exact pos_of_mul_pos_right ht (le_of_lt (Real.exp_pos _))
      rw [hn_u, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hnorm_pos),
        Real.log_exp, one_div, Real.log_inv]
      ring
    simpa using (hlog.sub_const (Real.log (1 / 2))).congr' hev
  have hu_arg : Tendsto (fun t ↦ (u t).arg) atTop (𝓝 0) := by
    have hslit : (1 / 2 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have h := (continuousAt_arg hslit).tendsto.comp hu_tendsto
    have h0 : ((1 / 2 : ℂ)).arg = 0 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
      exact arg_ofReal_of_nonneg (by norm_num)
    rwa [h0] at h
  have harg_tendsto : Tendsto (fun t ↦
      (Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)).arg -
        π / 2 * (1 - (γ t).re))
      atTop (𝓝 0) := by
    have hev : ∀ᶠ t in atTop,
        (Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)).arg -
          π / 2 * (1 - (γ t).re) = (u t).arg := by
      filter_upwards [hγ, hu_arg.eventually (Metric.ball_mem_nhds (0 : ℝ)
        (by positivity : 0 < π / 4))] with t hγt hu_ball
      rw [dist_zero_right, Real.norm_eq_abs] at hu_ball
      have hre_bounds := (Complex.mem_halfChannel_iff.mp hγt).1
      have him_w : 0 < (Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)).im := by
        have hmem := Complex.halfChannelToUpperHalfPlane_mem_upperHalfPlaneSet hγt
        change 0 < (Complex.halfChannelToUpperHalfPlane (γ t)).im at hmem
        simpa using hmem
      have harg_w := abs_sub_lt_iff.mp (abs_arg_sub_pi_div_two_lt_of_im_pos him_w)
      have hθ_pos : 0 < π / 2 * (1 - (γ t).re) := by
        have := Real.pi_pos; nlinarith [hre_bounds.2]
      have hθ_lt : π / 2 * (1 - (γ t).re) < π := by
        have := Real.pi_pos; nlinarith [hre_bounds.1]
      have hw_eq : Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ) =
          ((Real.exp (π / 2 * (γ t).im) : ℝ) : ℂ) *
            (exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) * u t) := by
        dsimp [u]
        have hexp1 : ((Real.exp (π / 2 * (γ t).im) : ℝ) : ℂ) *
            (Real.exp (-(π / 2 * (γ t).im)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
        have hexp2 : exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) *
            exp (-(((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I)) = 1 := by
          rw [← exp_add, add_neg_cancel, exp_zero]
        calc Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)
            = (((Real.exp (π / 2 * (γ t).im) : ℝ) : ℂ) *
                (Real.exp (-(π / 2 * (γ t).im)) : ℂ)) *
              (Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)) *
              (exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) *
                exp (-(((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I))) := by
              rw [hexp1, hexp2, one_mul, mul_one]
          _ = ((Real.exp (π / 2 * (γ t).im) : ℝ) : ℂ) *
              (exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) *
                ((Real.exp (-(π / 2 * (γ t).im)) : ℂ) *
                  (Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)) *
                  exp (-(((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I)))) := by ring
      have harg_scale : (Complex.halfChannelToUpperHalfPlane (γ t) - (r : ℂ)).arg =
          (exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) * u t).arg := by
        rw [hw_eq, arg_real_mul _ (Real.exp_pos _)]
      have hprod_arg :
          (exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) * u t).arg =
            π / 2 * (1 - (γ t).re) + (u t).arg := by
        have heq_ang : ((exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) * u t).arg : Real.Angle) =
            ((π / 2 * (1 - (γ t).re) + (u t).arg : ℝ) : Real.Angle) := by
          have hu_ne : u t ≠ 0 := by
            intro h0
            rw [h0, mul_zero, arg_zero] at harg_scale
            rw [harg_scale] at harg_w
            linarith [harg_w.1]
          rw [arg_mul_coe_angle (exp_ne_zero _) hu_ne, arg_exp_mul_I]
          simp [Real.Angle.coe_add]
        rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at heq_ang
        rcases heq_ang with ⟨k, hk⟩
        have hlo : -(2 * π) < (exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) * u t).arg -
            (π / 2 * (1 - (γ t).re) + (u t).arg) := by
          linarith [harg_scale, harg_w.1, (abs_lt.mp hu_ball).2]
        have hhi : (exp (((π / 2 * (1 - (γ t).re) : ℝ) : ℂ) * I) * u t).arg -
            (π / 2 * (1 - (γ t).re) + (u t).arg) < 2 * π := by
          linarith [harg_scale, harg_w.2, (abs_lt.mp hu_ball).1]
        have hk0 : k = 0 := by
          have hpi := Real.pi_pos
          have hk1 : -1 < (k : ℝ) := by nlinarith
          have hk2 : (k : ℝ) < 1 := by nlinarith
          have hk_gt : (-1 : ℤ) < k := Int.cast_lt.mp (by push_cast; exact hk1)
          have hk_lt : k < 1 := Int.cast_lt.mp (by push_cast; exact hk2)
          omega
        rw [hk0, Int.cast_zero, mul_zero] at hk
        linarith
      linarith
    exact hu_arg.congr' (hev.mono fun _ h ↦ h.symm)
  exact ⟨hlog_tendsto, harg_tendsto⟩

/-- High-ordinate asymptotic convergence of the first tip trajectory `γ₁(t) = x₁(t) + i y₁(t)` in
`Complex.halfChannel`: as `y₁(t) → +∞` along the tip trajectory equations, `x₁(t)` converges to
`twoFingerAsymptoticX1 d1 d2 a1 a2 = (α₁ - α₂ - α₃) / 2` and `y₁(t) - (π / 2) t` converges to a
finite constant (hence `y₁(t) / t → π / 2`). Under `0 < d₂` and `d₁ + d₂ = 1`,
`twoFingerAsymptoticX_bounds` additionally locates `x₁ < x₂` in `(-1, 1)`. -/
theorem tendsto_twoFingerTip1_asymptotics {d1 d2 a1 a2 : ℝ}
    (hd1 : 0 < d1) (ha1 : -1 < a1) (ha : a1 < a2) (ha2 : a2 < 1)
    {γ₁ : ℝ → ℂ} (hγ₁ : ∀ᶠ t in atTop, γ₁ t ∈ Complex.halfChannel)
    (hy₁ : Tendsto (fun t ↦ (γ₁ t).im) atTop atTop)
    (hmod : ∀ᶠ t in atTop,
      let w := Complex.halfChannelToUpperHalfPlane (γ₁ t)
      let c := twoFingerZeroPoint d1 d2 a1 a2
      ‖(w + 1) / ((a1 : ℂ) + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
        ‖(w - 1) / ((a1 : ℂ) - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
        ‖(w - (c : ℂ)) / ((d1 * (a1 - a2) : ℝ) : ℂ)‖ ^ twoFingerAlpha3 d1 d2 a1 a2 =
        Real.exp (π ^ 2 / 2 * t))
    (harg : ∀ᶠ t in atTop,
      let w := Complex.halfChannelToUpperHalfPlane (γ₁ t)
      let c := twoFingerZeroPoint d1 d2 a1 a2
      twoFingerAlpha1 d1 d2 a1 a2 * (w + 1).arg +
        twoFingerAlpha2 d1 d2 a1 a2 * ((w - 1).arg - π) +
        twoFingerAlpha3 d1 d2 a1 a2 * ((w - (c : ℂ)).arg - π) = 0) :
    Tendsto (fun t ↦ (γ₁ t).re) atTop (𝓝 (twoFingerAsymptoticX1 d1 d2 a1 a2)) ∧
      Tendsto (fun t ↦ (γ₁ t).im - π / 2 * t) atTop
        (𝓝 ((2 * Real.log 2 +
          twoFingerAlpha1 d1 d2 a1 a2 * Real.log |a1 + 1| +
          twoFingerAlpha2 d1 d2 a1 a2 * Real.log |a1 - 1| +
          twoFingerAlpha3 d1 d2 a1 a2 * Real.log |d1 * (a1 - a2)|) / π)) ∧
      Tendsto (fun t ↦ (γ₁ t).im / t) atTop (𝓝 (π / 2)) := by
  set α₁ := twoFingerAlpha1 d1 d2 a1 a2
  set α₂ := twoFingerAlpha2 d1 d2 a1 a2
  set α₃ := twoFingerAlpha3 d1 d2 a1 a2
  set c := twoFingerZeroPoint d1 d2 a1 a2
  have hsum_α : α₁ + α₂ + α₃ = 2 := by
    dsimp [α₃]; rw [twoFingerAlpha3_apply]; ring
  have hlim_m1 := tendsto_halfChannel_shift_log_and_arg hγ₁ hy₁ (-1)
  have hlim_p1 := tendsto_halfChannel_shift_log_and_arg hγ₁ hy₁ 1
  have hlim_c := tendsto_halfChannel_shift_log_and_arg hγ₁ hy₁ c
  have hx : Tendsto (fun t ↦ (γ₁ t).re) atTop (𝓝 (twoFingerAsymptoticX1 d1 d2 a1 a2)) := by
    have hcomb : Tendsto (fun t ↦
        α₁ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1).arg - π / 2 * (1 - (γ₁ t).re)) +
        α₂ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) - 1).arg - π / 2 * (1 - (γ₁ t).re)) +
        α₃ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) - (c : ℂ)).arg -
          π / 2 * (1 - (γ₁ t).re)))
        atTop (𝓝 0) := by
      have hm1' : Tendsto (fun t ↦
          (Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1).arg - π / 2 * (1 - (γ₁ t).re))
          atTop (𝓝 0) := by
        rw [show (fun t ↦
            (Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1).arg - π / 2 * (1 - (γ₁ t).re)) =
          (fun t ↦
            (Complex.halfChannelToUpperHalfPlane (γ₁ t) - ((-1 : ℝ) : ℂ)).arg -
              π / 2 * (1 - (γ₁ t).re)) by
          funext t; congr 2; push_cast; ring]
        exact hlim_m1.2
      simpa using ((hm1'.const_mul α₁).add (hlim_p1.2.const_mul α₂)).add (hlim_c.2.const_mul α₃)
    have hrew : ∀ᶠ t in atTop,
        α₁ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1).arg - π / 2 * (1 - (γ₁ t).re)) +
        α₂ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) - 1).arg - π / 2 * (1 - (γ₁ t).re)) +
        α₃ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) - (c : ℂ)).arg -
          π / 2 * (1 - (γ₁ t).re)) =
        π * ((γ₁ t).re - twoFingerAsymptoticX1 d1 d2 a1 a2) := by
      filter_upwards [harg] with t ht
      rw [twoFingerAsymptoticX1_apply]
      change α₁ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1).arg - π / 2 * (1 - (γ₁ t).re)) +
          α₂ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) - 1).arg - π / 2 * (1 - (γ₁ t).re)) +
          α₃ * ((Complex.halfChannelToUpperHalfPlane (γ₁ t) - (c : ℂ)).arg -
            π / 2 * (1 - (γ₁ t).re)) =
        π * ((γ₁ t).re - (α₁ - α₂ - α₃) / 2)
      linear_combination ht + (π / 2 * (γ₁ t).re) * hsum_α
    have hdiff0 := hcomb.congr' hrew
    have hdiff0' : Tendsto (fun t ↦ (γ₁ t).re - twoFingerAsymptoticX1 d1 d2 a1 a2) atTop (𝓝 0) := by
      simpa [Real.pi_ne_zero] using hdiff0.div_const π
    simpa using (tendsto_const_nhds (x := twoFingerAsymptoticX1 d1 d2 a1 a2)).add hdiff0'
  set L := (2 * Real.log 2 + α₁ * Real.log |a1 + 1| + α₂ * Real.log |a1 - 1| +
    α₃ * Real.log |d1 * (a1 - a2)|) / π
  have hy_sub : Tendsto (fun t ↦ (γ₁ t).im - π / 2 * t) atTop (𝓝 L) := by
    have hcomb : Tendsto (fun t ↦
        α₁ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1‖ -
          (π / 2 * (γ₁ t).im - Real.log 2)) +
        α₂ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) - 1‖ -
          (π / 2 * (γ₁ t).im - Real.log 2)) +
        α₃ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) - (c : ℂ)‖ -
          (π / 2 * (γ₁ t).im - Real.log 2)))
        atTop (𝓝 0) := by
      have hm1' : Tendsto (fun t ↦
          Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1‖ -
            (π / 2 * (γ₁ t).im - Real.log 2))
          atTop (𝓝 0) := by
        rw [show (fun t ↦
            Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1‖ -
              (π / 2 * (γ₁ t).im - Real.log 2)) =
          (fun t ↦
            Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) - ((-1 : ℝ) : ℂ)‖ -
              (π / 2 * (γ₁ t).im - Real.log 2)) by
          funext t; congr 3; push_cast; ring]
        exact hlim_m1.1
      simpa using ((hm1'.const_mul α₁).add (hlim_p1.1.const_mul α₂)).add (hlim_c.1.const_mul α₃)
    have hrew : ∀ᶠ t in atTop,
        α₁ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) + 1‖ -
          (π / 2 * (γ₁ t).im - Real.log 2)) +
        α₂ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) - 1‖ -
          (π / 2 * (γ₁ t).im - Real.log 2)) +
        α₃ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₁ t) - (c : ℂ)‖ -
          (π / 2 * (γ₁ t).im - Real.log 2)) =
        π * (L - ((γ₁ t).im - π / 2 * t)) := by
      filter_upwards [hγ₁, hmod] with t hγt hm
      set w := Complex.halfChannelToUpperHalfPlane (γ₁ t)
      have hw_im : 0 < w.im := Complex.halfChannelToUpperHalfPlane_mem_upperHalfPlaneSet hγt
      have hw_nr : ∀ r : ℝ, w ≠ (r : ℂ) := by
        intro r h0; have him0 : w.im = 0 := by rw [h0, ofReal_im]
        linarith
      have hn_wp1 : ‖w + 1‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        intro h0; apply hw_nr (-1); push_cast; linear_combination h0)
      have hn_wm1 : ‖w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        have := hw_nr 1; push_cast at this; exact sub_ne_zero.mpr this)
      have hn_wc : ‖w - (c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hw_nr c))
      have hd1_ne : ‖(a1 : ℂ) + 1‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        exact_mod_cast (show a1 + 1 ≠ 0 by linarith))
      have hd2_ne : ‖(a1 : ℂ) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        exact_mod_cast (show a1 - 1 ≠ 0 by linarith))
      have hd3_ne : ‖((d1 * (a1 - a2) : ℝ) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        exact_mod_cast (mul_ne_zero (ne_of_gt hd1) (by linarith)))
      have hq1 : 0 < ‖(w + 1) / ((a1 : ℂ) + 1)‖ := by
        rw [norm_div]
        exact div_pos (lt_of_le_of_ne (norm_nonneg _) hn_wp1.symm)
          (lt_of_le_of_ne (norm_nonneg _) hd1_ne.symm)
      have hq2 : 0 < ‖(w - 1) / ((a1 : ℂ) - 1)‖ := by
        rw [norm_div]
        exact div_pos (lt_of_le_of_ne (norm_nonneg _) hn_wm1.symm)
          (lt_of_le_of_ne (norm_nonneg _) hd2_ne.symm)
      have hq3 : 0 < ‖(w - (c : ℂ)) / ((d1 * (a1 - a2) : ℝ) : ℂ)‖ := by
        rw [norm_div]
        exact div_pos (lt_of_le_of_ne (norm_nonneg _) hn_wc.symm)
          (lt_of_le_of_ne (norm_nonneg _) hd3_ne.symm)
      have hlog_eq :
          α₁ * (Real.log ‖w + 1‖ - Real.log |a1 + 1|) +
          α₂ * (Real.log ‖w - 1‖ - Real.log |a1 - 1|) +
          α₃ * (Real.log ‖w - (c : ℂ)‖ - Real.log |d1 * (a1 - a2)|) = π ^ 2 / 2 * t := by
        have hm' := congr_arg Real.log hm
        rw [Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos hq1 _).ne'
            (Real.rpow_pos_of_pos hq2 _).ne') (Real.rpow_pos_of_pos hq3 _).ne',
          Real.log_mul (Real.rpow_pos_of_pos hq1 _).ne' (Real.rpow_pos_of_pos hq2 _).ne',
          Real.log_rpow hq1, Real.log_rpow hq2, Real.log_rpow hq3, Real.log_exp,
          norm_div, norm_div, norm_div,
          Real.log_div hn_wp1 hd1_ne,
          Real.log_div hn_wm1 hd2_ne,
          Real.log_div hn_wc hd3_ne] at hm'
        have hn1 : ‖(a1 : ℂ) + 1‖ = |a1 + 1| := by
          rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs]
        have hn2 : ‖(a1 : ℂ) - 1‖ = |a1 - 1| := by
          rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
        have hn3 : ‖((d1 * (a1 - a2) : ℝ) : ℂ)‖ = |d1 * (a1 - a2)| := by
          rw [norm_real, Real.norm_eq_abs]
        rwa [hn1, hn2, hn3] at hm'
      have hlog2 :
          2 * (α₁ * (Real.log ‖w + 1‖ - Real.log |a1 + 1|) +
            α₂ * (Real.log ‖w - 1‖ - Real.log |a1 - 1|) +
            α₃ * (Real.log ‖w - (c : ℂ)‖ - Real.log |d1 * (a1 - a2)|)) = π ^ 2 * t := by
        linear_combination 2 * hlog_eq
      dsimp [L]
      field_simp [Real.pi_ne_zero]
      linear_combination hlog2 - (π * (γ₁ t).im - 2 * Real.log 2) * hsum_α
    have hdiff0 := hcomb.congr' hrew
    have hdiff0' : Tendsto (fun t ↦ L - ((γ₁ t).im - π / 2 * t)) atTop (𝓝 0) := by
      simpa [Real.pi_ne_zero] using hdiff0.div_const π
    simpa using (tendsto_const_nhds (x := L)).sub hdiff0'
  have hy_div : Tendsto (fun t ↦ (γ₁ t).im / t) atTop (𝓝 (π / 2)) := by
    have hL_div : Tendsto (fun t : ℝ ↦ ((γ₁ t).im - π / 2 * t) / t) atTop (𝓝 0) :=
      hy_sub.div_atTop tendsto_id
    have hev : ∀ᶠ t : ℝ in atTop,
        ((γ₁ t).im - π / 2 * t) / t + π / 2 = (γ₁ t).im / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ne_of_gt ht]
      ring
    simpa using (hL_div.add_const (π / 2)).congr' hev
  exact ⟨hx, hy_sub, hy_div⟩

/-- High-ordinate asymptotic convergence of the second tip trajectory `γ₂(t) = x₂(t) + i y₂(t)` in
`Complex.halfChannel`: as `y₂(t) → +∞` along the tip trajectory equations, `x₂(t)` converges to
`twoFingerAsymptoticX2 d1 d2 a1 a2 = (α₁ - α₂ + α₃) / 2` and `y₂(t) - (π / 2) t` converges to a
finite constant (hence `y₂(t) / t → π / 2`). Under `0 < d₁` and `d₁ + d₂ = 1`,
`twoFingerAsymptoticX_bounds` additionally locates `x₁ < x₂` in `(-1, 1)`. -/
theorem tendsto_twoFingerTip2_asymptotics {d1 d2 a1 a2 : ℝ}
    (hd2 : 0 < d2) (ha1 : -1 < a1) (ha : a1 < a2) (ha2 : a2 < 1)
    {γ₂ : ℝ → ℂ} (hγ₂ : ∀ᶠ t in atTop, γ₂ t ∈ Complex.halfChannel)
    (hy₂ : Tendsto (fun t ↦ (γ₂ t).im) atTop atTop)
    (hmod : ∀ᶠ t in atTop,
      let w := Complex.halfChannelToUpperHalfPlane (γ₂ t)
      let c := twoFingerZeroPoint d1 d2 a1 a2
      ‖(w + 1) / ((a2 : ℂ) + 1)‖ ^ twoFingerAlpha1 d1 d2 a1 a2 *
        ‖(w - 1) / ((a2 : ℂ) - 1)‖ ^ twoFingerAlpha2 d1 d2 a1 a2 *
        ‖(w - (c : ℂ)) / ((d2 * (a2 - a1) : ℝ) : ℂ)‖ ^ twoFingerAlpha3 d1 d2 a1 a2 =
        Real.exp (π ^ 2 / 2 * t))
    (harg : ∀ᶠ t in atTop,
      let w := Complex.halfChannelToUpperHalfPlane (γ₂ t)
      let c := twoFingerZeroPoint d1 d2 a1 a2
      twoFingerAlpha1 d1 d2 a1 a2 * (w + 1).arg +
        twoFingerAlpha2 d1 d2 a1 a2 * ((w - 1).arg - π) +
        twoFingerAlpha3 d1 d2 a1 a2 * (w - (c : ℂ)).arg = 0) :
    Tendsto (fun t ↦ (γ₂ t).re) atTop (𝓝 (twoFingerAsymptoticX2 d1 d2 a1 a2)) ∧
      Tendsto (fun t ↦ (γ₂ t).im - π / 2 * t) atTop
        (𝓝 ((2 * Real.log 2 +
          twoFingerAlpha1 d1 d2 a1 a2 * Real.log |a2 + 1| +
          twoFingerAlpha2 d1 d2 a1 a2 * Real.log |a2 - 1| +
          twoFingerAlpha3 d1 d2 a1 a2 * Real.log |d2 * (a2 - a1)|) / π)) ∧
      Tendsto (fun t ↦ (γ₂ t).im / t) atTop (𝓝 (π / 2)) := by
  set α₁ := twoFingerAlpha1 d1 d2 a1 a2
  set α₂ := twoFingerAlpha2 d1 d2 a1 a2
  set α₃ := twoFingerAlpha3 d1 d2 a1 a2
  set c := twoFingerZeroPoint d1 d2 a1 a2
  have hsum_α : α₁ + α₂ + α₃ = 2 := by
    dsimp [α₃]; rw [twoFingerAlpha3_apply]; ring
  have hlim_m1 := tendsto_halfChannel_shift_log_and_arg hγ₂ hy₂ (-1)
  have hlim_p1 := tendsto_halfChannel_shift_log_and_arg hγ₂ hy₂ 1
  have hlim_c := tendsto_halfChannel_shift_log_and_arg hγ₂ hy₂ c
  have hx : Tendsto (fun t ↦ (γ₂ t).re) atTop (𝓝 (twoFingerAsymptoticX2 d1 d2 a1 a2)) := by
    have hcomb : Tendsto (fun t ↦
        α₁ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1).arg - π / 2 * (1 - (γ₂ t).re)) +
        α₂ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) - 1).arg - π / 2 * (1 - (γ₂ t).re)) +
        α₃ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) - (c : ℂ)).arg -
          π / 2 * (1 - (γ₂ t).re)))
        atTop (𝓝 0) := by
      have hm1' : Tendsto (fun t ↦
          (Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1).arg - π / 2 * (1 - (γ₂ t).re))
          atTop (𝓝 0) := by
        rw [show (fun t ↦
            (Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1).arg - π / 2 * (1 - (γ₂ t).re)) =
          (fun t ↦
            (Complex.halfChannelToUpperHalfPlane (γ₂ t) - ((-1 : ℝ) : ℂ)).arg -
              π / 2 * (1 - (γ₂ t).re)) by
          funext t; congr 2; push_cast; ring]
        exact hlim_m1.2
      simpa using ((hm1'.const_mul α₁).add (hlim_p1.2.const_mul α₂)).add (hlim_c.2.const_mul α₃)
    have hrew : ∀ᶠ t in atTop,
        α₁ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1).arg - π / 2 * (1 - (γ₂ t).re)) +
        α₂ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) - 1).arg - π / 2 * (1 - (γ₂ t).re)) +
        α₃ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) - (c : ℂ)).arg -
          π / 2 * (1 - (γ₂ t).re)) =
        π * ((γ₂ t).re - twoFingerAsymptoticX2 d1 d2 a1 a2) := by
      filter_upwards [harg] with t ht
      rw [twoFingerAsymptoticX2_apply]
      change α₁ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1).arg - π / 2 * (1 - (γ₂ t).re)) +
          α₂ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) - 1).arg - π / 2 * (1 - (γ₂ t).re)) +
          α₃ * ((Complex.halfChannelToUpperHalfPlane (γ₂ t) - (c : ℂ)).arg -
            π / 2 * (1 - (γ₂ t).re)) =
        π * ((γ₂ t).re - (α₁ - α₂ + α₃) / 2)
      linear_combination ht + (π / 2 * (γ₂ t).re) * hsum_α
    have hdiff0 := hcomb.congr' hrew
    have hdiff0' : Tendsto (fun t ↦ (γ₂ t).re - twoFingerAsymptoticX2 d1 d2 a1 a2) atTop (𝓝 0) := by
      simpa [Real.pi_ne_zero] using hdiff0.div_const π
    simpa using (tendsto_const_nhds (x := twoFingerAsymptoticX2 d1 d2 a1 a2)).add hdiff0'
  set L := (2 * Real.log 2 + α₁ * Real.log |a2 + 1| + α₂ * Real.log |a2 - 1| +
    α₃ * Real.log |d2 * (a2 - a1)|) / π
  have hy_sub : Tendsto (fun t ↦ (γ₂ t).im - π / 2 * t) atTop (𝓝 L) := by
    have hcomb : Tendsto (fun t ↦
        α₁ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1‖ -
          (π / 2 * (γ₂ t).im - Real.log 2)) +
        α₂ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) - 1‖ -
          (π / 2 * (γ₂ t).im - Real.log 2)) +
        α₃ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) - (c : ℂ)‖ -
          (π / 2 * (γ₂ t).im - Real.log 2)))
        atTop (𝓝 0) := by
      have hm1' : Tendsto (fun t ↦
          Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1‖ -
            (π / 2 * (γ₂ t).im - Real.log 2))
          atTop (𝓝 0) := by
        rw [show (fun t ↦
            Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1‖ -
              (π / 2 * (γ₂ t).im - Real.log 2)) =
          (fun t ↦
            Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) - ((-1 : ℝ) : ℂ)‖ -
              (π / 2 * (γ₂ t).im - Real.log 2)) by
          funext t; congr 3; push_cast; ring]
        exact hlim_m1.1
      simpa using ((hm1'.const_mul α₁).add (hlim_p1.1.const_mul α₂)).add (hlim_c.1.const_mul α₃)
    have hrew : ∀ᶠ t in atTop,
        α₁ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) + 1‖ -
          (π / 2 * (γ₂ t).im - Real.log 2)) +
        α₂ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) - 1‖ -
          (π / 2 * (γ₂ t).im - Real.log 2)) +
        α₃ * (Real.log ‖Complex.halfChannelToUpperHalfPlane (γ₂ t) - (c : ℂ)‖ -
          (π / 2 * (γ₂ t).im - Real.log 2)) =
        π * (L - ((γ₂ t).im - π / 2 * t)) := by
      filter_upwards [hγ₂, hmod] with t hγt hm
      set w := Complex.halfChannelToUpperHalfPlane (γ₂ t)
      have hw_im : 0 < w.im := Complex.halfChannelToUpperHalfPlane_mem_upperHalfPlaneSet hγt
      have hw_nr : ∀ r : ℝ, w ≠ (r : ℂ) := by
        intro r h0; have him0 : w.im = 0 := by rw [h0, ofReal_im]
        linarith
      have hn_wp1 : ‖w + 1‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        intro h0; apply hw_nr (-1); push_cast; linear_combination h0)
      have hn_wm1 : ‖w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        have := hw_nr 1; push_cast at this; exact sub_ne_zero.mpr this)
      have hn_wc : ‖w - (c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hw_nr c))
      have hd1_ne : ‖(a2 : ℂ) + 1‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        exact_mod_cast (show a2 + 1 ≠ 0 by linarith))
      have hd2_ne : ‖(a2 : ℂ) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        exact_mod_cast (show a2 - 1 ≠ 0 by linarith))
      have hd3_ne : ‖((d2 * (a2 - a1) : ℝ) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        exact_mod_cast (mul_ne_zero (ne_of_gt hd2) (by linarith)))
      have hq1 : 0 < ‖(w + 1) / ((a2 : ℂ) + 1)‖ := by
        rw [norm_div]
        exact div_pos (lt_of_le_of_ne (norm_nonneg _) hn_wp1.symm)
          (lt_of_le_of_ne (norm_nonneg _) hd1_ne.symm)
      have hq2 : 0 < ‖(w - 1) / ((a2 : ℂ) - 1)‖ := by
        rw [norm_div]
        exact div_pos (lt_of_le_of_ne (norm_nonneg _) hn_wm1.symm)
          (lt_of_le_of_ne (norm_nonneg _) hd2_ne.symm)
      have hq3 : 0 < ‖(w - (c : ℂ)) / ((d2 * (a2 - a1) : ℝ) : ℂ)‖ := by
        rw [norm_div]
        exact div_pos (lt_of_le_of_ne (norm_nonneg _) hn_wc.symm)
          (lt_of_le_of_ne (norm_nonneg _) hd3_ne.symm)
      have hlog_eq :
          α₁ * (Real.log ‖w + 1‖ - Real.log |a2 + 1|) +
          α₂ * (Real.log ‖w - 1‖ - Real.log |a2 - 1|) +
          α₃ * (Real.log ‖w - (c : ℂ)‖ - Real.log |d2 * (a2 - a1)|) = π ^ 2 / 2 * t := by
        have hm' := congr_arg Real.log hm
        rw [Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos hq1 _).ne'
            (Real.rpow_pos_of_pos hq2 _).ne') (Real.rpow_pos_of_pos hq3 _).ne',
          Real.log_mul (Real.rpow_pos_of_pos hq1 _).ne' (Real.rpow_pos_of_pos hq2 _).ne',
          Real.log_rpow hq1, Real.log_rpow hq2, Real.log_rpow hq3, Real.log_exp,
          norm_div, norm_div, norm_div,
          Real.log_div hn_wp1 hd1_ne,
          Real.log_div hn_wm1 hd2_ne,
          Real.log_div hn_wc hd3_ne] at hm'
        have hn1 : ‖(a2 : ℂ) + 1‖ = |a2 + 1| := by
          rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs]
        have hn2 : ‖(a2 : ℂ) - 1‖ = |a2 - 1| := by
          rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
        have hn3 : ‖((d2 * (a2 - a1) : ℝ) : ℂ)‖ = |d2 * (a2 - a1)| := by
          rw [norm_real, Real.norm_eq_abs]
        rwa [hn1, hn2, hn3] at hm'
      have hlog2 :
          2 * (α₁ * (Real.log ‖w + 1‖ - Real.log |a2 + 1|) +
            α₂ * (Real.log ‖w - 1‖ - Real.log |a2 - 1|) +
            α₃ * (Real.log ‖w - (c : ℂ)‖ - Real.log |d2 * (a2 - a1)|)) = π ^ 2 * t := by
        linear_combination 2 * hlog_eq
      dsimp [L]
      field_simp [Real.pi_ne_zero]
      linear_combination hlog2 - (π * (γ₂ t).im - 2 * Real.log 2) * hsum_α
    have hdiff0 := hcomb.congr' hrew
    have hdiff0' : Tendsto (fun t ↦ L - ((γ₂ t).im - π / 2 * t)) atTop (𝓝 0) := by
      simpa [Real.pi_ne_zero] using hdiff0.div_const π
    simpa using (tendsto_const_nhds (x := L)).sub hdiff0'
  have hy_div : Tendsto (fun t ↦ (γ₂ t).im / t) atTop (𝓝 (π / 2)) := by
    have hL_div : Tendsto (fun t : ℝ ↦ ((γ₂ t).im - π / 2 * t) / t) atTop (𝓝 0) :=
      hy_sub.div_atTop tendsto_id
    have hev : ∀ᶠ t : ℝ in atTop,
        ((γ₂ t).im - π / 2 * t) / t + π / 2 = (γ₂ t).im / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ne_of_gt ht]
      ring
    simpa using (hL_div.add_const (π / 2)).congr' hev
  exact ⟨hx, hy_sub, hy_div⟩

/-! ### Section 2: Asymmetric Benchmark (`d₁ = 2 / 3`, `d₂ = 1 / 3`) -/

private lemma sin_poly9_bounds {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 ≤ Real.sin y ∧
      Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 := by
  have h1 : ∀ x ∈ Ici (0 : ℝ),
      0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
    intro x hx
    have hmono : MonotoneOn (fun u : ℝ ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_const.sub (continuous_pow 2 |>.div_const 2)).add
          (continuous_pow 4 |>.div_const 24)).sub Real.continuous_cos |>.continuousOn
      · intro u _
        exact (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
            |>.differentiableAt.differentiableWithinAt
      · intro u hu
        have hder := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
        have hd : deriv (fun v : ℝ ↦ (1 - v ^ 2 / 2 + v ^ 4 / 24) - Real.cos v) u =
            Real.sin u - (u - u ^ 3 / 6) := by
          rw [show deriv (fun v : ℝ ↦ (1 - v ^ 2 / 2 + v ^ 4 / 24) - Real.cos v) u = _ from
            hder.deriv]
          ring
        rw [hd]
        linarith [Real.sin_ge_sub_cube (interior_subset hu)]
    have h0 : (1 - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 4 / 24) - Real.cos 0 = 0 := by norm_num
    linarith [hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx (show (0 : ℝ) ≤ x from hx)]
  have h2 : ∀ x ∈ Ici (0 : ℝ),
      0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := by
    intro x hx
    have hmono : MonotoneOn (fun u : ℝ ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_id.sub (continuous_pow 3 |>.div_const 6)).add
          (continuous_pow 5 |>.div_const 120)).sub Real.continuous_sin).continuousOn
      · intro u _
        exact ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u))
            |>.differentiableAt.differentiableWithinAt
      · intro u hu
        have hder := (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
        have hd : deriv (fun v : ℝ ↦ (v - v ^ 3 / 6 + v ^ 5 / 120) - Real.sin v) u =
            (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u := by
          rw [show deriv (fun v : ℝ ↦ (v - v ^ 3 / 6 + v ^ 5 / 120) - Real.sin v) u = _ from
            hder.deriv]
          ring
        rw [hd]
        exact h1 u (interior_subset hu)
    have h0 : ((0 : ℝ) - (0 : ℝ) ^ 3 / 6 + (0 : ℝ) ^ 5 / 120) - Real.sin 0 = 0 := by norm_num
    linarith [hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx (show (0 : ℝ) ≤ x from hx)]
  have h3 : ∀ x ∈ Ici (0 : ℝ),
      0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
    intro x hx
    have hmono : MonotoneOn
        (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub (((continuous_const.sub
          (continuous_pow 2 |>.div_const 2)).add (continuous_pow 4 |>.div_const 24)).sub
          (continuous_pow 6 |>.div_const 720))).continuousOn
      · intro u _
        exact ((Real.hasDerivAt_cos u).sub ((((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
          ((hasDerivAt_pow 6 u).div_const 720))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hder := (Real.hasDerivAt_cos u).sub ((((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
          ((hasDerivAt_pow 6 u).div_const 720))
        have hd : deriv
            (fun v : ℝ ↦ Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720)) u =
            (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u := by
          rw [show deriv
              (fun v : ℝ ↦ Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720)) u = _ from
            hder.deriv]
          ring
        rw [hd]
        exact h2 u (interior_subset hu)
    have h0 : Real.cos 0 - (1 - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 4 / 24 - (0 : ℝ) ^ 6 / 720) = 0 := by
      norm_num
    linarith [hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx (show (0 : ℝ) ≤ x from hx)]
  have h4 : ∀ x ∈ Ici (0 : ℝ),
      0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
    intro x hx
    have hmono : MonotoneOn
        (fun u : ℝ ↦ Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sin.sub ((((continuous_id.sub
          (continuous_pow 3 |>.div_const 6)).add (continuous_pow 5 |>.div_const 120)).sub
          (continuous_pow 7 |>.div_const 5040)))).continuousOn
      · intro u _
        exact ((Real.hasDerivAt_sin u).sub (((((hasDerivAt_id u).sub
          ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120)).sub
          ((hasDerivAt_pow 7 u).div_const 5040)))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hder := (Real.hasDerivAt_sin u).sub (((((hasDerivAt_id u).sub
          ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120)).sub
          ((hasDerivAt_pow 7 u).div_const 5040)))
        have hd : deriv
            (fun v : ℝ ↦ Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040)) u =
            Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) := by
          rw [show deriv
              (fun v : ℝ ↦ Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040)) u = _ from
            hder.deriv]
          ring
        rw [hd]
        exact h3 u (interior_subset hu)
    have h0 : Real.sin 0 - ((0 : ℝ) - (0 : ℝ) ^ 3 / 6 + (0 : ℝ) ^ 5 / 120 -
        (0 : ℝ) ^ 7 / 5040) = 0 := by norm_num
    linarith [hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx (show (0 : ℝ) ≤ x from hx)]
  have h5 : ∀ x ∈ Ici (0 : ℝ),
      0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x := by
    intro x hx
    have hmono : MonotoneOn
        (fun u : ℝ ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u)
        (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((((continuous_const.sub (continuous_pow 2 |>.div_const 2)).add
          (continuous_pow 4 |>.div_const 24)).sub (continuous_pow 6 |>.div_const 720)).add
          (continuous_pow 8 |>.div_const 40320)).sub Real.continuous_cos).continuousOn
      · intro u _
        exact ((((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
          ((hasDerivAt_pow 8 u).div_const 40320)).sub (Real.hasDerivAt_cos u))
            |>.differentiableAt.differentiableWithinAt
      · intro u hu
        have hder := (((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
          ((hasDerivAt_pow 8 u).div_const 40320)).sub (Real.hasDerivAt_cos u)
        have hd : deriv
            (fun v : ℝ ↦ (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320) -
              Real.cos v) u =
            Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) := by
          rw [show deriv
              (fun v : ℝ ↦ (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320) -
                Real.cos v) u = _ from hder.deriv]
          ring
        rw [hd]
        exact h4 u (interior_subset hu)
    have h0 : (1 - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 4 / 24 - (0 : ℝ) ^ 6 / 720 +
        (0 : ℝ) ^ 8 / 40320) - Real.cos 0 = 0 := by norm_num
    linarith [hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx (show (0 : ℝ) ≤ x from hx)]
  have h6 : ∀ x ∈ Ici (0 : ℝ),
      0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x := by
    intro x hx
    have hmono : MonotoneOn
        (fun u : ℝ ↦ (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u)
        (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((((continuous_id.sub (continuous_pow 3 |>.div_const 6)).add
          (continuous_pow 5 |>.div_const 120)).sub (continuous_pow 7 |>.div_const 5040)).add
          (continuous_pow 9 |>.div_const 362880)).sub Real.continuous_sin).continuousOn
      · intro u _
        exact ((((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
          ((hasDerivAt_pow 9 u).div_const 362880)).sub (Real.hasDerivAt_sin u))
            |>.differentiableAt.differentiableWithinAt
      · intro u hu
        have hder := (((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
          ((hasDerivAt_pow 9 u).div_const 362880)).sub (Real.hasDerivAt_sin u)
        have hd : deriv
            (fun v : ℝ ↦ (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 + v ^ 9 / 362880) -
              Real.sin v) u =
            (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u := by
          rw [show deriv
              (fun v : ℝ ↦ (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 + v ^ 9 / 362880) -
                Real.sin v) u = _ from hder.deriv]
          ring
        rw [hd]
        exact h5 u (interior_subset hu)
    have h0 : ((0 : ℝ) - (0 : ℝ) ^ 3 / 6 + (0 : ℝ) ^ 5 / 120 - (0 : ℝ) ^ 7 / 5040 +
        (0 : ℝ) ^ 9 / 362880) - Real.sin 0 = 0 := by norm_num
    linarith [hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx (show (0 : ℝ) ≤ x from hx)]
  exact ⟨by linarith [h4 y hy], by linarith [h6 y hy]⟩

private lemma sin_poly9_upper_of_Icc {y a b : ℝ} (ha : 0 ≤ a) (hlo : a ≤ y) (hhi : y ≤ b) :
    Real.sin y ≤ b - a ^ 3 / 6 + b ^ 5 / 120 - a ^ 7 / 5040 + b ^ 9 / 362880 := by
  have hy : 0 ≤ y := le_trans ha hlo
  have h1 := (sin_poly9_bounds hy).2
  have h3 := pow_le_pow_left₀ ha hlo 3
  have h5 := pow_le_pow_left₀ hy hhi 5
  have h7 := pow_le_pow_left₀ ha hlo 7
  have h9 := pow_le_pow_left₀ hy hhi 9
  linarith

private lemma sin_poly9_lower_of_Icc {y a b : ℝ} (ha : 0 ≤ a) (hlo : a ≤ y) (hhi : y ≤ b) :
    a - b ^ 3 / 6 + a ^ 5 / 120 - b ^ 7 / 5040 ≤ Real.sin y := by
  have hy : 0 ≤ y := le_trans ha hlo
  have h1 := (sin_poly9_bounds hy).1
  have h3 := pow_le_pow_left₀ hy hhi 3
  have h5 := pow_le_pow_left₀ ha hlo 5
  have h7 := pow_le_pow_left₀ hy hhi 7
  linarith

private lemma sqrt_two_fifths_bounds :
    (0.63245 : ℝ) < Real.sqrt (2 / 5) ∧ Real.sqrt (2 / 5) < 0.63246 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.63245)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.63246)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma twoFingerBenchmark_exact_coords :
    twoFingerStationaryLeft (2 / 3) (1 / 3) = -Real.sqrt (5 / 18) ∧
      twoFingerStationaryRight (2 / 3) (1 / 3) = Real.sqrt (32 / 45) ∧
      twoFingerAsymptoticX1 (2 / 3) (1 / 3)
        (twoFingerStationaryLeft (2 / 3) (1 / 3)) (twoFingerStationaryRight (2 / 3) (1 / 3)) =
        (10 * Real.sqrt (2 / 5) - 26) / 53 ∧
      twoFingerAsymptoticX2 (2 / 3) (1 / 3)
        (twoFingerStationaryLeft (2 / 3) (1 / 3)) (twoFingerStationaryRight (2 / 3) (1 / 3)) =
        (26 + 10 * Real.sqrt (2 / 5)) / 53 := by
  have hL : twoFingerStationaryLeft (2 / 3) (1 / 3) = -Real.sqrt (5 / 18) := by
    rw [twoFingerStationaryLeft_apply]; norm_num
  have hR : twoFingerStationaryRight (2 / 3) (1 / 3) = Real.sqrt (32 / 45) := by
    rw [twoFingerStationaryRight_apply]; norm_num
  set s := Real.sqrt (2 / 5)
  have hs_sq : s ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hsqrt518 : Real.sqrt (5 / 18) = (5 / 6) * s := by
    have : 5 / 18 = ((5 / 6) * s) ^ 2 := by nlinarith [hs_sq]
    rw [this, Real.sqrt_sq (by positivity)]
  have hsqrt3245 : Real.sqrt (32 / 45) = (4 / 3) * s := by
    have : 32 / 45 = ((4 / 3) * s) ^ 2 := by nlinarith [hs_sq]
    rw [this, Real.sqrt_sq (by positivity)]
  have hdiv_p : (1 + -(5 / 6 * s)) * (1 + 4 / 3 * s) /
      (1 + (2 / 3 * (4 / 3 * s) + 1 / 3 * -(5 / 6 * s))) =
      (1 + -(5 / 6 * s)) * (1 + 4 / 3 * s) * (90 * (18 - 11 * s) / 1378) := by
    rw [div_eq_mul_inv]; congr 1
    exact inv_eq_of_mul_eq_one_right (by linear_combination -605 / 1378 * hs_sq)
  have hdiv_m : (1 - -(5 / 6 * s)) * (1 - 4 / 3 * s) /
      (1 - (2 / 3 * (4 / 3 * s) + 1 / 3 * -(5 / 6 * s))) =
      (1 - -(5 / 6 * s)) * (1 - 4 / 3 * s) * (90 * (18 + 11 * s) / 1378) := by
    rw [div_eq_mul_inv]; congr 1
    exact inv_eq_of_mul_eq_one_right (by linear_combination -605 / 1378 * hs_sq)
  have hx1_exact :
      twoFingerAsymptoticX1 (2 / 3) (1 / 3)
        (twoFingerStationaryLeft (2 / 3) (1 / 3)) (twoFingerStationaryRight (2 / 3) (1 / 3)) =
        (10 * s - 26) / 53 := by
    rw [hL, hR, hsqrt518, hsqrt3245, twoFingerAsymptoticX1_apply, twoFingerAlpha3_apply,
      twoFingerAlpha1_apply, twoFingerZeroPoint_apply, hdiv_p]
    linear_combination ((1100 * s - 2295) / 1378) * hs_sq
  have hx2_exact :
      twoFingerAsymptoticX2 (2 / 3) (1 / 3)
        (twoFingerStationaryLeft (2 / 3) (1 / 3)) (twoFingerStationaryRight (2 / 3) (1 / 3)) =
        (26 + 10 * s) / 53 := by
    rw [hL, hR, hsqrt518, hsqrt3245, twoFingerAsymptoticX2_apply, twoFingerAlpha3_apply,
      twoFingerAlpha2_apply, twoFingerZeroPoint_apply, hdiv_m]
    linear_combination ((1100 * s + 2295) / 1378) * hs_sq
  exact ⟨hL, hR, hx1_exact, hx2_exact⟩

private lemma twoFingerBenchmark_arcsin1 :
    |2 / π * Real.arcsin (-Real.sqrt (5 / 18)) - (-0.3534)| < 1 / 10000 := by
  rcases sqrt_two_fifths_bounds with ⟨hs_lo, hs_hi⟩
  have hsqrt518 : Real.sqrt (5 / 18) = (5 / 6) * Real.sqrt (2 / 5) := by
    have hsq : 5 / 18 = ((5 / 6) * Real.sqrt (2 / 5)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  rw [Real.arcsin_neg]
  have hlo : (0.35335 : ℝ) ≤ 2 / π * Real.arcsin (Real.sqrt (5 / 18)) := by
    have hy_lo : (0.55504 : ℝ) ≤ π / 2 * 0.35335 := by linarith
    have hy_hi : π / 2 * 0.35335 ≤ (0.555041 : ℝ) := by linarith
    have hup := sin_poly9_upper_of_Icc (by norm_num : (0 : ℝ) ≤ 0.55504) hy_lo hy_hi
    have hnum : (0.555041 : ℝ) - 0.55504 ^ 3 / 6 + 0.555041 ^ 5 / 120 -
        0.55504 ^ 7 / 5040 + 0.555041 ^ 9 / 362880 ≤ (5 / 6) * 0.63245 := by norm_num
    have hsin_lt : Real.sin (π / 2 * 0.35335) ≤ Real.sqrt (5 / 18) := by
      rw [hsqrt518]; linarith
    have hle := (Real.le_arcsin_iff_sin_le
      ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.sqrt_nonneg (5 / 18 : ℝ)], by rw [hsqrt518]; linarith⟩).mpr hsin_lt
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have hhi : 2 / π * Real.arcsin (Real.sqrt (5 / 18)) ≤ (0.35349 : ℝ) := by
    have hy_lo : (0.55526 : ℝ) ≤ π / 2 * 0.35349 := by linarith
    have hy_hi : π / 2 * 0.35349 ≤ (0.555261 : ℝ) := by linarith
    have hdn := sin_poly9_lower_of_Icc (by norm_num : (0 : ℝ) ≤ 0.55526) hy_lo hy_hi
    have hnum : (5 / 6 : ℝ) * 0.63246 ≤ 0.55526 - 0.555261 ^ 3 / 6 +
        0.55526 ^ 5 / 120 - 0.555261 ^ 7 / 5040 := by norm_num
    have hsin_gt : Real.sqrt (5 / 18) ≤ Real.sin (π / 2 * 0.35349) := by
      rw [hsqrt518]; linarith
    have hge := (Real.arcsin_le_iff_le_sin
      ⟨by linarith [Real.sqrt_nonneg (5 / 18 : ℝ)], by rw [hsqrt518]; linarith⟩
      ⟨by linarith, by linarith⟩).mpr hsin_gt
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  rw [abs_lt]
  constructor <;> linarith

private lemma twoFingerBenchmark_arcsin2 :
    |2 / π * Real.arcsin (Real.sqrt (32 / 45)) - 0.6387| < 1 / 10000 := by
  rcases sqrt_two_fifths_bounds with ⟨hs_lo, hs_hi⟩
  have hsqrt3245 : Real.sqrt (32 / 45) = (4 / 3) * Real.sqrt (2 / 5) := by
    have hsq : 32 / 45 = ((4 / 3) * Real.sqrt (2 / 5)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hlo : (0.63865 : ℝ) ≤ 2 / π * Real.arcsin (Real.sqrt (32 / 45)) := by
    have hy_lo : (1.003188 : ℝ) ≤ π / 2 * 0.63865 := by linarith
    have hy_hi : π / 2 * 0.63865 ≤ (1.00319 : ℝ) := by linarith
    have hup := sin_poly9_upper_of_Icc (by norm_num : (0 : ℝ) ≤ 1.003188) hy_lo hy_hi
    have hnum : (1.00319 : ℝ) - 1.003188 ^ 3 / 6 + 1.00319 ^ 5 / 120 -
        1.003188 ^ 7 / 5040 + 1.00319 ^ 9 / 362880 ≤ (4 / 3) * 0.63245 := by norm_num
    have hsin_lt : Real.sin (π / 2 * 0.63865) ≤ Real.sqrt (32 / 45) := by
      rw [hsqrt3245]; linarith
    have hle := (Real.le_arcsin_iff_sin_le
      ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.sqrt_nonneg (32 / 45 : ℝ)], by rw [hsqrt3245]; linarith⟩).mpr hsin_lt
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have hhi : 2 / π * Real.arcsin (Real.sqrt (32 / 45)) ≤ (0.63879 : ℝ) := by
    have hy_lo : (1.003408 : ℝ) ≤ π / 2 * 0.63879 := by linarith
    have hy_hi : π / 2 * 0.63879 ≤ (1.00341 : ℝ) := by linarith
    have hdn := sin_poly9_lower_of_Icc (by norm_num : (0 : ℝ) ≤ 1.003408) hy_lo hy_hi
    have hnum : (4 / 3 : ℝ) * 0.63246 ≤ 1.003408 - 1.00341 ^ 3 / 6 +
        1.003408 ^ 5 / 120 - 1.00341 ^ 7 / 5040 := by norm_num
    have hsin_gt : Real.sqrt (32 / 45) ≤ Real.sin (π / 2 * 0.63879) := by
      rw [hsqrt3245]; linarith
    have hge := (Real.arcsin_le_iff_le_sin
      ⟨by linarith [Real.sqrt_nonneg (32 / 45 : ℝ)], by rw [hsqrt3245]; linarith⟩
      ⟨by linarith, by linarith⟩).mpr hsin_gt
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-- Exact algebraic values and four-decimal numerical enclosures for the asymmetric two-finger
stationary solution with `d₁ = 2 / 3` and `d₂ = 1 / 3`. -/
theorem twoFingerBenchmark_twoThirds_oneThird :
    twoFingerStationaryLeft (2 / 3) (1 / 3) = -Real.sqrt (5 / 18) ∧
      twoFingerStationaryRight (2 / 3) (1 / 3) = Real.sqrt (32 / 45) ∧
      twoFingerAsymptoticX1 (2 / 3) (1 / 3)
        (twoFingerStationaryLeft (2 / 3) (1 / 3)) (twoFingerStationaryRight (2 / 3) (1 / 3)) =
        (10 * Real.sqrt (2 / 5) - 26) / 53 ∧
      twoFingerAsymptoticX2 (2 / 3) (1 / 3)
        (twoFingerStationaryLeft (2 / 3) (1 / 3)) (twoFingerStationaryRight (2 / 3) (1 / 3)) =
        (26 + 10 * Real.sqrt (2 / 5)) / 53 ∧
      |2 / π * Real.arcsin (twoFingerStationaryLeft (2 / 3) (1 / 3)) - (-0.3534)| < 1 / 10000 ∧
      |2 / π * Real.arcsin (twoFingerStationaryRight (2 / 3) (1 / 3)) - 0.6387| < 1 / 10000 ∧
      |twoFingerAsymptoticX1 (2 / 3) (1 / 3)
        (twoFingerStationaryLeft (2 / 3) (1 / 3)) (twoFingerStationaryRight (2 / 3) (1 / 3)) -
        (-0.3712)| < 1 / 10000 ∧
      |twoFingerAsymptoticX2 (2 / 3) (1 / 3)
        (twoFingerStationaryLeft (2 / 3) (1 / 3)) (twoFingerStationaryRight (2 / 3) (1 / 3)) -
        0.6099| < 1 / 10000 := by
  rcases twoFingerBenchmark_exact_coords with ⟨hL, hR, hx1, hx2⟩
  rcases sqrt_two_fifths_bounds with ⟨hs_lo, hs_hi⟩
  refine ⟨hL, hR, hx1, hx2, ?_, ?_, ?_, ?_⟩
  · rw [hL]; exact twoFingerBenchmark_arcsin1
  · rw [hR]; exact twoFingerBenchmark_arcsin2
  · rw [hx1, abs_lt]; constructor <;> linarith
  · rw [hx2, abs_lt]; constructor <;> linarith

end Papers.arxiv_1107_1915
