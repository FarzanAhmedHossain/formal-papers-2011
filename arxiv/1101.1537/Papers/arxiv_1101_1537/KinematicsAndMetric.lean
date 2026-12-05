module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rafie-Rad, "Time-Optimal solutions of
   Parallel Navigation and Finsler geodesics", arXiv:1101.1537 (v1),
   https://arxiv.org/abs/1101.1537v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.AlphaBeta
public import PaperLib.Geometry.Finsler.Cartan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Parallel-Navigation Kinematics and the Matsumoto Guidance Metric

Relative guidance kinematics, the control-dependent Matsumoto Finsler metric of parallel
navigation, planar polar guidance equations, general $n$-dimensional parallel-navigation
trajectories, and unit-speed indicatrix normalization under standard Lean axioms.

## Main declarations

- **Relative kinematics**: `rangeVec`, `rM_eq_sub_rangeVec`, `relVel`, `hasDerivAt_rangeVec`,
  `closingVel`, `norm_closingVel`.
- **Navigation Matsumoto & zero-lead metrics**: `navFinslerMetric`, `navFinslerMetric_smul_pos`,
  `navFinslerMetric_pos`, `zeroLeadMetric`, `navIndicatrix`, `zeroLeadMetric_le_navFinslerMetric`,
  `zeroLeadMetric_le_navFinslerMetric_of_norm_lt`, `integral_zeroLeadMetric_le_navFinslerMetric`.
- **Matsumoto $(\alpha,\beta)$ bridge & strong convexity**: `navFinslerMetric_eq_matsumotoNorm`,
  `navFinslerMetric_eq_matsumotoMetric`, `isMinkowskiNorm_navFinslerMetric_of_two_mul_norm_lt`,
  `isMinkowskiNorm_navFinslerMetric_iff`, `isSmoothFinslerMetricOn_navFinslerMetric`,
  `isSmoothFinslerMetricOn_zeroLeadMetric`, `isSmoothFinslerMetric_navFinslerMetric_const`.
- **Planar polar & $n$-dimensional parallel navigation**: `planarUnit`,
  `planar_polar_guidance_radial`, `planar_polar_guidance_transverse`,
  `planar_polar_guidance_lam_deriv_eq_zero_iff`, `exists_pursuerVel_iff_transverse_norm`,
  `IsParallelNavSolution`, `IsParallelNavSolution.deriv_eq`, `IsParallelNavSolution.norm_deriv_eq`,
  `IsParallelNavSolution.hasDerivAt_norm`, `IsParallelNavSolution.inner_pos_neg`,
  `isParallelNavSolution_of_planar_polar`.
- **Indicatrix normalization & physical-time velocity analysis**:
  `IsParallelNavSolution.navFinslerMetric_closingVel_eq_one`,
  `IsParallelNavSolution.closingVel_mem_navIndicatrix`,
  `IsParallelNavSolution.navFinslerMetric_deriv_eq`,
  `IsParallelNavSolution.navFinslerMetric_deriv_eq_one_iff`,
  `navFinslerMetric_relVel_ne_one_planar_counterexample`, `exists_unitSpeed_reparam_of_pos`,
  `IsParallelNavSolution.exists_unitIndicatrix_reparam`.

## Source correspondence (`arXiv:1101.1537v1`)

- Section 1 (Equation (1), Theorem 1.1, indicatrix $S({\bf r}, \delta)$): `rangeVec`,
  `rM_eq_sub_rangeVec`, `relVel`, `closingVel`, `navFinslerMetric`, `navIndicatrix`,
  `exists_unitSpeed_reparam_of_pos`, `IsParallelNavSolution.exists_unitIndicatrix_reparam`.
- Section 2 (Matsumoto $(\alpha, \beta)$ identification $F = \alpha^2 / (\alpha - \beta)$):
  `navFinslerMetric_eq_matsumotoNorm`, `isMinkowskiNorm_navFinslerMetric_iff`,
  `isSmoothFinslerMetricOn_navFinslerMetric`.
- Subsection 2.1 (Equations (6)–(7)): `planarUnit`,
  `planar_polar_guidance_radial`, `planar_polar_guidance_transverse`,
  `planar_polar_guidance_lam_deriv_eq_zero_iff`, `IsParallelNavSolution`.
- Subsection 4.1 (proof of Theorem 1.1) & Subsection 4.2 ($F_0 \le F_\delta$):
  `IsParallelNavSolution.navFinslerMetric_closingVel_eq_one`,
  `IsParallelNavSolution.navFinslerMetric_deriv_eq`,
  `navFinslerMetric_relVel_ne_one_planar_counterexample`, `exists_unitSpeed_reparam_of_pos`,
  `zeroLeadMetric_le_navFinslerMetric`.

## Formalization notes

In `arXiv:1101.1537v1`, Section 1 defines the range ${\bf r} = {\bf r}_T - {\bf r}_M$, relative
velocity ${\bf v} = \dot{\bf r} = {\bf v}_T - {\bf v}_M$, closing velocity
${\bf v}_C = -\dot{\bf r}$, and Finsler metric
$F({\bf r}, {\bf v}, \delta) = |{\bf v}|^2 / (v_M \cos\delta\,|{\bf v}| - \langle {\bf v},
{\bf v}_T \rangle)$ (Equation (1)), and Theorem 1.1 asserts that a parallel-navigation trajectory
can be reparametrized so that $F({\bf r}(t), {\bf v}(t), \delta(t)) = 1$. In Subsection 4.1,
however, the calculation writes $|{\bf v}| = v_M \cos\delta - \langle {\bf v}_T, {\bf v} \rangle /
|{\bf v}|$ directly in physical time without reparametrizing $t$. Because $\dot{\bf r}$ points
opposite to ${\bf r}$ when $\dot{r} < 0$, that sign holds for ${\bf v}_C = -\dot{\bf r}$
(`IsParallelNavSolution.navFinslerMetric_closingVel_eq_one`), whereas for ${\bf v} = \dot{\bf r}$
along unit line-of-sight ${\bf u}_0$ one has $F({\bf r}(t), \dot{\bf r}(t), \delta(t)) =
(v_M \cos\delta - \langle {\bf v}_T, {\bf u}_0 \rangle) / (v_M \cos\delta + \langle {\bf v}_T,
{\bf u}_0 \rangle)$ (`IsParallelNavSolution.navFinslerMetric_deriv_eq`), which differs from $1$
whenever $\langle {\bf v}_T, {\bf u}_0 \rangle \neq 0$
(`navFinslerMetric_relVel_ne_one_planar_counterexample`). Arc-length reparametrization restores
$F({\bf r}(\tau(s)), \frac{d}{ds}({\bf r}(\tau(s))), \delta(\tau(s))) = 1$ verbatim
(`exists_unitSpeed_reparam_of_pos`, `IsParallelNavSolution.exists_unitIndicatrix_reparam`).
-/

@[expose] public section
open Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace
namespace Papers.arxiv_1101_1537

/-! ### 1. Relative Kinematics, Range Vector, and Closing Velocity -/
section RelativeKinematics
variable {n : ℕ}

/-- Range vector `r = rT - rM` from the pursuer position `rM` to the target position `rT`. -/
def rangeVec (rT rM : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := rT - rM
/-- Definitional formula for `rangeVec`. -/
theorem rangeVec_def : rangeVec (n := n) = fun rT rM ↦ rT - rM := rfl
/-- Evaluation of `rangeVec rT rM`. -/
@[simp, grind =] theorem rangeVec_apply (rT rM : EuclideanSpace ℝ (Fin n)) :
    rangeVec rT rM = rT - rM := rfl
/-- Recovering the pursuer position `rM = rT - rangeVec rT rM` from target position and range. -/
@[grind =] theorem rM_eq_sub_rangeVec (rT rM : EuclideanSpace ℝ (Fin n)) :
    rT - rangeVec rT rM = rM := sub_sub_self rT rM
/-- Recovering the target position `rT = rM + rangeVec rT rM` from pursuer position and range. -/
@[grind =] theorem rT_eq_add_rangeVec (rT rM : EuclideanSpace ℝ (Fin n)) :
    rM + rangeVec rT rM = rT := add_sub_cancel rM rT
/-- Relative velocity `v = vT - vM` between target velocity `vT` and pursuer velocity `vM`. -/
def relVel (vT vM : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := vT - vM
/-- Definitional formula for `relVel`. -/
theorem relVel_def : relVel (n := n) = fun vT vM ↦ vT - vM := rfl
/-- Evaluation of `relVel vT vM`. -/
@[simp, grind =] theorem relVel_apply (vT vM : EuclideanSpace ℝ (Fin n)) :
    relVel vT vM = vT - vM := rfl
/-- Recovering the pursuer velocity `vM = vT - relVel vT vM`. -/
@[grind =] theorem vM_eq_sub_relVel (vT vM : EuclideanSpace ℝ (Fin n)) :
    vT - relVel vT vM = vM := sub_sub_self vT vM
/-- Time derivative of the range trajectory `t ↦ rangeVec (rT t) (rM t)` equals `relVel vT vM`. -/
theorem hasDerivAt_rangeVec {rT rM : ℝ → EuclideanSpace ℝ (Fin n)}
    {vT vM : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hT : HasDerivAt rT vT t) (hM : HasDerivAt rM vM t) :
    HasDerivAt (fun s ↦ rangeVec (rT s) (rM s)) (relVel vT vM) t := hT.sub hM
/-- Pointwise `deriv` formula for `t ↦ rangeVec (rT t) (rM t)`. -/
theorem deriv_rangeVec {rT rM : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hT : DifferentiableAt ℝ rT t) (hM : DifferentiableAt ℝ rM t) :
    deriv (fun s ↦ rangeVec (rT s) (rM s)) t = relVel (deriv rT t) (deriv rM t) :=
  (hasDerivAt_rangeVec hT.hasDerivAt hM.hasDerivAt).deriv
/-- Closing velocity `vC(t) = -deriv r t` along a range trajectory `r`. -/
noncomputable def closingVel (r : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := -deriv r t
/-- Definitional formula for `closingVel`. -/
theorem closingVel_def (r : ℝ → EuclideanSpace ℝ (Fin n)) : closingVel r = fun t ↦ -deriv r t := rfl
/-- Evaluation of `closingVel r t`. -/
@[simp, grind =] theorem closingVel_apply (r : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    closingVel r t = -deriv r t := rfl
/-- Euclidean norm of `closingVel r t` coincides with `‖deriv r t‖`. -/
@[grind =] theorem norm_closingVel (r : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖closingVel r t‖ = ‖deriv r t‖ := norm_neg (deriv r t)
/-- Along differentiable target and pursuer trajectories, `closingVel` equals `vM - vT`. -/
theorem closingVel_rangeVec {rT rM : ℝ → EuclideanSpace ℝ (Fin n)}
    {vT vM : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hT : HasDerivAt rT vT t) (hM : HasDerivAt rM vM t) :
    closingVel (fun s ↦ rangeVec (rT s) (rM s)) t = vM - vT := by
  rw [closingVel_apply, (hasDerivAt_rangeVec hT hM).deriv, relVel_apply, neg_sub]
end RelativeKinematics

/-! ### 2. Parallel-Navigation Matsumoto Metric, Indicatrix, and Zero-Lead Metric -/

section NavigationMetric
variable {n : ℕ}

section Explicit
variable (vM : ℝ) (vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Control-dependent Matsumoto metric `F(r, v, δ) = ‖v‖^2 / (vM * cos δ * ‖v‖ - ⟪v, vT r⟫)`. -/
noncomputable def navFinslerMetric (δ : ℝ) (r v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if v = 0 then 0 else ‖v‖ ^ 2 / (vM * Real.cos δ * ‖v‖ - inner ℝ v (vT r))
/-- Definitional formula for `navFinslerMetric`. -/
theorem navFinslerMetric_def (δ : ℝ) : navFinslerMetric vM vT δ = fun r v ↦
    if v = 0 then 0 else ‖v‖ ^ 2 / (vM * Real.cos δ * ‖v‖ - inner ℝ v (vT r)) := rfl
/-- Pointwise evaluation of `navFinslerMetric` at `(r, v)`. -/
@[simp, grind =] theorem navFinslerMetric_apply (δ : ℝ) (r v : EuclideanSpace ℝ (Fin n)) :
    navFinslerMetric vM vT δ r v =
      if v = 0 then 0 else ‖v‖ ^ 2 / (vM * Real.cos δ * ‖v‖ - inner ℝ v (vT r)) := rfl
/-- `navFinslerMetric` vanishes at the zero tangent vector. -/
theorem navFinslerMetric_zero (δ : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    navFinslerMetric vM vT δ r 0 = 0 := by simp
/-- Evaluation of `navFinslerMetric` at a nonzero tangent vector `v ≠ 0`. -/
theorem navFinslerMetric_ne_zero (δ : ℝ) (r : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    navFinslerMetric vM vT δ r v = ‖v‖ ^ 2 / (vM * Real.cos δ * ‖v‖ - inner ℝ v (vT r)) := by
  simp [hv]
/-- Positive `1`-homogeneity of `navFinslerMetric` for strictly positive scalars `0 < c`. -/
theorem navFinslerMetric_smul_pos (δ : ℝ) (r v : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c) :
    navFinslerMetric vM vT δ r (c • v) = c * navFinslerMetric vM vT δ r v := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [navFinslerMetric_ne_zero vM vT δ r (smul_ne_zero hc.ne' hv),
      navFinslerMetric_ne_zero vM vT δ r hv, norm_smul, Real.norm_of_nonneg hc.le,
      real_inner_smul_left, show (c * ‖v‖) ^ 2 = c * (c * ‖v‖ ^ 2) by ring,
      show vM * Real.cos δ * (c * ‖v‖) - c * inner ℝ v (vT r) =
        c * (vM * Real.cos δ * ‖v‖ - inner ℝ v (vT r)) by ring,
      mul_div_mul_left _ _ hc.ne', mul_div_assoc]
/-- Nonnegative `1`-homogeneity of `navFinslerMetric` for `0 ≤ c`. -/
theorem navFinslerMetric_smul_nonneg (δ : ℝ) (r v : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 ≤ c) :
    navFinslerMetric vM vT δ r (c • v) = c * navFinslerMetric vM vT δ r v := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · exact navFinslerMetric_smul_pos vM vT δ r v hc_pos
/-- Zero-lead Matsumoto metric `F_0(r, v) = navFinslerMetric vM vT 0 r v` (`δ = 0`). -/
noncomputable def zeroLeadMetric (r v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  navFinslerMetric vM vT 0 r v
/-- Definitional formula for `zeroLeadMetric`. -/
theorem zeroLeadMetric_def : zeroLeadMetric vM vT = navFinslerMetric vM vT 0 := rfl
/-- Evaluation of `zeroLeadMetric` in terms of `navFinslerMetric` at `δ = 0`. -/
@[simp, grind =] theorem zeroLeadMetric_apply (r v : EuclideanSpace ℝ (Fin n)) :
    zeroLeadMetric vM vT r v = navFinslerMetric vM vT 0 r v := rfl
/-- Explicit rational formula for `zeroLeadMetric` at any nonzero tangent vector `v ≠ 0`. -/
theorem zeroLeadMetric_eq_of_ne_zero (r : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    zeroLeadMetric vM vT r v = ‖v‖ ^ 2 / (vM * ‖v‖ - inner ℝ v (vT r)) := by
  rw [zeroLeadMetric_apply, navFinslerMetric_ne_zero vM vT 0 r hv, Real.cos_zero, mul_one]
/-- The unit indicatrix `S(r, δ) = {v | navFinslerMetric vM vT δ r v = 1}`. -/
noncomputable def navIndicatrix (δ : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := FinslerGeometry.indicatrix (navFinslerMetric vM vT δ r)
/-- Definitional formula for `navIndicatrix`. -/
theorem navIndicatrix_def (δ : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    navIndicatrix vM vT δ r = FinslerGeometry.indicatrix (navFinslerMetric vM vT δ r) := rfl
/-- Equality `navFinslerMetric vM vT δ r v = zeroLeadMetric vM vT r v` when `cos δ = 1`. -/
theorem navFinslerMetric_eq_zeroLeadMetric_of_cos_eq_one {δ : ℝ} (hcos : Real.cos δ = 1)
    (r v : EuclideanSpace ℝ (Fin n)) :
    navFinslerMetric vM vT δ r v = zeroLeadMetric vM vT r v := by simp [hcos]
end Explicit

section Implicit
variable {vM : ℝ} {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {δ : ℝ}

private lemma nav_denom_pos_of_norm_lt {w v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) (hbound : ‖w‖ < vM * Real.cos δ) :
    0 < vM * Real.cos δ * ‖v‖ - inner ℝ v w := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hcs : inner ℝ v w ≤ ‖v‖ * ‖w‖ := (le_abs_self _).trans (abs_real_inner_le_norm v w)
  linarith [show ‖v‖ * ‖w‖ < vM * Real.cos δ * ‖v‖ by
    simpa only [mul_comm] using mul_lt_mul_of_pos_left hbound hvn]
/-- Strict positivity of `navFinslerMetric` off the origin when `‖vT r‖ < vM * cos δ`. -/
theorem navFinslerMetric_pos {r v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hbound : ‖vT r‖ < vM * Real.cos δ) : 0 < navFinslerMetric vM vT δ r v := by
  rw [navFinslerMetric_ne_zero vM vT δ r hv]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) (nav_denom_pos_of_norm_lt hv hbound)
/-- Nonnegativity of `navFinslerMetric` for all `v` whenever `‖vT r‖ < vM * cos δ`. -/
theorem navFinslerMetric_nonneg {r : EuclideanSpace ℝ (Fin n)}
    (hbound : ‖vT r‖ < vM * Real.cos δ) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ navFinslerMetric vM vT δ r v := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (navFinslerMetric_pos hv hbound).le
/-- Membership characterization for `navIndicatrix`. -/
@[simp, grind =] theorem mem_navIndicatrix {r v : EuclideanSpace ℝ (Fin n)} :
    v ∈ navIndicatrix vM vT δ r ↔ navFinslerMetric vM vT δ r v = 1 := Iff.rfl
/-- Canonical unit normalization `(F(r, v, δ))⁻¹ • v` lands in `navIndicatrix` when `F > 0`. -/
theorem smul_inv_mem_navIndicatrix {r v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hbound : ‖vT r‖ < vM * Real.cos δ) :
    (navFinslerMetric vM vT δ r v)⁻¹ • v ∈ navIndicatrix vM vT δ r := by
  have hpos := navFinslerMetric_pos hv hbound
  rw [mem_navIndicatrix, navFinslerMetric_smul_pos vM vT δ r v (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']
/-- Pointwise lower bound `F_0(r, v) ≤ F_δ(r, v)` when `0 ≤ vM` and denominator is `> 0`. -/
theorem zeroLeadMetric_le_navFinslerMetric {r v : EuclideanSpace ℝ (Fin n)} (hvM : 0 ≤ vM)
    (hden : 0 < vM * Real.cos δ * ‖v‖ - inner ℝ v (vT r)) :
    zeroLeadMetric vM vT r v ≤ navFinslerMetric vM vT δ r v := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [zeroLeadMetric_eq_of_ne_zero vM vT r hv, navFinslerMetric_ne_zero vM vT δ r hv]
    have h1 : vM * Real.cos δ ≤ vM * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one δ) hvM
    have hle : vM * Real.cos δ * ‖v‖ ≤ vM * ‖v‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    exact div_le_div_of_nonneg_left (sq_nonneg ‖v‖) hden (by linarith)
/-- Pointwise bound `F_0(r, v) ≤ F_δ(r, v)` for all `v` when `0 ≤ vM` and `‖vT r‖ < vM * cos δ`. -/
theorem zeroLeadMetric_le_navFinslerMetric_of_norm_lt {r : EuclideanSpace ℝ (Fin n)}
    (hvM : 0 ≤ vM) (hbound : ‖vT r‖ < vM * Real.cos δ) (v : EuclideanSpace ℝ (Fin n)) :
    zeroLeadMetric vM vT r v ≤ navFinslerMetric vM vT δ r v := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact zeroLeadMetric_le_navFinslerMetric hvM (nav_denom_pos_of_norm_lt hv hbound)
end Implicit

/-- Integral cost comparison `∫ F_0(γ, γ̇) ≤ ∫ F_δ(γ, γ̇)` along a curve on `[a, b]`. -/
theorem integral_zeroLeadMetric_le_navFinslerMetric {vM : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ} (hab : a ≤ b) (hvM : 0 ≤ vM)
    (hint₀ : IntervalIntegrable (fun t ↦ zeroLeadMetric vM vT (γ t) (deriv γ t))
      MeasureTheory.volume a b)
    (hintδ : IntervalIntegrable (fun t ↦ navFinslerMetric vM vT (δ t) (γ t) (deriv γ t))
      MeasureTheory.volume a b)
    (hbound : ∀ t ∈ Set.Icc a b, ‖vT (γ t)‖ < vM * Real.cos (δ t)) :
    (∫ t in a..b, zeroLeadMetric vM vT (γ t) (deriv γ t)) ≤
      ∫ t in a..b, navFinslerMetric vM vT (δ t) (γ t) (deriv γ t) :=
  intervalIntegral.integral_mono_on hab hint₀ hintδ fun t ht ↦
    zeroLeadMetric_le_navFinslerMetric_of_norm_lt hvM (hbound t ht) (deriv γ t)
end NavigationMetric

/-! ### 3. Bridge to `FinslerGeometry.matsumotoNorm` and Smooth Strong Convexity -/
section MatsumotoBridge
variable {n : ℕ}
private lemma dotProduct_ofLp_self (v : EuclideanSpace ℝ (Fin n)) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
private lemma posDef_smul_one {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.one_apply, eq_comm], fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hsum : 0 < x ⬝ᵥ x :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rw [star_trivial, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos ha hsum
private lemma inv_smul_one {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = a⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, Matrix.mul_one])
private lemma riemannianNorm_sq_smul_one {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.riemannianNorm ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) v = c * ‖v‖ := by
  rw [FinslerGeometry.riemannianNorm_apply, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_ofLp_self, ← mul_pow, Real.sqrt_sq (mul_nonneg hc.le (norm_nonneg v))]
private lemma covectorNormSq_sq_smul_one {c : ℝ} (hc : 0 < c) (w : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.covectorNormSq ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) ((c ^ 2) • w) =
      (c * ‖w‖) ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  rw [FinslerGeometry.covectorNormSq_apply, inv_smul_one hc2, WithLp.ofLp_smul, smul_mulVec,
    one_mulVec, smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_ofLp_self, mul_pow]

/-- Fiberwise identification of `navFinslerMetric vM vT δ r` with `matsumotoNorm`. -/
theorem navFinslerMetric_eq_matsumotoNorm {vM : ℝ}
    (vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hpos : 0 < vM * Real.cos δ) (r : EuclideanSpace ℝ (Fin n)) :
    let c := (vM * Real.cos δ)⁻¹
    navFinslerMetric vM vT δ r = FinslerGeometry.matsumotoNorm
      ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) ((c ^ 2) • vT r) := by
  intro c; have hc : 0 < c := inv_pos.mpr hpos; have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  ext v; by_cases hv : v = 0
  · subst hv; simp
  · simp only [navFinslerMetric_apply, FinslerGeometry.matsumotoNorm_apply, hv, ↓reduceIte,
      riemannianNorm_sq_smul_one hc v, real_inner_smul_left]
    conv_rhs => rw [real_inner_comm v (vT r)]
    have hden : c * ‖v‖ - c ^ 2 * inner ℝ v (vT r) =
        c ^ 2 * (vM * Real.cos δ * ‖v‖ - inner ℝ v (vT r)) := by
      calc c * ‖v‖ - c ^ 2 * inner ℝ v (vT r)
          = c * (c * (vM * Real.cos δ)) * ‖v‖ - c ^ 2 * inner ℝ v (vT r) := by
            rw [inv_mul_cancel₀ hpos.ne', mul_one]
        _ = c ^ 2 * (vM * Real.cos δ * ‖v‖ - inner ℝ v (vT r)) := by ring
    rw [mul_pow, hden, mul_div_mul_left _ _ hc2]
/-- Global identification of `navFinslerMetric` with `FinslerGeometry.matsumotoMetric`. -/
theorem navFinslerMetric_eq_matsumotoMetric {vM : ℝ}
    (vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hpos : 0 < vM * Real.cos δ) :
    let c := (vM * Real.cos δ)⁻¹
    navFinslerMetric vM vT δ = FinslerGeometry.matsumotoMetric
      (fun _ ↦ (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun r ↦ (c ^ 2) • vT r) := by
  intro c; ext r v; exact congrFun (navFinslerMetric_eq_matsumotoNorm vT hpos r) v

private lemma sq_covector_lt_quarter_iff {vM δ : ℝ} (hpos : 0 < vM * Real.cos δ)
    (w : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.covectorNormSq
        (((vM * Real.cos δ)⁻¹ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (((vM * Real.cos δ)⁻¹ ^ 2) • w) < 1 / 4 ↔ 2 * ‖w‖ < vM * Real.cos δ := by
  have hc : 0 < (vM * Real.cos δ)⁻¹ := inv_pos.mpr hpos
  rw [covectorNormSq_sq_smul_one hc w, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_lt_sq,
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg w)), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    inv_mul_eq_div, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

section ImplicitBridge
variable {vM : ℝ} {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {δ : ℝ}
/-- Sufficient strong-convexity criterion in all dimensions `n` when `2 * ‖vT r‖ < vM * cos δ`. -/
theorem isMinkowskiNorm_navFinslerMetric_of_two_mul_norm_lt {r : EuclideanSpace ℝ (Fin n)}
    (hbound : 2 * ‖vT r‖ < vM * Real.cos δ) :
    FinslerGeometry.IsMinkowskiNorm (navFinslerMetric vM vT δ r) := by
  have hpos : 0 < vM * Real.cos δ := by linarith [norm_nonneg (vT r)]
  rw [navFinslerMetric_eq_matsumotoNorm vT hpos r]
  exact FinslerGeometry.isMinkowskiNorm_matsumotoNorm_of_lt_quarter
    (posDef_smul_one (sq_pos_of_pos (inv_pos.mpr hpos)))
    ((sq_covector_lt_quarter_iff hpos (vT r)).mpr hbound)
/-- Sharp strong-convexity characterization of `navFinslerMetric` in dimensions `n ≥ 2`. -/
theorem isMinkowskiNorm_navFinslerMetric_iff (hn : 2 ≤ n) (hpos : 0 < vM * Real.cos δ)
    (r : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.IsMinkowskiNorm (navFinslerMetric vM vT δ r) ↔
      2 * ‖vT r‖ < vM * Real.cos δ := by
  rw [navFinslerMetric_eq_matsumotoNorm vT hpos r,
    FinslerGeometry.isMinkowskiNorm_matsumotoNorm_iff hn
      (posDef_smul_one (sq_pos_of_pos (inv_pos.mpr hpos))),
    sq_covector_lt_quarter_iff hpos (vT r)]
/-- Smooth Finsler metric theorem for `navFinslerMetric` on `U`. -/
theorem isSmoothFinslerMetricOn_navFinslerMetric {U : Set (EuclideanSpace ℝ (Fin n))}
    (hvT : ContDiffOn ℝ ∞ vT U) (hbound : ∀ r ∈ U, 2 * ‖vT r‖ < vM * Real.cos δ) :
    FinslerGeometry.IsSmoothFinslerMetricOn (navFinslerMetric vM vT δ) U := by
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
  refine ⟨?_, fun r hr ↦ isMinkowskiNorm_navFinslerMetric_of_two_mul_norm_lt (hbound r hr)⟩
  have hnorm : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖) S :=
    FinslerGeometry.isMinkowskiNorm_norm.contDiffOn.comp contDiffOn_snd fun _ hp ↦ hp.2
  have hden : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        vM * Real.cos δ * ‖p.2‖ - inner ℝ p.2 (vT p.1)) S :=
    (contDiffOn_const.mul hnorm).sub
      (contDiffOn_snd.inner ℝ (hvT.comp contDiffOn_fst fun _ hp ↦ hp.1))
  refine ((hnorm.pow 2).div hden fun p hp ↦ ?_).congr fun p hp ↦
    navFinslerMetric_ne_zero vM vT δ p.1 hp.2
  exact (nav_denom_pos_of_norm_lt hp.2 (by linarith [hbound p.1 hp.1, norm_nonneg (vT p.1)])).ne'
/-- Smooth Finsler metric corollary for `zeroLeadMetric vM vT` when `2 * ‖vT r‖ < vM` on `U`. -/
theorem isSmoothFinslerMetricOn_zeroLeadMetric {U : Set (EuclideanSpace ℝ (Fin n))}
    (hvT : ContDiffOn ℝ ∞ vT U) (hbound : ∀ r ∈ U, 2 * ‖vT r‖ < vM) :
    FinslerGeometry.IsSmoothFinslerMetricOn (zeroLeadMetric vM vT) U := by
  rw [zeroLeadMetric_def]
  exact isSmoothFinslerMetricOn_navFinslerMetric hvT fun r hr ↦ by
    simpa only [Real.cos_zero, mul_one] using hbound r hr
end ImplicitBridge

/-- Global smooth Minkowski-Finsler metric corollary for constant `vT = fun _ ↦ w`. -/
theorem isSmoothFinslerMetric_navFinslerMetric_const {vM : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hbound : 2 * ‖w‖ < vM * Real.cos δ) :
    FinslerGeometry.IsSmoothFinslerMetric (navFinslerMetric vM (fun _ ↦ w) δ) :=
  isSmoothFinslerMetricOn_navFinslerMetric contDiffOn_const fun _ _ ↦ hbound
/-- Sharp global smooth Finsler characterization for constant target velocity in `n ≥ 2`. -/
theorem isSmoothFinslerMetric_navFinslerMetric_const_iff (hn : 2 ≤ n) {vM : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hpos : 0 < vM * Real.cos δ) :
    FinslerGeometry.IsSmoothFinslerMetric (navFinslerMetric vM (fun _ ↦ w) δ) ↔
      2 * ‖w‖ < vM * Real.cos δ := by
  refine ⟨fun h ↦ ?_, isSmoothFinslerMetric_navFinslerMetric_const⟩
  have hfin : FinslerGeometry.IsFinslerMetricOn (navFinslerMetric vM (fun _ ↦ w) δ) Set.univ :=
    And.right h
  exact (isMinkowskiNorm_navFinslerMetric_iff (vT := fun _ ↦ w) hn hpos 0).mp
    (hfin 0 (Set.mem_univ 0))
end MatsumotoBridge

/-! ### 4. Planar Polar Guidance and General `n`-Dimensional Parallel Navigation -/
section ParallelNavigationKinematics
/-- Planar unit vector `(cos φ, sin φ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarUnit (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ]
/-- Definitional formula for `planarUnit`. -/
theorem planarUnit_def (φ : ℝ) : planarUnit φ = WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := rfl
/-- Zeroth coordinate of `planarUnit φ`. -/
@[simp, grind =] theorem planarUnit_apply_zero (φ : ℝ) : planarUnit φ 0 = Real.cos φ := rfl
/-- First coordinate of `planarUnit φ`. -/
@[simp, grind =] theorem planarUnit_apply_one (φ : ℝ) : planarUnit φ 1 = Real.sin φ := rfl
/-- `planarUnit φ` has unit Euclidean norm. -/
@[simp, grind =] theorem norm_planarUnit (φ : ℝ) : ‖planarUnit φ‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]
/-- `planarUnit φ` is never zero. -/
theorem planarUnit_ne_zero (φ : ℝ) : planarUnit φ ≠ 0 := by
  intro h; have h1 := norm_planarUnit φ; rw [h, norm_zero] at h1; norm_num at h1
/-- Euclidean inner product `⟪planarUnit φ, planarUnit ψ⟫ = cos(φ - ψ)`. -/
theorem inner_planarUnit (φ ψ : ℝ) :
    inner ℝ (planarUnit φ) (planarUnit ψ) = Real.cos (φ - ψ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Real.cos_sub]; simp [mul_comm]
/-- Self inner product of `planarUnit φ` equals `1`. -/
@[grind =] theorem inner_planarUnit_self (φ : ℝ) :
    inner ℝ (planarUnit φ) (planarUnit φ) = 1 := by rw [inner_planarUnit, sub_self, Real.cos_zero]
/-- `planarUnit φ` and `planarUnit (φ + π / 2)` are orthogonal. -/
@[simp, grind =] theorem inner_planarUnit_perp (φ : ℝ) :
    inner ℝ (planarUnit φ) (planarUnit (φ + Real.pi / 2)) = 0 := by
  rw [inner_planarUnit, show φ - (φ + Real.pi / 2) = -(Real.pi / 2) by ring, Real.cos_neg,
    Real.cos_pi_div_two]
private lemma planarUnit_eq_linear_comb (φ : ℝ) : planarUnit φ =
    Real.cos φ • EuclideanSpace.single 0 1 + Real.sin φ • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]
/-- Derivative of `planarUnit` at `φ` is the quarter-turn vector `planarUnit (φ + π / 2)`. -/
theorem hasDerivAt_planarUnit (φ : ℝ) :
    HasDerivAt planarUnit (planarUnit (φ + Real.pi / 2)) φ := by
  rw [funext planarUnit_eq_linear_comb]; dsimp only
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact ((Real.hasDerivAt_cos φ).smul_const _).add ((Real.hasDerivAt_sin φ).smul_const _)
/-- Orthonormal expansion of any `z : EuclideanSpace ℝ (Fin 2)` in `{planarUnit φ, ...}`. -/
theorem planar_ortho_decomp (φ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    z = inner ℝ z (planarUnit φ) • planarUnit φ +
      inner ℝ z (planarUnit (φ + Real.pi / 2)) • planarUnit (φ + Real.pi / 2) := by
  ext i
  have h0 : inner ℝ z (planarUnit φ) = z 0 * Real.cos φ + z 1 * Real.sin φ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have h1 : inner ℝ z (planarUnit (φ + Real.pi / 2)) = -z 0 * Real.sin φ + z 1 * Real.cos φ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnit_apply_zero,
      Real.cos_add_pi_div_two, h0, h1]; linear_combination z 0 * (Real.cos_sq_add_sin_sq φ).symm
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnit_apply_one,
      Real.sin_add_pi_div_two, h0, h1]; linear_combination z 1 * (Real.cos_sq_add_sin_sq φ).symm
private lemma hasDerivAt_polar_curve {ρ lam : ℝ → ℝ} {ρ' lam' t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hlam : HasDerivAt lam lam' t) :
    HasDerivAt (fun s ↦ ρ s • planarUnit (lam s))
      (ρ' • planarUnit (lam t) + (ρ t * lam') • planarUnit (lam t + Real.pi / 2)) t := by
  refine (hρ.smul ((hasDerivAt_planarUnit (lam t)).scomp t hlam)).congr_deriv ?_
  rw [Function.comp_apply, smul_smul, add_comm]

/-- Planar polar radial guidance law `ρ' = sT * cos θ - sM * cos δ`. -/
theorem planar_polar_guidance_radial {r : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ lam : ℝ → ℝ} {ρ' lam' sT sM θ δ t : ℝ} (hr_polar : ∀ s, r s = ρ s • planarUnit (lam s))
    (hρ : HasDerivAt ρ ρ' t) (hlam : HasDerivAt lam lam' t)
    (hr_vel : HasDerivAt r (sT • planarUnit (lam t + θ) - sM • planarUnit (lam t + δ)) t) :
    ρ' = sT * Real.cos θ - sM * Real.cos δ := by
  have heq := ((funext hr_polar) ▸ hasDerivAt_polar_curve hρ hlam).unique hr_vel
  simpa only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_planarUnit_self,
    inner_planarUnit, add_sub_cancel_left, Real.cos_pi_div_two, mul_one, mul_zero,
    add_zero] using congrArg (fun w ↦ inner ℝ w (planarUnit (lam t))) heq
/-- Planar polar transverse guidance law `ρ t * lam' = sT * sin θ - sM * sin δ`. -/
theorem planar_polar_guidance_transverse {r : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ lam : ℝ → ℝ} {ρ' lam' sT sM θ δ t : ℝ} (hr_polar : ∀ s, r s = ρ s • planarUnit (lam s))
    (hρ : HasDerivAt ρ ρ' t) (hlam : HasDerivAt lam lam' t)
    (hr_vel : HasDerivAt r (sT • planarUnit (lam t + θ) - sM • planarUnit (lam t + δ)) t) :
    ρ t * lam' = sT * Real.sin θ - sM * Real.sin δ := by
  have heq := ((funext hr_polar) ▸ hasDerivAt_polar_curve hρ hlam).unique hr_vel
  have hin := congrArg (fun w ↦ inner ℝ w (planarUnit (lam t + Real.pi / 2))) heq
  have hcos_sin : ∀ α : ℝ, Real.cos (lam t + α - (lam t + Real.pi / 2)) = Real.sin α := fun α ↦ by
    rw [show lam t + α - (lam t + Real.pi / 2) = -(Real.pi / 2 - α) by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_planarUnit_perp,
    inner_planarUnit_self, mul_zero, mul_one, zero_add] at hin
  simpa only [inner_planarUnit, hcos_sin] using hin
/-- At nonzero range `ρ t ≠ 0`, `lam' = 0` iff `sT * sin θ - sM * sin δ = 0`. -/
theorem planar_polar_guidance_lam_deriv_eq_zero_iff {r : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ lam : ℝ → ℝ} {ρ' lam' sT sM θ δ t : ℝ} (hr_polar : ∀ s, r s = ρ s • planarUnit (lam s))
    (hρ : HasDerivAt ρ ρ' t) (hlam : HasDerivAt lam lam' t)
    (hr_vel : HasDerivAt r (sT • planarUnit (lam t + θ) - sM • planarUnit (lam t + δ)) t)
    (hρ_ne : ρ t ≠ 0) : lam' = 0 ↔ sT * Real.sin θ - sM * Real.sin δ = 0 := by
  have htr := planar_polar_guidance_transverse hr_polar hρ hlam hr_vel
  exact ⟨fun h0 ↦ by rw [← htr, h0, mul_zero],
    fun h0 ↦ (mul_eq_zero.mp (htr.trans h0)).resolve_left hρ_ne⟩

/-- Geometric characterization of pursuer velocity in `ℝⁿ` via orthogonal norm `vM * |sin δ|`. -/
theorem exists_pursuerVel_iff_transverse_norm {n : ℕ} {u₀ w : EuclideanSpace ℝ (Fin n)}
    {vM δ : ℝ} (hu₀ : ‖u₀‖ = 1) (hvM : 0 ≤ vM) :
    (∃ vM_vec : EuclideanSpace ℝ (Fin n),
      ‖vM_vec‖ = vM ∧ inner ℝ vM_vec u₀ = vM * Real.cos δ ∧
        relVel w vM_vec = (inner ℝ w u₀ - vM * Real.cos δ) • u₀) ↔
      ‖w - inner ℝ w u₀ • u₀‖ = vM * |Real.sin δ| := by
  set w_perp : EuclideanSpace ℝ (Fin n) := w - inner ℝ w u₀ • u₀
  have horth : inner ℝ w_perp u₀ = 0 := by simp [w_perp, inner_sub_left, real_inner_smul_left, hu₀]
  have hpyth : ‖w_perp + (vM * Real.cos δ) • u₀‖ ^ 2 = ‖w_perp‖ ^ 2 + (vM * Real.cos δ) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₀, one_pow, mul_one,
      real_inner_smul_right, horth, mul_zero, mul_zero, add_zero]
  constructor
  · rintro ⟨vM_vec, hnorm, _, hrel⟩
    have hvM_eq : vM_vec = w_perp + (vM * Real.cos δ) • u₀ := by
      rw [relVel_apply, sub_eq_iff_eq_add] at hrel
      ext i; have hi := congrFun (congrArg WithLp.ofLp hrel) i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, w_perp] at hi ⊢; linarith
    have h1 : ‖w_perp + (vM * Real.cos δ) • u₀‖ ^ 2 = vM ^ 2 := by rw [← hvM_eq, hnorm]
    rw [hpyth] at h1
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hvM (abs_nonneg _))).mp ?_
    calc ‖w_perp‖ ^ 2 = vM ^ 2 * (1 - Real.cos δ ^ 2) := by linarith
      _ = (vM * |Real.sin δ|) ^ 2 := by rw [← Real.sin_sq, mul_pow, sq_abs]
  · intro htr
    refine ⟨w_perp + (vM * Real.cos δ) • u₀, (sq_eq_sq₀ (norm_nonneg _) hvM).mp ?_,
      by simp [inner_add_left, horth, real_inner_smul_left, hu₀], ?_⟩
    · rw [hpyth, htr, mul_pow, sq_abs]; linear_combination vM ^ 2 * Real.sin_sq_add_cos_sq δ
    · ext i; simp only [relVel_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, w_perp]; ring
/-- In `ℝ²`, `sT * sin θ = vM * sin δ` (`0 ≤ vM`) implies `‖vT - ⟪vT, u₀⟫ • u₀‖ = vM * |sin δ|`. -/
theorem planar_transverse_norm_of_sin_eq {lam₀ sT θ vM δ : ℝ} (hvM : 0 ≤ vM)
    (hsin : sT * Real.sin θ = vM * Real.sin δ) :
    let u₀ := planarUnit lam₀
    let w := sT • planarUnit (lam₀ + θ)
    ‖w - inner ℝ w u₀ • u₀‖ = vM * |Real.sin δ| := by
  intro u₀ w
  have hin : inner ℝ w (planarUnit (lam₀ + Real.pi / 2)) = sT * Real.sin θ := by
    simp only [w, real_inner_smul_left, inner_planarUnit,
      show lam₀ + θ - (lam₀ + Real.pi / 2) = -(Real.pi / 2 - θ) by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [sub_eq_of_eq_add' (planar_ortho_decomp lam₀ w), hin, hsin, norm_smul, norm_planarUnit,
    mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hvM]

/-- **General `n`-Dimensional Parallel-Navigation Solution Predicate on `[a, b]`.** -/
def IsParallelNavSolution {n : ℕ} (vM : ℝ)
    (vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a b : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ → ℝ) : Prop :=
  0 < vM ∧ a < b ∧ ContinuousOn r (Set.Icc a b) ∧ ContinuousOn δ (Set.Icc a b) ∧
    (∀ t ∈ Set.Ico a b, r t ≠ 0) ∧
    ∃ u₀ : EuclideanSpace ℝ (Fin n), ‖u₀‖ = 1 ∧ (∀ t ∈ Set.Ico a b, r t = ‖r t‖ • u₀) ∧
      ∀ t ∈ Set.Ioo a b,
        HasDerivAt r ((inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀) t ∧
        inner ℝ (vT (r t)) u₀ < vM * Real.cos (δ t) ∧
        ‖vT (r t) - inner ℝ (vT (r t)) u₀ • u₀‖ = vM * |Real.sin (δ t)|
/-- Definitional formula for `IsParallelNavSolution`. -/
theorem isParallelNavSolution_def {n : ℕ} (vM : ℝ)
    (vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a b : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ → ℝ) :
    IsParallelNavSolution vM vT a b r δ =
      (0 < vM ∧ a < b ∧ ContinuousOn r (Set.Icc a b) ∧ ContinuousOn δ (Set.Icc a b) ∧
        (∀ t ∈ Set.Ico a b, r t ≠ 0) ∧
        ∃ u₀ : EuclideanSpace ℝ (Fin n), ‖u₀‖ = 1 ∧ (∀ t ∈ Set.Ico a b, r t = ‖r t‖ • u₀) ∧
          ∀ t ∈ Set.Ioo a b,
            HasDerivAt r ((inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀) t ∧
            inner ℝ (vT (r t)) u₀ < vM * Real.cos (δ t) ∧
            ‖vT (r t) - inner ℝ (vT (r t)) u₀ • u₀‖ = vM * |Real.sin (δ t)|) := rfl
/-- Equivalence unfolding `IsParallelNavSolution`. -/
@[simp, grind =] theorem isParallelNavSolution_iff {n : ℕ} {vM : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} {r : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ} :
    IsParallelNavSolution vM vT a b r δ ↔
      0 < vM ∧ a < b ∧ ContinuousOn r (Set.Icc a b) ∧ ContinuousOn δ (Set.Icc a b) ∧
        (∀ t ∈ Set.Ico a b, r t ≠ 0) ∧
        ∃ u₀ : EuclideanSpace ℝ (Fin n), ‖u₀‖ = 1 ∧ (∀ t ∈ Set.Ico a b, r t = ‖r t‖ • u₀) ∧
          ∀ t ∈ Set.Ioo a b,
            HasDerivAt r ((inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀) t ∧
            inner ℝ (vT (r t)) u₀ < vM * Real.cos (δ t) ∧
            ‖vT (r t) - inner ℝ (vT (r t)) u₀ • u₀‖ = vM * |Real.sin (δ t)| := Iff.rfl

section SolutionProperties
variable {n : ℕ} {vM : ℝ} {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {a b : ℝ} {r : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ}

private lemma u₀_eq_initial_los (hab : a < b) (hne : ∀ t ∈ Set.Ico a b, r t ≠ 0)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hr_u₀ : ∀ t ∈ Set.Ico a b, r t = ‖r t‖ • u₀) :
    u₀ = ‖r a‖⁻¹ • r a := by
  have ha_mem : a ∈ Set.Ico a b := ⟨le_rfl, hab⟩
  symm; calc ‖r a‖⁻¹ • r a = ‖r a‖⁻¹ • (‖r a‖ • u₀) := congrArg (‖r a‖⁻¹ • ·) (hr_u₀ a ha_mem)
    _ = u₀ := by rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne a ha_mem)), one_smul]
/-- Canonical initial line-of-sight vector `‖r a‖⁻¹ • r a` witnesses `IsParallelNavSolution`. -/
theorem IsParallelNavSolution.los_properties (h : IsParallelNavSolution vM vT a b r δ) :
    let u₀ := ‖r a‖⁻¹ • r a
    ‖u₀‖ = 1 ∧ (∀ t ∈ Set.Ico a b, r t = ‖r t‖ • u₀) ∧
      ∀ t ∈ Set.Ioo a b,
        HasDerivAt r ((inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀) t ∧
        inner ℝ (vT (r t)) u₀ < vM * Real.cos (δ t) ∧
        ‖vT (r t) - inner ℝ (vT (r t)) u₀ • u₀‖ = vM * |Real.sin (δ t)| := by
  obtain ⟨_, hab, _, _, hne, u₀, hu₀, hr_u₀, hIoo⟩ := h
  obtain rfl := u₀_eq_initial_los hab hne hr_u₀; exact ⟨hu₀, hr_u₀, hIoo⟩
/-- Explicit formula for `deriv r t` along `u₀ = ‖r a‖⁻¹ • r a` on `Set.Ioo a b`. -/
theorem IsParallelNavSolution.deriv_eq (h : IsParallelNavSolution vM vT a b r δ)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    let u₀ := ‖r a‖⁻¹ • r a
    deriv r t = (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀ :=
  ((h.los_properties.2.2 t ht).1).deriv
/-- Speed formula `‖deriv r t‖ = vM * cos (δ t) - ⟪vT (r t), u₀⟫` on `Set.Ioo a b`. -/
theorem IsParallelNavSolution.norm_deriv_eq (h : IsParallelNavSolution vM vT a b r δ)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    let u₀ := ‖r a‖⁻¹ • r a
    ‖deriv r t‖ = vM * Real.cos (δ t) - inner ℝ (vT (r t)) u₀ := by
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r a‖⁻¹ • r a
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨hu₀, _, hIoo⟩ := hlos
  have hlt : inner ℝ (vT (r t)) u₀ < vM * Real.cos (δ t) := (hIoo t ht).2.1
  have hdr : deriv r t = (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀ := h.deriv_eq ht
  rw [hdr, norm_smul, hu₀, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
/-- Nonvanishing relative velocity `deriv r t ≠ 0` on `Set.Ioo a b`. -/
theorem IsParallelNavSolution.deriv_ne_zero (h : IsParallelNavSolution vM vT a b r δ)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) : deriv r t ≠ 0 :=
  norm_pos_iff.mp (by rw [h.norm_deriv_eq ht]; linarith [(h.los_properties.2.2 t ht).2.1])
/-- Range-rate law `d/dt ‖r t‖ = ⟪vT (r t), u₀⟫ - vM * cos (δ t)` on `Set.Ioo a b`. -/
theorem IsParallelNavSolution.hasDerivAt_norm (h : IsParallelNavSolution vM vT a b r δ)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    let u₀ := ‖r a‖⁻¹ • r a
    HasDerivAt (fun s ↦ ‖r s‖) (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) t := by
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r a‖⁻¹ • r a
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨hu₀, hr_u₀, hIoo⟩ := hlos
  have hu₀_sq : inner ℝ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  have hev : (fun s ↦ ‖r s‖) =ᶠ[𝓝 t] fun s ↦ inner ℝ (r s) u₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hrs : r s = ‖r s‖ • u₀ := hr_u₀ s ⟨hs.1.le, hs.2⟩
    conv_rhs => rw [hrs, real_inner_smul_left, hu₀_sq, mul_one]
  have hr_d : HasDerivAt r ((inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀) t := (hIoo t ht).1
  have hin : HasDerivAt (fun s ↦ inner ℝ (r s) u₀)
      (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) t := by
    convert hr_d.inner ℝ (hasDerivAt_const t u₀) using 1
    rw [inner_zero_right, zero_add, real_inner_smul_left, hu₀_sq, mul_one]
  exact hin.congr_of_eventuallyEq hev
/-- Coordinate-free range-rate identity `d/dt ‖r t‖ = -‖deriv r t‖` on `Set.Ioo a b`. -/
theorem IsParallelNavSolution.hasDerivAt_norm_eq_neg_norm_deriv
    (h : IsParallelNavSolution vM vT a b r δ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ ‖r s‖) (-‖deriv r t‖) t := by
  convert h.hasDerivAt_norm ht using 1; rw [h.norm_deriv_eq ht]; ring
/-- Approaching condition `⟪r t, deriv r t⟫ < 0` on `Set.Ioo a b`. -/
theorem IsParallelNavSolution.inner_pos_neg (h : IsParallelNavSolution vM vT a b r δ)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) : inner ℝ (r t) (deriv r t) < 0 := by
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r a‖⁻¹ • r a
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨hu₀, hr_u₀, hIoo⟩ := hlos
  have hrt_pos : 0 < ‖r t‖ := norm_pos_iff.mpr (h.2.2.2.2.1 t ⟨ht.1.le, ht.2⟩)
  have hu₀_sq : inner ℝ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  have hrt_eq : r t = ‖r t‖ • u₀ := hr_u₀ t ⟨ht.1.le, ht.2⟩
  have hdr_eq : deriv r t = (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀ := h.deriv_eq ht
  rw [hrt_eq, hdr_eq, real_inner_smul_left, real_inner_smul_right, hu₀_sq, mul_one]
  exact mul_neg_of_pos_of_neg hrt_pos (sub_neg.mpr (hIoo t ht).2.1)
/-- Antiparallel collinearity `∃ c < 0, deriv r t = c • r t` on `Set.Ioo a b`. -/
theorem IsParallelNavSolution.exists_neg_smul_eq_deriv (h : IsParallelNavSolution vM vT a b r δ)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) : ∃ c : ℝ, c < 0 ∧ deriv r t = c • r t := by
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r a‖⁻¹ • r a
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨_, hr_u₀, hIoo⟩ := hlos
  have hrt_pos : 0 < ‖r t‖ := norm_pos_iff.mpr (h.2.2.2.2.1 t ⟨ht.1.le, ht.2⟩)
  have hrt_eq : r t = ‖r t‖ • u₀ := hr_u₀ t ⟨ht.1.le, ht.2⟩
  have hdr_eq : deriv r t = (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀ := h.deriv_eq ht
  set s : ℝ := inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)
  refine ⟨s / ‖r t‖, div_neg_of_neg_of_pos (sub_neg.mpr (hIoo t ht).2.1) hrt_pos, ?_⟩
  calc deriv r t = s • u₀ := hdr_eq
    _ = ((s / ‖r t‖) * ‖r t‖) • u₀ := by rw [div_mul_cancel₀ s hrt_pos.ne']
    _ = (s / ‖r t‖) • r t := by rw [← smul_smul, ← hrt_eq]
/-- Recovered pursuer velocity `vT (r t) - deriv r t` has norm `vM` on `Set.Ioo a b`. -/
theorem IsParallelNavSolution.norm_vT_sub_deriv_eq_vM (h : IsParallelNavSolution vM vT a b r δ)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) : ‖vT (r t) - deriv r t‖ = vM := by
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r a‖⁻¹ • r a
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨hu₀, _, hIoo⟩ := hlos
  obtain ⟨vM_vec, hnorm, _, hrel⟩ :=
    (exists_pursuerVel_iff_transverse_norm hu₀ h.1.le).mpr (hIoo t ht).2.2
  have hdr_eq : deriv r t = (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀ := h.deriv_eq ht
  rw [hdr_eq, ← hrel, vM_eq_sub_relVel, hnorm]
end SolutionProperties

/-- Planar polar constructor for `IsParallelNavSolution` along fixed line-of-sight angle `lam₀`. -/
theorem isParallelNavSolution_of_planar_polar {vM : ℝ}
    {vT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {a b lam₀ : ℝ} {ρ δ sT θ : ℝ → ℝ} (hvM : 0 < vM) (hab : a < b)
    (hρ_cont : ContinuousOn ρ (Set.Icc a b)) (hδ_cont : ContinuousOn δ (Set.Icc a b))
    (hρ_pos : ∀ t ∈ Set.Ico a b, 0 < ρ t)
    (hvT_polar : ∀ t ∈ Set.Ioo a b,
      vT (ρ t • planarUnit lam₀) = sT t • planarUnit (lam₀ + θ t))
    (hρ_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt ρ (sT t * Real.cos (θ t) - vM * Real.cos (δ t)) t)
    (happroach : ∀ t ∈ Set.Ioo a b, sT t * Real.cos (θ t) < vM * Real.cos (δ t))
    (htrans : ∀ t ∈ Set.Ioo a b, sT t * Real.sin (θ t) = vM * Real.sin (δ t)) :
    IsParallelNavSolution vM vT a b (fun t ↦ ρ t • planarUnit lam₀) δ := by
  refine ⟨hvM, hab, hρ_cont.smul continuousOn_const, hδ_cont, fun t ht ↦
    smul_ne_zero (hρ_pos t ht).ne' (planarUnit_ne_zero lam₀), planarUnit lam₀,
    norm_planarUnit lam₀, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [norm_smul, norm_planarUnit, mul_one, Real.norm_of_nonneg (hρ_pos t ht).le]
  · have hin : inner ℝ (vT (ρ t • planarUnit lam₀)) (planarUnit lam₀) =
        sT t * Real.cos (θ t) := by
      rw [hvT_polar t ht, real_inner_smul_left, inner_planarUnit, add_sub_cancel_left]
    refine ⟨hin ▸ (hρ_deriv t ht).smul_const (planarUnit lam₀), hin ▸ happroach t ht, ?_⟩
    rw [hvT_polar t ht]; exact planar_transverse_norm_of_sin_eq hvM.le (htrans t ht)
end ParallelNavigationKinematics

/-! ### 5. Closing-Velocity Identity, Physical-Time Counterexample, and Reparametrization -/
section IndicatrixAndReparametrization
section PhysicalTimeAnalysis
variable {n : ℕ} {vM : ℝ} {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {a b : ℝ} {r : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ}
/-- Physical-time closing-velocity unit identity `F(r t, closingVel r t, δ t) = 1`. -/
theorem IsParallelNavSolution.navFinslerMetric_closingVel_eq_one
    (h : IsParallelNavSolution vM vT a b r δ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    navFinslerMetric vM vT (δ t) (r t) (closingVel r t) = 1 := by
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r a‖⁻¹ • r a
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨hu₀, _, hIoo⟩ := hlos
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
  set s : ℝ := vM * Real.cos (δ t) - inner ℝ (vT (r t)) u₀
  have hs_pos : 0 < s := sub_pos.mpr (hIoo t ht).2.1
  have hdr_eq : deriv r t = (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀ := h.deriv_eq ht
  have hc_eq : closingVel r t = s • u₀ := by rw [closingVel_apply, hdr_eq, ← neg_smul, neg_sub]
  have hc_ne : closingVel r t ≠ 0 := by rw [hc_eq]; exact smul_ne_zero hs_pos.ne' hu₀_ne
  have hc_norm : ‖closingVel r t‖ = s := by
    rw [hc_eq, norm_smul, hu₀, mul_one, Real.norm_of_nonneg hs_pos.le]
  have hc_inner : inner ℝ (closingVel r t) (vT (r t)) = s * inner ℝ (vT (r t)) u₀ := by
    rw [hc_eq, real_inner_smul_left, real_inner_comm u₀ (vT (r t))]
  rw [navFinslerMetric_ne_zero vM vT (δ t) (r t) hc_ne, hc_norm, hc_inner,
    show vM * Real.cos (δ t) * s - s * inner ℝ (vT (r t)) u₀ = s ^ 2 by simp only [s]; ring,
    div_self (pow_ne_zero 2 hs_pos.ne')]
/-- The physical-time closing velocity `closingVel r t` lies in `navIndicatrix` on `(a, b)`. -/
theorem IsParallelNavSolution.closingVel_mem_navIndicatrix
    (h : IsParallelNavSolution vM vT a b r δ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    closingVel r t ∈ navIndicatrix vM vT (δ t) (r t) := h.navFinslerMetric_closingVel_eq_one ht
/-- Physical-time relative-velocity formula `(vM * cos δ - ⟪vT, u₀⟫) / (vM * cos δ + ⟪vT, u₀⟫)`. -/
theorem IsParallelNavSolution.navFinslerMetric_deriv_eq
    (h : IsParallelNavSolution vM vT a b r δ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    let u₀ := ‖r a‖⁻¹ • r a
    navFinslerMetric vM vT (δ t) (r t) (deriv r t) =
      (vM * Real.cos (δ t) - inner ℝ (vT (r t)) u₀) /
        (vM * Real.cos (δ t) + inner ℝ (vT (r t)) u₀) := by
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r a‖⁻¹ • r a
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨_, _, hIoo⟩ := hlos
  set s : ℝ := vM * Real.cos (δ t) - inner ℝ (vT (r t)) u₀
  have hs_pos : 0 < s := sub_pos.mpr (hIoo t ht).2.1
  have hdr_eq : deriv r t = (-s) • u₀ := by rw [h.deriv_eq ht]; congr 1; simp only [s]; ring
  have hd_inner : inner ℝ (deriv r t) (vT (r t)) = -s * inner ℝ (vT (r t)) u₀ := by
    rw [hdr_eq, real_inner_smul_left, real_inner_comm u₀ (vT (r t))]
  have hd_norm : ‖deriv r t‖ = s := h.norm_deriv_eq ht
  rw [navFinslerMetric_ne_zero vM vT (δ t) (r t) (h.deriv_ne_zero ht), hd_norm, hd_inner, sq,
    show vM * Real.cos (δ t) * s - -s * inner ℝ (vT (r t)) u₀ =
      s * (vM * Real.cos (δ t) + inner ℝ (vT (r t)) u₀) by ring,
    mul_div_mul_left _ _ hs_pos.ne']
/-- Physical-time `deriv r t` has unit Matsumoto norm iff `⟪vT (r t), u₀⟫ = 0`. -/
theorem IsParallelNavSolution.navFinslerMetric_deriv_eq_one_iff
    (h : IsParallelNavSolution vM vT a b r δ) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hden : vM * Real.cos (δ t) + inner ℝ (vT (r t)) (‖r a‖⁻¹ • r a) ≠ 0) :
    navFinslerMetric vM vT (δ t) (r t) (deriv r t) = 1 ↔
      inner ℝ (vT (r t)) (‖r a‖⁻¹ • r a) = 0 := by
  rw [h.navFinslerMetric_deriv_eq ht, div_eq_one_iff_eq hden]
  exact ⟨fun heq ↦ by linarith, fun h0 ↦ by rw [h0]; ring⟩
end PhysicalTimeAnalysis

/-- Planar physical-time counterexample where `F(r t, deriv r t, δ t) = 1 / 2 ≠ 1` on `(0, 5)`. -/
theorem navFinslerMetric_relVel_ne_one_planar_counterexample :
    let vT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ planarUnit 0
    let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (10 - 2 * t) • planarUnit 0
    let δ : ℝ → ℝ := fun _ ↦ 0
    FinslerGeometry.IsSmoothFinslerMetric (navFinslerMetric 3 vT 0) ∧
      IsParallelNavSolution 3 vT 0 5 r δ ∧ r 5 = 0 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 5,
        navFinslerMetric 3 vT (δ t) (r t) (deriv r t) = 1 / 2 ∧
          navFinslerMetric 3 vT (δ t) (r t) (deriv r t) ≠ 1 ∧
          navFinslerMetric 3 vT (δ t) (r t) (closingVel r t) = 1 := by
  intro vT r δ
  have hsmooth : FinslerGeometry.IsSmoothFinslerMetric (navFinslerMetric 3 vT 0) :=
    isSmoothFinslerMetric_navFinslerMetric_const (by simp; norm_num)
  have hsol : IsParallelNavSolution 3 vT 0 5 r δ := by
    refine isParallelNavSolution_of_planar_polar (lam₀ := 0) (sT := fun _ ↦ 1) (θ := fun _ ↦ 0)
      (by norm_num) (by norm_num) (by fun_prop) continuousOn_const
      (fun t ht ↦ by linarith [ht.2]) (fun _ _ ↦ by simp [vT])
      (fun t _ ↦ ?_) (fun _ _ ↦ by simp [δ]) (fun _ _ ↦ by simp [δ])
    convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (10 : ℝ) using 1; simp [δ]; norm_num
  refine ⟨hsmooth, hsol, by norm_num [r], fun t ht ↦ ?_⟩
  have hu₀ : ‖r 0‖⁻¹ • r 0 = planarUnit 0 := by
    have hr0 : r 0 = (10 : ℝ) • planarUnit 0 := by simp [r]
    rw [hr0, norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs, smul_smul]; norm_num
  have hval : navFinslerMetric 3 vT (δ t) (r t) (deriv r t) = 1 / 2 := by
    rw [hsol.navFinslerMetric_deriv_eq ht, hu₀]; simp [vT, δ]; norm_num
  exact ⟨hval, by rw [hval]; norm_num, hsol.navFinslerMetric_closingVel_eq_one ht⟩

section Reparametrization
variable {n : ℕ} {vM : ℝ} {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Arc-length reparametrization `τ` normalizing `r ∘ τ` to unit Matsumoto speed on `(0, L)`. -/
theorem exists_unitSpeed_reparam_of_pos {a b : ℝ} {r : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ}
    (hab : a < b) (hr : ContDiff ℝ 1 r) (hδ : ContinuousOn δ (Set.Icc a b))
    (hvT : ContinuousOn (fun t ↦ vT (r t)) (Set.Icc a b))
    (hderiv_ne : ∀ t ∈ Set.Icc a b, deriv r t ≠ 0)
    (hbound : ∀ t ∈ Set.Icc a b, ‖vT (r t)‖ < vM * Real.cos (δ t)) :
    let L := ∫ t in a..b, navFinslerMetric vM vT (δ t) (r t) (deriv r t)
    0 < L ∧ ∃ τ : ℝ → ℝ, StrictMono τ ∧ Continuous τ ∧ Function.Bijective τ ∧
      τ 0 = a ∧ τ L = b ∧ τ '' Set.Icc 0 L = Set.Icc a b ∧
      ∀ s ∈ Set.Ioo 0 L, τ s ∈ Set.Ioo a b ∧
        HasDerivAt τ (navFinslerMetric vM vT (δ (τ s)) (r (τ s)) (deriv r (τ s)))⁻¹ s ∧
        navFinslerMetric vM vT (δ (τ s)) (r (τ s)) (deriv (r ∘ τ) s) = 1 ∧
        deriv (r ∘ τ) s ∈ navIndicatrix vM vT (δ (τ s)) (r (τ s)) := by
  intro L; let speed : ℝ → ℝ := fun t ↦ navFinslerMetric vM vT (δ t) (r t) (deriv r t)
  have hdr_cont : Continuous (deriv r) := hr.continuous_deriv le_rfl
  have hspeed_pos : ∀ t ∈ Set.Icc a b, 0 < speed t := fun t ht ↦
    navFinslerMetric_pos (hderiv_ne t ht) (hbound t ht)
  have hspeed_cont : ContinuousOn speed (Icc a b) := by
    have hden_cont : ContinuousOn
        (fun t ↦ vM * Real.cos (δ t) * ‖deriv r t‖ - inner ℝ (deriv r t) (vT (r t))) (Icc a b) :=
      ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hδ)).mul
        hdr_cont.norm.continuousOn).sub (hdr_cont.continuousOn.inner hvT)
    exact (((hdr_cont.norm.pow 2).continuousOn).div hden_cont fun t ht ↦
      (nav_denom_pos_of_norm_lt (hderiv_ne t ht) (hbound t ht)).ne').congr fun t ht ↦
      navFinslerMetric_ne_zero vM vT (δ t) (r t) (hderiv_ne t ht)
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc a b := fun t ↦
    ⟨le_max_left a (min b t), max_le hab.le (min_le_left b t)⟩
  have hclamp_eq : ∀ {t : ℝ}, t ∈ Icc a b → clamp t = t := fun ht ↦ by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let f : ℝ → ℝ := fun t ↦ speed (clamp t)
  have hf_cont : Continuous f := hspeed_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hspeed_cont
  let c : ℝ := speed t₀; have hc_pos : 0 < c := hspeed_pos t₀ ht₀_mem
  have hc_le : ∀ t : ℝ, c ≤ f t := fun t ↦ ht₀_min (hclamp_mem t)
  let σ : ℝ → ℝ := fun t ↦ ∫ u in a..t, f u
  have hσ_deriv : ∀ t : ℝ, HasDerivAt σ (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable a t)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hσ_cont : Continuous σ := Differentiable.continuous fun t ↦ (hσ_deriv t).differentiableAt
  have hσ_mono : StrictMono σ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hσ_deriv t).deriv]; exact lt_of_lt_of_le hc_pos (hc_le t)
  have hσ_a : σ a = 0 := intervalIntegral.integral_same
  have hσ_b : σ b = L := intervalIntegral.integral_congr fun u hu ↦ by
    rw [uIcc_of_le hab.le] at hu; exact congrArg speed (hclamp_eq hu)
  have hL_pos : 0 < L := by rw [← hσ_b, ← hσ_a]; exact hσ_mono hab
  have hσ_ge : ∀ {t : ℝ}, a ≤ t → c * (t - a) ≤ σ t := fun {t} ht ↦ by
    rw [show c * (t - a) = ∫ _ in a..t, c by simp [mul_comm]]
    exact intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (hf_cont.intervalIntegrable a t) fun u _ ↦ hc_le u
  have hσ_le : ∀ {t : ℝ}, t ≤ a → σ t ≤ c * (t - a) := fun {t} ht ↦ by
    have h1 : c * (a - t) ≤ ∫ u in t..a, f u := by
      rw [show c * (a - t) = ∫ _ in t..a, c by simp [mul_comm]]
      exact intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (hf_cont.intervalIntegrable t a) fun u _ ↦ hc_le u
    linarith [intervalIntegral.integral_symm t a (f := f) (μ := MeasureTheory.volume)]
  have hσ_surj : Function.Surjective σ := fun y ↦ by
    by_cases hy : 0 ≤ y
    · have ha_le : a ≤ a + y / c := le_add_of_nonneg_right (div_nonneg hy hc_pos.le)
      have htop : y ≤ σ (a + y / c) :=
        (by field_simp [hc_pos.ne']; ring : y = c * ((a + y / c) - a)).trans_le (hσ_ge ha_le)
      obtain ⟨x, _, hxy⟩ := intermediate_value_Icc ha_le hσ_cont.continuousOn ⟨by rwa [hσ_a], htop⟩
      exact ⟨x, hxy⟩
    · push Not at hy
      have hle_a : a + y / c ≤ a :=
        add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hy.le hc_pos.le)
      have hbot : σ (a + y / c) ≤ y :=
        (hσ_le hle_a).trans_eq (by field_simp [hc_pos.ne']; ring)
      obtain ⟨x, _, hxy⟩ :=
        intermediate_value_Icc hle_a hσ_cont.continuousOn ⟨hbot, by rw [hσ_a]; exact hy.le⟩
      exact ⟨x, hxy⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective σ hσ_mono hσ_surj
  let τ : ℝ → ℝ := e.symm
  have hτ0 : τ 0 = a := e.symm_apply_eq.mpr hσ_a.symm
  have hτL : τ L = b := e.symm_apply_eq.mpr hσ_b.symm
  refine ⟨hL_pos, τ, e.symm.strictMono, e.symm.continuous, e.symm.bijective, hτ0, hτL,
    by simpa only [τ, hτ0, hτL] using e.symm.image_Icc 0 L, fun s hs ↦ ?_⟩
  have hτ_mem : τ s ∈ Ioo a b := by
    rw [← hτ0, ← hτL]; exact ⟨e.symm.strictMono hs.1, e.symm.strictMono hs.2⟩
  have hf_τ : f (τ s) = speed (τ s) := congrArg speed (hclamp_eq ⟨hτ_mem.1.le, hτ_mem.2.le⟩)
  have hsp_pos : 0 < speed (τ s) := hspeed_pos (τ s) ⟨hτ_mem.1.le, hτ_mem.2.le⟩
  have hτ_deriv : HasDerivAt τ (speed (τ s))⁻¹ s := by
    rw [← hf_τ]
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hσ_deriv (τ s))
      (by rw [hf_τ]; exact hsp_pos.ne') (Eventually.of_forall fun y ↦ e.apply_symm_apply y)
  have hcomp_deriv : HasDerivAt (r ∘ τ) ((speed (τ s))⁻¹ • deriv r (τ s)) s :=
    (((hr.differentiable one_ne_zero) (τ s)).hasDerivAt).scomp s hτ_deriv
  have hunit : navFinslerMetric vM vT (δ (τ s)) (r (τ s)) (deriv (r ∘ τ) s) = 1 := by
    rw [hcomp_deriv.deriv, navFinslerMetric_smul_pos vM vT (δ (τ s)) (r (τ s))
      (deriv r (τ s)) (inv_pos.mpr hsp_pos), inv_mul_cancel₀ hsp_pos.ne']
  exact ⟨hτ_mem, hτ_deriv, hunit, hunit⟩

/-- Unit-indicatrix reparametrization of any `C^1` parallel-navigation solution on `[a, b']`. -/
theorem IsParallelNavSolution.exists_unitIndicatrix_reparam {a b b' : ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ}
    (hsol : IsParallelNavSolution vM vT a b r δ) (hab' : a < b') (hb' : b' ≤ b)
    (hr : ContDiff ℝ 1 r) (hvT : ContinuousOn (fun t ↦ vT (r t)) (Set.Icc a b'))
    (hbound : ∀ t ∈ Set.Icc a b', ‖vT (r t)‖ < vM * Real.cos (δ t)) :
    let L := ∫ t in a..b', navFinslerMetric vM vT (δ t) (r t) (deriv r t)
    0 < L ∧ ∃ τ : ℝ → ℝ, StrictMono τ ∧ Continuous τ ∧ Function.Bijective τ ∧
      τ 0 = a ∧ τ L = b' ∧ τ '' Set.Icc 0 L = Set.Icc a b' ∧
      ∀ s ∈ Set.Ioo 0 L, τ s ∈ Set.Ioo a b' ∧
        HasDerivAt τ (navFinslerMetric vM vT (δ (τ s)) (r (τ s)) (deriv r (τ s)))⁻¹ s ∧
        navFinslerMetric vM vT (δ (τ s)) (r (τ s)) (deriv (r ∘ τ) s) = 1 ∧
        deriv (r ∘ τ) s ∈ navIndicatrix vM vT (δ (τ s)) (r (τ s)) := by
  have hδ' : ContinuousOn δ (Icc a b') := hsol.2.2.2.1.mono (Icc_subset_Icc_right hb')
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r a‖⁻¹ • r a
  have hlos := hsol.los_properties; dsimp only at hlos; obtain ⟨hu₀, _, _⟩ := hlos
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
  have hdr_formula : EqOn (deriv r)
      (fun t ↦ (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀) (Icc a b') := by
    have hIoo_eq : EqOn (deriv r)
        (fun t ↦ (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀) (Ioo a b') :=
      fun t ht ↦ hsol.deriv_eq ⟨ht.1, ht.2.trans_le hb'⟩
    have hrhs_cont : ContinuousOn
        (fun t ↦ (inner ℝ (vT (r t)) u₀ - vM * Real.cos (δ t)) • u₀) (Icc a b') := by
      have hcos_c : ContinuousOn (fun t ↦ vM * Real.cos (δ t)) (Icc a b') :=
        continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hδ')
      exact ((hvT.inner continuousOn_const).sub hcos_c).smul continuousOn_const
    rw [← closure_Ioo hab'.ne]
    exact hIoo_eq.of_subset_closure (hr.continuous_deriv le_rfl).continuousOn
      (by rwa [closure_Ioo hab'.ne]) subset_closure subset_rfl
  refine exists_unitSpeed_reparam_of_pos hab' hr hδ' hvT (fun t ht ↦ ?_) hbound
  rw [hdr_formula ht]
  have hcs : inner ℝ (vT (r t)) u₀ ≤ ‖vT (r t)‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm (vT (r t)) u₀).trans_eq (by rw [hu₀, mul_one]))
  exact smul_ne_zero (sub_neg.mpr (lt_of_le_of_lt hcs (hbound t ht))).ne hu₀_ne
end Reparametrization
end IndicatrixAndReparametrization
end Papers.arxiv_1101_1537
