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

public import Papers.arxiv_1101_1537.KinematicsAndMetric
public import Papers.arxiv_1101_1537.VariationalAndPontryagin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Optimal Parallel Navigation and Finsler Geodesics

Control-parametric Finsler length dominance, straight-line Finsler geodesics and global intercept
time-optimality for nonmaneuvering parallel navigation, Finsler geodesic stationarity of
unconstrained unit-indicatrix time-optimal transfers, and a planar shear-flow counterexample to
unconstrained geodesic equations along constrained parallel-navigation rays, formalized under
standard Lean axioms.

## Main declarations

- **Control-parametric Finsler length dominance**: `controlFinslerLength`,
  `controlFinslerLength_def`, `controlFinslerLength_apply`, `controlFinslerLength_same`,
  `controlFinslerLength_const_eq_finslerLength`,
  `controlFinslerLength_zero_eq_finslerLength_zeroLeadMetric`,
  `finslerLength_zeroLeadMetric_le_controlFinslerLength`,
  `finslerLength_zeroLeadMetric_eq_controlFinslerLength_zero`.
- **Nonmaneuvering parallel navigation (`vT` constant)**:
  `IsParallelNavSolution.eq_affine_line_of_const`,
  `IsParallelNavSolution.intercept_time_eq_of_const`,
  `isFinslerGeodesicOn_navFinslerMetric_affine_const`,
  `isFinslerGeodesicOn_zeroLeadMetric_affine_const`, `isFinslerGeodesicOn_of_parallelNav_const`,
  `isFinslerGeodesicOn_zeroLeadMetric_of_parallelNav_const`,
  `finslerLength_navFinslerMetric_le_of_parallelNav_const`,
  `finslerLength_zeroLeadMetric_le_of_parallelNav_const`, `intercept_time_le_of_parallelNav_const`,
  `intercept_time_const_le_of_parallelNav`.
- **Unconstrained unit-indicatrix time-optimal trajectories**: `IsAdmissibleIndicatrixTransfer`,
  `isAdmissibleIndicatrixTransfer_def`, `isAdmissibleIndicatrixTransfer_iff`,
  `IsAdmissibleIndicatrixTransfer.finslerLength_zeroLeadMetric_le_time`,
  `isFinslerGeodesicOn_navFinslerMetric_of_timeOptimal_fixedControl`,
  `isFinslerGeodesicOn_zeroLeadMetric_of_timeOptimal_indicatrix`.
- **Planar spatially-varying shear counterexample**:
  `not_isFinslerGeodesicOn_timeOptimal_parallelNav_counterexample`.

## Source correspondence (`arXiv:1101.1537v1`)

- Section 1 (Equations (2)–(3), Theorem 1.2, lines 99–119):
  `IsAdmissibleIndicatrixTransfer`, `controlFinslerLength`,
  `isFinslerGeodesicOn_of_parallelNav_const`,
  `isFinslerGeodesicOn_zeroLeadMetric_of_timeOptimal_indicatrix`,
  `not_isFinslerGeodesicOn_timeOptimal_parallelNav_counterexample`.
- Subsection 4.2 ($\mathcal{L}_0(\gamma) \le \mathcal{L}_\delta(\gamma)$ and Theorem 4.1,
  lines 261–288): `finslerLength_zeroLeadMetric_le_controlFinslerLength`,
  `IsAdmissibleIndicatrixTransfer.finslerLength_zeroLeadMetric_le_time`,
  `isFinslerGeodesicOn_navFinslerMetric_of_timeOptimal_fixedControl`,
  `isFinslerGeodesicOn_zeroLeadMetric_of_timeOptimal_indicatrix`.
- Subsection 4.2, Example 4.1 (plane nonmaneuvering target, lines 290–299):
  `IsParallelNavSolution.eq_affine_line_of_const`,
  `IsParallelNavSolution.intercept_time_eq_of_const`,
  `intercept_time_le_of_parallelNav_const`, `intercept_time_const_le_of_parallelNav`.

## Formalization notes

In `arXiv:1101.1537v1`, Section 1 (Theorem 1.2) and Subsection 4.2 (Theorem 4.1, lines 285–287)
state that the trajectory $\mathbf{r}(t)$ of any time-optimal solution of parallel navigation is a
geodesic of the Matsumoto Finsler metric $F(\mathbf{r}, \mathbf{v}, \delta)$ and of the zero-lead
Matsumoto metric $F_0(\mathbf{r}, \mathbf{v})$. Parallel navigation imposes the kinematic
line-of-sight constraint that $\mathbf{r}(t)$ and $\dot{\mathbf{r}}(t)$ remain collinear,
restricting radial rays joining a given initial state $\mathbf{r}_0$ to the origin to straight
segments along $\mathbf{r}_0$ while the unconstrained Finsler geodesic equation extremizes length
across arbitrary transverse path variations. When the target velocity field
$\mathbf{v}_T(\mathbf{r})$ varies in space with a nonvanishing transverse gradient
$\partial_{\perp}\langle \mathbf{v}, \mathbf{v}_T(\mathbf{r}) \rangle \neq 0$ along the line of
sight, the position derivative $\partial_{\mathbf{r}}(\tfrac{1}{2} F_0^2)$ acquires a nonzero
transverse component whereas a collinear trajectory has zero transverse acceleration
(`not_isFinslerGeodesicOn_timeOptimal_parallelNav_counterexample`). The Finsler geodesic conclusion
holds in two natural regimes formalized here: (1) for nonmaneuvering targets ($\mathbf{v}_T$
spatially constant), where constant-lead parallel-navigation trajectories are straight-line
Minkowski geodesics of both $F_{\delta_0}$ and $F_0$ and achieve minimum intercept time among all
time-varying parallel-navigation solutions (`isFinslerGeodesicOn_of_parallelNav_const`,
`isFinslerGeodesicOn_zeroLeadMetric_of_parallelNav_const`,
`intercept_time_le_of_parallelNav_const`); and (2) for unconstrained time-optimal trajectories of
the unit-indicatrix control system $\dot{\mathbf{r}} \in S(\mathbf{r}, \delta)$ without the
collinearity restriction (`isFinslerGeodesicOn_zeroLeadMetric_of_timeOptimal_indicatrix`).
-/

@[expose] public section
open Filter Function MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology
namespace Papers.arxiv_1101_1537

/-! ### 1. Control-Parametric Finsler Length Functional Dominance -/
section ControlFinslerLength
variable {n : ℕ}
section Defs
variable (vM : ℝ) (vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
/-- Control-parametric Matsumoto arc-length functional
`∫ t in a..b, navFinslerMetric vM vT (δ t) (γ t) (deriv γ t)` along `(γ, δ)`. -/
noncomputable def controlFinslerLength (δ : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    ℝ := ∫ t in a..b, navFinslerMetric vM vT (δ t) (γ t) (deriv γ t)
/-- Definitional formula for `controlFinslerLength`. -/
theorem controlFinslerLength_def (δ : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    controlFinslerLength vM vT δ γ a b =
      ∫ t in a..b, navFinslerMetric vM vT (δ t) (γ t) (deriv γ t) := rfl
/-- Pointwise evaluation of `controlFinslerLength`. -/
@[simp, grind =] theorem controlFinslerLength_apply (δ : ℝ → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : controlFinslerLength vM vT δ γ a b =
      ∫ t in a..b, navFinslerMetric vM vT (δ t) (γ t) (deriv γ t) := rfl
/-- `controlFinslerLength` over a degenerate interval `[a, a]` vanishes. -/
theorem controlFinslerLength_same (δ : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    controlFinslerLength vM vT δ γ a a = 0 := intervalIntegral.integral_same
/-- For a constant control `fun _ ↦ δ₀`, `controlFinslerLength` coincides with `finslerLength` of
`navFinslerMetric vM vT δ₀`. -/
theorem controlFinslerLength_const_eq_finslerLength (δ₀ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    controlFinslerLength vM vT (fun _ ↦ δ₀) γ a b =
      finslerLength (navFinslerMetric vM vT δ₀) γ a b := by
  rw [controlFinslerLength_apply, finslerLength_def]
/-- For the zero control `fun _ ↦ 0`, `controlFinslerLength` coincides with `finslerLength` of
`zeroLeadMetric vM vT`. -/
theorem controlFinslerLength_zero_eq_finslerLength_zeroLeadMetric
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    controlFinslerLength vM vT (fun _ ↦ 0) γ a b =
      finslerLength (zeroLeadMetric vM vT) γ a b := by
  rw [controlFinslerLength_const_eq_finslerLength, zeroLeadMetric_def]
end Defs
/-- Whenever `Real.cos (δ t) = 1` on `[a, b]` (`a ≤ b`), `controlFinslerLength` equals
`finslerLength` of `zeroLeadMetric vM vT`. -/
theorem controlFinslerLength_eq_finslerLength_zeroLeadMetric_of_cos_eq_one {vM : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hcos : ∀ t ∈ Set.Icc a b, Real.cos (δ t) = 1) :
    controlFinslerLength vM vT δ γ a b = finslerLength (zeroLeadMetric vM vT) γ a b := by
  rw [controlFinslerLength_apply, finslerLength_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  exact navFinslerMetric_eq_zeroLeadMetric_of_cos_eq_one vM vT
    (hcos t (Set.uIcc_of_le hab ▸ ht)) (γ t) (deriv γ t)

private lemma abs_matsumoto_denom_ge {c : ℝ} {u w : EuclideanSpace ℝ (Fin n)} :
    (|c| - ‖u‖) * ‖w‖ ≤ |c * ‖w‖ - inner ℝ w u| := by
  have h1 : |c| * ‖w‖ = |c * ‖w‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg w)]
  linarith [abs_real_inner_le_norm w u, abs_sub_abs_le_abs_sub (c * ‖w‖) (inner ℝ w u)]

private lemma continuousOn_matsumoto_quotient {a b : ℝ}
    {c_fn : ℝ → ℝ} {u_fn w_fn : ℝ → EuclideanSpace ℝ (Fin n)}
    (hc : ContinuousOn c_fn (Set.Icc a b)) (hu : ContinuousOn u_fn (Set.Icc a b))
    (hw : ContinuousOn w_fn (Set.Icc a b)) (hgap : ∀ t ∈ Set.Icc a b, ‖u_fn t‖ < |c_fn t|) :
    ContinuousOn (fun t ↦ if w_fn t = 0 then (0 : ℝ)
      else ‖w_fn t‖ ^ 2 / (c_fn t * ‖w_fn t‖ - inner ℝ (w_fn t) (u_fn t))) (Set.Icc a b) := by
  intro t₀ ht₀
  let g : ℝ → ℝ := fun t ↦ if w_fn t = 0 then 0
    else ‖w_fn t‖ ^ 2 / (c_fn t * ‖w_fn t‖ - inner ℝ (w_fn t) (u_fn t))
  change ContinuousWithinAt g (Set.Icc a b) t₀
  have hpos₀ : 0 < |c_fn t₀| - ‖u_fn t₀‖ := sub_pos.mpr (hgap t₀ ht₀)
  by_cases hw₀ : w_fn t₀ = 0
  · rw [ContinuousWithinAt, show g t₀ = 0 by simp [g, hw₀]]
    let maj : ℝ → ℝ := fun t ↦ ‖w_fn t‖ / (|c_fn t| - ‖u_fn t‖)
    have hmaj_cont : ContinuousWithinAt maj (Set.Icc a b) t₀ :=
      (hw.norm t₀ ht₀).div ((hc.abs t₀ ht₀).sub (hu.norm t₀ ht₀)) hpos₀.ne'
    refine squeeze_zero_norm' ?_ ((show maj t₀ = 0 by simp [maj, hw₀]) ▸ hmaj_cont.tendsto)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs]
    by_cases hwt : w_fn t = 0
    · simp [g, maj, hwt]
    · have hwn : 0 < ‖w_fn t‖ := norm_pos_iff.mpr hwt
      have hg_eq : |g t| = ‖w_fn t‖ ^ 2 / |c_fn t * ‖w_fn t‖ - inner ℝ (w_fn t) (u_fn t)| := by
        simp only [g, hwt, ↓reduceIte, abs_div, abs_pow, abs_norm]
      rw [hg_eq]
      calc ‖w_fn t‖ ^ 2 / |c_fn t * ‖w_fn t‖ - inner ℝ (w_fn t) (u_fn t)|
          ≤ ‖w_fn t‖ ^ 2 / ((|c_fn t| - ‖u_fn t‖) * ‖w_fn t‖) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (sub_pos.mpr (hgap t ht)) hwn)
              abs_matsumoto_denom_ge
        _ = maj t := by
            dsimp only [maj]
            rw [sq, mul_comm (|c_fn t| - ‖u_fn t‖) ‖w_fn t‖, mul_div_mul_left _ _ hwn.ne']
  · have hden₀ : c_fn t₀ * ‖w_fn t₀‖ - inner ℝ (w_fn t₀) (u_fn t₀) ≠ 0 := fun h0 ↦ by
      have hlb := lt_of_lt_of_le (mul_pos hpos₀ (norm_pos_iff.mpr hw₀)) abs_matsumoto_denom_ge
      rw [h0, abs_zero] at hlb; exact lt_irrefl 0 hlb
    have hquot : ContinuousWithinAt
        (fun t ↦ ‖w_fn t‖ ^ 2 / (c_fn t * ‖w_fn t‖ - inner ℝ (w_fn t) (u_fn t)))
        (Set.Icc a b) t₀ :=
      ((hw.norm.pow 2) t₀ ht₀).div ((hc.mul hw.norm |>.sub (hw.inner hu)) t₀ ht₀) hden₀
    refine hquot.congr_of_eventuallyEq ?_ (by simp [g, hw₀])
    filter_upwards [(hw t₀ ht₀).eventually (isOpen_compl_singleton.mem_nhds hw₀)] with t hwt
    simp [g, show w_fn t ≠ 0 from hwt]

private lemma zeroLeadMetric_le_navFinslerMetric_of_norm_lt_any_sign {vM δ : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin n)} (hbound : ‖vT r‖ < vM * Real.cos δ)
    (v : EuclideanSpace ℝ (Fin n)) :
    zeroLeadMetric vM vT r v ≤ navFinslerMetric vM vT δ r v := by
  by_cases hvM : 0 ≤ vM
  · exact zeroLeadMetric_le_navFinslerMetric_of_norm_lt hvM hbound v
  · push Not at hvM
    by_cases hv : v = 0
    · subst hv; simp
    · have hpos_δ : 0 < navFinslerMetric vM vT δ r v := navFinslerMetric_pos hv hbound
      have hsum_neg : vM + ‖vT r‖ < 0 := by nlinarith [Real.neg_one_le_cos δ]
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hcs : -inner ℝ v (vT r) ≤ ‖v‖ * ‖vT r‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm v (vT r))
      have hden0_neg : vM * ‖v‖ - inner ℝ v (vT r) < 0 := by
        linarith [mul_neg_of_neg_of_pos hsum_neg hvn,
          show vM * ‖v‖ + ‖v‖ * ‖vT r‖ = (vM + ‖vT r‖) * ‖v‖ by ring]
      rw [zeroLeadMetric_eq_of_ne_zero vM vT r hv]
      exact (div_neg_of_pos_of_neg (sq_pos_of_pos hvn) hden0_neg).le.trans hpos_δ.le

/-- **Zero-Lead Dominance of the Control-Parametric Finsler Length Functional.**
Along any `C¹` trajectory `γ` on `[a, b]` (`a ≤ b`) and continuous control law `δ` satisfying the
capturability bound `‖vT (γ t)‖ < vM * cos (δ t)` on `[a, b]`, the zero-lead Matsumoto length
`finslerLength (zeroLeadMetric vM vT) γ a b` is at most `controlFinslerLength vM vT δ γ a b`. -/
theorem finslerLength_zeroLeadMetric_le_controlFinslerLength {vM : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (hδ : ContinuousOn δ (Set.Icc a b))
    (hvT : ContinuousOn (fun t ↦ vT (γ t)) (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, ‖vT (γ t)‖ < vM * Real.cos (δ t)) :
    finslerLength (zeroLeadMetric vM vT) γ a b ≤ controlFinslerLength vM vT δ γ a b := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [finslerLength_same, controlFinslerLength_same]
  · let w : ℝ → EuclideanSpace ℝ (Fin n) := derivWithin γ (Set.Icc a b)
    have hw_cont : ContinuousOn w (Set.Icc a b) :=
      hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab_lt) le_rfl
    have hw_Ioo : ∀ t ∈ Set.Ioo a b, deriv γ t = w t := fun t ht ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    have hcongr : ∀ g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        (∫ t in a..b, g t (deriv γ t)) = ∫ t in a..b, g t (w t) := fun g ↦ by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).mem_iff] with t ht htu
      rw [Set.uIoc_of_le hab] at htu; rw [hw_Ioo t (ht.mpr htu)]
    rw [finslerLength_def, controlFinslerLength_apply, hcongr, hcongr]
    have hcont₀ : ContinuousOn (fun t ↦ zeroLeadMetric vM vT (γ t) (w t)) (Set.Icc a b) := by
      refine (continuousOn_matsumoto_quotient (c_fn := fun _ ↦ vM * Real.cos 0)
        continuousOn_const hvT hw_cont fun t ht ↦ ?_).congr fun t _ ↦ by
          rw [zeroLeadMetric_apply, navFinslerMetric_apply]
      calc ‖vT (γ t)‖ < vM * Real.cos (δ t) := hbound t ht
        _ ≤ |vM * Real.cos (δ t)| := le_abs_self _
        _ = |vM| * |Real.cos (δ t)| := abs_mul vM (Real.cos (δ t))
        _ ≤ |vM| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (δ t)) (abs_nonneg vM)
        _ = |vM * Real.cos 0| := by rw [Real.cos_zero, mul_one, mul_one]
    have hcontδ : ContinuousOn (fun t ↦ navFinslerMetric vM vT (δ t) (γ t) (w t))
        (Set.Icc a b) :=
      (continuousOn_matsumoto_quotient
        (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hδ)) hvT hw_cont
        fun t ht ↦ (hbound t ht).trans_le (le_abs_self _)).congr fun t _ ↦
          navFinslerMetric_apply vM vT (δ t) (γ t) (w t)
    exact intervalIntegral.integral_mono_on hab
      (Set.uIcc_of_le hab ▸ hcont₀).intervalIntegrable
      (Set.uIcc_of_le hab ▸ hcontδ).intervalIntegrable
      fun t ht ↦ zeroLeadMetric_le_navFinslerMetric_of_norm_lt_any_sign (hbound t ht) (w t)

/-- Attained equality in `finslerLength_zeroLeadMetric_le_controlFinslerLength` when `δ` vanishes
on `[a, b]`. -/
theorem finslerLength_zeroLeadMetric_eq_controlFinslerLength_zero {vM : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hδ : ∀ t ∈ Set.Icc a b, δ t = 0) :
    finslerLength (zeroLeadMetric vM vT) γ a b = controlFinslerLength vM vT δ γ a b :=
  (controlFinslerLength_eq_finslerLength_zeroLeadMetric_of_cos_eq_one hab fun t ht ↦ by
    rw [hδ t ht, Real.cos_zero]).symm
end ControlFinslerLength

/-! ### 2. Nonmaneuvering Parallel Navigation: Straight-Line Geodesics and Time-Optimality -/
section NonmaneuveringParallelNavigation
variable {n : ℕ}

/-- **Affine Straight-Line Trajectory of Constant-Lead Nonmaneuvering Parallel Navigation.**
If `(r, fun _ ↦ δ₀)` is a parallel-navigation solution against a spatially constant target velocity
`fun _ ↦ w` on `[a, b]`, then `v₀ := (⟪w, u₀⟫ - vM * cos δ₀) • u₀` (`u₀ = ‖r a‖⁻¹ • r a`) is
nonzero and `r t = r a + (t - a) • v₀` for every `t ∈ [a, b]`. -/
theorem IsParallelNavSolution.eq_affine_line_of_const {vM a b δ₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {r : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsParallelNavSolution vM (fun _ ↦ w) a b r (fun _ ↦ δ₀)) :
    let u₀ := ‖r a‖⁻¹ • r a
    let v₀ := (inner ℝ w u₀ - vM * Real.cos δ₀) • u₀
    v₀ ≠ 0 ∧ ∀ t ∈ Set.Icc a b, r t = r a + (t - a) • v₀ := by
  intro u₀ v₀
  have hab : a < b := h.2.1
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨hu₀, _, hIoo⟩ := hlos
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
  have hlt : inner ℝ w u₀ < vM * Real.cos δ₀ :=
    (hIoo ((a + b) / 2) ⟨by linarith, by linarith⟩).2.1
  refine ⟨smul_ne_zero (sub_neg.mpr hlt).ne hu₀_ne, fun t ht ↦ ?_⟩
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ r s - (r a + (s - a) • v₀)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    h.2.2.1.sub (continuousOn_const.add
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const))
  have hg_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt g 0 s := fun s hs ↦ by
    have haff_s : HasDerivAt (fun τ ↦ r a + (τ - a) • v₀) v₀ s := by
      simpa only [one_smul] using (((hasDerivAt_id' s).sub_const a).smul_const v₀).const_add (r a)
    have hsub := ((hIoo s hs).1).fun_sub haff_s; rwa [sub_self] at hsub
  have hg_zero : g t = 0 := by
    rcases ht.1.eq_or_lt with rfl | hat
    · simp [g]
    · refine ext_inner_right ℝ fun z ↦ ?_
      rw [inner_zero_left]
      let φ : ℝ → ℝ := fun s ↦ inner ℝ (g s) z
      have hφ_cont : ContinuousOn φ (Set.Icc a t) :=
        (hg_cont.mono (Set.Icc_subset_Icc_right ht.2)).inner continuousOn_const
      have hφ_deriv : ∀ s ∈ Set.Ioo a t, HasDerivAt φ 0 s := fun s hs ↦ by
        simpa using (hg_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).inner ℝ (hasDerivAt_const s z)
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hat hφ_cont hφ_deriv
      have hdiv0 : (φ t - φ a) / (t - a) = 0 := hslope.symm
      rw [show φ a = 0 by simp [φ, g], sub_zero, div_eq_zero_iff] at hdiv0
      exact hdiv0.resolve_right (sub_pos.mpr hat).ne'
  exact sub_eq_zero.mp hg_zero

/-- Explicit intercept duration `b - a = ‖r a‖ / (vM * cos δ₀ - ⟪w, u₀⟫)` for a constant-lead
nonmaneuvering parallel-navigation solution reaching `r b = 0`. -/
theorem IsParallelNavSolution.intercept_time_eq_of_const {vM a b δ₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {r : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsParallelNavSolution vM (fun _ ↦ w) a b r (fun _ ↦ δ₀)) (hrb : r b = 0) :
    let u₀ := ‖r a‖⁻¹ • r a
    b - a = ‖r a‖ / (vM * Real.cos δ₀ - inner ℝ w u₀) := by
  intro u₀
  have hlos := h.los_properties; dsimp only at hlos; obtain ⟨hu₀, hr_u₀, hIoo⟩ := hlos
  have hpos : 0 < vM * Real.cos δ₀ - inner ℝ w u₀ :=
    sub_pos.mpr (hIoo ((a + b) / 2) ⟨by linarith [h.2.1], by linarith [h.2.1]⟩).2.1
  have hrb_aff := (h.eq_affine_line_of_const).2 b ⟨h.2.1.le, le_rfl⟩
  have hu₀_sq : inner ℝ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  have hin_ra : inner ℝ (r a) u₀ = ‖r a‖ := by
    conv_lhs => rw [hr_u₀ a ⟨le_rfl, h.2.1⟩]
    rw [real_inner_smul_left, hu₀_sq, mul_one]
  have hin := congrArg (fun z ↦ inner ℝ z u₀) hrb_aff
  rw [hrb, inner_zero_left, inner_add_left, hin_ra, smul_smul, real_inner_smul_left, hu₀_sq,
    mul_one] at hin
  rw [eq_div_iff hpos.ne']; linarith

/-- Every nonconstant affine trajectory `t ↦ r₀ + (t - a) • v₀` (`v₀ ≠ 0`) is a Finsler geodesic
of the spatially constant navigation metric `navFinslerMetric vM (fun _ ↦ w) δ₀`. -/
theorem isFinslerGeodesicOn_navFinslerMetric_affine_const (vM : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (δ₀ : ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : v₀ ≠ 0) (a b : ℝ) :
    IsFinslerGeodesicOn (navFinslerMetric vM (fun _ ↦ w) δ₀) Set.univ
      (fun t ↦ r₀ + (t - a) • v₀) a b := by
  have hF_const : navFinslerMetric vM (fun _ ↦ w) δ₀ =
      fun _ y ↦ navFinslerMetric vM (fun _ ↦ w) δ₀ 0 y := by
    ext x y; simp only [navFinslerMetric_apply]
  have hcurve : (fun t ↦ r₀ + (t - a) • v₀) = fun t ↦ (r₀ - a • v₀) + t • v₀ := by
    ext t i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hF_const, hcurve]
  exact isFinslerGeodesicOn_affine_line (navFinslerMetric vM (fun _ ↦ w) δ₀ 0)
    (r₀ - a • v₀) hv₀ a b
/-- Every nonconstant affine trajectory `t ↦ r₀ + (t - a) • v₀` (`v₀ ≠ 0`) is a Finsler geodesic
of the spatially constant zero-lead metric `zeroLeadMetric vM (fun _ ↦ w)`. -/
theorem isFinslerGeodesicOn_zeroLeadMetric_affine_const (vM : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (r₀ : EuclideanSpace ℝ (Fin n))
    {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : v₀ ≠ 0) (a b : ℝ) :
    IsFinslerGeodesicOn (zeroLeadMetric vM (fun _ ↦ w)) Set.univ
      (fun t ↦ r₀ + (t - a) • v₀) a b := by
  rw [zeroLeadMetric_def]; exact isFinslerGeodesicOn_navFinslerMetric_affine_const vM w 0 r₀ hv₀ a b

private lemma isFinslerGeodesicOn_const_of_eq_affine {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {a b : ℝ} (hab : a < b) {r : ℝ → EuclideanSpace ℝ (Fin n)}
    {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : v₀ ≠ 0)
    (haff : ∀ t ∈ Set.Icc a b, r t = r a + (t - a) • v₀)
    (hra : DifferentiableAt ℝ r a) (hrb : DifferentiableAt ℝ r b) :
    IsFinslerGeodesicOn (fun _ y ↦ F₀ y) Set.univ r a b := by
  have hdr : ∀ t ∈ Set.Icc a b, deriv r t = v₀ := fun t ht ↦ by
    have hr_diff : DifferentiableAt ℝ r t := by
      rcases ht.1.eq_or_lt with rfl | hat
      · exact hra
      · rcases ht.2.eq_or_lt with rfl | htb
        · exact hrb
        · have hev : r =ᶠ[𝓝 t] fun s ↦ r a + (s - a) • v₀ := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hat, htb⟩] with s hs
            exact haff s ⟨hs.1.le, hs.2.le⟩
          exact ((((hasDerivAt_id' t).sub_const a).smul_const v₀).const_add
            (r a)).differentiableAt.congr_of_eventuallyEq hev
    have hwithin_r := hr_diff.hasDerivAt.hasDerivWithinAt (s := Set.Icc a b)
    have hwithin_aff : HasDerivWithinAt (fun s ↦ r a + (s - a) • v₀) v₀ (Set.Icc a b) t := by
      simpa only [one_smul] using
        ((((hasDerivAt_id' t).sub_const a).smul_const v₀).const_add (r a)).hasDerivWithinAt
    exact (hwithin_r.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
      ((hwithin_aff.congr (fun s hs ↦ haff s hs) (haff t ht)).derivWithin
        (uniqueDiffOn_Icc hab t ht))
  have hcd : ContDiffOn ℝ 2 r (Set.Icc a b) :=
    (contDiffOn_const.add ((contDiffOn_id.sub contDiffOn_const).smul contDiffOn_const)).congr
      fun t ht ↦ haff t ht
  rw [isFinslerGeodesicOn_iff]
  refine ⟨hcd, fun t ht ↦ ⟨trivial, by rw [hdr t ht]; exact hv₀⟩, fun t ht ↦ ?_⟩
  have hdr_ev : deriv r =ᶠ[𝓝 t] fun _ ↦ v₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hdr s ⟨hs.1.le, hs.2.le⟩
  rw [hdr_ev.deriv_eq, deriv_const, sprayCoeff_const_eq_zero, smul_zero, add_zero]

/-- **Constant-Lead Nonmaneuvering Parallel Navigation Trajectories Are `F_{δ₀}`-Geodesics.**
Every constant-lead parallel-navigation solution `(r, fun _ ↦ δ₀)` against a spatially constant
target velocity `fun _ ↦ w` (differentiable at the endpoints `a` and `b`) is a Finsler geodesic of
`navFinslerMetric vM (fun _ ↦ w) δ₀` on `[a, b]`. -/
theorem isFinslerGeodesicOn_of_parallelNav_const {vM a b δ₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {r : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsParallelNavSolution vM (fun _ ↦ w) a b r (fun _ ↦ δ₀))
    (hra : DifferentiableAt ℝ r a) (hrb : DifferentiableAt ℝ r b) :
    IsFinslerGeodesicOn (navFinslerMetric vM (fun _ ↦ w) δ₀) Set.univ r a b := by
  obtain ⟨hv₀, haff⟩ := h.eq_affine_line_of_const
  rw [show navFinslerMetric vM (fun _ ↦ w) δ₀ = fun _ y ↦ navFinslerMetric vM (fun _ ↦ w) δ₀ 0 y by
    ext x y; simp only [navFinslerMetric_apply]]
  exact isFinslerGeodesicOn_const_of_eq_affine h.2.1 hv₀ haff hra hrb
/-- **Constant-Lead Nonmaneuvering Parallel Navigation Trajectories Are `F_0`-Geodesics.**
Every constant-lead parallel-navigation solution `(r, fun _ ↦ δ₀)` against a spatially constant
target velocity `fun _ ↦ w` (differentiable at the endpoints `a` and `b`) is also a Finsler
geodesic of `zeroLeadMetric vM (fun _ ↦ w)` on `[a, b]`. -/
theorem isFinslerGeodesicOn_zeroLeadMetric_of_parallelNav_const {vM a b δ₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {r : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsParallelNavSolution vM (fun _ ↦ w) a b r (fun _ ↦ δ₀))
    (hra : DifferentiableAt ℝ r a) (hrb : DifferentiableAt ℝ r b) :
    IsFinslerGeodesicOn (zeroLeadMetric vM (fun _ ↦ w)) Set.univ r a b := by
  obtain ⟨hv₀, haff⟩ := h.eq_affine_line_of_const
  rw [show zeroLeadMetric vM (fun _ ↦ w) = fun _ y ↦ zeroLeadMetric vM (fun _ ↦ w) 0 y by
    ext x y; simp only [zeroLeadMetric_apply, navFinslerMetric_apply]]
  exact isFinslerGeodesicOn_const_of_eq_affine h.2.1 hv₀ haff hra hrb

private lemma finslerLength_const_eq_of_eq_affine {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {a b : ℝ} (hab : a < b) {r : ℝ → EuclideanSpace ℝ (Fin n)}
    {v₀ : EuclideanSpace ℝ (Fin n)} (haff : ∀ t ∈ Set.Icc a b, r t = r a + (t - a) • v₀) :
    finslerLength (fun _ y ↦ F₀ y) r a b =
      finslerLength (fun _ y ↦ F₀ y) (fun t ↦ r a + t • v₀) a b := by
  rw [finslerLength_affine_line, finslerLength_def]
  have hcongr : ∫ t in a..b, F₀ (deriv r t) = ∫ _ in a..b, F₀ v₀ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).mem_iff] with t ht htu
    rw [Set.uIoc_of_le hab.le] at htu
    have hev : r =ᶠ[𝓝 t] fun s ↦ r a + (s - a) • v₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds (ht.mpr htu)] with s hs; exact haff s ⟨hs.1.le, hs.2.le⟩
    have hd : deriv r t = v₀ := by
      rw [hev.deriv_eq]
      simpa only [one_smul] using
        ((((hasDerivAt_id' t).sub_const a).smul_const v₀).const_add (r a)).deriv
    rw [hd]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]

/-- **Global `F_{δ₀}`-Length Minimization of Nonmaneuvering Parallel Navigation.**
When `2 * ‖w‖ < vM * cos δ₀`, a constant-lead parallel-navigation solution `r` against `fun _ ↦ w`
globally minimizes `finslerLength (navFinslerMetric vM (fun _ ↦ w) δ₀)` among all `C¹` curves on
`[a, b]` with the same endpoints. -/
theorem finslerLength_navFinslerMetric_le_of_parallelNav_const {vM a b δ₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {r γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsParallelNavSolution vM (fun _ ↦ w) a b r (fun _ ↦ δ₀))
    (hbound : 2 * ‖w‖ < vM * Real.cos δ₀)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (hγa : γ a = r a) (hγb : γ b = r b) :
    finslerLength (navFinslerMetric vM (fun _ ↦ w) δ₀) r a b ≤
      finslerLength (navFinslerMetric vM (fun _ ↦ w) δ₀) γ a b := by
  obtain ⟨_, haff⟩ := h.eq_affine_line_of_const
  have hF_const : navFinslerMetric vM (fun _ ↦ w) δ₀ =
      fun _ y ↦ navFinslerMetric vM (fun _ ↦ w) δ₀ 0 y := by
    ext x y; simp only [navFinslerMetric_apply]
  have hMink : FinslerGeometry.IsMinkowskiNorm (navFinslerMetric vM (fun _ ↦ w) δ₀ 0) :=
    isMinkowskiNorm_navFinslerMetric_of_two_mul_norm_lt hbound
  rw [hF_const, finslerLength_const_eq_of_eq_affine h.2.1 haff]
  exact finslerLength_affine_line_le hMink h.2.1.le (r a) _ hγ hγa
    (hγb.trans (haff b ⟨h.2.1.le, le_rfl⟩))
/-- **Global `F_0`-Length Minimization of Nonmaneuvering Parallel Navigation.**
When `2 * ‖w‖ < vM * cos δ₀`, a constant-lead parallel-navigation solution `r` against `fun _ ↦ w`
also globally minimizes `finslerLength (zeroLeadMetric vM (fun _ ↦ w))` among all `C¹` curves on
`[a, b]` with the same endpoints. -/
theorem finslerLength_zeroLeadMetric_le_of_parallelNav_const {vM a b δ₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {r γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsParallelNavSolution vM (fun _ ↦ w) a b r (fun _ ↦ δ₀))
    (hbound : 2 * ‖w‖ < vM * Real.cos δ₀)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (hγa : γ a = r a) (hγb : γ b = r b) :
    finslerLength (zeroLeadMetric vM (fun _ ↦ w)) r a b ≤
      finslerLength (zeroLeadMetric vM (fun _ ↦ w)) γ a b := by
  obtain ⟨_, haff⟩ := h.eq_affine_line_of_const
  have hF_const : zeroLeadMetric vM (fun _ ↦ w) =
      fun _ y ↦ zeroLeadMetric vM (fun _ ↦ w) 0 y := by
    ext x y; simp only [zeroLeadMetric_apply, navFinslerMetric_apply]
  have hbound₀ : 2 * ‖w‖ < vM * Real.cos 0 := hbound.trans_le (by
    rw [Real.cos_zero]; exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) h.1.le)
  have hMink : FinslerGeometry.IsMinkowskiNorm (zeroLeadMetric vM (fun _ ↦ w) 0) := by
    rw [zeroLeadMetric_def]; exact isMinkowskiNorm_navFinslerMetric_of_two_mul_norm_lt hbound₀
  rw [hF_const, finslerLength_const_eq_of_eq_affine h.2.1 haff]
  exact finslerLength_affine_line_le hMink h.2.1.le (r a) _ hγ hγa
    (hγb.trans (haff b ⟨h.2.1.le, le_rfl⟩))

/-- **Global Intercept Time-Optimality Bound for Nonmaneuvering Parallel Navigation.**
For any parallel-navigation solution `(r, δ)` (allowing arbitrary continuous time-varying `δ`)
against a constant target velocity `fun _ ↦ w` from `r 0 = r₀` to intercept `r T = 0`, the maximum
closing speed `vM * √(1 - (‖w_perp‖ / vM)²) - ⟪w, u₀⟫` (`u₀ = ‖r₀‖⁻¹ • r₀`,
`w_perp = w - ⟪w, u₀⟫ • u₀`) is strictly positive and `‖r₀‖ / v_close ≤ T`. -/
theorem intercept_time_le_of_parallelNav_const {vM T : ℝ}
    {w r₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ}
    (h : IsParallelNavSolution vM (fun _ ↦ w) 0 T r δ) (hr0 : r 0 = r₀) (hrT : r T = 0) :
    let u₀ := ‖r₀‖⁻¹ • r₀
    let w_perp := w - inner ℝ w u₀ • u₀
    0 < vM * Real.sqrt (1 - (‖w_perp‖ / vM) ^ 2) - inner ℝ w u₀ ∧
      ‖r₀‖ / (vM * Real.sqrt (1 - (‖w_perp‖ / vM) ^ 2) - inner ℝ w u₀) ≤ T := by
  intro u₀ w_perp
  have hlos := h.los_properties; dsimp only at hlos; rw [hr0] at hlos; obtain ⟨_, _, hIoo⟩ := hlos
  set v_close : ℝ := vM * Real.sqrt (1 - (‖w_perp‖ / vM) ^ 2) - inner ℝ w u₀
  have hcos_le : ∀ t ∈ Set.Ioo 0 T,
      Real.cos (δ t) ≤ Real.sqrt (1 - (‖w_perp‖ / vM) ^ 2) := fun t ht ↦ by
    have hdiv : ‖w_perp‖ / vM = |Real.sin (δ t)| := by
      rw [(hIoo t ht).2.2, mul_div_cancel_left₀ _ h.1.ne']
    have hsq : 1 - (‖w_perp‖ / vM) ^ 2 = Real.cos (δ t) ^ 2 := by rw [hdiv, sq_abs, Real.cos_sq']
    rw [hsq, Real.sqrt_sq_eq_abs]; exact le_abs_self _
  have hrate_le : ∀ t ∈ Set.Ioo 0 T,
      vM * Real.cos (δ t) - inner ℝ w u₀ ≤ v_close := fun t ht ↦ by
    dsimp only [v_close]; linarith [mul_le_mul_of_nonneg_left (hcos_le t ht) h.1.le]
  have hmid : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith [h.2.1], by linarith [h.2.1]⟩
  have hv_pos : 0 < v_close :=
    lt_of_lt_of_le (sub_pos.mpr (hIoo (T / 2) hmid).2.1) (hrate_le (T / 2) hmid)
  refine ⟨hv_pos, ?_⟩
  let φ : ℝ → ℝ := fun s ↦ -‖r s‖
  have hφ_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt φ (vM * Real.cos (δ t) - inner ℝ w u₀) t := fun t ht ↦ by
    have hd := h.hasDerivAt_norm ht; dsimp only at hd; rw [hr0] at hd
    convert hd.fun_neg using 1; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ vM * Real.cos (δ t) - inner ℝ w u₀) h.2.1 h.2.2.1.norm.neg hφ_deriv
  rw [show φ T - φ 0 = ‖r₀‖ by simp [φ, hr0, hrT], sub_zero] at hslope
  rw [div_le_iff₀ hv_pos]
  linarith [(div_le_iff₀ h.2.1).mp (hslope.symm.trans_le (hrate_le c hc))]

/-- **Global Time-Optimality of Constant-Lead Parallel Navigation (`cos δ₀ ≥ 0`).**
Any constant-lead parallel-navigation solution `(r_opt, fun _ ↦ δ₀)` with `0 ≤ Real.cos δ₀`
reaching `0` from `r₀` at time `T_opt` achieves `T_opt ≤ T` against every time-varying
parallel-navigation solution `(r, δ)` from `r₀` to `0`. -/
theorem intercept_time_const_le_of_parallelNav {vM δ₀ T_opt T : ℝ}
    {w r₀ : EuclideanSpace ℝ (Fin n)} {r_opt r : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ}
    (h_opt : IsParallelNavSolution vM (fun _ ↦ w) 0 T_opt r_opt (fun _ ↦ δ₀))
    (hcos₀ : 0 ≤ Real.cos δ₀) (hr_opt0 : r_opt 0 = r₀) (hr_optT : r_opt T_opt = 0)
    (h : IsParallelNavSolution vM (fun _ ↦ w) 0 T r δ) (hr0 : r 0 = r₀) (hrT : r T = 0) :
    T_opt ≤ T := by
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖r₀‖⁻¹ • r₀
  set w_perp : EuclideanSpace ℝ (Fin n) := w - inner ℝ w u₀ • u₀
  have hT_eq := h_opt.intercept_time_eq_of_const hr_optT
  dsimp only at hT_eq; rw [sub_zero, hr_opt0] at hT_eq
  have hlos_opt := h_opt.los_properties; dsimp only at hlos_opt; rw [hr_opt0] at hlos_opt
  have hmid : T_opt / 2 ∈ Set.Ioo 0 T_opt := ⟨by linarith [h_opt.2.1], by linarith [h_opt.2.1]⟩
  have hdiv : ‖w_perp‖ / vM = |Real.sin δ₀| := by
    rw [(hlos_opt.2.2 (T_opt / 2) hmid).2.2, mul_div_cancel_left₀ _ h_opt.1.ne']
  rw [show Real.cos δ₀ = Real.sqrt (1 - (‖w_perp‖ / vM) ^ 2) by
    rw [hdiv, sq_abs, ← Real.cos_sq', Real.sqrt_sq hcos₀]] at hT_eq
  rw [hT_eq]; exact (intercept_time_le_of_parallelNav_const h hr0 hrT).2
end NonmaneuveringParallelNavigation

/-! ### 3. Unconstrained Unit-Indicatrix Time-Optimal Trajectories -/
section UnconstrainedIndicatrixGeodesics
variable {n : ℕ}

/-- Admissible unit-indicatrix transfer `(γ, δ)` on `U` joining `x_i` to `x_f` in duration `T > 0`
along the control system `γ'(t) ∈ navIndicatrix vM vT (δ t) (γ t)`. -/
def IsAdmissibleIndicatrixTransfer (vM : ℝ)
    (vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (x_i x_f : EuclideanSpace ℝ (Fin n))
    (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ → ℝ) : Prop :=
  0 < T ∧ ContinuousOn γ (Set.Icc 0 T) ∧ ContinuousOn δ (Set.Icc 0 T) ∧ γ 0 = x_i ∧ γ T = x_f ∧
    ∀ t ∈ Set.Ioo 0 T, γ t ∈ U ∧ DifferentiableAt ℝ γ t ∧
      ‖vT (γ t)‖ < vM * Real.cos (δ t) ∧ deriv γ t ∈ navIndicatrix vM vT (δ t) (γ t)
/-- Definitional formula for `IsAdmissibleIndicatrixTransfer`. -/
theorem isAdmissibleIndicatrixTransfer_def (vM : ℝ)
    (vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (x_i x_f : EuclideanSpace ℝ (Fin n))
    (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ → ℝ) :
    IsAdmissibleIndicatrixTransfer vM vT U x_i x_f T γ δ =
      (0 < T ∧ ContinuousOn γ (Set.Icc 0 T) ∧ ContinuousOn δ (Set.Icc 0 T) ∧ γ 0 = x_i ∧
        γ T = x_f ∧ ∀ t ∈ Set.Ioo 0 T, γ t ∈ U ∧ DifferentiableAt ℝ γ t ∧
          ‖vT (γ t)‖ < vM * Real.cos (δ t) ∧ deriv γ t ∈ navIndicatrix vM vT (δ t) (γ t)) := rfl
/-- Equivalence unfolding `IsAdmissibleIndicatrixTransfer`. -/
@[simp, grind =] theorem isAdmissibleIndicatrixTransfer_iff {vM : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x_i x_f : EuclideanSpace ℝ (Fin n)}
    {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ} :
    IsAdmissibleIndicatrixTransfer vM vT U x_i x_f T γ δ ↔
      0 < T ∧ ContinuousOn γ (Set.Icc 0 T) ∧ ContinuousOn δ (Set.Icc 0 T) ∧ γ 0 = x_i ∧
        γ T = x_f ∧ ∀ t ∈ Set.Ioo 0 T, γ t ∈ U ∧ DifferentiableAt ℝ γ t ∧
          ‖vT (γ t)‖ < vM * Real.cos (δ t) ∧ deriv γ t ∈ navIndicatrix vM vT (δ t) (γ t) := Iff.rfl

/-- Along any `C¹` admissible unit-indicatrix transfer `(γ, δ)` on `[0, T]` with continuous target
velocity `t ↦ vT (γ t)` and endpoint capturability, `controlFinslerLength vM vT δ γ 0 T = T` and
`finslerLength (zeroLeadMetric vM vT) γ 0 T ≤ T`. -/
theorem IsAdmissibleIndicatrixTransfer.finslerLength_zeroLeadMetric_le_time {vM T : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x_i x_f : EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ}
    (htr : IsAdmissibleIndicatrixTransfer vM vT U x_i x_f T γ δ)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 T)) (hvT : ContinuousOn (fun t ↦ vT (γ t)) (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc 0 T, ‖vT (γ t)‖ < vM * Real.cos (δ t)) :
    controlFinslerLength vM vT δ γ 0 T = T ∧
      finslerLength (zeroLeadMetric vM vT) γ 0 T ≤ T := by
  have hlen_T : controlFinslerLength vM vT δ γ 0 T = T := by
    rw [controlFinslerLength_apply]
    have hcongr : ∫ t in (0 : ℝ)..T, navFinslerMetric vM vT (δ t) (γ t) (deriv γ t) =
        ∫ _ in (0 : ℝ)..T, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := T)).mem_iff] with t ht htu
      rw [Set.uIoc_of_le htr.1.le] at htu
      exact mem_navIndicatrix.mp (htr.2.2.2.2.2 t (ht.mpr htu)).2.2.2
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact ⟨hlen_T, (finslerLength_zeroLeadMetric_le_controlFinslerLength htr.1.le hγ htr.2.2.1 hvT
    hbound).trans_eq hlen_T⟩

private lemma hasDerivAt_deriv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ → E} {t : ℝ} (hc : ContDiffAt ℝ 2 c t) :
    HasDerivAt (deriv c) (deriv (deriv c) t) t :=
  (((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp t
    (hc.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero).hasDerivAt

private lemma exists_contDiff_one_extension {a b : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 γ t) :
    ∃ γ_ext : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 γ_ext ∧
      Set.EqOn γ_ext γ (Set.Icc a b) ∧ Set.EqOn (deriv γ_ext) (deriv γ) (Set.Icc a b) := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b := fun t ↦
    ⟨le_max_left a (min b t), max_le hab.le (min_le_left b t)⟩
  have hdr_on : ContinuousOn (deriv γ) (Set.Icc a b) := fun t ht ↦
    (hasDerivAt_deriv_of_contDiffAt_two (hγ t ht)).continuousAt.continuousWithinAt
  let w : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ deriv γ (clamp t)
  have hw_cont : Continuous w :=
    hdr_on.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  let γ_ext : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ a + ∫ u in a..t, w u
  have hhas_deriv : ∀ t : ℝ, HasDerivAt γ_ext (w t) t := fun t ↦ by
    simpa only [zero_add] using (hasDerivAt_const t (γ a)).fun_add
      (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable a t)
        (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt)
  have hfderiv_cont : Continuous (fderiv ℝ γ_ext) := by
    rw [show fderiv ℝ γ_ext = fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (w t) by
      ext t x; rw [(hhas_deriv t).hasFDerivAt.fderiv]; rfl]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin n)) 1).continuous.comp hw_cont
  refine ⟨γ_ext, contDiff_one_iff_fderiv.mpr ⟨fun t ↦ (hhas_deriv t).differentiableAt,
    hfderiv_cont⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hcongr : ∫ u in a..t, w u = ∫ u in a..t, deriv γ u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hu
      simp [w, clamp, min_eq_right (hu.2.trans ht.2), max_eq_right hu.1]
    have hftc : ∫ u in a..t, deriv γ u = γ t - γ a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ by
          rw [Set.uIcc_of_le ht.1] at hu
          exact ((hγ u ⟨hu.1, hu.2.trans ht.2⟩).differentiableAt two_ne_zero).hasDerivAt)
        ((Set.uIcc_of_le ht.1 ▸ hdr_on.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable)
    simp [γ_ext, hcongr, hftc]
  · rw [(hhas_deriv t).deriv]; simp [w, clamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma isFinslerGeodesicOn_of_regular_unitSpeed_length_min
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) {a b : ℝ} (hab : a < b)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 c t)
    (hunit : ∀ t ∈ Set.Icc a b, c t ∈ U ∧ F (c t) (deriv c t) = 1)
    (hmin : ∀ γ : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 γ t) → γ a = c a → γ b = c b →
      (∀ t ∈ Set.Icc a b, γ t ∈ U) → (∀ t ∈ Set.Icc a b, deriv γ t ≠ 0) →
      finslerLength F c a b ≤ finslerLength F γ a b) :
    IsFinslerGeodesicOn F U c a b := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcU : ∀ t ∈ Set.Icc a b, c t ∈ U ∧ deriv c t ≠ 0 := fun t ht ↦ by
    refine ⟨(hunit t ht).1, fun h0 ↦ ?_⟩
    have hFx := (FinslerGeometry.isSmoothFinslerMetricOn_iff.mp hF).2 (c t) (hunit t ht).1
    have h1 := (hunit t ht).2; rw [h0, hFx.map_zero] at h1; exact zero_ne_one h1
  have hlen_c : finslerLength F c a b = b - a := by
    rw [finslerLength_def, intervalIntegral.integral_congr
      (g := fun _ ↦ (1 : ℝ)) (fun t ht ↦ (hunit t (Set.uIcc_of_le hab.le ▸ ht)).2)]; simp
  have hact_c : TauCeti.lagrangianAction (fun _ ↦ finslerEnergyLagrangian F) c a b =
      (b - a) / 2 := by
    rw [TauCeti.lagrangianAction_def, intervalIntegral.integral_congr (g := fun _ ↦ (1 / 2 : ℝ))
      (fun t ht ↦ by
        rw [finslerEnergyLagrangian_apply, FinslerGeometry.halfSq_apply,
          (hunit t (Set.uIcc_of_le hab.le ▸ ht)).2]; norm_num)]; simp [div_eq_mul_inv]
  have hstat : TauCeti.IsActionStationary 2 (fun _ ↦ finslerEnergyLagrangian F) c a b := by
    refine ⟨by rwa [Set.uIcc_of_le hab.le], fun {Q} hQ0 hQ ↦ ?_⟩
    have hQ_cd : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 (Function.uncurry Q) (0, t) := fun t ht ↦
      contMDiffAt_iff_contDiffAt.mp (hQ.contMDiffAt t ht)
    have hEL : ContDiffOn ℝ ∞ (finslerEnergyLagrangian F) (U ×ˢ ({(0 : E)}ᶜ : Set E)) := by
      rw [show finslerEnergyLagrangian F = fun p ↦ (1 / 2 : ℝ) * (Function.uncurry F p) ^ 2 by
        ext ⟨q, v⟩; simp [finslerEnergyLagrangian_apply, FinslerGeometry.halfSq_apply]]
      exact contDiffOn_const.mul (hF.1.pow 2)
    have hL_cd : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 1
        (Function.uncurry (fun _ : ℝ ↦ finslerEnergyLagrangian F))
        (t, (Q 0 t, deriv (Q 0) t)) := by
      rw [hQ0, Set.uIcc_of_le hab.le]; intro t ht
      exact (((hEL.contDiffAt ((hU.prod isOpen_compl_singleton).mem_nhds
        (show (c t, deriv c t) ∈ U ×ˢ {0}ᶜ from hcU t ht))).of_le (by simp)).comp
        (t, (c t, deriv c t)) contDiffAt_snd)
    have hdiff_act := (TauCeti.hasDerivAt_lagrangianAction hQ_cd hL_cd).differentiableAt
    have hderiv_slice : ∀ {s t : ℝ}, DifferentiableAt ℝ (Function.uncurry Q) (s, t) →
        deriv (Q s) t = fderiv ℝ (Function.uncurry Q) (s, t) (0, 1) := fun {s t} hd ↦
      (hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))).deriv
    let W : Set (ℝ × ℝ) := {z | ContDiffAt ℝ 2 (Function.uncurry Q) z ∧
      Function.uncurry Q z ∈ U ∧ fderiv ℝ (Function.uncurry Q) z (0, 1) ≠ 0}
    have hWo : IsOpen W := by
      rw [isOpen_iff_mem_nhds]; rintro z ⟨hz1, hz2, hz3⟩
      have h3 : ContinuousAt (fun w ↦ fderiv ℝ (Function.uncurry Q) w (0, 1)) z :=
        ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.continuousAt).comp
          (hz1.fderiv_right (m := 1) le_rfl).continuousAt
      filter_upwards [hz1.eventually (by simp), hz1.continuousAt.eventually (hU.mem_nhds hz2),
        h3.eventually (isOpen_compl_singleton.mem_nhds hz3)] with _ hw1 hw2 hw3
      exact ⟨hw1, hw2, hw3⟩
    have h0_sub : ({0} : Set ℝ) ×ˢ Set.Icc a b ⊆ W := by
      rintro ⟨_, t⟩ ⟨rfl, ht⟩
      have hcd0 := hQ_cd t (Set.uIcc_of_le hab.le ▸ ht)
      refine ⟨hcd0, by change Q 0 t ∈ U; rw [hQ0]; exact (hcU t ht).1, ?_⟩
      rw [← hderiv_slice (hcd0.differentiableAt two_ne_zero), hQ0]; exact (hcU t ht).2
    obtain ⟨U₀, V₀, hU₀_open, -, h0U₀, hV₀, hUV₀⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hWo h0_sub
    have hloc : IsLocalMin
        (fun s ↦ TauCeti.lagrangianAction (fun _ ↦ finslerEnergyLagrangian F) (Q s) a b) 0 := by
      filter_upwards [hU₀_open.mem_nhds (h0U₀ rfl), hQ.eventually_apply_left,
        hQ.eventually_apply_right] with s hsU hQa hQb
      rw [hQ0, hact_c]
      have hQs_W : ∀ t ∈ Set.Icc a b, (s, t) ∈ W := fun t ht ↦ hUV₀ ⟨hsU, hV₀ ht⟩
      have hQs_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (Q s) t := fun t ht ↦
        (hQs_W t ht).1.comp t (contDiff_prodMk_right s).contDiffAt
      have hQs_U : ∀ t ∈ Set.Icc a b, Q s t ∈ U := fun t ht ↦ (hQs_W t ht).2.1
      have hQs_ne : ∀ t ∈ Set.Icc a b, deriv (Q s) t ≠ 0 := fun t ht ↦ by
        rw [hderiv_slice ((hQs_W t ht).1.differentiableAt two_ne_zero)]; exact (hQs_W t ht).2.2
      have hF_cont : ContinuousOn (fun t ↦ F (Q s t) (deriv (Q s) t)) (Set.Icc a b) := by
        have hpair : ContinuousOn (fun t ↦ (Q s t, deriv (Q s) t)) (Set.Icc a b) := fun t ht ↦
          ((hQs_cd t ht).continuousAt.prodMk
            (hasDerivAt_deriv_of_contDiffAt_two (hQs_cd t ht)).continuousAt).continuousWithinAt
        exact hF.1.continuousOn.comp hpair fun t ht ↦ ⟨hQs_U t ht, hQs_ne t ht⟩
      have hint_F : IntervalIntegrable (fun t ↦ F (Q s t) (deriv (Q s) t)) volume a b :=
        (Set.uIcc_of_le hab.le ▸ hF_cont).intervalIntegrable
      have hint_sq : IntervalIntegrable
          (fun t ↦ finslerEnergyLagrangian F (Q s t, deriv (Q s) t)) volume a b :=
        ((Set.uIcc_of_le hab.le ▸
          ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hF_cont.pow 2))).intervalIntegrable).congr
            fun t _ ↦ by simp [finslerEnergyLagrangian_apply, FinslerGeometry.halfSq_apply]
      have hint_half : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume a b :=
        intervalIntegrable_const
      have hlen_le_act : finslerLength F (Q s) a b ≤
          TauCeti.lagrangianAction (fun _ ↦ finslerEnergyLagrangian F) (Q s) a b +
            (b - a) / 2 := by
        rw [finslerLength_def, TauCeti.lagrangianAction_def]
        have hmono := intervalIntegral.integral_mono_on hab.le hint_F (hint_sq.add hint_half)
          fun t _ ↦ by
            rw [finslerEnergyLagrangian_apply, FinslerGeometry.halfSq_apply]
            nlinarith [sq_nonneg (F (Q s t) (deriv (Q s) t) - 1)]
        rw [intervalIntegral.integral_add hint_sq hint_half, intervalIntegral.integral_const,
          smul_eq_mul] at hmono; linarith
      have hmin_s : b - a ≤ finslerLength F (Q s) a b := by
        rw [← hlen_c]
        exact hmin (Q s) hQs_cd (hQa.trans (congrFun hQ0 a)) (hQb.trans (congrFun hQ0 b))
          hQs_U hQs_ne
      linarith
    exact hdiff_act.hasDerivAt.congr_deriv hloc.deriv_eq_zero
  exact (isActionStationary_finslerEnergy_iff_isFinslerGeodesicOn hU hF hab hc hcU).mp hstat

/-- **Fixed-Control Unit-Indicatrix Time-Optimality Implies `F_{δ₀}`-Geodesic.**
If `U` is open, `vT` is `C^∞` on `U` with `2 * ‖vT x‖ < vM * cos δ₀`, and `c` is a `C²`
unit-`F_{δ₀}` trajectory on `[0, t_f]` (`0 < t_f`) minimizing transfer duration among all
fixed-`δ₀` unit-indicatrix transfers in `U` with the same endpoints, then `c` is a Finsler
geodesic of `navFinslerMetric vM vT δ₀` in `U`. -/
theorem isFinslerGeodesicOn_navFinslerMetric_of_timeOptimal_fixedControl {vM δ₀ t_f : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hvT : ContDiffOn ℝ ∞ vT U) (hbound : ∀ x ∈ U, 2 * ‖vT x‖ < vM * Real.cos δ₀)
    (ht_f : 0 < t_f) {c : ℝ → EuclideanSpace ℝ (Fin n)}
    (hc : ∀ t ∈ Set.Icc 0 t_f, ContDiffAt ℝ 2 c t)
    (hunit : ∀ t ∈ Set.Icc 0 t_f, c t ∈ U ∧ deriv c t ∈ navIndicatrix vM vT δ₀ (c t))
    (hopt : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsAdmissibleIndicatrixTransfer vM vT U (c 0) (c t_f) T γ (fun _ ↦ δ₀) → t_f ≤ T) :
    IsFinslerGeodesicOn (navFinslerMetric vM vT δ₀) U c 0 t_f := by
  have hF := isSmoothFinslerMetricOn_navFinslerMetric hvT hbound
  have hunit' : ∀ t ∈ Set.Icc 0 t_f,
      c t ∈ U ∧ navFinslerMetric vM vT δ₀ (c t) (deriv c t) = 1 :=
    fun t ht ↦ ⟨(hunit t ht).1, mem_navIndicatrix.mp (hunit t ht).2⟩
  have hlen_c : finslerLength (navFinslerMetric vM vT δ₀) c 0 t_f = t_f := by
    rw [finslerLength_def, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))
      (fun t ht ↦ (hunit' t (Set.uIcc_of_le ht_f.le ▸ ht)).2)]; simp
  refine isFinslerGeodesicOn_of_regular_unitSpeed_length_min hU hF ht_f hc hunit'
    fun γ hγ hγ0 hγf hγU hγ_ne ↦ ?_
  rw [hlen_c]
  obtain ⟨γ_ext, hγ_ext_cd, hγ_ext_eq, hdr_ext_eq⟩ := exists_contDiff_one_extension ht_f hγ
  have hvT_cont : ContinuousOn (fun t ↦ vT (γ_ext t)) (Set.Icc 0 t_f) :=
    hvT.continuousOn.comp hγ_ext_cd.continuous.continuousOn fun t ht ↦ by
      rw [hγ_ext_eq ht]; exact hγU t ht
  have hdr_ne : ∀ t ∈ Set.Icc 0 t_f, deriv γ_ext t ≠ 0 := fun t ht ↦ by
    rw [hdr_ext_eq ht]; exact hγ_ne t ht
  have hlt : ∀ t ∈ Set.Icc 0 t_f, ‖vT (γ_ext t)‖ < vM * Real.cos δ₀ := fun t ht ↦ by
    rw [hγ_ext_eq ht]; linarith [hbound (γ t) (hγU t ht), norm_nonneg (vT (γ t))]
  have hrep := exists_unitSpeed_reparam_of_pos (δ := fun _ ↦ δ₀) ht_f hγ_ext_cd
    continuousOn_const hvT_cont hdr_ne hlt
  dsimp only at hrep; obtain ⟨hL_pos, τ, _, hτ_cont, _, hτ0, hτL, _, hτ_Ioo⟩ := hrep
  set L : ℝ := ∫ t in (0 : ℝ)..t_f, navFinslerMetric vM vT δ₀ (γ_ext t) (deriv γ_ext t)
  rw [← show L = finslerLength (navFinslerMetric vM vT δ₀) γ 0 t_f by
    rw [finslerLength_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht_f.le] at ht; rw [hγ_ext_eq ht, hdr_ext_eq ht]]
  refine hopt L (γ_ext ∘ τ) ⟨hL_pos, (hγ_ext_cd.continuous.comp hτ_cont).continuousOn,
    continuousOn_const, ?_, ?_, fun s hs ↦ ?_⟩
  · simp [Function.comp_apply, hτ0, hγ_ext_eq ⟨le_rfl, ht_f.le⟩, hγ0]
  · simp [Function.comp_apply, hτL, hγ_ext_eq ⟨ht_f.le, le_rfl⟩, hγf]
  · obtain ⟨hτs, hτ_d, _, hmem_ind⟩ := hτ_Ioo s hs
    have hτs_Icc : τ s ∈ Set.Icc 0 t_f := ⟨hτs.1.le, hτs.2.le⟩
    exact ⟨by simp only [Function.comp_apply, hγ_ext_eq hτs_Icc]; exact hγU (τ s) hτs_Icc,
      ((hγ_ext_cd.differentiable one_ne_zero) (τ s)).comp s hτ_d.differentiableAt,
      hlt (τ s) hτs_Icc, hmem_ind⟩

private lemma eq_zero_of_continuousOn_nonneg_integral_eq_zero {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_nn : ∀ t ∈ Set.Icc a b, 0 ≤ g t)
    (hint0 : ∫ t in a..b, g t = 0) : ∀ t ∈ Set.Icc a b, g t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hg_pos : 0 < g t₀ := lt_of_le_of_ne (hg_nn t₀ ht₀) (Ne.symm hne)
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont t₀ ht₀) (g t₀ / 2) (half_pos hg_pos)
  set a₁ : ℝ := max a (t₀ - ε / 2)
  set b₁ : ℝ := min b (t₀ + ε / 2)
  have ha_le : a ≤ a₁ := le_max_left _ _
  have hb_le : b₁ ≤ b := min_le_left _ _
  have ha₁_lt : a₁ < b₁ :=
    lt_min (max_lt hab (by linarith [ht₀.2])) (max_lt (by linarith [ht₀.1]) (by linarith))
  have hsub_bound : ∀ s ∈ Set.Icc a₁ b₁, g t₀ / 2 ≤ g s := fun s hs ↦ by
    have hs_ab : s ∈ Set.Icc a b := ⟨ha_le.trans hs.1, hs.2.trans hb_le⟩
    have hdist : dist s t₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ le_max_right a (t₀ - ε / 2), hs.1],
        by linarith [min_le_right b (t₀ + ε / 2), hs.2]⟩
    have hlt := hε hs_ab hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hint_on : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable g volume x y :=
    fun x y hx hxy hy ↦ (hg_cont.mono (Set.Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  have h1 := hint_on a a₁ le_rfl ha_le (ha₁_lt.le.trans hb_le)
  have h2 := hint_on a₁ b₁ ha_le ha₁_lt.le hb_le
  have h3 := hint_on b₁ b (ha_le.trans ha₁_lt.le) hb_le le_rfl
  have hsplit : (∫ t in a..a₁, g t) + (∫ t in a₁..b₁, g t) + (∫ t in b₁..b, g t) =
      ∫ t in a..b, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  have hnn1 : 0 ≤ ∫ t in a..a₁, g t := intervalIntegral.integral_nonneg ha_le fun s hs ↦
    hg_nn s ⟨hs.1, hs.2.trans (ha₁_lt.le.trans hb_le)⟩
  have hnn3 : 0 ≤ ∫ t in b₁..b, g t := intervalIntegral.integral_nonneg hb_le fun s hs ↦
    hg_nn s ⟨(ha_le.trans ha₁_lt.le).trans hs.1, hs.2⟩
  have hmid : (b₁ - a₁) * (g t₀ / 2) ≤ ∫ t in a₁..b₁, g t := by
    have hm := intervalIntegral.integral_mono_on ha₁_lt.le intervalIntegrable_const h2 hsub_bound
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hpos_mid : 0 < (b₁ - a₁) * (g t₀ / 2) := mul_pos (sub_pos.mpr ha₁_lt) (half_pos hg_pos)
  linarith [hsplit, hint0]

/-- **Unconstrained Unit-Indicatrix Time-Optimality Implies Zero-Lead Reduction and Geodesicity.**
If `U` is open, `vT` is `C^∞` on `U` with `2 * ‖vT x‖ < vM`, and `(c, δ_opt)` is a `C²`
trajectory with continuous lead control `δ_opt` on `[0, t_f]` (`0 < t_f`) satisfying
`‖vT (c t)‖ < vM * cos (δ_opt t)` and `c'(t) ∈ navIndicatrix vM vT (δ_opt t) (c t)` inside `U`
that minimizes transfer time `T` among all admissible unit-indicatrix transfers `(γ, δ)` in `U`
with the same endpoints, then `cos (δ_opt t) = 1` and `c'(t) ∈ navIndicatrix vM vT 0 (c t)` across
`[0, t_f]`, and `c` is a Finsler geodesic of both `zeroLeadMetric vM vT` and every
`navFinslerMetric vM vT (δ_opt s)` (`s ∈ [0, t_f]`) in `U`. -/
theorem isFinslerGeodesicOn_zeroLeadMetric_of_timeOptimal_indicatrix {vM t_f : ℝ}
    {vT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hvT : ContDiffOn ℝ ∞ vT U) (hbound : ∀ x ∈ U, 2 * ‖vT x‖ < vM)
    (ht_f : 0 < t_f) {c : ℝ → EuclideanSpace ℝ (Fin n)} {δ_opt : ℝ → ℝ}
    (hc : ∀ t ∈ Set.Icc 0 t_f, ContDiffAt ℝ 2 c t)
    (hδ : ContinuousOn δ_opt (Set.Icc 0 t_f))
    (hcapt : ∀ t ∈ Set.Icc 0 t_f, ‖vT (c t)‖ < vM * Real.cos (δ_opt t))
    (hunit : ∀ t ∈ Set.Icc 0 t_f, c t ∈ U ∧ deriv c t ∈ navIndicatrix vM vT (δ_opt t) (c t))
    (hopt : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ → ℝ),
      IsAdmissibleIndicatrixTransfer vM vT U (c 0) (c t_f) T γ δ → t_f ≤ T) :
    (∀ t ∈ Set.Icc 0 t_f, Real.cos (δ_opt t) = 1 ∧ deriv c t ∈ navIndicatrix vM vT 0 (c t)) ∧
      IsFinslerGeodesicOn (zeroLeadMetric vM vT) U c 0 t_f ∧
      ∀ s ∈ Set.Icc 0 t_f, IsFinslerGeodesicOn (navFinslerMetric vM vT (δ_opt s)) U c 0 t_f := by
  obtain ⟨c_ext, hc_ext_cd, hc_ext_eq, hdr_ext_eq⟩ := exists_contDiff_one_extension ht_f hc
  have hvT_cont : ContinuousOn (fun t ↦ vT (c_ext t)) (Set.Icc 0 t_f) :=
    hvT.continuousOn.comp hc_ext_cd.continuous.continuousOn fun t ht ↦ by
      rw [hc_ext_eq ht]; exact (hunit t ht).1
  have hcapt_ext : ∀ t ∈ Set.Icc 0 t_f, ‖vT (c_ext t)‖ < vM * Real.cos (δ_opt t) := fun t ht ↦ by
    rw [hc_ext_eq ht]; exact hcapt t ht
  have htr_opt : IsAdmissibleIndicatrixTransfer vM vT U (c 0) (c t_f) t_f c_ext δ_opt :=
    ⟨ht_f, hc_ext_cd.continuous.continuousOn, hδ, hc_ext_eq ⟨le_rfl, ht_f.le⟩,
      hc_ext_eq ⟨ht_f.le, le_rfl⟩, fun t ht ↦ by
        have ht_Icc : t ∈ Set.Icc 0 t_f := ⟨ht.1.le, ht.2.le⟩
        refine ⟨?_, (hc_ext_cd.differentiable one_ne_zero) t, hcapt_ext t ht_Icc, ?_⟩
        · rw [hc_ext_eq ht_Icc]; exact (hunit t ht_Icc).1
        · rw [hc_ext_eq ht_Icc, hdr_ext_eq ht_Icc]; exact (hunit t ht_Icc).2⟩
  have hlen_le : finslerLength (zeroLeadMetric vM vT) c_ext 0 t_f ≤ t_f :=
    (htr_opt.finslerLength_zeroLeadMetric_le_time hc_ext_cd.contDiffOn hvT_cont hcapt_ext).2
  have hdr_ne_c : ∀ t ∈ Set.Icc 0 t_f, deriv c t ≠ 0 := fun t ht h0 ↦ by
    have h1 := mem_navIndicatrix.mp (hunit t ht).2
    rw [h0, navFinslerMetric_zero] at h1; exact zero_ne_one h1
  have hdr_ne : ∀ t ∈ Set.Icc 0 t_f, deriv c_ext t ≠ 0 := fun t ht ↦ by
    rw [hdr_ext_eq ht]; exact hdr_ne_c t ht
  have hlt0 : ∀ t ∈ Set.Icc 0 t_f, ‖vT (c_ext t)‖ < vM * Real.cos 0 := fun t ht ↦ by
    rw [hc_ext_eq ht, Real.cos_zero, mul_one]
    linarith [hbound (c t) (hunit t ht).1, norm_nonneg (vT (c t))]
  have hrep := exists_unitSpeed_reparam_of_pos (δ := fun _ ↦ 0) ht_f hc_ext_cd
    continuousOn_const hvT_cont hdr_ne hlt0
  dsimp only at hrep; obtain ⟨hL_pos, τ, _, hτ_cont, _, hτ0, hτL, _, hτ_Ioo⟩ := hrep
  have hvM_pos : 0 < vM :=
    by linarith [hbound (c 0) (hunit 0 ⟨le_rfl, ht_f.le⟩).1, norm_nonneg (vT (c 0))]
  set L₀ : ℝ := ∫ t in (0 : ℝ)..t_f, navFinslerMetric vM vT 0 (c_ext t) (deriv c_ext t)
  have hlen_ge : t_f ≤ finslerLength (zeroLeadMetric vM vT) c_ext 0 t_f := by
    have hL_eq : L₀ = finslerLength (zeroLeadMetric vM vT) c_ext 0 t_f := by
      rw [finslerLength_def, zeroLeadMetric_def]
    rw [← hL_eq]
    refine hopt L₀ (c_ext ∘ τ) (fun _ ↦ 0)
      ⟨hL_pos, (hc_ext_cd.continuous.comp hτ_cont).continuousOn,
        continuousOn_const, ?_, ?_, fun s hs ↦ ?_⟩
    · change c_ext (τ 0) = c 0; rw [hτ0, hc_ext_eq ⟨le_rfl, ht_f.le⟩]
    · change c_ext (τ L₀) = c t_f; rw [hτL, hc_ext_eq ⟨ht_f.le, le_rfl⟩]
    · obtain ⟨hτs, hτ_d, _, hmem_ind⟩ := hτ_Ioo s hs
      have hτs_Icc : τ s ∈ Set.Icc 0 t_f := ⟨hτs.1.le, hτs.2.le⟩
      exact ⟨by simp only [Function.comp_apply, hc_ext_eq hτs_Icc]; exact (hunit _ hτs_Icc).1,
        ((hc_ext_cd.differentiable one_ne_zero) (τ s)).comp s hτ_d.differentiableAt,
        hlt0 (τ s) hτs_Icc, hmem_ind⟩
  have hlen_eq : finslerLength (zeroLeadMetric vM vT) c_ext 0 t_f = t_f :=
    le_antisymm hlen_le hlen_ge
  have hF0_smooth := isSmoothFinslerMetricOn_zeroLeadMetric hvT hbound
  have hF0_cont : ContinuousOn
      (fun t ↦ zeroLeadMetric vM vT (c_ext t) (deriv c_ext t)) (Set.Icc 0 t_f) := by
    have hpair : ContinuousOn (fun t ↦ (c_ext t, deriv c_ext t)) (Set.Icc 0 t_f) :=
      (hc_ext_cd.continuous.prodMk (hc_ext_cd.continuous_deriv le_rfl)).continuousOn
    exact hF0_smooth.1.continuousOn.comp hpair fun t ht ↦
      ⟨by dsimp only; rw [hc_ext_eq ht]; exact (hunit t ht).1, hdr_ne t ht⟩
  have hF0_le_one : ∀ t ∈ Set.Icc 0 t_f,
      zeroLeadMetric vM vT (c_ext t) (deriv c_ext t) ≤ 1 := fun t ht ↦ by
    calc zeroLeadMetric vM vT (c_ext t) (deriv c_ext t)
        ≤ navFinslerMetric vM vT (δ_opt t) (c_ext t) (deriv c_ext t) :=
          zeroLeadMetric_le_navFinslerMetric_of_norm_lt hvM_pos.le (hcapt_ext t ht) (deriv c_ext t)
      _ = 1 := by
          rw [hc_ext_eq ht, hdr_ext_eq ht]; exact mem_navIndicatrix.mp (hunit t ht).2
  have hg_zero : ∀ t ∈ Set.Icc 0 t_f,
      1 - zeroLeadMetric vM vT (c_ext t) (deriv c_ext t) = 0 := by
    refine eq_zero_of_continuousOn_nonneg_integral_eq_zero ht_f (continuousOn_const.sub hF0_cont)
      (fun t ht ↦ sub_nonneg.mpr (hF0_le_one t ht)) ?_
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hF0_cont.intervalIntegrable_of_Icc ht_f.le), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, ← finslerLength_def, hlen_eq, sub_self]
  have hzero_unit : ∀ t ∈ Set.Icc 0 t_f,
      Real.cos (δ_opt t) = 1 ∧ deriv c t ∈ navIndicatrix vM vT 0 (c t) := fun t ht ↦ by
    have hF0_one : zeroLeadMetric vM vT (c t) (deriv c t) = 1 := by
      have h := sub_eq_zero.mp (hg_zero t ht)
      rw [hc_ext_eq ht, hdr_ext_eq ht] at h; exact h.symm
    have hmem0 : deriv c t ∈ navIndicatrix vM vT 0 (c t) := by
      rw [mem_navIndicatrix, ← zeroLeadMetric_apply]; exact hF0_one
    have hFδ_one : navFinslerMetric vM vT (δ_opt t) (c t) (deriv c t) = 1 :=
      mem_navIndicatrix.mp (hunit t ht).2
    have hne := hdr_ne_c t ht
    have hnorm_pos : 0 < ‖deriv c t‖ := norm_pos_iff.mpr hne
    rw [zeroLeadMetric_eq_of_ne_zero vM vT (c t) hne] at hF0_one
    rw [navFinslerMetric_ne_zero vM vT (δ_opt t) (c t) hne] at hFδ_one
    have hd0_ne : vM * ‖deriv c t‖ - inner ℝ (deriv c t) (vT (c t)) ≠ 0 :=
      fun h0 ↦ by rw [h0, div_zero] at hF0_one; exact zero_ne_one hF0_one
    have hdδ_ne : vM * Real.cos (δ_opt t) * ‖deriv c t‖ - inner ℝ (deriv c t) (vT (c t)) ≠ 0 :=
      fun h0 ↦ by rw [h0, div_zero] at hFδ_one; exact zero_ne_one hFδ_one
    have heq1 := (div_eq_one_iff_eq hd0_ne).mp hF0_one
    have heq2 := (div_eq_one_iff_eq hdδ_ne).mp hFδ_one
    have hprod : vM * (1 - Real.cos (δ_opt t)) * ‖deriv c t‖ = 0 := by linarith
    have hprod' : vM * (1 - Real.cos (δ_opt t)) = 0 :=
      (mul_eq_zero.mp hprod).resolve_right hnorm_pos.ne'
    have hsub0 : 1 - Real.cos (δ_opt t) = 0 :=
      (mul_eq_zero.mp hprod').resolve_left hvM_pos.ne'
    exact ⟨by linarith, hmem0⟩
  have hgeo0 : IsFinslerGeodesicOn (zeroLeadMetric vM vT) U c 0 t_f := by
    rw [zeroLeadMetric_def]
    exact isFinslerGeodesicOn_navFinslerMetric_of_timeOptimal_fixedControl hU hvT
      (fun x hx ↦ by simpa only [Real.cos_zero, mul_one] using hbound x hx)
      ht_f hc (fun t ht ↦ ⟨(hunit t ht).1, (hzero_unit t ht).2⟩)
      fun T γ htr ↦ hopt T γ (fun _ ↦ 0) htr
  refine ⟨hzero_unit, hgeo0, fun s hs ↦ ?_⟩
  have hF_eq : navFinslerMetric vM vT (δ_opt s) = zeroLeadMetric vM vT := by
    ext x y; simp [zeroLeadMetric_apply, navFinslerMetric_apply, (hzero_unit s hs).1]
  rwa [hF_eq]
end UnconstrainedIndicatrixGeodesics

/-! ### 4. Planar Spatially-Varying Shear Counterexample -/
section ShearCounterexample

private lemma halfSq_shear_zeroLeadMetric_neg_ten_e0 (z : EuclideanSpace ℝ (Fin 2)) :
    let vT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ (r 1) • planarUnit 0
    let y : EuclideanSpace ℝ (Fin 2) := (-10 : ℝ) • planarUnit 0
    FinslerGeometry.halfSq (zeroLeadMetric 10 vT z) y = 50 / (10 + z 1) ^ 2 := by
  intro vT y
  have hy_norm : ‖y‖ = 10 := by
    simp only [y, norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs]; norm_num
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; norm_num)
  have hinner : inner ℝ y (vT z) = -10 * z 1 := by
    simp only [y, vT, real_inner_smul_left, real_inner_smul_right, inner_planarUnit_self, mul_one]
    ring
  rw [FinslerGeometry.halfSq_apply, zeroLeadMetric_eq_of_ne_zero 10 vT z hy_ne, hy_norm, hinner,
    show (10 : ℝ) ^ 2 = 10 * 10 by norm_num,
    show (10 : ℝ) * 10 - -10 * z 1 = 10 * (10 + z 1) by ring,
    mul_div_mul_left (10 : ℝ) (10 + z 1) (by norm_num), div_pow]; ring

private lemma sprayRHS_shear_counterexample {t : ℝ} :
    let vT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ (r 1) • planarUnit 0
    let x : EuclideanSpace ℝ (Fin 2) := (1 - 10 * t) • planarUnit 0
    let y : EuclideanSpace ℝ (Fin 2) := (-10 : ℝ) • planarUnit 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := planarUnit (Real.pi / 2)
    FinslerGeometry.sprayRHS (zeroLeadMetric 10 vT) x y e₁ = 1 / 10 := by
  intro vT x y e₁
  let F := zeroLeadMetric 10 vT
  change FinslerGeometry.sprayRHS F x y e₁ = 1 / 10
  rw [FinslerGeometry.sprayRHS_apply]
  have hvel_zero : fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z y) x y e₁ = 0 := by
    let g : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      fun z ↦ FinslerGeometry.velDerivHalfSq F z y
    change fderiv ℝ g x y e₁ = 0
    by_cases hg : DifferentiableAt ℝ g x
    · have hline : ∀ s : ℝ, F (x + s • y) = F x := fun s ↦ by
        ext v
        have hx1 : x 1 = 0 := by simp [x]
        have hz1 : (x + s • y) 1 = 0 := by simp [hx1, show y 1 = 0 by simp [y]]
        simp only [F, zeroLeadMetric_apply, navFinslerMetric_apply, vT, hx1, hz1, zero_smul]
      have hg_const : (fun s : ℝ ↦ g (x + s • y)) = fun _ ↦ g x := by
        ext s v; simp only [g, FinslerGeometry.velDerivHalfSq_def, hline s]
      have hd1 : HasDerivAt (fun s : ℝ ↦ g (x + s • y)) (fderiv ℝ g x y) 0 := by
        have hpath : HasDerivAt (fun s : ℝ ↦ x + s • y) y 0 := by
          simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)
        have hg_at : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • y) := by simpa using hg.hasFDerivAt
        exact hg_at.comp_hasDerivAt 0 hpath
      have hd2 : HasDerivAt (fun s : ℝ ↦ g (x + s • y)) 0 0 := by
        rw [hg_const]; exact hasDerivAt_const 0 (g x)
      rw [hd1.unique hd2, zero_apply]
    · rw [fderiv_zero_of_not_differentiableAt hg]; simp
  have hpos_val : FinslerGeometry.posDerivHalfSq F x y e₁ = -1 / 10 := by
    rw [FinslerGeometry.posDerivHalfSq_apply]
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let φ : ℝ → ℝ := fun u ↦ 50 / (10 + u) ^ 2
    have hfun : (fun z ↦ FinslerGeometry.halfSq (F z) y) = φ ∘ p₁ :=
      funext halfSq_shear_zeroLeadMetric_neg_ten_e0
    have hφ_deriv : HasDerivAt φ (-1 / 10) (p₁ x) := by
      rw [show p₁ x = 0 by simp [p₁, x]]
      have hsq : HasDerivAt (fun u : ℝ ↦ (10 + u) ^ 2) 20 0 := by
        convert ((hasDerivAt_id' (0 : ℝ)).const_add (10 : ℝ)).pow 2 using 1; norm_num
      convert (hasDerivAt_const (0 : ℝ) (50 : ℝ)).div hsq (by norm_num : (10 + (0 : ℝ)) ^ 2 ≠ 0)
        using 1; norm_num
    have hcomp := hφ_deriv.hasFDerivAt.comp x p₁.hasFDerivAt
    rw [hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply, show p₁ e₁ = 1 by simp [p₁, e₁]]; simp
  rw [hvel_zero, hpos_val]; ring

/-- **Planar Spatially-Varying Shear Counterexample to Unconstrained Geodesic Optimality.**
On `U = Metric.ball 0 4 ⊆ ℝ²` with pursuer speed `vM = 10` and smooth shear target velocity field
`vT r = (r 1) • planarUnit 0`:
1. `zeroLeadMetric 10 vT` is a smooth strongly convex Matsumoto Finsler metric on `U`;
2. `r_opt t = (1 - 10 * t) • planarUnit 0` with `δ_opt = 0` is a unit-speed parallel-navigation
   solution on `[0, 1 / 10]` from `planarUnit 0` to `0` lying inside `U`;
3. `1 / 10 ≤ T` for every parallel-navigation solution `(r, δ)` from `planarUnit 0` to `0`, so
   `(r_opt, δ_opt)` is globally time-optimal among all parallel-navigation solutions;
4. the Finsler geodesic equation for `zeroLeadMetric 10 vT` fails at every `t ∈ (0, 1 / 10)`, and
   in particular `¬ IsFinslerGeodesicOn (zeroLeadMetric 10 vT) U r_opt (1 / 40) (3 / 40)`. -/
theorem not_isFinslerGeodesicOn_timeOptimal_parallelNav_counterexample :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 4
    let vT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ (r 1) • planarUnit 0
    let r_opt : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - 10 * t) • planarUnit 0
    let δ_opt : ℝ → ℝ := fun _ ↦ 0
    FinslerGeometry.IsSmoothFinslerMetricOn (zeroLeadMetric 10 vT) U ∧
      IsParallelNavSolution 10 vT 0 (1 / 10) r_opt δ_opt ∧
      r_opt 0 = planarUnit 0 ∧ r_opt (1 / 10) = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 10),
        r_opt t ∈ U ∧ navFinslerMetric 10 vT (δ_opt t) (r_opt t) (deriv r_opt t) = 1) ∧
      (∀ (T : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ → ℝ),
        IsParallelNavSolution 10 vT 0 T r δ → r 0 = planarUnit 0 → r T = 0 → 1 / 10 ≤ T) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 10),
        deriv (deriv r_opt) t +
          (2 : ℝ) • FinslerGeometry.sprayCoeff (zeroLeadMetric 10 vT)
            (r_opt t) (deriv r_opt t) ≠ 0) ∧
      ¬ IsFinslerGeodesicOn (zeroLeadMetric 10 vT) U r_opt (1 / 40) (3 / 40) := by
  intro U vT r_opt δ_opt
  have hvT_smooth : ContDiffOn ℝ ∞ vT U := by
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    exact ((show vT = fun r ↦ p₁ r • planarUnit 0 from rfl) ▸
      (p₁.contDiff.smul contDiff_const).contDiffOn)
  have hvT_bound : ∀ r ∈ U, 2 * ‖vT r‖ < 10 := fun r hr ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hr
    have hr1_eq : r 1 = inner ℝ r (planarUnit (Real.pi / 2)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; simp
    have hr1_le : |r 1| ≤ ‖r‖ := by
      rw [hr1_eq]
      simpa only [norm_planarUnit, mul_one] using
        abs_real_inner_le_norm r (planarUnit (Real.pi / 2))
    linarith [show ‖vT r‖ = |r 1| by simp [vT, norm_smul, Real.norm_eq_abs]]
  have hF_smooth := isSmoothFinslerMetricOn_zeroLeadMetric hvT_smooth hvT_bound
  have hsol : IsParallelNavSolution 10 vT 0 (1 / 10) r_opt δ_opt := by
    refine isParallelNavSolution_of_planar_polar (lam₀ := 0) (sT := fun _ ↦ 0) (θ := fun _ ↦ 0)
      (by norm_num) (by norm_num) (by fun_prop) continuousOn_const
      (fun t ht ↦ by linarith [ht.2]) (fun t _ ↦ by simp [vT])
      (fun t _ ↦ ?_) (fun _ _ ↦ by simp [δ_opt]) (fun _ _ ↦ by simp [δ_opt])
    convert ((hasDerivAt_id' t).const_mul (10 : ℝ)).const_sub (1 : ℝ) using 1; simp [δ_opt]
  have hr_deriv : ∀ t : ℝ, HasDerivAt r_opt ((-10 : ℝ) • planarUnit 0) t := fun t ↦ by
    convert (((hasDerivAt_id' t).const_mul (10 : ℝ)).const_sub (1 : ℝ)).smul_const (planarUnit 0)
      using 1; simp
  have hdr_eq : deriv r_opt = fun _ ↦ (-10 : ℝ) • planarUnit 0 := funext fun t ↦ (hr_deriv t).deriv
  have hIcc_prop : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10),
      r_opt t ∈ U ∧ navFinslerMetric 10 vT (δ_opt t) (r_opt t) (deriv r_opt t) = 1 := fun t ht ↦ by
    have hmemU : r_opt t ∈ U := by
      rw [Metric.mem_ball, dist_zero_right]
      simp only [r_opt, norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    refine ⟨hmemU, ?_⟩; rw [hdr_eq]
    have hy_norm : ‖(-10 : ℝ) • planarUnit 0‖ = 10 := by
      simp only [norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs]; norm_num
    have hy_ne : (-10 : ℝ) • planarUnit 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; norm_num)
    rw [navFinslerMetric_ne_zero 10 vT (δ_opt t) (r_opt t) hy_ne, hy_norm,
      show vT (r_opt t) = 0 by simp [vT, r_opt]]
    simp [δ_opt]; norm_num
  have htime_opt : ∀ (T : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ → ℝ),
      IsParallelNavSolution 10 vT 0 T r δ → r 0 = planarUnit 0 → r T = 0 → 1 / 10 ≤ T := by
    intro T r δ h hr0 hrT
    have hu₀ : ‖r 0‖⁻¹ • r 0 = planarUnit 0 := by simp [hr0]
    have hlos := h.los_properties; dsimp only at hlos; rw [hu₀] at hlos
    obtain ⟨_, hr_u₀, _⟩ := hlos
    let φ : ℝ → ℝ := fun s ↦ -‖r s‖
    have hφ_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt φ (10 * Real.cos (δ s)) s := fun s hs ↦ by
      have hrs1 : (r s) 1 = 0 := by rw [hr_u₀ s ⟨hs.1.le, hs.2⟩]; simp
      have hd := h.hasDerivAt_norm hs; dsimp only at hd
      rw [hu₀, show vT (r s) = 0 by simp [vT, hrs1], inner_zero_left, zero_sub] at hd
      convert hd.fun_neg using 1; ring
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ 10 * Real.cos (δ s))
      h.2.1 h.2.2.1.norm.neg hφ_deriv
    rw [show φ T - φ 0 = 1 by simp [φ, hr0, hrT], sub_zero] at hslope
    have hle : 1 / T ≤ 10 := hslope.symm.trans_le (by linarith [Real.cos_le_one (δ c)])
    linarith [(div_le_iff₀ h.2.1).mp hle]
  have hnot_spray : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 10),
      deriv (deriv r_opt) t +
        (2 : ℝ) • FinslerGeometry.sprayCoeff (zeroLeadMetric 10 vT)
          (r_opt t) (deriv r_opt t) ≠ 0 := fun t ht hzero ↦ by
    rw [show deriv (deriv r_opt) t = 0 by rw [hdr_eq, deriv_const], zero_add] at hzero
    have hFx : FinslerGeometry.IsMinkowskiNorm (zeroLeadMetric 10 vT (r_opt t)) :=
      (FinslerGeometry.isSmoothFinslerMetricOn_iff.mp hF_smooth).2 (r_opt t)
        (hIcc_prop t ⟨ht.1.le, ht.2.le⟩).1
    have hy_ne : deriv r_opt t ≠ 0 := by
      rw [hdr_eq]; exact smul_ne_zero (by norm_num) (planarUnit_ne_zero 0)
    have hsp := FinslerGeometry.fundamentalTensor_two_smul_sprayCoeff hFx hy_ne
      (planarUnit (Real.pi / 2))
    rw [hzero, map_zero, zero_apply, hdr_eq, sprayRHS_shear_counterexample] at hsp
    norm_num at hsp
  have hnot_geo : ¬ IsFinslerGeodesicOn (zeroLeadMetric 10 vT) U r_opt (1 / 40) (3 / 40) :=
    fun hgeo ↦ hnot_spray (1 / 20) ⟨by norm_num, by norm_num⟩
      ((isFinslerGeodesicOn_iff.mp hgeo).2.2 (1 / 20) ⟨by norm_num, by norm_num⟩)
  exact ⟨hF_smooth, hsol, by norm_num [r_opt], by norm_num [r_opt], hIcc_prop, htime_opt,
    hnot_spray, hnot_geo⟩

end ShearCounterexample
end Papers.arxiv_1101_1537
