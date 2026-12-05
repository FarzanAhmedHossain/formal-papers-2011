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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_1101_1537.KinematicsAndMetric
public import Papers.arxiv_1101_1537.TimeOptimalGeodesics
public import Papers.arxiv_1101_1537.VariationalAndPontryagin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Berwald Pursuer Second-Order ODE and the Planar Nonmaneuvering Example

Formalization under standard Lean axioms of the Berwald connection differential operators and
pursuer second-order geodesic ODE (Theorem 1.3, Section 1, lines 120–132) together with the
planar nonmaneuvering target example (Subsection 4.2, Example 4.1, lines 290–299) of M. Rafie-Rad,
*Time-Optimal solutions of Parallel Navigation and Finsler geodesics* (`arXiv:1101.1537v1`).

## Main declarations

- **Berwald differential operators & Euler contraction**:
  `paperBerwaldDeriv`, `paperBerwaldDeriv_def`, `paperBerwaldDeriv_apply`,
  `berwaldCovDeriv`, `berwaldCovDeriv_def`, `berwaldCovDeriv_apply`,
  `berwaldCovDeriv_add`, `berwaldCovDeriv_sub`, `berwaldCovDeriv_const_smul`,
  `berwaldConn_self_self_eq_two_smul_sprayCoeff`,
  `berwaldCovDeriv_deriv_eq_spray`, `paperBerwaldDeriv_deriv_eq_spray`, `paperBerwaldDeriv_sub`.
- **Pursuer second-order ODEs & counterexamples**:
  `pursuer_ode_berwaldCovDeriv`, `pursuer_ode_berwaldCovDeriv_coord`,
  `pursuer_ode_paperBerwaldDeriv`, `pursuer_ode_paperBerwaldDeriv_coord`,
  `IsFinslerGeodesicOn.pursuer_ode_berwaldCovDeriv`,
  `IsFinslerGeodesicOn.pursuer_ode_paperBerwaldDeriv`,
  `pursuer_ode_paperBerwaldDeriv_of_const_vT`,
  `not_pursuer_ode_timeOptimal_parallelNav_counterexample`,
  `pursuer_ode_quadratic_sign_counterexample`.
- **Planar nonmaneuvering target & joint benchmark**:
  `velocityRatio`, `nonmaneuveringLeadAngle`, `nonmaneuvering_transverse_law`,
  `nonmaneuvering_straight_line_geodesic`, `nonmaneuvering_metric_flat_and_geodesic`,
  `nonmaneuvering_intercept_solution`, `planar_nonmaneuvering_joint_benchmark`.

## Source correspondence (`arXiv:1101.1537v1`)

- Section 1 (Theorem 1.3, lines 120–132): `paperBerwaldDeriv`, `berwaldCovDeriv`,
  `berwaldConn_self_self_eq_two_smul_sprayCoeff`, `pursuer_ode_berwaldCovDeriv`,
  `pursuer_ode_berwaldCovDeriv_coord`, `pursuer_ode_paperBerwaldDeriv`,
  `pursuer_ode_paperBerwaldDeriv_coord`, `pursuer_ode_paperBerwaldDeriv_of_const_vT`,
  `not_pursuer_ode_timeOptimal_parallelNav_counterexample`,
  `pursuer_ode_quadratic_sign_counterexample`.
- Subsection 4.2, Example 4.1 (lines 290–299): `velocityRatio`,
  `nonmaneuveringLeadAngle`, `nonmaneuvering_transverse_law`,
  `nonmaneuvering_metric_flat_and_geodesic`, `nonmaneuvering_intercept_solution`,
  `planar_nonmaneuvering_joint_benchmark`.

## Formalization notes

In `arXiv:1101.1537v1`, Section 1 (line 122) defines the differential operator along a range curve
$\mathbf{r}$ by $\frac{\nabla Y^i}{dt} := \frac{dY^i}{dt} + G^i_{jk}(\mathbf{r}, \dot{\mathbf{r}},
\delta) Y^j Y^k$, which is quadratic in $Y$ rather than linear, and Theorem 1.3 (line 130) states
that the time-optimal parallel-navigation pursuer trajectory $\mathbf{r}_M$ satisfies
$\ddot{\mathbf{r}}_M^i + G^i_{jk}(\mathbf{r}, \mathbf{v}, \delta) \mathbf{v}_M^j \mathbf{v}_M^k =
\frac{\nabla \mathbf{v}_T^i}{dt}$. Along any Finsler geodesic $\mathbf{r} = \mathbf{r}_T -
\mathbf{r}_M$ with $\dot{\mathbf{r}} = \mathbf{v}_T - \mathbf{v}_M$, Euler's contraction
$G^i_{jk}(\mathbf{r}, \dot{\mathbf{r}}, \delta) \dot{r}^j \dot{r}^k = 2 G^i(\mathbf{r},
\dot{\mathbf{r}}, \delta)$ (`berwaldConn_self_self_eq_two_smul_sprayCoeff`) makes the geodesic
equation read $\frac{d\dot{\mathbf{r}}}{dt} + \Gamma(\dot{\mathbf{r}}, \dot{\mathbf{r}}) = 0$.
Expanding $\dot{\mathbf{r}} = \mathbf{v}_T - \mathbf{v}_M$ in only the second slot yields the
standard linear Berwald covariant-derivative ODE $\ddot{\mathbf{r}}_M + \Gamma(\dot{\mathbf{r}},
\mathbf{v}_M) = \dot{\mathbf{v}}_T + \Gamma(\dot{\mathbf{r}}, \mathbf{v}_T)$
(`pursuer_ode_berwaldCovDeriv`), whereas expanding $\Gamma(\mathbf{v}_T - \mathbf{v}_M,
\mathbf{v}_T - \mathbf{v}_M)$ in both slots yields the quadratic identity
$\ddot{\mathbf{r}}_M - \Gamma(\mathbf{v}_M, \mathbf{v}_M) + 2\,\Gamma(\mathbf{v}_T, \mathbf{v}_M) =
\dot{\mathbf{v}}_T + \Gamma(\mathbf{v}_T, \mathbf{v}_T)$ (`pursuer_ode_paperBerwaldDeriv`). When
$\mathbf{v}_T$ is constant in position, $\Gamma = 0$ and the literal equation holds
(`pursuer_ode_paperBerwaldDeriv_of_const_vT`). For spatially varying planar target fields,
`not_pursuer_ode_timeOptimal_parallelNav_counterexample` refutes the literal equation along a
globally time-optimal parallel-navigation intercept trajectory with constant pursuer speed
$\|\dot{\mathbf{r}}_M(t)\| = v_M$, and `pursuer_ode_quadratic_sign_counterexample` refutes the
$+ \Gamma(\mathbf{v}_M, \mathbf{v}_M)$ sign even along a globally time-optimal unit-speed
Matsumoto geodesic at an interior point with $\|\dot{\mathbf{r}}_M\| = v_M$.
-/

@[expose] public section
open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_1101_1537

/-! ### 1. Berwald Differential Operators and Pursuer Second-Order ODE -/

section PursuerOde
variable {n : ℕ}

section BerwaldOperators
variable (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (r : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ → ℝ)

/-- Quadratic Berwald differential operator `Y'(t) + Γ_{F(δ(t))}(r(t), r'(t))(Y(t), Y(t))`
evaluated along a trajectory `r` and control profile `δ`. -/
noncomputable def paperBerwaldDeriv (Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  deriv Y t + FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (Y t) (Y t)
/-- Definitional formula for `paperBerwaldDeriv`. -/
theorem paperBerwaldDeriv_def (Y : ℝ → EuclideanSpace ℝ (Fin n)) : paperBerwaldDeriv F r δ Y =
    fun t ↦ deriv Y t + FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (Y t) (Y t) := rfl
/-- Pointwise evaluation of `paperBerwaldDeriv`. -/
@[simp, grind =] theorem paperBerwaldDeriv_apply (Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    paperBerwaldDeriv F r δ Y t =
      deriv Y t + FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (Y t) (Y t) := rfl

/-- Standard linear Berwald covariant derivative `Y'(t) + Γ_{F(δ(t))}(r(t), r'(t))(r'(t), Y(t))`
of a vector field `Y` along a trajectory `r` and control profile `δ`. -/
noncomputable def berwaldCovDeriv (Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  deriv Y t + FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (Y t)
/-- Definitional formula for `berwaldCovDeriv`. -/
theorem berwaldCovDeriv_def (Y : ℝ → EuclideanSpace ℝ (Fin n)) : berwaldCovDeriv F r δ Y =
    fun t ↦ deriv Y t + FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (Y t) :=
  rfl
/-- Pointwise evaluation of `berwaldCovDeriv`. -/
@[simp, grind =] theorem berwaldCovDeriv_apply (Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    berwaldCovDeriv F r δ Y t =
      deriv Y t + FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (Y t) := rfl

/-- Additivity of `berwaldCovDeriv` on vector fields differentiable at `t`. -/
theorem berwaldCovDeriv_add {Y Z : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hY : DifferentiableAt ℝ Y t) (hZ : DifferentiableAt ℝ Z t) :
    berwaldCovDeriv F r δ (fun s ↦ Y s + Z s) t =
      berwaldCovDeriv F r δ Y t + berwaldCovDeriv F r δ Z t := by
  have hd : deriv (fun s ↦ Y s + Z s) t = deriv Y t + deriv Z t := deriv_add hY hZ
  rw [berwaldCovDeriv_apply, berwaldCovDeriv_apply, berwaldCovDeriv_apply, hd, map_add]; abel

/-- Linearity of `berwaldCovDeriv` under subtraction of vector fields differentiable at `t`. -/
theorem berwaldCovDeriv_sub {Y Z : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hY : DifferentiableAt ℝ Y t) (hZ : DifferentiableAt ℝ Z t) :
    berwaldCovDeriv F r δ (fun s ↦ Y s - Z s) t =
      berwaldCovDeriv F r δ Y t - berwaldCovDeriv F r δ Z t := by
  have hd : deriv (fun s ↦ Y s - Z s) t = deriv Y t - deriv Z t := deriv_sub hY hZ
  rw [berwaldCovDeriv_apply, berwaldCovDeriv_apply, berwaldCovDeriv_apply, hd, map_sub]; abel

/-- Scalar-multiplication homogeneity of `berwaldCovDeriv` for constants `c : ℝ`. -/
theorem berwaldCovDeriv_const_smul (c : ℝ) {Y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hY : DifferentiableAt ℝ Y t) :
    berwaldCovDeriv F r δ (fun s ↦ c • Y s) t = c • berwaldCovDeriv F r δ Y t := by
  have hd : deriv (fun s ↦ c • Y s) t = c • deriv Y t := deriv_const_smul c hY
  rw [berwaldCovDeriv_apply, berwaldCovDeriv_apply, hd, map_smul, smul_add]
end BerwaldOperators

/-- **Euler's Quadratic Berwald Contraction.**
For a smooth Finsler metric `G` on an open set `U`, `x ∈ U`, and a nonzero tangent vector `y ≠ 0`,
contracting `berwaldConn G x y` twice along `y` recovers `2 • sprayCoeff G x y`. -/
theorem berwaldConn_self_self_eq_two_smul_sprayCoeff
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hG : FinslerGeometry.IsSmoothFinslerMetricOn G U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    FinslerGeometry.berwaldConn G x y y y = (2 : ℝ) • FinslerGeometry.sprayCoeff G x y := by
  rw [hG.berwaldConn_apply_self hU hx hy, hG.nonlinearConn_apply_self hU hx hy]

section PursuerOdeTheorems
variable {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Along the velocity vector field `deriv r` of a curve in an open Finsler domain `U` with
`deriv r t ≠ 0`, `berwaldCovDeriv` reproduces the geodesic spray expression. -/
theorem berwaldCovDeriv_deriv_eq_spray (hU : IsOpen U) {r : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {t : ℝ} (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U)
    (hrU : r t ∈ U) (hdr : deriv r t ≠ 0) :
    berwaldCovDeriv F r δ (deriv r) t =
      deriv (deriv r) t + (2 : ℝ) • FinslerGeometry.sprayCoeff (F (δ t)) (r t) (deriv r t) := by
  rw [berwaldCovDeriv_apply, berwaldConn_self_self_eq_two_smul_sprayCoeff hU hF hrU hdr]

/-- Along the velocity vector field `deriv r` itself, `paperBerwaldDeriv` also reproduces the
geodesic spray expression and agrees with `berwaldCovDeriv`. -/
theorem paperBerwaldDeriv_deriv_eq_spray (hU : IsOpen U) {r : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {t : ℝ} (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U)
    (hrU : r t ∈ U) (hdr : deriv r t ≠ 0) :
    paperBerwaldDeriv F r δ (deriv r) t =
      deriv (deriv r) t + (2 : ℝ) • FinslerGeometry.sprayCoeff (F (δ t)) (r t) (deriv r t) := by
  rw [paperBerwaldDeriv_apply, berwaldConn_self_self_eq_two_smul_sprayCoeff hU hF hrU hdr]

/-- Quadratic polarization identity for `paperBerwaldDeriv` on a difference `Y - Z`. -/
theorem paperBerwaldDeriv_sub (hU : IsOpen U) {r : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ → ℝ}
    {Y Z : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U) (hrU : r t ∈ U)
    (hdr : deriv r t ≠ 0) (hY : DifferentiableAt ℝ Y t) (hZ : DifferentiableAt ℝ Z t) :
    paperBerwaldDeriv F r δ (fun s ↦ Y s - Z s) t =
      paperBerwaldDeriv F r δ Y t - deriv Z t +
        FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (Z t) (Z t) -
        (2 : ℝ) • FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (Y t) (Z t) := by
  let B := FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t)
  have hsym : B (Z t) (Y t) = B (Y t) (Z t) := hF.berwaldConn_symm hU hrU hdr (Z t) (Y t)
  have hd : deriv (fun s ↦ Y s - Z s) t = deriv Y t - deriv Z t := deriv_sub hY hZ
  rw [paperBerwaldDeriv_apply, paperBerwaldDeriv_apply, hd]
  change (deriv Y t - deriv Z t) + B (Y t - Z t) (Y t - Z t) =
    (deriv Y t + B (Y t) (Y t)) - deriv Z t + B (Z t) (Z t) - (2 : ℝ) • B (Y t) (Z t)
  rw [map_sub, map_sub, sub_apply, sub_apply, hsym, two_smul]; abel

private lemma deriv_deriv_rangeVec_eq {rT rM : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hrT : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rT s) (hrM : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rM s)
    (hdrT : DifferentiableAt ℝ (deriv rT) t) (hdrM : DifferentiableAt ℝ (deriv rM) t) :
    deriv (fun s ↦ rangeVec (rT s) (rM s)) t = deriv rT t - deriv rM t ∧
      deriv (deriv (fun s ↦ rangeVec (rT s) (rM s))) t =
        deriv (deriv rT) t - deriv (deriv rM) t := by
  have hdr_ev : deriv (fun s ↦ rangeVec (rT s) (rM s)) =ᶠ[𝓝 t] fun s ↦ deriv rT s - deriv rM s := by
    filter_upwards [hrT, hrM] with s hsT hsM; rw [deriv_rangeVec hsT hsM, relVel_apply]
  have hd_sub :
      deriv (fun s ↦ deriv rT s - deriv rM s) t = deriv (deriv rT) t - deriv (deriv rM) t :=
    deriv_sub hdrT hdrM
  exact ⟨by rw [deriv_rangeVec hrT.self_of_nhds hrM.self_of_nhds, relVel_apply],
    by rw [hdr_ev.deriv_eq, hd_sub]⟩

/-- **Linear Berwald Covariant-Derivative Pursuer ODE.**
If `r(s) = rangeVec (rT s) (rM s)` satisfies the Finsler geodesic spray equation at `t` for a
smooth Finsler metric `F (δ t)` on an open set `U`, with `rT, rM` differentiable near `t` and
`deriv rT, deriv rM` differentiable at `t`, then the pursuer trajectory `rM` satisfies
`rM''(t) + Γ(r(t), r'(t))(r'(t), rM'(t)) = berwaldCovDeriv F r δ (deriv rT) t`. -/
theorem pursuer_ode_berwaldCovDeriv (hU : IsOpen U) {rT rM : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {t : ℝ} (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U)
    (hrU : rangeVec (rT t) (rM t) ∈ U) (hdr : deriv (fun s ↦ rangeVec (rT s) (rM s)) t ≠ 0)
    (hrT : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rT s) (hrM : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rM s)
    (hdrT : DifferentiableAt ℝ (deriv rT) t) (hdrM : DifferentiableAt ℝ (deriv rM) t)
    (hgeo : deriv (deriv (fun s ↦ rangeVec (rT s) (rM s))) t +
      (2 : ℝ) • FinslerGeometry.sprayCoeff (F (δ t)) (rangeVec (rT t) (rM t))
        (deriv (fun s ↦ rangeVec (rT s) (rM s)) t) = 0) :
    let r := fun s ↦ rangeVec (rT s) (rM s)
    deriv (deriv rM) t +
        FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (deriv rM t) =
      berwaldCovDeriv F r δ (deriv rT) t := by
  intro r
  obtain ⟨hdr_eq, hdd_eq⟩ := deriv_deriv_rangeVec_eq hrT hrM hdrT hdrM
  change deriv r t = deriv rT t - deriv rM t at hdr_eq
  change deriv (deriv r) t = deriv (deriv rT) t - deriv (deriv rM) t at hdd_eq
  have hcov : berwaldCovDeriv F r δ (deriv r) t = 0 := by
    rw [berwaldCovDeriv_deriv_eq_spray hU hF hrU hdr]; exact hgeo
  rw [berwaldCovDeriv_apply, hdd_eq] at hcov
  conv_lhs at hcov =>
    rw [show FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (deriv r t) =
        FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t)
          (deriv rT t - deriv rM t) from
      congrArg (FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t)) hdr_eq,
      map_sub]
  rw [berwaldCovDeriv_apply]; refine eq_of_sub_eq_zero ?_
  calc (deriv (deriv rM) t +
          FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (deriv rM t)) -
        (deriv (deriv rT) t +
          FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (deriv rT t))
      = -(deriv (deriv rT) t - deriv (deriv rM) t +
          (FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (deriv rT t) -
            FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (deriv rM t))) :=
        by abel
    _ = 0 := by rw [hcov, neg_zero]

/-- Coordinatewise form (`∀ i : Fin n`) of the linear Berwald covariant-derivative pursuer ODE. -/
theorem pursuer_ode_berwaldCovDeriv_coord (hU : IsOpen U) {rT rM : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {t : ℝ} (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U)
    (hrU : rangeVec (rT t) (rM t) ∈ U) (hdr : deriv (fun s ↦ rangeVec (rT s) (rM s)) t ≠ 0)
    (hrT : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rT s) (hrM : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rM s)
    (hdrT : DifferentiableAt ℝ (deriv rT) t) (hdrM : DifferentiableAt ℝ (deriv rM) t)
    (hgeo : deriv (deriv (fun s ↦ rangeVec (rT s) (rM s))) t +
      (2 : ℝ) • FinslerGeometry.sprayCoeff (F (δ t)) (rangeVec (rT t) (rM t))
        (deriv (fun s ↦ rangeVec (rT s) (rM s)) t) = 0) :
    let r := fun s ↦ rangeVec (rT s) (rM s)
    ∀ i : Fin n,
      deriv (deriv rM) t i +
          FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (deriv rM t) i =
        berwaldCovDeriv F r δ (deriv rT) t i := by
  intro r i
  simpa only [PiLp.add_apply] using congrFun (congrArg WithLp.ofLp
    (pursuer_ode_berwaldCovDeriv hU hF hrU hdr hrT hrM hdrT hdrM hgeo)) i

/-- **Exact Quadratic Expansion Pursuer ODE (`paperBerwaldDeriv` Form).**
If `r(s) = rangeVec (rT s) (rM s)` satisfies the Finsler geodesic spray equation at `t` for a
smooth Finsler metric `F (δ t)` on an open set `U`, with `rT, rM` differentiable near `t` and
`deriv rT, deriv rM` differentiable at `t`, then expanding `Γ(r, r')(r', r')` via symmetry of the
Berwald connection yields
`rM''(t) - Γ(rM'(t), rM'(t)) + 2 • Γ(rT'(t), rM'(t)) = paperBerwaldDeriv F r δ (deriv rT) t`. -/
theorem pursuer_ode_paperBerwaldDeriv (hU : IsOpen U) {rT rM : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {t : ℝ} (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U)
    (hrU : rangeVec (rT t) (rM t) ∈ U) (hdr : deriv (fun s ↦ rangeVec (rT s) (rM s)) t ≠ 0)
    (hrT : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rT s) (hrM : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rM s)
    (hdrT : DifferentiableAt ℝ (deriv rT) t) (hdrM : DifferentiableAt ℝ (deriv rM) t)
    (hgeo : deriv (deriv (fun s ↦ rangeVec (rT s) (rM s))) t +
      (2 : ℝ) • FinslerGeometry.sprayCoeff (F (δ t)) (rangeVec (rT t) (rM t))
        (deriv (fun s ↦ rangeVec (rT s) (rM s)) t) = 0) :
    let r := fun s ↦ rangeVec (rT s) (rM s)
    deriv (deriv rM) t -
        FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv rM t) (deriv rM t) +
        (2 : ℝ) • FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t)
          (deriv rT t) (deriv rM t) =
      paperBerwaldDeriv F r δ (deriv rT) t := by
  intro r
  have hdr_ev : deriv r =ᶠ[𝓝 t] fun s ↦ deriv rT s - deriv rM s := by
    filter_upwards [hrT, hrM] with s hsT hsM; rw [deriv_rangeVec hsT hsM, relVel_apply]
  have hp_congr : paperBerwaldDeriv F r δ (deriv r) t =
      paperBerwaldDeriv F r δ (fun s ↦ deriv rT s - deriv rM s) t := by
    simp only [paperBerwaldDeriv_apply, hdr_ev.deriv_eq, hdr_ev.self_of_nhds]
  have hzero : paperBerwaldDeriv F r δ (fun s ↦ deriv rT s - deriv rM s) t = 0 := by
    rw [← hp_congr, paperBerwaldDeriv_deriv_eq_spray hU hF hrU hdr]; exact hgeo
  rw [paperBerwaldDeriv_sub hU hF hrU hdr hdrT hdrM] at hzero
  change paperBerwaldDeriv F r δ (deriv rT) t - deriv (deriv rM) t +
      FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv rM t) (deriv rM t) -
      (2 : ℝ) • FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t)
        (deriv rT t) (deriv rM t) = 0 at hzero
  refine eq_of_sub_eq_zero ?_
  calc (deriv (deriv rM) t -
          FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv rM t) (deriv rM t) +
          (2 : ℝ) • FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t)
            (deriv rT t) (deriv rM t)) - paperBerwaldDeriv F r δ (deriv rT) t
      = -(paperBerwaldDeriv F r δ (deriv rT) t - deriv (deriv rM) t +
          FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv rM t) (deriv rM t) -
          (2 : ℝ) • FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t)
            (deriv rT t) (deriv rM t)) := by abel
    _ = 0 := by rw [hzero, neg_zero]

/-- Coordinatewise form (`∀ i : Fin n`) of the quadratic `paperBerwaldDeriv` pursuer ODE. -/
theorem pursuer_ode_paperBerwaldDeriv_coord (hU : IsOpen U) {rT rM : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {t : ℝ} (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U)
    (hrU : rangeVec (rT t) (rM t) ∈ U) (hdr : deriv (fun s ↦ rangeVec (rT s) (rM s)) t ≠ 0)
    (hrT : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rT s) (hrM : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rM s)
    (hdrT : DifferentiableAt ℝ (deriv rT) t) (hdrM : DifferentiableAt ℝ (deriv rM) t)
    (hgeo : deriv (deriv (fun s ↦ rangeVec (rT s) (rM s))) t +
      (2 : ℝ) • FinslerGeometry.sprayCoeff (F (δ t)) (rangeVec (rT t) (rM t))
        (deriv (fun s ↦ rangeVec (rT s) (rM s)) t) = 0) :
    let r := fun s ↦ rangeVec (rT s) (rM s)
    ∀ i : Fin n,
      deriv (deriv rM) t i -
          FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv rM t) (deriv rM t) i +
          2 * FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv rT t) (deriv rM t) i =
        paperBerwaldDeriv F r δ (deriv rT) t i := by
  intro r i
  simpa only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
    congrFun (congrArg WithLp.ofLp
      (pursuer_ode_paperBerwaldDeriv hU hF hrU hdr hrT hrM hdrT hdrM hgeo)) i

private lemma diff_near_and_deriv_of_contDiffOn_two {c : ℝ → EuclideanSpace ℝ (Fin n)} {a b t : ℝ}
    (hc : ContDiffOn ℝ 2 c (Set.Icc a b)) (ht : t ∈ Set.Ioo a b) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ c s) ∧ DifferentiableAt ℝ (deriv c) t := by
  have hcd : ContDiffAt ℝ 2 c t := hc.contDiffAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨(hcd.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt two_ne_zero, ?_⟩
  exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (1 : ℝ)).contDiff.contDiffAt.comp t
    (hcd.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero

/-- Convenience specialization of `pursuer_ode_berwaldCovDeriv` along a Finsler geodesic
`IsFinslerGeodesicOn` with `C²` target and pursuer trajectories on `[a, b]`. -/
theorem IsFinslerGeodesicOn.pursuer_ode_berwaldCovDeriv {rT rM : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {a b t : ℝ}
    (hgeo : IsFinslerGeodesicOn (F (δ t)) U (fun s ↦ rangeVec (rT s) (rM s)) a b)
    (hU : IsOpen U) (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U)
    (hrT : ContDiffOn ℝ 2 rT (Set.Icc a b)) (hrM : ContDiffOn ℝ 2 rM (Set.Icc a b))
    (ht : t ∈ Set.Ioo a b) :
    let r := fun s ↦ rangeVec (rT s) (rM s)
    deriv (deriv rM) t +
        FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv r t) (deriv rM t) =
      berwaldCovDeriv F r δ (deriv rT) t := by
  obtain ⟨_, hcU, hsp⟩ := isFinslerGeodesicOn_iff.mp hgeo
  obtain ⟨hrT_ev, hdrT⟩ := diff_near_and_deriv_of_contDiffOn_two hrT ht
  obtain ⟨hrM_ev, hdrM⟩ := diff_near_and_deriv_of_contDiffOn_two hrM ht
  have ht_Icc : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht
  exact Papers.arxiv_1101_1537.pursuer_ode_berwaldCovDeriv hU hF (hcU t ht_Icc).1
    (hcU t ht_Icc).2 hrT_ev hrM_ev hdrT hdrM (hsp t ht)

/-- Convenience specialization of `pursuer_ode_paperBerwaldDeriv` along a Finsler geodesic
`IsFinslerGeodesicOn` with `C²` target and pursuer trajectories on `[a, b]`. -/
theorem IsFinslerGeodesicOn.pursuer_ode_paperBerwaldDeriv {rT rM : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ → ℝ} {a b t : ℝ}
    (hgeo : IsFinslerGeodesicOn (F (δ t)) U (fun s ↦ rangeVec (rT s) (rM s)) a b)
    (hU : IsOpen U) (hF : FinslerGeometry.IsSmoothFinslerMetricOn (F (δ t)) U)
    (hrT : ContDiffOn ℝ 2 rT (Set.Icc a b)) (hrM : ContDiffOn ℝ 2 rM (Set.Icc a b))
    (ht : t ∈ Set.Ioo a b) :
    let r := fun s ↦ rangeVec (rT s) (rM s)
    deriv (deriv rM) t -
        FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv rM t) (deriv rM t) +
        (2 : ℝ) • FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t)
          (deriv rT t) (deriv rM t) =
      paperBerwaldDeriv F r δ (deriv rT) t := by
  obtain ⟨_, hcU, hsp⟩ := isFinslerGeodesicOn_iff.mp hgeo
  obtain ⟨hrT_ev, hdrT⟩ := diff_near_and_deriv_of_contDiffOn_two hrT ht
  obtain ⟨hrM_ev, hdrM⟩ := diff_near_and_deriv_of_contDiffOn_two hrM ht
  have ht_Icc : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht
  exact Papers.arxiv_1101_1537.pursuer_ode_paperBerwaldDeriv hU hF (hcU t ht_Icc).1
    (hcU t ht_Icc).2 hrT_ev hrM_ev hdrT hdrM (hsp t ht)

end PursuerOdeTheorems

/-- **Flat / Nonmaneuvering Specialization of the Pursuer ODE.**
When the target velocity field `fun _ ↦ w` is position-independent, the navigation metric
`navFinslerMetric vM (fun _ ↦ w)` has vanishing spray and Berwald connection, so
`rM''(t) + Γ(rM'(t), rM'(t)) = paperBerwaldDeriv (navFinslerMetric vM (fun _ ↦ w)) r δ (deriv rT) t`
holds literally and both sides equal `deriv (deriv rT) t`. -/
theorem pursuer_ode_paperBerwaldDeriv_of_const_vT (vM : ℝ) (w : EuclideanSpace ℝ (Fin n))
    {rT rM : ℝ → EuclideanSpace ℝ (Fin n)} (δ : ℝ → ℝ) {t : ℝ}
    (hrT : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rT s) (hrM : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ rM s)
    (hdrT : DifferentiableAt ℝ (deriv rT) t) (hdrM : DifferentiableAt ℝ (deriv rM) t)
    (hgeo : deriv (deriv (fun s ↦ rangeVec (rT s) (rM s))) t +
      (2 : ℝ) • FinslerGeometry.sprayCoeff (navFinslerMetric vM (fun _ ↦ w) (δ t))
        (rangeVec (rT t) (rM t)) (deriv (fun s ↦ rangeVec (rT s) (rM s)) t) = 0) :
    let F := navFinslerMetric vM (fun _ ↦ w)
    let r := fun s ↦ rangeVec (rT s) (rM s)
    deriv (deriv rM) t +
        FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) (deriv rM t) (deriv rM t) =
      paperBerwaldDeriv F r δ (deriv rT) t ∧
    paperBerwaldDeriv F r δ (deriv rT) t = deriv (deriv rT) t := by
  intro F r
  have hconst : F (δ t) = fun _ y ↦ F (δ t) 0 y := by ext x y; simp only [F, navFinslerMetric_apply]
  have hsp0 : FinslerGeometry.sprayCoeff (F (δ t)) (r t) (deriv r t) = 0 := by
    rw [hconst]; exact sprayCoeff_const_eq_zero (F (δ t) 0) (r t) (deriv r t)
  have hber0 : FinslerGeometry.berwaldConn (F (δ t)) (r t) (deriv r t) = 0 := by
    rw [hconst]; exact berwaldConn_const_eq_zero (F (δ t) 0) (r t) (deriv r t)
  obtain ⟨_, hdd_eq⟩ := deriv_deriv_rangeVec_eq hrT hrM hdrT hdrM
  change deriv (deriv r) t = deriv (deriv rT) t - deriv (deriv rM) t at hdd_eq
  rw [hsp0, smul_zero, add_zero, hdd_eq] at hgeo
  have hddM : deriv (deriv rM) t = deriv (deriv rT) t := (sub_eq_zero.mp hgeo).symm
  exact ⟨by simp [paperBerwaldDeriv_apply, hber0, hddM], by simp [paperBerwaldDeriv_apply, hber0]⟩

/-! ### 1b. Explicit Counterexamples to the Literal Pursuer ODE -/

/-- **Time-Optimal Parallel-Navigation Counterexample to the Literal Pursuer ODE.**
On `U = Metric.ball 0 4 ⊆ ℝ²` with pursuer speed `vM = 10`, smooth shear target velocity field
`vT r = (r 1) • planarUnit 0`, stationary target `rT t = 0`, constant-speed pursuer trajectory
`rM t = (10 * t - 1) • planarUnit 0`, range trajectory `r_opt t = (1 - 10 * t) • planarUnit 0`, and
zero lead control `δ_opt = 0` on `[0, 1 / 10]`:
1. `navFinslerMetric 10 vT 0` is a smooth strongly convex Finsler metric on `U`;
2. `(r_opt, δ_opt)` is a parallel-navigation solution on `[0, 1 / 10]` from `planarUnit 0` to
   intercept `0` with unit physical-time Matsumoto speed;
3. `rangeVec (rT t) (rM t) = r_opt t`, `rT'(t) = vT (r_opt t)`, and `‖rM'(t)‖ = 10` for all `t`;
4. `(r_opt, δ_opt)` is globally time-optimal among all parallel-navigation solutions from
   `planarUnit 0` to `0`;
5. At every `t ∈ (0, 1 / 10)`, `rM''(t) + Γ(rM'(t), rM'(t)) ≠ paperBerwaldDeriv ... rT' t`. -/
theorem not_pursuer_ode_timeOptimal_parallelNav_counterexample :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 4
    let vT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ (r 1) • planarUnit 0
    let rT : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let rM : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (10 * t - 1) • planarUnit 0
    let r_opt : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - 10 * t) • planarUnit 0
    let δ_opt : ℝ → ℝ := fun _ ↦ 0
    FinslerGeometry.IsSmoothFinslerMetricOn (navFinslerMetric 10 vT 0) U ∧
      IsParallelNavSolution 10 vT 0 (1 / 10) r_opt δ_opt ∧
      r_opt 0 = planarUnit 0 ∧ r_opt (1 / 10) = 0 ∧
      (∀ t : ℝ, rangeVec (rT t) (rM t) = r_opt t ∧ deriv rT t = vT (r_opt t) ∧
        ‖deriv rM t‖ = 10) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 10),
        r_opt t ∈ U ∧ navFinslerMetric 10 vT (δ_opt t) (r_opt t) (deriv r_opt t) = 1) ∧
      (∀ (T : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ → ℝ),
        IsParallelNavSolution 10 vT 0 T r δ → r 0 = planarUnit 0 → r T = 0 → 1 / 10 ≤ T) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 10),
        deriv (deriv rM) t +
          FinslerGeometry.berwaldConn (navFinslerMetric 10 vT (δ_opt t))
            (r_opt t) (deriv r_opt t) (deriv rM t) (deriv rM t) ≠
          paperBerwaldDeriv (navFinslerMetric 10 vT) r_opt δ_opt (deriv rT) t := by
  intro U vT rT rM r_opt δ_opt
  obtain ⟨hF0, hsol, hr0, hr_end, hIcc, htime_opt, hnot_spray, -⟩ :=
    not_isFinslerGeodesicOn_timeOptimal_parallelNav_counterexample
  have hF : FinslerGeometry.IsSmoothFinslerMetricOn (navFinslerMetric 10 vT 0) U := by
    rwa [← zeroLeadMetric_def]
  have hrM_deriv : ∀ t : ℝ, HasDerivAt rM ((10 : ℝ) • planarUnit 0) t := fun t ↦ by
    convert (((hasDerivAt_id' t).const_mul (10 : ℝ)).sub_const (1 : ℝ)).smul_const (planarUnit 0)
      using 1; simp
  have hr_deriv : ∀ t : ℝ, HasDerivAt r_opt ((-10 : ℝ) • planarUnit 0) t := fun t ↦ by
    convert (((hasDerivAt_id' t).const_mul (10 : ℝ)).const_sub (1 : ℝ)).smul_const (planarUnit 0)
      using 1; simp
  have hdrM_eq : deriv rM = fun _ ↦ (10 : ℝ) • planarUnit 0 := funext fun t ↦ (hrM_deriv t).deriv
  have hdr_eq : deriv r_opt = fun _ ↦ (-10 : ℝ) • planarUnit 0 := funext fun t ↦ (hr_deriv t).deriv
  have hdrT_eq : deriv rT = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 0
  have hkin : ∀ t : ℝ,
      rangeVec (rT t) (rM t) = r_opt t ∧ deriv rT t = vT (r_opt t) ∧ ‖deriv rM t‖ = 10 := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · simp only [rangeVec_apply, rT, rM, r_opt, zero_sub, ← neg_smul]; congr 1; ring
    · simp [hdrT_eq, vT, r_opt]
    · rw [hdrM_eq, norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs]; norm_num
  refine ⟨hF, hsol, hr0, hr_end, hkin, hIcc, htime_opt, fun t ht hbad ↦ ?_⟩
  have hddM : deriv (deriv rM) t = 0 := by rw [hdrM_eq, deriv_const]
  have hdd_r : deriv (deriv r_opt) t = 0 := by rw [hdr_eq, deriv_const]
  have hrhs0 : paperBerwaldDeriv (navFinslerMetric 10 vT) r_opt δ_opt (deriv rT) t = 0 := by
    rw [paperBerwaldDeriv_apply, hdrT_eq, deriv_const]; simp
  have hrM_neg : deriv rM t = -deriv r_opt t := by
    rw [hdrM_eq, hdr_eq, ← neg_smul]; norm_num
  have hy_ne : deriv r_opt t ≠ 0 := by
    rw [hdr_eq]; exact smul_ne_zero (by norm_num) (planarUnit_ne_zero 0)
  have hsp_eq := berwaldConn_self_self_eq_two_smul_sprayCoeff Metric.isOpen_ball hF
    (hIcc t ⟨ht.1.le, ht.2.le⟩).1 hy_ne
  rw [hddM, zero_add, hrhs0, hrM_neg, map_neg, map_neg, neg_apply, neg_neg,
    show δ_opt t = 0 from rfl, hsp_eq] at hbad
  exact hnot_spray t ht (by rw [hdd_r, zero_add, zeroLeadMetric_def]; exact hbad)

private lemma coord_zero_shifted_bounds_of_mem_ball {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.ball ((5 : ℝ) • planarUnit 0) 4) : 1 < p 0 ∧ p 0 < 9 := by
  have hp_norm : ‖p - (5 : ℝ) • planarUnit 0‖ < 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hp
  have hcoord : |(p - (5 : ℝ) • planarUnit 0) 0| ≤ ‖p - (5 : ℝ) • planarUnit 0‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p - (5 : ℝ) • planarUnit 0) 0
  have hsub : |p 0 - 5| < 4 := by
    have h0 : (p - (5 : ℝ) • planarUnit 0) 0 = p 0 - 5 := by simp
    linarith [h0 ▸ hcoord]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hsub
  exact ⟨by linarith, by linarith⟩

private lemma inner_planarUnit_zero_right (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (planarUnit 0) = v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; simp

private lemma matsumoto_shifted_calibration_le {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.ball ((5 : ℝ) • planarUnit 0) 4) (v : EuclideanSpace ℝ (Fin 2)) :
    let vT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ ((q 0 - 5) / 10) • planarUnit 0
    (-10 / (95 + p 0)) * v 0 ≤ zeroLeadMetric 10 vT p v := by
  intro vT
  obtain ⟨hp_lo, hp_hi⟩ := coord_zero_shifted_bounds_of_mem_ball hp
  by_cases hv : v = 0
  · subst hv; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨hv0_lo, hv0_hi⟩ := abs_le.mp (show |v 0| ≤ ‖v‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0)
    have hin : inner ℝ v (vT p) = ((p 0 - 5) / 10) * v 0 := by
      simp only [vT, real_inner_smul_right, inner_planarUnit_zero_right]
    rw [zeroLeadMetric_eq_of_ne_zero 10 vT p hv, hin]
    set q₀ : ℝ := p 0 - 5
    set D : ℝ := 10 * ‖v‖ - (q₀ / 10) * v 0
    have hD_nine : 9 * ‖v‖ ≤ D := by
      have hid : D - 9 * ‖v‖ = ((10 - q₀) * (‖v‖ + v 0) + (10 + q₀) * (‖v‖ - v 0)) / 20 := by
        simp only [D]; ring
      have hnn1 : 0 ≤ (10 - q₀) * (‖v‖ + v 0) := mul_nonneg (by linarith) (by linarith)
      have hnn2 : 0 ≤ (10 + q₀) * (‖v‖ - v 0) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hD_pos : 0 < D := by linarith
    have hp95_pos : 0 < 95 + p 0 := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp95_pos hD_pos]
    have hfactor : ‖v‖ ^ 2 * (95 + p 0) - (-10 * v 0) * D =
        (‖v‖ + v 0) * (100 * ‖v‖ + q₀ * (‖v‖ - v 0)) := by simp only [D, q₀]; ring
    have h1 : 0 ≤ ‖v‖ + v 0 := by linarith
    have h2 : 0 ≤ 100 * ‖v‖ + q₀ * (‖v‖ - v 0) := by
      have hm := mul_le_mul_of_nonneg_right (show (-4 : ℝ) ≤ q₀ by linarith)
        (show 0 ≤ ‖v‖ - v 0 by linarith)
      linarith
    nlinarith [mul_nonneg h1 h2]

private lemma hasDerivAt_exp_shifted_div_ten (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp ((1 / 8 - t) / 10))
      ((-1 / 10 : ℝ) * Real.exp ((1 / 8 - s) / 10)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 8 - t) / 10) (-1 / 10 : ℝ) s := by
    convert (((hasDerivAt_id' s).const_sub (1 / 8 : ℝ)).div_const (10 : ℝ)) using 1
  exact hlin.exp.congr_deriv (by ring)

/-- **Time-Optimal Matsumoto Geodesic Counterexample to the `+ Γ(vM, vM)` Sign.**
On `U = Metric.ball (5 • e₀) 4 ⊆ ℝ²` (`0 ∉ U`) with pursuer speed `vM = 10`, smooth planar target
field `vT(p) = ((p₀ - 5) / 10) • e₀`, zero lead control `δ = 0`, smooth curve
`c(s) = (100 * exp((1 / 8 - s) / 10) - 95) • e₀` on `[0, 1 / 4]`, target trajectory
`rT(s) = (-100 * exp((1 / 8 - s) / 10) - 10 * s + 100) • e₀`, and pursuer trajectory
`rM(s) = rT(s) - c(s)`:
1. `navFinslerMetric 10 vT 0` is a smooth strongly convex Finsler metric on `U`;
2. `c s ∈ U` and `c s ≠ 0` (non-collision) for every `s ∈ [0, 1 / 4]`;
3. `rangeVec (rT s) (rM s) = c s` and `rT'(s) = vT (c s)` for all `s`, with `‖rM'(1 / 8)‖ = 10`;
4. `(c, δ)` is an admissible unit-indicatrix transfer on `[0, 1 / 4]` that globally minimizes
   transfer time `T` among all admissible unit-indicatrix transfers in `U` with its endpoints, and
   `c` is a smooth Finsler geodesic of `navFinslerMetric 10 vT 0` on `[0, 1 / 4]`;
5. At `s = 1 / 8 ∈ (0, 1 / 4)`, the literal `+ Γ(rM', rM')` equation fails:
   `rM''(1 / 8) + Γ(rM'(1 / 8), rM'(1 / 8)) ≠
   paperBerwaldDeriv (navFinslerMetric 10 vT) c δ rT' (1 / 8)`. -/
theorem pursuer_ode_quadratic_sign_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := planarUnit 0
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball ((5 : ℝ) • e₀) 4
    let vT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ ((p 0 - 5) / 10) • e₀
    let c : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ (100 * Real.exp ((1 / 8 - s) / 10) - 95) • e₀
    let rT : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ (-100 * Real.exp ((1 / 8 - s) / 10) - 10 * s + 100) • e₀
    let rM : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ rT s - c s
    let δ : ℝ → ℝ := fun _ ↦ 0
    FinslerGeometry.IsSmoothFinslerMetricOn (navFinslerMetric 10 vT 0) U ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (1 / 4), c s ∈ U ∧ c s ≠ 0) ∧
      (∀ s : ℝ, rangeVec (rT s) (rM s) = c s ∧ deriv rT s = vT (c s)) ∧
      ‖deriv rM (1 / 8)‖ = 10 ∧
      IsAdmissibleIndicatrixTransfer 10 vT U (c 0) (c (1 / 4)) (1 / 4) c δ ∧
      (∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (δ' : ℝ → ℝ),
        IsAdmissibleIndicatrixTransfer 10 vT U (c 0) (c (1 / 4)) T γ δ' → 1 / 4 ≤ T) ∧
      IsFinslerGeodesicOn (navFinslerMetric 10 vT 0) U c 0 (1 / 4) ∧
      deriv (deriv rM) (1 / 8) +
          FinslerGeometry.berwaldConn (navFinslerMetric 10 vT 0) (c (1 / 8)) (deriv c (1 / 8))
            (deriv rM (1 / 8)) (deriv rM (1 / 8)) ≠
        paperBerwaldDeriv (navFinslerMetric 10 vT) c δ (deriv rT) (1 / 8) := by
  intro e₀ U vT c rT rM δ
  have hU : IsOpen U := Metric.isOpen_ball
  have hvT_cd : ContDiff ℝ ∞ vT :=
    ((((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.sub
      contDiff_const).div_const (10 : ℝ)).smul contDiff_const)
  have hvT_bound : ∀ p ∈ U, 2 * ‖vT p‖ < 10 := fun p hp ↦ by
    obtain ⟨hp_lo, hp_hi⟩ := coord_zero_shifted_bounds_of_mem_ball hp
    rw [norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith [abs_lt.mpr ⟨show -4 < p 0 - 5 by linarith, show p 0 - 5 < 4 by linarith⟩]
  have hF : FinslerGeometry.IsSmoothFinslerMetricOn (navFinslerMetric 10 vT 0) U :=
    isSmoothFinslerMetricOn_navFinslerMetric hvT_cd.contDiffOn fun p hp ↦ by
      simpa only [Real.cos_zero, mul_one] using hvT_bound p hp
  have hc_deriv : ∀ s : ℝ,
      HasDerivAt c ((-10 * Real.exp ((1 / 8 - s) / 10)) • e₀) s := fun s ↦ by
    refine ((((hasDerivAt_exp_shifted_div_ten s).const_mul 100).sub_const 95).smul_const
      e₀).congr_deriv ?_
    congr 1; ring
  have hc_deriv2 : ∀ s : ℝ,
      HasDerivAt (deriv c) ((Real.exp ((1 / 8 - s) / 10)) • e₀) s := fun s ↦ by
    rw [funext fun t ↦ (hc_deriv t).deriv]
    refine (((hasDerivAt_exp_shifted_div_ten s).const_mul (-10)).smul_const e₀).congr_deriv ?_
    congr 1; ring
  have hrT_deriv : ∀ s : ℝ,
      HasDerivAt rT ((10 * Real.exp ((1 / 8 - s) / 10) - 10) • e₀) s := fun s ↦ by
    have h1 := (((hasDerivAt_exp_shifted_div_ten s).const_mul (-100)).sub
      ((hasDerivAt_id' s).const_mul 10)).add_const 100
    refine (h1.smul_const e₀).congr_deriv ?_; congr 1; ring
  have hrM_deriv : ∀ s : ℝ,
      HasDerivAt rM ((20 * Real.exp ((1 / 8 - s) / 10) - 10) • e₀) s := fun s ↦ by
    refine ((hrT_deriv s).sub (hc_deriv s)).congr_deriv ?_; rw [← sub_smul]; congr 1; ring
  have hkin : ∀ s : ℝ, rangeVec (rT s) (rM s) = c s ∧ deriv rT s = vT (c s) := fun s ↦ by
    refine ⟨by simp [rM], ?_⟩
    rw [(hrT_deriv s).deriv]
    simp only [vT, c, e₀, PiLp.smul_apply, planarUnit_apply_zero, Real.cos_zero, smul_eq_mul,
      mul_one]
    congr 1; ring
  have hrM_speed : ‖deriv rM (1 / 8)‖ = 10 := by
    rw [(hrM_deriv (1 / 8)).deriv, show ((1 / 8 : ℝ) - 1 / 8) / 10 = 0 by norm_num, Real.exp_zero,
      norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs]
    norm_num
  have hc_mem_U : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4), c s ∈ U ∧ c s ≠ 0 := fun s hs ↦ by
    set u : ℝ := (1 / 8 - s) / 10
    have hu_lo : -1 / 80 ≤ u := by dsimp only [u]; linarith [hs.2]
    have hu_hi : u ≤ 1 / 80 := by dsimp only [u]; linarith [hs.1]
    have hexp_ge : 79 / 80 ≤ Real.exp u :=
      (by linarith : (79 / 80 : ℝ) ≤ u + 1).trans (Real.add_one_le_exp u)
    have hexp_neg_ge : 79 / 80 ≤ Real.exp (-u) :=
      (by linarith : (79 / 80 : ℝ) ≤ -u + 1).trans (Real.add_one_le_exp (-u))
    have hexp_le : Real.exp u ≤ 80 / 79 := by
      have hprod : (79 / 80 : ℝ) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_right hexp_neg_ge (Real.exp_pos u).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
      linarith
    have hmem : c s ∈ U := by
      rw [Metric.mem_ball, dist_eq_norm, show c s - (5 : ℝ) • e₀ =
        (100 * Real.exp u - 100) • e₀ by simp only [c, u, ← sub_smul]; congr 1; ring,
        norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨hmem, fun h0 ↦ ?_⟩
    have hc0_gt : 1 < (c s) 0 := (coord_zero_shifted_bounds_of_mem_ball hmem).1
    rw [h0] at hc0_gt; simp at hc0_gt; linarith
  have hc_unit : ∀ s : ℝ, navFinslerMetric 10 vT 0 (c s) (deriv c s) = 1 := fun s ↦ by
    set E_s : ℝ := Real.exp ((1 / 8 - s) / 10)
    have hE_pos : 0 < E_s := Real.exp_pos _
    have hdc_eq : deriv c s = (-10 * E_s) • e₀ := (hc_deriv s).deriv
    have hdc_ne : deriv c s ≠ 0 := by
      rw [hdc_eq]; exact smul_ne_zero (by linarith) (planarUnit_ne_zero 0)
    have hdc_norm : ‖deriv c s‖ = 10 * E_s := by
      rw [hdc_eq, norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    have hvTc : vT (c s) = (10 * E_s - 10) • e₀ := by rw [← (hkin s).2, (hrT_deriv s).deriv]
    have hin : inner ℝ (deriv c s) (vT (c s)) = (-10 * E_s) * (10 * E_s - 10) := by
      rw [hdc_eq, hvTc, real_inner_smul_left, real_inner_smul_right, inner_planarUnit_self,
        mul_one]
    rw [navFinslerMetric_ne_zero 10 vT 0 (c s) hdc_ne, hdc_norm, hin, Real.cos_zero, mul_one,
      show 10 * (10 * E_s) - (-10 * E_s) * (10 * E_s - 10) = (10 * E_s) ^ 2 by ring,
      div_self (pow_ne_zero 2 (by linarith))]
  have hc_cd : ContDiff ℝ ∞ c :=
    ((contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_const.sub contDiff_id).div_const (10 : ℝ)))).sub contDiff_const).smul
      contDiff_const
  have hcapt_c : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4), ‖vT (c s)‖ < 10 * Real.cos (δ s) := fun s hs ↦ by
    have hb := hvT_bound (c s) (hc_mem_U s hs).1
    simp only [δ, Real.cos_zero, mul_one]
    linarith [norm_nonneg (vT (c s))]
  have htr_c : IsAdmissibleIndicatrixTransfer 10 vT U (c 0) (c (1 / 4)) (1 / 4) c δ :=
    ⟨by norm_num, hc_cd.continuous.continuousOn, continuousOn_const, rfl, rfl, fun s hs ↦
      ⟨(hc_mem_U s ⟨hs.1.le, hs.2.le⟩).1, (hc_cd.differentiable (by simp)) s,
        hcapt_c s ⟨hs.1.le, hs.2.le⟩, mem_navIndicatrix.mpr (hc_unit s)⟩⟩
  have hopt_c : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (δ' : ℝ → ℝ),
      IsAdmissibleIndicatrixTransfer 10 vT U (c 0) (c (1 / 4)) T γ δ' → 1 / 4 ≤ T := by
    intro T γ δ' htr
    have hγU_Icc : ∀ t ∈ Set.Icc 0 T, γ t ∈ U := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [htr.2.2.2.1]; exact (hc_mem_U 0 ⟨le_rfl, by norm_num⟩).1
      · rcases eq_or_lt_of_le ht.2 with rfl | htT
        · rw [htr.2.2.2.2.1]; exact (hc_mem_U (1 / 4) ⟨by norm_num, le_rfl⟩).1
        · exact (htr.2.2.2.2.2 t ⟨ht0, htT⟩).1
    let ψ : ℝ → ℝ := fun t ↦ -10 * Real.log (95 + γ t 0)
    have h0_cont : ContinuousOn (fun t ↦ 95 + γ t 0) (Set.Icc 0 T) :=
      continuousOn_const.add
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn htr.2.1)
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
      continuousOn_const.mul (Real.continuousOn_log.comp h0_cont fun t ht ↦ ne_of_gt
        (by dsimp only; linarith [(coord_zero_shifted_bounds_of_mem_ball (hγU_Icc t ht)).1]))
    have hψ_deriv : ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt ψ ((-10 / (95 + γ t 0)) * deriv γ t 0) t := fun t ht ↦ by
      obtain ⟨hγt_U, hγt_diff, -, -⟩ := htr.2.2.2.2.2 t ht
      have hp95 : 95 + γ t 0 ≠ 0 := by
        linarith [(coord_zero_shifted_bounds_of_mem_ball hγt_U).1]
      have hd0 : HasDerivAt (fun s ↦ 95 + γ s 0) (deriv γ t 0) t := by
        simpa using (((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
          hγt_diff.hasDerivAt).const_add 95)
      refine (((Real.hasDerivAt_log hp95).scomp t hd0).const_mul (-10 : ℝ)).congr_deriv ?_
      simp only [smul_eq_mul]; ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ
      (fun t ↦ (-10 / (95 + γ t 0)) * deriv γ t 0) htr.1 hψ_cont hψ_deriv
    obtain ⟨hξ_U, -, hξ_capt, hξ_ind⟩ := htr.2.2.2.2.2 ξ hξ
    have hrate_le : (-10 / (95 + γ ξ 0)) * deriv γ ξ 0 ≤ 1 := by
      calc (-10 / (95 + γ ξ 0)) * deriv γ ξ 0
          ≤ zeroLeadMetric 10 vT (γ ξ) (deriv γ ξ) :=
            matsumoto_shifted_calibration_le hξ_U (deriv γ ξ)
        _ ≤ navFinslerMetric 10 vT (δ' ξ) (γ ξ) (deriv γ ξ) :=
            zeroLeadMetric_le_navFinslerMetric_of_norm_lt (by norm_num) hξ_capt (deriv γ ξ)
        _ = 1 := mem_navIndicatrix.mp hξ_ind
    have hψ_diff : ψ T - ψ 0 = 1 / 4 := by
      dsimp only [ψ]
      rw [htr.2.2.2.2.1, htr.2.2.2.1]
      have hc0 : 95 + c 0 0 = 100 * Real.exp (1 / 80) := by
        simp [c, e₀, planarUnit_apply_zero]; ring_nf
      have hc1 : 95 + c (1 / 4) 0 = 100 * Real.exp (-1 / 80) := by
        simp [c, e₀, planarUnit_apply_zero]; ring_nf
      rw [hc1, hc0, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      ring
    rw [hψ_diff, sub_zero] at hslope
    linarith [(div_le_iff₀ htr.1).mp (hslope.symm.trans_le hrate_le)]
  have hc_geo : IsFinslerGeodesicOn (navFinslerMetric 10 vT 0) U c 0 (1 / 4) := by
    rw [← zeroLeadMetric_def]
    exact (isFinslerGeodesicOn_zeroLeadMetric_of_timeOptimal_indicatrix hU hvT_cd.contDiffOn
      hvT_bound (by norm_num) (fun t _ ↦ hc_cd.contDiffAt.of_le (by simp)) continuousOn_const
      hcapt_c (fun t ht ↦ ⟨(hc_mem_U t ht).1, mem_navIndicatrix.mpr (hc_unit t)⟩) hopt_c).2.1
  refine ⟨hF, hc_mem_U, hkin, hrM_speed, htr_c, hopt_c, hc_geo, fun hbad ↦ ?_⟩
  have hs_Ioo : (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4) := by constructor <;> norm_num
  have hrT_cd : ContDiff ℝ ∞ rT :=
    (((contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_const.sub contDiff_id).div_const (10 : ℝ)))).sub
      (contDiff_const.mul contDiff_id)).add contDiff_const).smul contDiff_const
  have hrM_cd : ContDiff ℝ ∞ rM := hrT_cd.sub hc_cd
  have hc_eq_range : (fun s ↦ rangeVec (rT s) (rM s)) = c := funext fun s ↦ (hkin s).1
  have hgeo_range : IsFinslerGeodesicOn (navFinslerMetric 10 vT (δ (1 / 8))) U
      (fun s ↦ rangeVec (rT s) (rM s)) 0 (1 / 4) := by simpa only [hc_eq_range, δ] using hc_geo
  have htrue := hgeo_range.pursuer_ode_paperBerwaldDeriv (F := navFinslerMetric 10 vT)
    hU hF (hrT_cd.contDiffOn.of_le (by simp)) (hrM_cd.contDiffOn.of_le (by simp)) hs_Ioo
  dsimp only at htrue
  simp only [hc_eq_range, (hkin (1 / 8)).1, δ] at htrue hbad
  have hdrT_zero : deriv rT (1 / 8) = 0 := by
    rw [(hrT_deriv (1 / 8)).deriv, show ((1 / 8 : ℝ) - 1 / 8) / 10 = 0 by norm_num, Real.exp_zero]
    norm_num
  let B := FinslerGeometry.berwaldConn (navFinslerMetric 10 vT 0) (c (1 / 8)) (deriv c (1 / 8))
  have h2B_zero : (2 : ℝ) • B (deriv rM (1 / 8)) (deriv rM (1 / 8)) = 0 := by
    change (deriv (deriv rM) (1 / 8) - B (deriv rM (1 / 8)) (deriv rM (1 / 8)) +
      (2 : ℝ) • B (deriv rT (1 / 8)) (deriv rM (1 / 8))) = _ at htrue
    rw [hdrT_zero, map_zero, zero_apply, smul_zero, add_zero] at htrue
    change deriv (deriv rM) (1 / 8) + B (deriv rM (1 / 8)) (deriv rM (1 / 8)) = _ at hbad
    have hsub := sub_eq_zero.mpr (hbad.trans htrue.symm)
    calc (2 : ℝ) • B (deriv rM (1 / 8)) (deriv rM (1 / 8))
        = (deriv (deriv rM) (1 / 8) + B (deriv rM (1 / 8)) (deriv rM (1 / 8))) -
            (deriv (deriv rM) (1 / 8) - B (deriv rM (1 / 8)) (deriv rM (1 / 8))) := by
          rw [two_smul]; abel
      _ = 0 := hsub
  have hB_rM_zero : B (deriv rM (1 / 8)) (deriv rM (1 / 8)) = 0 :=
    (smul_eq_zero.mp h2B_zero).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
  have hrM_neg_c : deriv rM (1 / 8) = -deriv c (1 / 8) := by
    rw [(hrM_deriv (1 / 8)).deriv, (hc_deriv (1 / 8)).deriv,
      show ((1 / 8 : ℝ) - 1 / 8) / 10 = 0 by norm_num, Real.exp_zero, ← neg_smul]
    norm_num
  have hB_cc : B (deriv c (1 / 8)) (deriv c (1 / 8)) = 0 := by
    rwa [hrM_neg_c, map_neg, map_neg, neg_apply, neg_neg] at hB_rM_zero
  have hsp_eq := berwaldConn_self_self_eq_two_smul_sprayCoeff hU hF
    (hc_mem_U (1 / 8) (Ioo_subset_Icc_self hs_Ioo)).1
    ((isFinslerGeodesicOn_iff.mp hc_geo).2.1 (1 / 8) (Ioo_subset_Icc_self hs_Ioo)).2
  have hgeo_pt := (isFinslerGeodesicOn_iff.mp hc_geo).2.2 (1 / 8) hs_Ioo
  rw [← hsp_eq, hB_cc, add_zero, (hc_deriv2 (1 / 8)).deriv,
    show ((1 / 8 : ℝ) - 1 / 8) / 10 = 0 by norm_num, Real.exp_zero, one_smul] at hgeo_pt
  exact planarUnit_ne_zero 0 hgeo_pt

end PursuerOde

/-! ### 2. Planar Nonmaneuvering Target Pursuit and Straight-Line Intercept -/

section PlanarNonmaneuvering

/-- Velocity ratio `K = vM / vT_speed` between pursuer speed `vM` and target speed `vT_speed`. -/
noncomputable def velocityRatio (vM vT_speed : ℝ) : ℝ := vM / vT_speed
/-- Definitional formula for `velocityRatio`. -/
theorem velocityRatio_def : velocityRatio = fun vM vT_speed ↦ vM / vT_speed := rfl
/-- Evaluation of `velocityRatio vM vT_speed`. -/
@[simp, grind =] theorem velocityRatio_apply (vM vT_speed : ℝ) :
    velocityRatio vM vT_speed = vM / vT_speed := rfl

/-- Strict positivity of `velocityRatio vM vT_speed` when `0 < vM` and `0 < vT_speed`. -/
theorem velocityRatio_pos {vM vT_speed : ℝ} (hvM : 0 < vM) (hvT : 0 < vT_speed) :
    0 < velocityRatio vM vT_speed := div_pos hvM hvT

/-- Constant parallel-navigation lead angle `δ₀ = arcsin (sin θ₀ / K)` for a planar
nonmaneuvering target moving at direction angle `θ₀` with velocity ratio `K`. -/
noncomputable def nonmaneuveringLeadAngle (K θ₀ : ℝ) : ℝ := Real.arcsin (Real.sin θ₀ / K)
/-- Definitional formula for `nonmaneuveringLeadAngle`. -/
theorem nonmaneuveringLeadAngle_def :
    nonmaneuveringLeadAngle = fun K θ₀ ↦ Real.arcsin (Real.sin θ₀ / K) := rfl
/-- Evaluation of `nonmaneuveringLeadAngle K θ₀`. -/
@[simp, grind =] theorem nonmaneuveringLeadAngle_apply (K θ₀ : ℝ) :
    nonmaneuveringLeadAngle K θ₀ = Real.arcsin (Real.sin θ₀ / K) := rfl

/-- **Transverse Parallel-Navigation Law for a Nonmaneuvering Planar Target.**
When `0 < vT_speed`, `0 < vM`, and `vT_speed * |sin θ₀| ≤ vM`, the constant lead angle
`δ₀ = nonmaneuveringLeadAngle (velocityRatio vM vT_speed) θ₀` satisfies
`vT_speed * sin θ₀ - vM * sin δ₀ = 0` and `0 ≤ cos δ₀` with `cos δ₀ = √(1 - (sin θ₀ / K)²)`. -/
theorem nonmaneuvering_transverse_law {vM vT_speed : ℝ} (hvT : 0 < vT_speed) (hvM : 0 < vM)
    (θ₀ : ℝ) (hsin : vT_speed * |Real.sin θ₀| ≤ vM) :
    let K := velocityRatio vM vT_speed
    let δ₀ := nonmaneuveringLeadAngle K θ₀
    vT_speed * Real.sin θ₀ - vM * Real.sin δ₀ = 0 ∧ 0 ≤ Real.cos δ₀ ∧
      Real.cos δ₀ = Real.sqrt (1 - (Real.sin θ₀ / K) ^ 2) := by
  intro K δ₀
  have hK_pos : 0 < K := velocityRatio_pos hvM hvT
  have hquot_abs : |Real.sin θ₀ / K| ≤ 1 := by
    rw [abs_div, abs_of_pos hK_pos, div_le_one hK_pos, show K = vM / vT_speed from rfl,
      le_div_iff₀ hvT, mul_comm]
    exact hsin
  obtain ⟨hlo, hhi⟩ := abs_le.mp hquot_abs
  have hsin_δ₀ : Real.sin δ₀ = Real.sin θ₀ / K := Real.sin_arcsin hlo hhi
  have hcos_δ₀ : Real.cos δ₀ = Real.sqrt (1 - (Real.sin θ₀ / K) ^ 2) := Real.cos_arcsin _
  refine ⟨?_, hcos_δ₀ ▸ Real.sqrt_nonneg _, hcos_δ₀⟩
  rw [hsin_δ₀, show K = vM / vT_speed from rfl]
  have hvM_ne : vM ≠ 0 := hvM.ne'; have hvT_ne : vT_speed ≠ 0 := hvT.ne'; field_simp; ring

/-- **Straight-Line Geodesics under Approaching Speed Condition.**
Whenever `vT_speed * cos θ₀ < vM * cos δ₀`, the constant closing velocity vector
`v₀ = -(vM * cos δ₀ - vT_speed * cos θ₀) • planarUnit 0` has positive norm
`‖v₀‖ = vM * cos δ₀ - vT_speed * cos θ₀ > 0`, and `t ↦ r₀ + t • v₀` is a Finsler geodesic of both
`navFinslerMetric vM vT_const δ₀` and `zeroLeadMetric vM vT_const` on any interval `[0, t_f]`. -/
theorem nonmaneuvering_straight_line_geodesic {vM vT_speed θ₀ δ₀ : ℝ}
    (happroach : vT_speed * Real.cos θ₀ < vM * Real.cos δ₀)
    (r₀ : EuclideanSpace ℝ (Fin 2)) (t_f : ℝ) :
    let vT_const : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ vT_speed • planarUnit θ₀
    let v₀ : EuclideanSpace ℝ (Fin 2) := -(vM * Real.cos δ₀ - vT_speed * Real.cos θ₀) • planarUnit 0
    let r_line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ r₀ + t • v₀
    ‖v₀‖ = vM * Real.cos δ₀ - vT_speed * Real.cos θ₀ ∧ 0 < ‖v₀‖ ∧
      IsFinslerGeodesicOn (navFinslerMetric vM vT_const δ₀) Set.univ r_line 0 t_f ∧
      IsFinslerGeodesicOn (zeroLeadMetric vM vT_const) Set.univ r_line 0 t_f := by
  intro vT_const v₀ r_line
  have hs_pos : 0 < vM * Real.cos δ₀ - vT_speed * Real.cos θ₀ := sub_pos.mpr happroach
  have hv₀_norm : ‖v₀‖ = vM * Real.cos δ₀ - vT_speed * Real.cos θ₀ := by
    rw [show v₀ = (-(vM * Real.cos δ₀ - vT_speed * Real.cos θ₀)) • planarUnit 0 from rfl,
      norm_smul, norm_planarUnit, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
  have hv₀_ne : v₀ ≠ 0 := norm_pos_iff.mp (hv₀_norm ▸ hs_pos)
  have hconst_δ : navFinslerMetric vM vT_const δ₀ =
      fun _ y ↦ navFinslerMetric vM vT_const δ₀ 0 y := by
    ext x y; simp only [navFinslerMetric_apply, vT_const]
  have hconst_0 : zeroLeadMetric vM vT_const = fun _ y ↦ zeroLeadMetric vM vT_const 0 y := by
    ext x y; simp only [zeroLeadMetric_apply, navFinslerMetric_apply, vT_const]
  exact ⟨hv₀_norm, hv₀_norm ▸ hs_pos,
    hconst_δ ▸ isFinslerGeodesicOn_affine_line _ r₀ hv₀_ne 0 t_f,
    hconst_0 ▸ isFinslerGeodesicOn_affine_line _ r₀ hv₀_ne 0 t_f⟩

/-- **Flat Minkowski Metric and Straight-Line Geodesic Package for Nonmaneuvering Pursuit.**
For a constant planar target velocity field `vT_const = fun _ ↦ vT_speed • planarUnit θ₀` with
`0 < vT_speed` and strong-convexity bound `2 * vT_speed < vM * cos δ₀` (where
`δ₀ = nonmaneuveringLeadAngle (velocityRatio vM vT_speed) θ₀`), both
`navFinslerMetric vM vT_const δ₀` and `zeroLeadMetric vM vT_const` are globally smooth flat
Minkowski–Finsler metrics (`sprayCoeff = 0`, `berwaldConn = 0`), and `r_line(t) = r₀ + t • v₀`
has `‖v₀‖ = vM * cos δ₀ - vT_speed * cos θ₀ > 0` and is a Finsler geodesic of both metrics. -/
theorem nonmaneuvering_metric_flat_and_geodesic {vM vT_speed : ℝ} (hvT : 0 < vT_speed) (θ₀ : ℝ)
    (hconv : 2 * vT_speed <
      vM * Real.cos (nonmaneuveringLeadAngle (velocityRatio vM vT_speed) θ₀))
    (r₀ : EuclideanSpace ℝ (Fin 2)) (t_f : ℝ) :
    let K := velocityRatio vM vT_speed
    let δ₀ := nonmaneuveringLeadAngle K θ₀
    let vT_const : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ vT_speed • planarUnit θ₀
    let v₀ : EuclideanSpace ℝ (Fin 2) := -(vM * Real.cos δ₀ - vT_speed * Real.cos θ₀) • planarUnit 0
    let r_line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ r₀ + t • v₀
    FinslerGeometry.IsSmoothFinslerMetric (navFinslerMetric vM vT_const δ₀) ∧
      FinslerGeometry.IsSmoothFinslerMetric (zeroLeadMetric vM vT_const) ∧
      (∀ x y, FinslerGeometry.sprayCoeff (navFinslerMetric vM vT_const δ₀) x y = 0) ∧
      (∀ x y, FinslerGeometry.berwaldConn (navFinslerMetric vM vT_const δ₀) x y = 0) ∧
      ‖v₀‖ = vM * Real.cos δ₀ - vT_speed * Real.cos θ₀ ∧ 0 < ‖v₀‖ ∧
      IsFinslerGeodesicOn (navFinslerMetric vM vT_const δ₀) Set.univ r_line 0 t_f ∧
      IsFinslerGeodesicOn (zeroLeadMetric vM vT_const) Set.univ r_line 0 t_f := by
  intro K δ₀ vT_const v₀ r_line
  have hcos_nn : 0 ≤ Real.cos δ₀ := by
    rw [show δ₀ = Real.arcsin (Real.sin θ₀ / K) from rfl, Real.cos_arcsin]
    exact Real.sqrt_nonneg _
  have hvM_pos : 0 < vM := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hcos_nn]
  have hw_norm : ‖vT_speed • planarUnit θ₀‖ = vT_speed := by
    rw [norm_smul, norm_planarUnit, mul_one, Real.norm_of_nonneg hvT.le]
  have hsm_δ : FinslerGeometry.IsSmoothFinslerMetric (navFinslerMetric vM vT_const δ₀) :=
    isSmoothFinslerMetric_navFinslerMetric_const (by rw [hw_norm]; exact hconv)
  have hsm_0 : FinslerGeometry.IsSmoothFinslerMetric (zeroLeadMetric vM vT_const) := by
    rw [zeroLeadMetric_def]; refine isSmoothFinslerMetric_navFinslerMetric_const ?_
    rw [hw_norm, Real.cos_zero, mul_one]
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one δ₀) hvM_pos.le]
  have hconst_δ : navFinslerMetric vM vT_const δ₀ =
      fun _ y ↦ navFinslerMetric vM vT_const δ₀ 0 y := by
    ext x y; simp only [navFinslerMetric_apply, vT_const]
  have hsp0 : ∀ x y, FinslerGeometry.sprayCoeff (navFinslerMetric vM vT_const δ₀) x y = 0 :=
    fun x y ↦ by rw [hconst_δ]; exact sprayCoeff_const_eq_zero _ x y
  have hber0 : ∀ x y, FinslerGeometry.berwaldConn (navFinslerMetric vM vT_const δ₀) x y = 0 :=
    fun x y ↦ by rw [hconst_δ]; exact berwaldConn_const_eq_zero _ x y
  have happroach : vT_speed * Real.cos θ₀ < vM * Real.cos δ₀ := by
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ₀) hvT.le]
  obtain ⟨hnorm, hpos, hgeo_δ, hgeo_0⟩ := nonmaneuvering_straight_line_geodesic happroach r₀ t_f
  exact ⟨hsm_δ, hsm_0, hsp0, hber0, hnorm, hpos, hgeo_δ, hgeo_0⟩

/-- **Exact Intercept Time, Parallel-Navigation Solution, and Shortest-Range Theorem.**
For a planar nonmaneuvering target with `0 < vT_speed`, `0 < vM`, initial range `r0_len > 0` along
`planarUnit 0`, transverse feasibility `vT_speed * |sin θ₀| ≤ vM`, and closing condition
`vT_speed * cos θ₀ < vM * cos δ₀`, the straight-line trajectory `t ↦ r₀ + t • v₀` intercepts the
origin at `t_f = r0_len / (vM * cos δ₀ - vT_speed * cos θ₀) =
r0_len / (vT_speed * (K * cos δ₀ - cos θ₀)) > 0`, forms a parallel-navigation solution on
`[0, t_f]`, has Euclidean length `r0_len`, and minimizes Euclidean length among all `C¹` curves
joining `r₀` to `0` on `[0, t_f]`. -/
theorem nonmaneuvering_intercept_solution {vM vT_speed r0_len : ℝ}
    (hvT : 0 < vT_speed) (hvM : 0 < vM) (hr0 : 0 < r0_len) (θ₀ : ℝ)
    (htrans : vT_speed * |Real.sin θ₀| ≤ vM)
    (happroach : vT_speed * Real.cos θ₀ <
      vM * Real.cos (nonmaneuveringLeadAngle (velocityRatio vM vT_speed) θ₀)) :
    let K := velocityRatio vM vT_speed
    let δ₀ := nonmaneuveringLeadAngle K θ₀
    let vT_const : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ vT_speed • planarUnit θ₀
    let r₀ : EuclideanSpace ℝ (Fin 2) := r0_len • planarUnit 0
    let v₀ : EuclideanSpace ℝ (Fin 2) := -(vM * Real.cos δ₀ - vT_speed * Real.cos θ₀) • planarUnit 0
    let t_f : ℝ := r0_len / (vM * Real.cos δ₀ - vT_speed * Real.cos θ₀)
    0 < t_f ∧ t_f = r0_len / (vT_speed * (K * Real.cos δ₀ - Real.cos θ₀)) ∧
      IsParallelNavSolution vM vT_const 0 t_f (fun t ↦ r₀ + t • v₀) (fun _ ↦ δ₀) ∧
      r₀ + (0 : ℝ) • v₀ = r₀ ∧ r₀ + t_f • v₀ = 0 ∧
      finslerLength (fun _ y ↦ ‖y‖) (fun t ↦ r₀ + t • v₀) 0 t_f = r0_len ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 γ (Set.Icc 0 t_f) →
        γ 0 = r₀ → γ t_f = 0 → r0_len ≤ finslerLength (fun _ y ↦ ‖y‖) γ 0 t_f := by
  intro K δ₀ vT_const r₀ v₀ t_f
  set s : ℝ := vM * Real.cos δ₀ - vT_speed * Real.cos θ₀
  have hs_pos : 0 < s := sub_pos.mpr happroach
  have htf_pos : 0 < t_f := div_pos hr0 hs_pos
  have htf_alt : t_f = r0_len / (vT_speed * (K * Real.cos δ₀ - Real.cos θ₀)) := by
    dsimp only [t_f]; congr 1; simp only [K, velocityRatio_apply]
    have hvT_ne : vT_speed ≠ 0 := hvT.ne'; field_simp
  have hsin_eq : vT_speed * Real.sin θ₀ = vM * Real.sin δ₀ :=
    sub_eq_zero.mp (nonmaneuvering_transverse_law hvT hvM θ₀ htrans).1
  let ρ : ℝ → ℝ := fun t ↦ r0_len - t * s
  have hr_eq : (fun t ↦ r₀ + t • v₀) = fun t ↦ ρ t • planarUnit 0 := by
    ext t i; simp only [r₀, v₀, ρ, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsol : IsParallelNavSolution vM vT_const 0 t_f (fun t ↦ r₀ + t • v₀) (fun _ ↦ δ₀) := by
    rw [hr_eq]
    refine isParallelNavSolution_of_planar_polar (lam₀ := 0) (sT := fun _ ↦ vT_speed)
      (θ := fun _ ↦ θ₀) hvM htf_pos
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) continuousOn_const
      (fun t ht ↦ ?_) (fun _ _ ↦ by simp [vT_const]) (fun t _ ↦ ?_)
      (fun _ _ ↦ happroach) (fun _ _ ↦ hsin_eq)
    · dsimp only [ρ]; linarith [mul_lt_mul_of_pos_right ht.2 hs_pos,
        div_mul_cancel₀ r0_len hs_pos.ne']
    · convert ((hasDerivAt_id' t).mul_const s).const_sub r0_len using 1
      simp only [one_mul, s]; ring
  have hit_zero : r₀ + t_f • v₀ = 0 := by
    ext i; change r0_len * planarUnit 0 i + t_f * (-s * planarUnit 0 i) = 0
    linear_combination (planarUnit 0 i) * (-(div_mul_cancel₀ r0_len hs_pos.ne'))
  have hlen : finslerLength (fun _ y ↦ ‖y‖) (fun t ↦ r₀ + t • v₀) 0 t_f = r0_len := by
    rw [finslerLength_affine_line, sub_zero, show ‖v₀‖ = s by
      rw [show v₀ = (-s) • planarUnit 0 from rfl, norm_smul, norm_planarUnit, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]]
    exact div_mul_cancel₀ r0_len hs_pos.ne'
  refine ⟨htf_pos, htf_alt, hsol, by simp, hit_zero, hlen, fun γ hγ hγ0 hγtf ↦ ?_⟩
  rw [← hlen]
  refine finslerLength_affine_line_le FinslerGeometry.isMinkowskiNorm_norm htf_pos.le r₀ v₀
    hγ hγ0 (by rw [sub_zero, hit_zero, hγtf])

end PlanarNonmaneuvering

/-! ### 3. Concrete Non-Degenerate Planar Pursuit Joint Benchmark Witness -/

section JointBenchmark

/-- **Non-Degenerate Planar Nonmaneuvering Pursuit Joint Benchmark Witness.**
Concrete oblique planar pursuit scenario on `EuclideanSpace ℝ (Fin 2)` with `vM = 5`,
`vT_speed = 1`, `K = 5`, `θ₀ = π / 6`, `δ₀ = arcsin (1 / 10) ≠ 0`, and `r₀ = 10 • planarUnit 0`,
simultaneously witnessing smooth non-reversible Matsumoto Finsler geometry, nonzero oblique lead
angle, parallel-navigation intercept, straight-line Finsler geodesicity for both `F_δ₀` and `F_0`,
and Euclidean shortest-path optimality. -/
theorem planar_nonmaneuvering_joint_benchmark :
    let K := velocityRatio 5 1
    let θ₀ : ℝ := Real.pi / 6
    let δ₀ := nonmaneuveringLeadAngle K θ₀
    let vT_const : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (1 : ℝ) • planarUnit θ₀
    let r₀ : EuclideanSpace ℝ (Fin 2) := (10 : ℝ) • planarUnit 0
    let v₀ : EuclideanSpace ℝ (Fin 2) := -(5 * Real.cos δ₀ - 1 * Real.cos θ₀) • planarUnit 0
    let t_f : ℝ := 10 / (5 * Real.cos δ₀ - 1 * Real.cos θ₀)
    let r_line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ r₀ + t • v₀
    FinslerGeometry.IsSmoothFinslerMetric (navFinslerMetric 5 vT_const δ₀) ∧
      ¬ FinslerGeometry.IsReversible (navFinslerMetric 5 vT_const δ₀ 0) ∧
      δ₀ ≠ 0 ∧ 0 < t_f ∧
      IsParallelNavSolution 5 vT_const 0 t_f r_line (fun _ ↦ δ₀) ∧ r_line t_f = 0 ∧
      IsFinslerGeodesicOn (navFinslerMetric 5 vT_const δ₀) Set.univ r_line 0 t_f ∧
      IsFinslerGeodesicOn (zeroLeadMetric 5 vT_const) Set.univ r_line 0 t_f ∧
      finslerLength (fun _ y ↦ ‖y‖) r_line 0 t_f = 10 ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 γ (Set.Icc 0 t_f) →
        γ 0 = r₀ → γ t_f = 0 → 10 ≤ finslerLength (fun _ y ↦ ‖y‖) γ 0 t_f := by
  intro K θ₀ δ₀ vT_const r₀ v₀ t_f r_line
  have hsin_θ₀ : Real.sin θ₀ = 1 / 2 := Real.sin_pi_div_six
  have hcos_θ₀ : Real.cos θ₀ = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hK : K = 5 := by simp [K]
  have hδ₀_eq : δ₀ = Real.arcsin (1 / 10) := by
    rw [show δ₀ = Real.arcsin (Real.sin θ₀ / K) from rfl, hsin_θ₀, hK]; norm_num
  have hδ₀_ne : δ₀ ≠ 0 := fun h0 ↦ by
    have hsin : Real.sin δ₀ = 1 / 10 := by
      rw [hδ₀_eq]; exact Real.sin_arcsin (by norm_num) (by norm_num)
    rw [h0, Real.sin_zero] at hsin; norm_num at hsin
  have hcos_δ₀ : Real.cos δ₀ = Real.sqrt (99 / 100) := by
    rw [hδ₀_eq, Real.cos_arcsin]; congr 1; norm_num
  have hconv : 2 * (1 : ℝ) < 5 * Real.cos δ₀ := by
    rw [hcos_δ₀]
    have hlt : (2 / 5 : ℝ) < Real.sqrt (99 / 100) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have htrans : (1 : ℝ) * |Real.sin θ₀| ≤ 5 := by rw [hsin_θ₀]; norm_num
  have happroach : (1 : ℝ) * Real.cos θ₀ < 5 * Real.cos δ₀ := by linarith [Real.cos_le_one θ₀]
  obtain ⟨hsm_δ, _, _, _, _, _, hgeo_δ, hgeo_0⟩ :=
    nonmaneuvering_metric_flat_and_geodesic (vM := 5) (vT_speed := 1) zero_lt_one θ₀ hconv r₀ t_f
  obtain ⟨htf_pos, _, hsol, _, hit0, hlen, hmin⟩ :=
    nonmaneuvering_intercept_solution (vM := 5) (vT_speed := 1) (r0_len := 10)
      zero_lt_one (by norm_num) (by norm_num) θ₀ htrans happroach
  have hnrev : ¬ FinslerGeometry.IsReversible (navFinslerMetric 5 vT_const δ₀ 0) := fun hrev ↦ by
    have heq := FinslerGeometry.isReversible_iff.mp hrev (planarUnit 0)
    have he₀ : planarUnit 0 ≠ 0 := planarUnit_ne_zero 0
    have hne₀ : -planarUnit 0 ≠ 0 := neg_ne_zero.mpr he₀
    have hin_pos : inner ℝ (planarUnit 0) (vT_const 0) = Real.sqrt 3 / 2 := by
      simp only [vT_const, one_smul, inner_planarUnit, zero_sub, Real.cos_neg, hcos_θ₀]
    have hin_neg : inner ℝ (-planarUnit 0) (vT_const 0) = -(Real.sqrt 3 / 2) := by
      rw [inner_neg_left, hin_pos]
    rw [navFinslerMetric_ne_zero 5 vT_const δ₀ 0 hne₀,
      navFinslerMetric_ne_zero 5 vT_const δ₀ 0 he₀, norm_neg, norm_planarUnit, hin_pos, hin_neg,
      one_pow, mul_one] at heq
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [div_eq_div_iff (by linarith) (by linarith)] at heq; linarith
  exact ⟨hsm_δ, hnrev, hδ₀_ne, htf_pos, hsol, hit0, hgeo_δ, hgeo_0, hlen, hmin⟩

end JointBenchmark
end Papers.arxiv_1101_1537
