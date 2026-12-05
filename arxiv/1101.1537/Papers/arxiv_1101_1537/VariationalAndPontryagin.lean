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

public import PaperLib.Geometry.Finsler.Cartan
public import PaperLib.Geometry.Finsler.Reversibility
public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Finsler Geodesics and the Free-Horizon Pontryagin Maximum Principle

Formalization under standard Lean axioms of the variational Finsler geodesic theory from
Section 2 (lines 148–170) and the optimal control Hamiltonian, Legendre–Euler–Lagrange bridge, and
free-horizon Pontryagin maximum principle from Section 3 (lines 210–244) of M. Rafie-Rad,
*Time-Optimal solutions of Parallel Navigation and Finsler geodesics* (`arXiv:1101.1537v1`).

## Main declarations

- **Finsler energy, arc length, and spray geodesics**:
  `finslerEnergyLagrangian`, `finslerLength`, `finslerLength_reverse`, `IsFinslerGeodesicOn`,
  `eulerLagrange_finslerEnergy_iff_spray`,
  `isActionStationary_finslerEnergy_iff_isFinslerGeodesicOn`,
  `isActionStationary_of_unitSpeed_length_min`, `isFinslerGeodesicOn_of_unitSpeed_length_min`.
- **Position-independent Minkowski geodesics and straight-line optimality**:
  `sprayCoeff_const_eq_zero`, `nonlinearConn_const_eq_zero`, `berwaldConn_const_eq_zero`,
  `isFinslerGeodesicOn_affine_line`, `finslerLength_affine_line`, `finslerLength_affine_line_le`.
- **Control Hamiltonian and Legendre–Euler–Lagrange bridge**:
  `controlHamiltonian`, `normalControlHamiltonian`, `maxNormalHamiltonian`,
  `innerLegendreHamiltonian`, `innerLegendreHamiltonian_eq_legendreHamiltonian`,
  `innerLegendreHamiltonian_finslerEnergy`, `hasFDerivAt_innerLegendreHamiltonian`,
  `eulerLagrange_of_hamiltonEquations`.
- **Free-horizon autonomous Lagrange Pontryagin maximum principle and abnormal counterexample**:
  `gradient_controlHamiltonian_state`, `pontryagin_freeHorizon_lagrange`,
  `pontryagin_freeHorizon_lagrange_normal`, `normal_pmp_multiplier_one_counterexample`.

## Source correspondence

- `arXiv:1101.1537v1`, Section 2 (Equations (4)–(5), lines 148–170):
  `finslerEnergyLagrangian`, `IsFinslerGeodesicOn`, `eulerLagrange_finslerEnergy_iff_spray`,
  `isActionStationary_finslerEnergy_iff_isFinslerGeodesicOn`,
  `isFinslerGeodesicOn_of_unitSpeed_length_min`, `sprayCoeff_const_eq_zero`,
  `isFinslerGeodesicOn_affine_line`, `finslerLength_affine_line_le`.
- `arXiv:1101.1537v1`, Section 3 (lines 215–236):
  `controlHamiltonian`, `normalControlHamiltonian`, `maxNormalHamiltonian`,
  `innerLegendreHamiltonian`, `hasFDerivAt_innerLegendreHamiltonian`,
  `eulerLagrange_of_hamiltonEquations`.
- `arXiv:1101.1537v1`, Section 3, Proposition 3.1 (lines 237–243):
  `pontryagin_freeHorizon_lagrange`, `pontryagin_freeHorizon_lagrange_normal`,
  `normal_pmp_multiplier_one_counterexample`.

## Formalization notes

In `arXiv:1101.1537v1`, Proposition 3.1 writes the Pontryagin Hamiltonian in normal form
$H(\mathbf{r}, \mathbf{p}, \delta) = \langle \mathbf{p}, f(\mathbf{r}, \delta) \rangle -
C(\mathbf{r}, \delta)$ (fixing the cost multiplier to $\lambda = 1$) and writes the adjoint ODE in
terms of the maximized envelope $\partial \hat{H} / \partial \mathbf{r}^i$. Without a normality
condition, fixed-endpoint free-horizon Lagrange problems admit globally optimal abnormal extremals
for which only $\lambda = 0$ multipliers exist and no costate $\mathbf{p}$ satisfies normal
Hamiltonian maximization (`normal_pmp_multiplier_one_counterexample`); moreover, the envelope
$\hat{H}(\mathbf{r}, \mathbf{p}) = \sup_\delta H(\mathbf{r}, \mathbf{p}, \lambda, \delta)$ need not
be everywhere differentiable in $\mathbf{r}$, whereas the standard Pontryagin adjoint equation uses
the partial state derivative of $H$ evaluated along the optimal control. Theorem
`pontryagin_freeHorizon_lagrange` states the sharp necessary conditions with $\lambda \ge 0$ and
$\lambda + \|\mathbf{p}(t_f)\| \ne 0$, and `pontryagin_freeHorizon_lagrange_normal` recovers the
$\lambda = 1$ normal form and $\hat{H} = 0$ whenever $\lambda > 0$.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1101_1537

/-! ### 1. Finsler Energy Lagrangian, Arc Length, and Spray Geodesics -/

section FinslerGeodesicDefs

variable {n : ℕ}

/-- Autonomous Finsler energy Lagrangian `(q, v) ↦ (1 / 2) * F q v ^ 2` on `ℝⁿ × ℝⁿ`. -/
noncomputable def finslerEnergyLagrangian
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (qv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  FinslerGeometry.halfSq (F qv.1) qv.2

/-- Definitional formula for `finslerEnergyLagrangian`. -/
theorem finslerEnergyLagrangian_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (qv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    finslerEnergyLagrangian F qv = FinslerGeometry.halfSq (F qv.1) qv.2 := rfl

@[simp, grind =]
theorem finslerEnergyLagrangian_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : EuclideanSpace ℝ (Fin n)) :
    finslerEnergyLagrangian F (q, v) = FinslerGeometry.halfSq (F q) v := rfl

/-- Finsler arc-length functional `∫ t in a..b, F (c t) (deriv c t)` along a curve `c : ℝ → ℝⁿ`. -/
noncomputable def finslerLength (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : ℝ :=
  ∫ t in a..b, F (c t) (deriv c t)

/-- Definitional formula for `finslerLength`. -/
theorem finslerLength_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    finslerLength F c a b = ∫ t in a..b, F (c t) (deriv c t) := rfl

@[grind =]
theorem finslerLength_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    finslerLength F c a b = ∫ t in a..b, F (c t) (deriv c t) := rfl

@[simp]
theorem finslerLength_same (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    finslerLength F c a a = 0 :=
  intervalIntegral.integral_same

/-- For a pointwise reversible Finsler metric family (`∀ x, IsReversible (F x)`), reversing a
differentiable curve via `t ↦ a + b - t` preserves `finslerLength`. -/
theorem finslerLength_reverse {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hrev : ∀ x, FinslerGeometry.IsReversible (F x))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : Differentiable ℝ c) (a b : ℝ) :
    finslerLength F (fun t ↦ c (a + b - t)) a b = finslerLength F c a b := by
  have hderiv : ∀ t : ℝ, deriv (fun s ↦ c (a + b - s)) t = -deriv c (a + b - t) := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ a + b - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (a + b)
    have hc_sub : HasDerivAt (fun s ↦ c (a + b - s)) ((-1 : ℝ) • deriv c (a + b - t)) t :=
      HasDerivAt.scomp t (hc (a + b - t)).hasDerivAt hsub
    rw [hc_sub.deriv, neg_one_smul]
  rw [finslerLength_def, finslerLength_def]
  have hcongr : (fun t ↦ F (c (a + b - t)) (deriv (fun s ↦ c (a + b - s)) t)) =
      fun t ↦ F (c (a + b - t)) (deriv c (a + b - t)) := by
    ext t; rw [hderiv t, FinslerGeometry.isReversible_iff.mp (hrev (c (a + b - t)))]
  rw [hcongr]
  simpa only [add_sub_cancel_right, add_sub_cancel_left] using
    intervalIntegral.integral_comp_sub_left (fun s ↦ F (c s) (deriv c s)) (a + b) (a := a) (b := b)

/-- A curve `c : ℝ → ℝⁿ` is a Finsler geodesic of `F` in `U` on `[a, b]` if `c` is `C²` on `[a, b]`,
stays in `U` with nowhere-vanishing velocity on `[a, b]`, and satisfies the spray ODE
`c''(t) + 2 • G(c(t), c'(t)) = 0` on `(a, b)`. -/
def IsFinslerGeodesicOn (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : Prop :=
  ContDiffOn ℝ 2 c (Set.Icc a b) ∧
  (∀ t ∈ Set.Icc a b, c t ∈ U ∧ deriv c t ≠ 0) ∧
  ∀ t ∈ Set.Ioo a b,
    deriv (deriv c) t + (2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t) = 0

/-- Definitional formula for `IsFinslerGeodesicOn`. -/
theorem isFinslerGeodesicOn_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    IsFinslerGeodesicOn F U c a b =
      (ContDiffOn ℝ 2 c (Set.Icc a b) ∧ (∀ t ∈ Set.Icc a b, c t ∈ U ∧ deriv c t ≠ 0) ∧
      ∀ t ∈ Set.Ioo a b,
        deriv (deriv c) t + (2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t) = 0) := rfl

@[simp, grind =]
theorem isFinslerGeodesicOn_iff {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} :
    IsFinslerGeodesicOn F U c a b ↔
      ContDiffOn ℝ 2 c (Set.Icc a b) ∧ (∀ t ∈ Set.Icc a b, c t ∈ U ∧ deriv c t ≠ 0) ∧
      ∀ t ∈ Set.Ioo a b,
        deriv (deriv c) t + (2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t) = 0 :=
  Iff.rfl

end FinslerGeodesicDefs

/-! ### 2. Variational Equivalence: Spray ODE, Euler–Lagrange, and Stationary Action -/

section VariationalEquivalence

variable {n : ℕ}

private lemma hasFDerivAt_pair_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y)) ((fderiv ℝ g (x, y)).comp (.inl ℝ E E)) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma hasFDerivAt_pair_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp (.inr ℝ E E)) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma contDiffOn_finslerEnergyLagrangian
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (finslerEnergyLagrangian F)
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  have heq : finslerEnergyLagrangian F = fun p ↦ (1 / 2 : ℝ) * (Function.uncurry F p) ^ 2 := by
    ext ⟨q, v⟩; simp [finslerEnergyLagrangian_apply, FinslerGeometry.halfSq_apply]
  rw [heq]; exact contDiffOn_const.mul (hF.1.pow 2)

private lemma contDiffOn_uncurry_velDerivHalfSq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      FinslerGeometry.velDerivHalfSq F p.1 p.2)
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n); let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have hL := contDiffOn_finslerEnergyLagrangian hF
  refine (((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (.inr ℝ E E)).contDiff.comp_contDiffOn
    (hL.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦ ?_
  rw [FinslerGeometry.velDerivHalfSq_def]
  exact (hasFDerivAt_pair_right
    ((hL.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv

private lemma hasDerivAt_deriv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ → E} {t : ℝ} (hc : ContDiffAt ℝ 2 c t) :
    HasDerivAt (deriv c) (deriv (deriv c) t) t := by
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ c) t := hc.fderiv_right (m := 1) le_rfl
  exact (((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp t hcd1).differentiableAt
    one_ne_zero).hasDerivAt

private lemma eulerLagrange_finslerEnergy_iff_spray_at
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hc : ContDiffAt ℝ 2 c t)
    (hct : c t ∈ U) (hvt : deriv c t ≠ 0) :
    HasDerivAt (fun s ↦ FinslerGeometry.velDerivHalfSq F (c s) (deriv c s))
        (FinslerGeometry.posDerivHalfSq F (c t) (deriv c t)) t ↔
      deriv (deriv c) t + (2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let V : E × E → (E →L[ℝ] ℝ) := fun p ↦ FinslerGeometry.velDerivHalfSq F p.1 p.2
  have hmem : (c t, deriv c t) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) := ⟨hct, hvt⟩
  have hdV : DifferentiableAt ℝ V (c t, deriv c t) :=
    ((contDiffOn_uncurry_velDerivHalfSq hU hF).contDiffAt
      ((hU.prod isOpen_compl_singleton).mem_nhds hmem)).differentiableAt (by simp)
  have hcomp := hdV.hasFDerivAt.comp_hasDerivAt t
    ((hc.differentiableAt (by simp)).hasDerivAt.prodMk (hasDerivAt_deriv_of_contDiffAt_two hc))
  have hsplit : fderiv ℝ V (c t, deriv c t) (deriv c t, deriv (deriv c) t) =
      fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z (deriv c t)) (c t) (deriv c t) +
        FinslerGeometry.fundamentalTensor (F (c t)) (deriv c t) (deriv (deriv c) t) := by
    have hpair : (deriv c t, deriv (deriv c) t) =
        ContinuousLinearMap.inl ℝ E E (deriv c t) +
          ContinuousLinearMap.inr ℝ E E (deriv (deriv c) t) := Prod.ext (by simp) (by simp)
    rw [hpair, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← (hasFDerivAt_pair_left hdV).fderiv, ← (hasFDerivAt_pair_right hdV).fderiv]
    rfl
  have hcomp' : HasDerivAt (fun s ↦ FinslerGeometry.velDerivHalfSq F (c s) (deriv c s))
      (fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z (deriv c t)) (c t) (deriv c t) +
        FinslerGeometry.fundamentalTensor (F (c t)) (deriv c t) (deriv (deriv c) t)) t :=
    hsplit ▸ hcomp
  have hFx : FinslerGeometry.IsMinkowskiNorm (F (c t)) :=
    (FinslerGeometry.isSmoothFinslerMetricOn_iff.mp hF).2 (c t) hct
  constructor
  · intro hEL
    have heq := hcomp'.unique hEL
    let u : E := deriv (deriv c) t + (2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t)
    by_contra hu
    have hpos : 0 < FinslerGeometry.fundamentalTensor (F (c t)) (deriv c t) u u :=
      hFx.fundamentalTensor_pos hvt hu
    have hw := DFunLike.congr_fun heq u
    rw [add_apply] at hw
    have hsp := FinslerGeometry.fundamentalTensor_two_smul_sprayCoeff hFx hvt u
    rw [FinslerGeometry.sprayRHS_apply] at hsp
    have hu_exp : FinslerGeometry.fundamentalTensor (F (c t)) (deriv c t) u u =
        FinslerGeometry.fundamentalTensor (F (c t)) (deriv c t) (deriv (deriv c) t) u +
          FinslerGeometry.fundamentalTensor (F (c t)) (deriv c t)
            ((2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t)) u :=
      DFunLike.congr_fun (map_add (FinslerGeometry.fundamentalTensor (F (c t)) (deriv c t))
        (deriv (deriv c) t) ((2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t))) u
    linarith
  · intro hspray
    refine hcomp'.congr_deriv ?_
    ext w
    have hsp := FinslerGeometry.fundamentalTensor_two_smul_sprayCoeff hFx hvt w
    rw [FinslerGeometry.sprayRHS_apply] at hsp
    have hdd : deriv (deriv c) t = -((2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t)) :=
      eq_neg_of_add_eq_zero_left hspray
    rw [hdd, map_neg, add_apply, neg_apply, hsp]
    ring

/-- **Pointwise Equivalence of Euler–Lagrange and Spray Geodesic Equations.**
Along a `C²` curve `c` on `[a, b]` lying in an open domain `U` with nowhere-vanishing velocity for a
smooth Finsler metric `F`, the Euler–Lagrange equation for `(1 / 2) * F²` holds at `t ∈ (a, b)` if
and only if the spray geodesic equation `c''(t) + 2 • G(c(t), c'(t)) = 0` holds at `t`. -/
theorem eulerLagrange_finslerEnergy_iff_spray
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) {c : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hc : ContDiffOn ℝ 2 c (Set.Icc a b)) (hcU : ∀ t ∈ Set.Icc a b, c t ∈ U ∧ deriv c t ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ FinslerGeometry.velDerivHalfSq F (c s) (deriv c s))
        (FinslerGeometry.posDerivHalfSq F (c t) (deriv c t)) t ↔
      deriv (deriv c) t + (2 : ℝ) • FinslerGeometry.sprayCoeff F (c t) (deriv c t) = 0 :=
  eulerLagrange_finslerEnergy_iff_spray_at hU hF (hc.contDiffAt (Icc_mem_nhds ht.1 ht.2))
    (hcU t (Ioo_subset_Icc_self ht)).1 (hcU t (Ioo_subset_Icc_self ht)).2

private lemma contDiffAt_uncurry_finslerEnergy
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) {t : ℝ} {q v : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ U) (hv : v ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (fun _ : ℝ ↦ finslerEnergyLagrangian F)) (t, (q, v)) :=
  (((contDiffOn_finslerEnergyLagrangian hF).contDiffAt
    ((hU.prod isOpen_compl_singleton).mem_nhds (show (q, v) ∈ U ×ˢ {0}ᶜ from ⟨hq, hv⟩))).of_le
      (by simp)).comp (t, (q, v)) contDiffAt_snd

/-- **Stationary Energy Action Characterization of Finsler Geodesics.**
For `a < b`, an open set `U`, a smooth Finsler metric `F` on `U`, and a curve `c` that is `C²` at
every point of `[a, b]` and stays in `U` with `deriv c t ≠ 0`, the Finsler energy action is
stationary among `C²` fixed-endpoint variations if and only if `c` is a Finsler geodesic on
`[a, b]`. -/
theorem isActionStationary_finslerEnergy_iff_isFinslerGeodesicOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) {a b : ℝ} (hab : a < b)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 c t)
    (hcU : ∀ t ∈ Set.Icc a b, c t ∈ U ∧ deriv c t ≠ 0) :
    TauCeti.IsActionStationary 2 (fun _ ↦ finslerEnergyLagrangian F) c a b ↔
      IsFinslerGeodesicOn F U c a b := by
  have hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 c t := by rwa [uIcc_of_le hab.le]
  have hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2
      (Function.uncurry (fun _ : ℝ ↦ finslerEnergyLagrangian F)) (t, (c t, deriv c t)) := by
    rw [uIcc_of_le hab.le]
    exact fun t ht ↦ contDiffAt_uncurry_finslerEnergy hU hF (hcU t ht).1 (hcU t ht).2
  have hc_on : ContDiffOn ℝ 2 c (Set.Icc a b) := fun t ht ↦ (hc t ht).contDiffWithinAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange (n := 2) le_rfl (by simp) hq hL,
    uIoo_of_lt hab, isFinslerGeodesicOn_iff]
  refine ⟨fun hEL ↦ ⟨hc_on, hcU, fun t ht ↦
      (eulerLagrange_finslerEnergy_iff_spray hU hF hc_on hcU ht).mp (hEL t ht)⟩,
    fun ⟨_, _, hsp⟩ t ht ↦
      (eulerLagrange_finslerEnergy_iff_spray hU hF hc_on hcU ht).mpr (hsp t ht)⟩

/-- **Unit-Speed Length Minimization Implies Stationary Energy Action.**
If a curve `c` is `C²` at every point of `[a, b]` (`a < b`), stays in an open set `U` with unit
Finsler speed `F (c t) (deriv c t) = 1`, and minimizes `finslerLength` among `C²` curves with the
same endpoints staying in `U`, then `c` is a stationary point of the Finsler energy action. -/
theorem isActionStationary_of_unitSpeed_length_min
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) {a b : ℝ} (hab : a < b)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 c t)
    (hunit : ∀ t ∈ Set.Icc a b, c t ∈ U ∧ F (c t) (deriv c t) = 1)
    (hmin : ∀ γ : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 γ t) → γ a = c a → γ b = c b →
      (∀ t ∈ Set.Icc a b, γ t ∈ U) → finslerLength F c a b ≤ finslerLength F γ a b) :
    TauCeti.IsActionStationary 2 (fun _ ↦ finslerEnergyLagrangian F) c a b := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcU : ∀ t ∈ Set.Icc a b, c t ∈ U ∧ deriv c t ≠ 0 := fun t ht ↦ by
    refine ⟨(hunit t ht).1, fun h0 ↦ ?_⟩
    have hFx := (FinslerGeometry.isSmoothFinslerMetricOn_iff.mp hF).2 (c t) (hunit t ht).1
    have h1 := (hunit t ht).2; rw [h0, hFx.map_zero] at h1; exact zero_ne_one h1
  have hlen_c : finslerLength F c a b = b - a := by
    rw [finslerLength_def, intervalIntegral.integral_congr
      (g := fun _ ↦ (1 : ℝ)) (fun t ht ↦ (hunit t (uIcc_of_le hab.le ▸ ht)).2)]; simp
  have hact_c : TauCeti.lagrangianAction (fun _ ↦ finslerEnergyLagrangian F) c a b =
      (b - a) / 2 := by
    rw [TauCeti.lagrangianAction_def, intervalIntegral.integral_congr (g := fun _ ↦ (1 / 2 : ℝ))
      (fun t ht ↦ by
        rw [finslerEnergyLagrangian_apply, FinslerGeometry.halfSq_apply,
          (hunit t (uIcc_of_le hab.le ▸ ht)).2]; norm_num)]
    simp [div_eq_mul_inv]
  refine ⟨by rwa [uIcc_of_le hab.le], fun {Q} hQ0 hQ ↦ ?_⟩
  have hQ_cd : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (Function.uncurry Q) (0, t) := fun t ht ↦
    contMDiffAt_iff_contDiffAt.mp (hQ.contMDiffAt t ht)
  have hL_cd : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1
      (Function.uncurry (fun _ : ℝ ↦ finslerEnergyLagrangian F)) (t, (Q 0 t, deriv (Q 0) t)) := by
    rw [hQ0, uIcc_of_le hab.le]
    exact fun t ht ↦ (contDiffAt_uncurry_finslerEnergy hU hF (hcU t ht).1 (hcU t ht).2).of_le
      one_le_two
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
    have hcd0 := hQ_cd t (uIcc_of_le hab.le ▸ ht)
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
    have hF_cont : ContinuousOn (fun t ↦ F (Q s t) (deriv (Q s) t)) (Set.Icc a b) := by
      have hpair : ContinuousOn (fun t ↦ (Q s t, deriv (Q s) t)) (Set.Icc a b) := fun t ht ↦
        ((hQs_cd t ht).continuousAt.prodMk
          (hasDerivAt_deriv_of_contDiffAt_two (hQs_cd t ht)).continuousAt).continuousWithinAt
      refine hF.1.continuousOn.comp hpair fun t ht ↦ ⟨hQs_U t ht, ?_⟩
      dsimp only
      rw [hderiv_slice ((hQs_W t ht).1.differentiableAt two_ne_zero)]; exact (hQs_W t ht).2.2
    have hint_F : IntervalIntegrable (fun t ↦ F (Q s t) (deriv (Q s) t)) volume a b :=
      (uIcc_of_le hab.le ▸ hF_cont).intervalIntegrable
    have hint_sq : IntervalIntegrable
        (fun t ↦ finslerEnergyLagrangian F (Q s t, deriv (Q s) t)) volume a b :=
      ((uIcc_of_le hab.le ▸
        ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hF_cont.pow 2))).intervalIntegrable).congr
          fun t _ ↦ by simp [finslerEnergyLagrangian_apply, FinslerGeometry.halfSq_apply]
    have hint_half : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume a b :=
      intervalIntegrable_const
    have hlen_le_act : finslerLength F (Q s) a b ≤
        TauCeti.lagrangianAction (fun _ ↦ finslerEnergyLagrangian F) (Q s) a b + (b - a) / 2 := by
      rw [finslerLength_def, TauCeti.lagrangianAction_def]
      have hmono := intervalIntegral.integral_mono_on hab.le hint_F (hint_sq.add hint_half)
        fun t _ ↦ by
          rw [finslerEnergyLagrangian_apply, FinslerGeometry.halfSq_apply]
          nlinarith [sq_nonneg (F (Q s t) (deriv (Q s) t) - 1)]
      rw [intervalIntegral.integral_add hint_sq hint_half, intervalIntegral.integral_const,
        smul_eq_mul] at hmono
      linarith
    have hmin_s : b - a ≤ finslerLength F (Q s) a b := by
      rw [← hlen_c]
      exact hmin (Q s) hQs_cd (hQa.trans (congrFun hQ0 a)) (hQb.trans (congrFun hQ0 b)) hQs_U
    linarith
  exact hdiff_act.hasDerivAt.congr_deriv hloc.deriv_eq_zero

/-- **Unit-Speed Length Minimization Implies Finsler Geodesic.**
If `a < b`, `U` is open, `F` is a smooth Finsler metric on `U`, `c` is `C²` at every point of
`[a, b]` with `c t ∈ U` and `F (c t) (deriv c t) = 1`, and `c` minimizes `finslerLength` among all
`C²` curves on `[a, b]` sharing its endpoints and staying in `U`, then
`IsFinslerGeodesicOn F U c a b`. -/
theorem isFinslerGeodesicOn_of_unitSpeed_length_min
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U) {a b : ℝ} (hab : a < b)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 c t)
    (hunit : ∀ t ∈ Set.Icc a b, c t ∈ U ∧ F (c t) (deriv c t) = 1)
    (hmin : ∀ γ : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 γ t) → γ a = c a → γ b = c b →
      (∀ t ∈ Set.Icc a b, γ t ∈ U) → finslerLength F c a b ≤ finslerLength F γ a b) :
    IsFinslerGeodesicOn F U c a b := by
  have hcU : ∀ t ∈ Set.Icc a b, c t ∈ U ∧ deriv c t ≠ 0 := fun t ht ↦ by
    refine ⟨(hunit t ht).1, fun h0 ↦ ?_⟩
    have hFx := (FinslerGeometry.isSmoothFinslerMetricOn_iff.mp hF).2 (c t) (hunit t ht).1
    have h1 := (hunit t ht).2; rw [h0, hFx.map_zero] at h1; exact zero_ne_one h1
  exact (isActionStationary_finslerEnergy_iff_isFinslerGeodesicOn hU hF hab hc hcU).mp
    (isActionStationary_of_unitSpeed_length_min hU hF hab hc hunit hmin)

end VariationalEquivalence

/-! ### 3. Position-Independent Minkowski Geodesics and Straight-Line Length Optimality -/

section MinkowskiGeodesics

variable {n : ℕ}

/-- For a position-independent functional `(x, y) ↦ F₀ y`, the Finsler spray coefficients vanish
identically. -/
theorem sprayCoeff_const_eq_zero (F₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.sprayCoeff (fun _ v ↦ F₀ v) x y = 0 := by
  have hpos : FinslerGeometry.posDerivHalfSq (fun _ v ↦ F₀ v) x y = 0 := by
    rw [FinslerGeometry.posDerivHalfSq_def]; exact fderiv_const_apply _
  have hvel : fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq (fun _ v ↦ F₀ v) z y) x = 0 := by
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦
        FinslerGeometry.velDerivHalfSq (fun _ v ↦ F₀ v) z y) =
      fun _ ↦ fderiv ℝ (FinslerGeometry.halfSq F₀) y from
        funext fun _ ↦ FinslerGeometry.velDerivHalfSq_def _ _ _]
    exact fderiv_const_apply _
  ext i; simp [FinslerGeometry.sprayCoeff_apply, FinslerGeometry.sprayRHS_apply, hpos, hvel]

/-- For a position-independent functional `(x, y) ↦ F₀ y`, the nonlinear connection vanishes. -/
theorem nonlinearConn_const_eq_zero (F₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.nonlinearConn (fun _ v ↦ F₀ v) x y = 0 := by
  rw [FinslerGeometry.nonlinearConn_def, show FinslerGeometry.sprayCoeff (fun _ v ↦ F₀ v) x =
    fun _ ↦ 0 from funext (sprayCoeff_const_eq_zero F₀ x), fderiv_const_apply]

/-- For a position-independent functional `(x, y) ↦ F₀ y`, the Berwald connection vanishes. -/
theorem berwaldConn_const_eq_zero (F₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.berwaldConn (fun _ v ↦ F₀ v) x y = 0 := by
  rw [FinslerGeometry.berwaldConn_def, show FinslerGeometry.nonlinearConn (fun _ v ↦ F₀ v) x =
    fun _ ↦ 0 from funext (nonlinearConn_const_eq_zero F₀ x), fderiv_const_apply]

/-- Every nonconstant affine line `t ↦ r₀ + t • v₀` (`v₀ ≠ 0`) is a Finsler geodesic of any
position-independent functional `(x, y) ↦ F₀ y` on `[a, b]`. -/
theorem isFinslerGeodesicOn_affine_line (F₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : v₀ ≠ 0) (a b : ℝ) :
    IsFinslerGeodesicOn (fun _ y ↦ F₀ y) Set.univ (fun t ↦ r₀ + t • v₀) a b := by
  have hd : ∀ t : ℝ, deriv (fun s ↦ r₀ + s • v₀) t = v₀ := fun t ↦ by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v₀).const_add r₀).deriv
  refine ⟨contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const),
    fun t _ ↦ ⟨trivial, by rw [hd t]; exact hv₀⟩, fun t _ ↦ ?_⟩
  rw [funext hd, deriv_const, sprayCoeff_const_eq_zero, smul_zero, add_zero]

/-- The Finsler length of an affine line `t ↦ r₀ + t • v₀` under a position-independent functional
`(x, y) ↦ F₀ y` on `[a, b]` equals `(b - a) * F₀ v₀`. -/
theorem finslerLength_affine_line (F₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (r₀ v₀ : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    finslerLength (fun _ y ↦ F₀ y) (fun t ↦ r₀ + t • v₀) a b = (b - a) * F₀ v₀ := by
  have hd : ∀ t : ℝ, deriv (fun s ↦ r₀ + s • v₀) t = v₀ := fun t ↦ by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v₀).const_add r₀).deriv
  rw [finslerLength_def, funext fun t ↦ congrArg F₀ (hd t), intervalIntegral.integral_const,
    smul_eq_mul]

/-- **Global Straight-Line Length Minimization in Minkowski Geometry.**
For any Minkowski norm `F₀` on `ℝⁿ`, `a ≤ b`, and any `C¹` curve `γ` on `[a, b]` from `r₀` to
`r₀ + (b - a) • v₀`, the affine segment `t ↦ r₀ + t • v₀` minimizes `finslerLength`. -/
theorem finslerLength_affine_line_le {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF₀ : FinslerGeometry.IsMinkowskiNorm F₀) {a b : ℝ} (hab : a ≤ b)
    (r₀ v₀ : EuclideanSpace ℝ (Fin n)) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hγa : γ a = r₀) (hγb : γ b = r₀ + (b - a) • v₀) :
    finslerLength (fun _ y ↦ F₀ y) (fun t ↦ r₀ + t • v₀) a b ≤
      finslerLength (fun _ y ↦ F₀ y) γ a b := by
  rw [finslerLength_affine_line]
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [sub_self, zero_mul, finslerLength_same]
  · let w : ℝ → EuclideanSpace ℝ (Fin n) := derivWithin γ (Set.Icc a b)
    have hw_cont : ContinuousOn w (Set.Icc a b) :=
      hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab_lt) le_rfl
    have hw_eq_Ioo : ∀ t ∈ Set.Ioo a b, deriv γ t = w t := fun t ht ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    have hγ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (w t) t := fun t ht ↦ by
      rw [← hw_eq_Ioo t ht]
      exact ((hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
    have hlen_eq : finslerLength (fun _ y ↦ F₀ y) γ a b = ∫ t in a..b, F₀ (w t) := by
      rw [finslerLength_def]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).mem_iff] with t ht ht_uIoc
      rw [uIoc_of_le hab] at ht_uIoc; rw [hw_eq_Ioo t (ht.mpr ht_uIoc)]
    rw [hlen_eq]
    have hint_F₀ : IntervalIntegrable (fun t ↦ F₀ (w t)) volume a b :=
      (uIcc_of_le hab ▸ (hF₀.continuous.comp_continuousOn hw_cont)).intervalIntegrable
    by_cases hv₀ : v₀ = 0
    · subst hv₀; rw [hF₀.map_zero, mul_zero]
      exact intervalIntegral.integral_nonneg hab fun t _ ↦ hF₀.nonneg (w t)
    · have hFv₀ : 0 < F₀ v₀ := hF₀.pos_of_ne_zero hv₀
      let ξ : EuclideanSpace ℝ (Fin n) := (F₀ v₀)⁻¹ • FinslerGeometry.legendreMap F₀ v₀
      have hξ_self : ⟪ξ, v₀⟫ = F₀ v₀ := by
        rw [real_inner_smul_left, hF₀.inner_legendreMap_self hv₀, sq,
          inv_mul_cancel_left₀ hFv₀.ne']
      have hξ_le : ∀ u, ⟪ξ, u⟫ ≤ F₀ u := fun u ↦ by
        rw [real_inner_smul_left]
        exact (mul_le_mul_of_nonneg_left (hF₀.inner_legendreMap_le hv₀ u)
          (inv_nonneg.mpr hFv₀.le)).trans_eq (inv_mul_cancel_left₀ hFv₀.ne' _)
      have hint_ξ : IntervalIntegrable (fun t ↦ ⟪ξ, w t⟫) volume a b :=
        (uIcc_of_le hab ▸ ((innerSL ℝ ξ).continuous.comp_continuousOn hw_cont)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        ((innerSL ℝ ξ).continuous.comp_continuousOn hγ.continuousOn)
        (fun t ht ↦ (innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)) hint_ξ
      have hsub_val : ⟪ξ, γ b⟫ - ⟪ξ, γ a⟫ = (b - a) * F₀ v₀ := by
        rw [hγb, hγa, inner_add_right, real_inner_smul_right, hξ_self, add_sub_cancel_left]
      exact (hsub_val.symm.trans hftc.symm).trans_le
        (intervalIntegral.integral_mono_on hab hint_ξ hint_F₀ fun t _ ↦ hξ_le (w t))

end MinkowskiGeodesics

/-! ### 4. Control Hamiltonian and Legendre–Euler–Lagrange Bridge -/

section ControlHamiltonianAndLegendre

/-- Pontryagin control Hamiltonian `H(r, p, λ, δ) = ⟪p, f(r, δ)⟫ - λ * C(r, δ)`. -/
def controlHamiltonian {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (lam : ℝ) (r p : E) (δ : U) : ℝ :=
  inner ℝ p (f (r, δ)) - lam * C (r, δ)

/-- Definitional formula for `controlHamiltonian`. -/
theorem controlHamiltonian_def {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (lam : ℝ) (r p : E) (δ : U) :
    controlHamiltonian f C lam r p δ = inner ℝ p (f (r, δ)) - lam * C (r, δ) := rfl

@[simp, grind =]
theorem controlHamiltonian_apply {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (lam : ℝ) (r p : E) (δ : U) :
    controlHamiltonian f C lam r p δ = inner ℝ p (f (r, δ)) - lam * C (r, δ) := rfl

/-- Normal-case (`λ = 1`) control Hamiltonian `H(r, p, δ) = ⟪p, f(r, δ)⟫ - C(r, δ)`. -/
def normalControlHamiltonian {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (r p : E) (δ : U) : ℝ :=
  controlHamiltonian f C 1 r p δ

/-- Definitional formula for `normalControlHamiltonian`. -/
theorem normalControlHamiltonian_def {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (r p : E) (δ : U) :
    normalControlHamiltonian f C r p δ = controlHamiltonian f C 1 r p δ := rfl

@[simp, grind =]
theorem normalControlHamiltonian_apply {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (r p : E) (δ : U) :
    normalControlHamiltonian f C r p δ = inner ℝ p (f (r, δ)) - C (r, δ) := by
  simp [normalControlHamiltonian_def]

/-- Maximized normal control Hamiltonian `Ĥ(r, p) = sup_{δ : U} H(r, p, δ)`. -/
noncomputable def maxNormalHamiltonian {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (r p : E) : ℝ :=
  sSup (Set.range fun δ : U ↦ normalControlHamiltonian f C r p δ)

/-- Definitional formula for `maxNormalHamiltonian`. -/
theorem maxNormalHamiltonian_def {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (r p : E) :
    maxNormalHamiltonian f C r p =
      sSup (Set.range fun δ : U ↦ normalControlHamiltonian f C r p δ) := rfl

@[simp, grind =]
theorem maxNormalHamiltonian_apply {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (C : E × U → ℝ) (r p : E) :
    maxNormalHamiltonian f C r p =
      sSup (Set.range fun δ : U ↦ inner ℝ p (f (r, δ)) - C (r, δ)) := by
  simp [maxNormalHamiltonian_def]

/-- Partial state gradient of `controlHamiltonian`:
`∇_r H(r, p, λ, δ) = (D_r f(r, δ))* p - λ • ∇_r C(r, δ)`. -/
theorem gradient_controlHamiltonian_state {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E × U → E} {C : E × U → ℝ}
    (lam : ℝ) (r p : E) (δ : U) (hf : DifferentiableAt ℝ (fun y ↦ f (y, δ)) r)
    (hC : DifferentiableAt ℝ (fun y ↦ C (y, δ)) r) :
    gradient (fun y ↦ controlHamiltonian f C lam y p δ) r =
      (fderiv ℝ (fun y ↦ f (y, δ)) r).adjoint p - lam • gradient (fun y ↦ C (y, δ)) r := by
  have hfd : HasFDerivAt (fun y ↦ controlHamiltonian f C lam y p δ)
      ((innerSL ℝ p).comp (fderiv ℝ (fun y ↦ f (y, δ)) r) -
        lam • fderiv ℝ (fun y ↦ C (y, δ)) r) r :=
    ((innerSL ℝ p).hasFDerivAt.comp r hf.hasFDerivAt).sub (hC.hasFDerivAt.const_smul lam)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, sub_apply,
    ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, gradient,
    InnerProductSpace.toDual_symm_apply]

/-- Inner-product Legendre Hamiltonian `Ĥ(r, p) = ⟪p, w(r, p)⟫ - L(r, w(r, p))` associated to a
Lagrangian `L : E × E → ℝ` and velocity-recovery map `w : E × E → E`. -/
def innerLegendreHamiltonian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E × E → ℝ) (w : E × E → E) (rp : E × E) : ℝ :=
  inner ℝ rp.2 (w rp) - L (rp.1, w rp)

/-- Definitional formula for `innerLegendreHamiltonian`. -/
theorem innerLegendreHamiltonian_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E × E → ℝ) (w : E × E → E) (rp : E × E) :
    innerLegendreHamiltonian L w rp = inner ℝ rp.2 (w rp) - L (rp.1, w rp) := rfl

@[simp, grind =]
theorem innerLegendreHamiltonian_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E × E → ℝ) (w : E × E → E) (r p : E) :
    innerLegendreHamiltonian L w (r, p) = inner ℝ p (w (r, p)) - L (r, w (r, p)) := rfl

/-- Riesz identification between `innerLegendreHamiltonian` on `E × E` and
`TauCeti.legendreHamiltonian` on `E × StrongDual ℝ E`. -/
theorem innerLegendreHamiltonian_eq_legendreHamiltonian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E × E → ℝ) (w : E × E → E) (r p : E) :
    innerLegendreHamiltonian L w (r, p) =
      TauCeti.legendreHamiltonian L
        (fun z ↦ w (z.1, (InnerProductSpace.toDual ℝ E).symm z.2)) (r, innerSL ℝ p) := by
  rw [TauCeti.legendreHamiltonian_apply]; dsimp only
  change innerLegendreHamiltonian L w (r, p) =
    (innerSL ℝ p) (w (r, (InnerProductSpace.toDual ℝ E).symm ((InnerProductSpace.toDual ℝ E) p))) -
      L (r, w (r, (InnerProductSpace.toDual ℝ E).symm ((InnerProductSpace.toDual ℝ E) p)))
  rw [(InnerProductSpace.toDual ℝ E).symm_apply_apply p, innerLegendreHamiltonian_apply,
    innerSL_apply_apply]

/-- For a Finsler metric `F` at a point `r` where `F r` is a Minkowski norm, the Legendre
Hamiltonian of `finslerEnergyLagrangian F` under `legendreInv (F r)` equals `(1 / 2) * F*(r, p)²`.
-/
theorem innerLegendreHamiltonian_finslerEnergy {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hFr : FinslerGeometry.IsMinkowskiNorm (F r))
    (p : EuclideanSpace ℝ (Fin n)) :
    innerLegendreHamiltonian (finslerEnergyLagrangian F)
        (fun rp ↦ FinslerGeometry.legendreInv (F rp.1) rp.2) (r, p) =
      FinslerGeometry.halfSq (FinslerGeometry.dualNorm (F r)) p := by
  rw [innerLegendreHamiltonian_apply, finslerEnergyLagrangian_apply,
    hFr.inner_legendreInv_self p, FinslerGeometry.halfSq_apply, FinslerGeometry.halfSq_apply,
    hFr.apply_legendreInv_eq_dualNorm p]
  ring

/-- **Legendre Partial-Derivative Identities.**
If `w` solves `∂_v L(r, w(r, p)) = ⟪p, ·⟫` at `(r, p)`, then
`D(innerLegendreHamiltonian L w)(r, p)(δr, δp) = -∂_r L(r, w(r, p))(δr) + ⟪w(r, p), δp⟫`. -/
theorem hasFDerivAt_innerLegendreHamiltonian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : E × E → ℝ} {w : E × E → E} {r p : E}
    (hw : DifferentiableAt ℝ w (r, p)) (hL : DifferentiableAt ℝ L (r, w (r, p)))
    (hp : fderiv ℝ (fun v ↦ L (r, v)) (w (r, p)) = innerSL ℝ p) :
    HasFDerivAt (innerLegendreHamiltonian L w)
      ((-fderiv ℝ (fun q ↦ L (q, w (r, p))) r).comp (.fst ℝ E E) +
        (innerSL ℝ (w (r, p))).comp (.snd ℝ E E)) (r, p) := by
  have h1 := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.inner ℝ hw.hasFDerivAt
  have h2 := hL.hasFDerivAt.comp (r, p)
    ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk hw.hasFDerivAt)
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨δr, δp⟩ ↦ ?_)
  have hL_split : fderiv ℝ L (r, w (r, p)) (δr, fderiv ℝ w (r, p) (δr, δp)) =
      fderiv ℝ (fun q ↦ L (q, w (r, p))) r δr +
        fderiv ℝ (fun v ↦ L (r, v)) (w (r, p)) (fderiv ℝ w (r, p) (δr, δp)) := by
    have hpair : (δr, fderiv ℝ w (r, p) (δr, δp)) =
        ContinuousLinearMap.inl ℝ E E δr +
          ContinuousLinearMap.inr ℝ E E (fderiv ℝ w (r, p) (δr, δp)) := Prod.ext (by simp) (by simp)
    rw [hpair, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← (hasFDerivAt_pair_left hL).fderiv, ← (hasFDerivAt_pair_right hL).fderiv]
  simp only [sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    innerSL_apply_apply]
  change inner ℝ p (fderiv ℝ w (r, p) (δr, δp)) + inner ℝ δp (w (r, p)) -
      fderiv ℝ L (r, w (r, p)) (δr, fderiv ℝ w (r, p) (δr, δp)) =
    -fderiv ℝ (fun q ↦ L (q, w (r, p))) r δr + inner ℝ (w (r, p)) δp
  rw [hL_split, hp, innerSL_apply_apply, real_inner_comm δp (w (r, p))]
  ring

/-- **Legendre–Hamilton–Euler–Lagrange Bridge.**
If `(r, p)` in a complete real inner product space satisfies the Legendre relation
`∂_v L(r(s), w(r(s), p(s))) = ⟪p(s), ·⟫` and Hamilton's first equation
`r'(s) = ∇_p Ĥ(r(s), p(s))` near `t`, together with Hamilton's second equation
`p'(t) = -∇_r Ĥ(r(t), p(t))` at `t`, then `r'(t) = w(r(t), p(t))` and `r` satisfies the
Euler–Lagrange equation `d/ds|_{s=t} ∂_v L(r(s), r'(s)) = ∂_r L(r(t), r'(t))`. -/
theorem eulerLagrange_of_hamiltonEquations {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E × E → ℝ} {w : E × E → E}
    {r p : ℝ → E} {t : ℝ}
    (h_near : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ w (r s, p s) ∧
      DifferentiableAt ℝ L (r s, w (r s, p s)) ∧
      fderiv ℝ (fun v ↦ L (r s, v)) (w (r s, p s)) = innerSL ℝ (p s) ∧
      HasDerivAt r (gradient (fun ξ ↦ innerLegendreHamiltonian L w (r s, ξ)) (p s)) s)
    (hp' : HasDerivAt p (-gradient (fun q ↦ innerLegendreHamiltonian L w (q, p t)) (r t)) t) :
    HasDerivAt r (w (r t, p t)) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun v ↦ L (r s, v)) (deriv r s))
        (fderiv ℝ (fun q ↦ L (q, deriv r t)) (r t)) t := by
  have hgrad_p : ∀ {q ξ : E}, DifferentiableAt ℝ w (q, ξ) → DifferentiableAt ℝ L (q, w (q, ξ)) →
      fderiv ℝ (fun v ↦ L (q, v)) (w (q, ξ)) = innerSL ℝ ξ →
      gradient (fun η ↦ innerLegendreHamiltonian L w (q, η)) ξ = w (q, ξ) :=
    fun {q ξ} hw hL hp ↦ by
      have hp_pair : HasFDerivAt (fun η ↦ (q, η)) ((0 : E →L[ℝ] E).prod (.id ℝ E)) ξ :=
        (hasFDerivAt_const q ξ).prodMk (hasFDerivAt_id ξ)
      have hfd : HasFDerivAt (fun η ↦ innerLegendreHamiltonian L w (q, η)) _ ξ :=
        (hasFDerivAt_innerLegendreHamiltonian hw hL hp).comp ξ hp_pair
      refine ext_inner_right ℝ fun u ↦ ?_
      rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]; simp [innerSL_apply_apply]
  have hvel_ev : ∀ᶠ s in 𝓝 t, HasDerivAt r (w (r s, p s)) s :=
    h_near.mono fun s ⟨hw, hL, hp, hr'⟩ ↦ by rwa [hgrad_p hw hL hp] at hr'
  have hr_t : HasDerivAt r (w (r t, p t)) t := hvel_ev.self_of_nhds
  obtain ⟨hw_t, hL_t, hp_t, _⟩ := h_near.self_of_nhds
  have hgrad_r : -gradient (fun q ↦ innerLegendreHamiltonian L w (q, p t)) (r t) =
      gradient (fun q ↦ L (q, deriv r t)) (r t) := by
    have hq_pair : HasFDerivAt (fun q ↦ (q, p t)) ((ContinuousLinearMap.id ℝ E).prod 0) (r t) :=
      (hasFDerivAt_id (r t)).prodMk (hasFDerivAt_const (p t) (r t))
    have hfd := (hasFDerivAt_innerLegendreHamiltonian hw_t hL_t hp_t).comp (r t) hq_pair
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_neg_left, gradient, gradient, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply,
      show (fun q ↦ innerLegendreHamiltonian L w (q, p t)) =
        innerLegendreHamiltonian L w ∘ fun q ↦ (q, p t) from rfl,
      hfd.fderiv, hr_t.deriv]; simp
  have hmom_ev : (fun s ↦ fderiv ℝ (fun v ↦ L (r s, v)) (deriv r s)) =ᶠ[𝓝 t]
      fun s ↦ innerSL ℝ (p s) := by
    filter_upwards [h_near, hvel_ev] with s ⟨_, _, hp_s, _⟩ hvs; rw [hvs.deriv, hp_s]
  have hp_dual : HasDerivAt (fun s ↦ innerSL ℝ (p s))
      (fderiv ℝ (fun q ↦ L (q, deriv r t)) (r t)) t :=
    (((InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap).hasFDerivAt
      |>.comp_hasDerivAt t hp').congr_deriv (by
        change innerSL ℝ (-gradient (fun q ↦ innerLegendreHamiltonian L w (q, p t)) (r t)) = _
        rw [hgrad_r]; ext u
        rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply])
  exact ⟨hr_t, hp_dual.congr_of_eventuallyEq hmom_ev⟩

end ControlHamiltonianAndLegendre

/-! ### 5. Free-Horizon Autonomous Lagrange Pontryagin Maximum Principle -/

section FreeHorizonLagrangePMP

section AugmentedStateHelpers

private abbrev AugState (E : Type*) := WithLp 2 (E × ℝ)

private noncomputable def augEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × ℝ) ≃L[ℝ] AugState E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm

private noncomputable def augFst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    AugState E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp ((augEquiv E).symm : AugState E →L[ℝ] E × ℝ)

private noncomputable def augSnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    AugState E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp ((augEquiv E).symm : AugState E →L[ℝ] E × ℝ)

private noncomputable def augInl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] AugState E :=
  ((augEquiv E) : (E × ℝ) →L[ℝ] AugState E).comp (.inl ℝ E ℝ)

private noncomputable def augInr (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℝ →L[ℝ] AugState E :=
  ((augEquiv E) : (E × ℝ) →L[ℝ] AugState E).comp (.inr ℝ E ℝ)

variable {E U : Type*}

private def augField (f : E × U → E) (C : E × U → ℝ) (zu : AugState E × U) : AugState E :=
  WithLp.toLp 2 (f ((WithLp.ofLp zu.1).1, zu.2), C ((WithLp.ofLp zu.1).1, zu.2))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma augField_eq_add (f : E × U → E) (C : E × U → ℝ) (z : AugState E) (u : U) :
    augField f C (z, u) = augInl E (f (augFst E z, u)) + augInr E (C (augFst E z, u)) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
  ext <;> simp [augField, augInl, augInr, augFst, augEquiv]

private lemma norm_augFst_le (z : AugState E) : ‖augFst E z‖ ≤ ‖z‖ := by
  have hsq : ‖augFst E z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp z).1‖ ^ 2 ≤ ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2
    linarith [sq_nonneg ‖(WithLp.ofLp z).2‖]
  nlinarith [norm_nonneg (augFst E z), norm_nonneg z]

private lemma norm_augInl_apply (x : E) : ‖augInl E x‖ = ‖x‖ := by
  have hsq : ‖augInl E x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖x‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = ‖x‖ ^ 2; simp
  nlinarith [norm_nonneg (augInl E x), norm_nonneg x]

private lemma norm_augInr_apply (r : ℝ) : ‖augInr E r‖ = |r| := by
  have hsq : ‖augInr E r‖ ^ 2 = |r| ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖(0 : E)‖ ^ 2 + ‖r‖ ^ 2 = |r| ^ 2
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (augInr E r), abs_nonneg r]

variable [TopologicalSpace U]

private lemma hasFDerivAt_augField {f : E × U → E} {C : E × U → ℝ} {M_f L_f : ℝ}
    (hf : Dynamics.IsRegularControlField f M_f L_f)
    (hC_diff : ∀ u, ContDiff ℝ 1 (fun x ↦ C (x, u))) (z : AugState E) (u : U) :
    HasFDerivAt (fun w ↦ augField f C (w, u))
      ((augInl E).comp ((fderiv ℝ (fun x ↦ f (x, u)) (augFst E z)).comp (augFst E)) +
        (augInr E).comp ((fderiv ℝ (fun x ↦ C (x, u)) (augFst E z)).comp (augFst E))) z := by
  simp_rw [augField_eq_add]
  exact ((augInl E).hasFDerivAt.comp z
    ((hf.differentiable_state u (augFst E z)).hasFDerivAt.comp z (augFst E).hasFDerivAt)).add
    ((augInr E).hasFDerivAt.comp z
      ((((hC_diff u).differentiable one_ne_zero (augFst E z)).hasFDerivAt).comp z
        (augFst E).hasFDerivAt))

private lemma isRegularControlField_augField {f : E × U → E} {C : E × U → ℝ}
    {M_f L_f M_C L_C : ℝ} (hf : Dynamics.IsRegularControlField f M_f L_f) (u₀ : U)
    (hC_cont : Continuous C) (hC_diff : ∀ u, ContDiff ℝ 1 (fun x ↦ C (x, u)))
    (hC_fderiv_cont : Continuous (fun q : E × U ↦ fderiv ℝ (fun x ↦ C (x, q.2)) q.1))
    (hC_bd : ∀ x u, |C (x, u)| ≤ M_C)
    (hC_lip : ∀ x u, ‖fderiv ℝ (fun y ↦ C (y, u)) x‖ ≤ L_C) :
    Dynamics.IsRegularControlField (augField f C) (M_f + M_C) (L_f + L_C) := by
  have hMC_nn : 0 ≤ M_C := (abs_nonneg (C (0, u₀))).trans (hC_bd 0 u₀)
  have hLC_nn : 0 ≤ L_C := (norm_nonneg _).trans (hC_lip 0 u₀)
  have hfderiv_eq : ∀ (z : AugState E) (u : U), fderiv ℝ (fun w ↦ augField f C (w, u)) z =
      (augInl E).comp ((fderiv ℝ (fun x ↦ f (x, u)) (augFst E z)).comp (augFst E)) +
        (augInr E).comp ((fderiv ℝ (fun x ↦ C (x, u)) (augFst E z)).comp (augFst E)) :=
    fun z u ↦ (hasFDerivAt_augField hf hC_diff z u).fderiv
  have hpair : Continuous (fun zu : AugState E × U ↦ (augFst E zu.1, zu.2)) :=
    ((augFst E).continuous.comp continuous_fst).prodMk continuous_snd
  rw [Dynamics.isRegularControlField_iff]
  refine ⟨add_nonneg hf.nonneg_bound hMC_nn, add_nonneg hf.nonneg_lip hLC_nn,
    (augEquiv E).continuous.comp ((hf.continuous.comp hpair).prodMk (hC_cont.comp hpair)),
    fun u ↦ (augEquiv E).contDiff.comp (((hf.contDiff_state u).comp (augFst E).contDiff).prodMk
      ((hC_diff u).comp (augFst E).contDiff)), ?_, ?_, ?_⟩
  · rw [show (fun p : AugState E × U ↦ fderiv ℝ (fun w ↦ augField f C (w, p.2)) p.1) = _ from
      funext fun p ↦ hfderiv_eq p.1 p.2]
    let cE1 := (ContinuousLinearMap.compL ℝ (AugState E) E E).flip (augFst E)
    let cE2 := ContinuousLinearMap.compL ℝ (AugState E) E (AugState E) (augInl E)
    let cR1 := (ContinuousLinearMap.compL ℝ (AugState E) E ℝ).flip (augFst E)
    let cR2 := ContinuousLinearMap.compL ℝ (AugState E) ℝ (AugState E) (augInr E)
    exact (cE2.continuous.comp (cE1.continuous.comp (hf.continuous_fderiv.comp hpair))).add
      (cR2.continuous.comp (cR1.continuous.comp (hC_fderiv_cont.comp hpair)))
  · intro z u
    rw [augField_eq_add]
    calc ‖augInl E (f (augFst E z, u)) + augInr E (C (augFst E z, u))‖
      _ ≤ ‖augInl E (f (augFst E z, u))‖ + ‖augInr E (C (augFst E z, u))‖ := norm_add_le _ _
      _ = ‖f (augFst E z, u)‖ + |C (augFst E z, u)| := by
          rw [norm_augInl_apply, norm_augInr_apply]
      _ ≤ M_f + M_C := add_le_add (hf.norm_le _ u) (hC_bd _ u)
  · intro z u
    rw [hfderiv_eq z u]
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hf.nonneg_lip hLC_nn) fun w ↦ ?_
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h1 : ‖fderiv ℝ (fun x ↦ f (x, u)) (augFst E z) (augFst E w)‖ ≤ L_f * ‖w‖ :=
      ((fderiv ℝ (fun x ↦ f (x, u)) (augFst E z)).le_opNorm (augFst E w)).trans
        ((mul_le_mul_of_nonneg_right (hf.norm_fderiv_le _ u) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (norm_augFst_le w) hf.nonneg_lip))
    have h2 : |fderiv ℝ (fun x ↦ C (x, u)) (augFst E z) (augFst E w)| ≤ L_C * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (fun x ↦ C (x, u)) (augFst E z)).le_opNorm (augFst E w)).trans
        ((mul_le_mul_of_nonneg_right (hC_lip _ u) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (norm_augFst_le w) hLC_nn))
    calc ‖augInl E (fderiv ℝ (fun x ↦ f (x, u)) (augFst E z) (augFst E w)) +
            augInr E (fderiv ℝ (fun x ↦ C (x, u)) (augFst E z) (augFst E w))‖
      _ ≤ ‖fderiv ℝ (fun x ↦ f (x, u)) (augFst E z) (augFst E w)‖ +
            |fderiv ℝ (fun x ↦ C (x, u)) (augFst E z) (augFst E w)| := by
          simpa only [norm_augInl_apply, norm_augInr_apply] using norm_add_le
            (augInl E (fderiv ℝ (fun x ↦ f (x, u)) (augFst E z) (augFst E w)))
            (augInr E (fderiv ℝ (fun x ↦ C (x, u)) (augFst E z) (augFst E w)))
      _ ≤ (L_f + L_C) * ‖w‖ := by linarith

private lemma adjoint_fderiv_augField [CompleteSpace E] {f : E × U → E} {C : E × U → ℝ}
    {M_f L_f : ℝ} (hf : Dynamics.IsRegularControlField f M_f L_f)
    (hC_diff : ∀ u, ContDiff ℝ 1 (fun x ↦ C (x, u))) (z P : AugState E) (u : U) :
    (fderiv ℝ (fun w ↦ augField f C (w, u)) z).adjoint P =
      WithLp.toLp 2 ((fderiv ℝ (fun x ↦ f (x, u)) (augFst E z)).adjoint (augFst E P) +
        (augSnd E P) • gradient (fun x ↦ C (x, u)) (augFst E z), 0) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_augField hf hC_diff z u).fderiv,
    add_apply, WithLp.prod_inner_apply]
  change inner ℝ P (WithLp.toLp 2 (fderiv ℝ (fun x ↦ f (x, u)) (augFst E z) (augFst E w), 0) +
      WithLp.toLp 2 (0, fderiv ℝ (fun x ↦ C (x, u)) (augFst E z) (augFst E w))) =
    inner ℝ ((fderiv ℝ (fun x ↦ f (x, u)) (augFst E z)).adjoint (augFst E P) +
      (augSnd E P) • gradient (fun x ↦ C (x, u)) (augFst E z)) (augFst E w) +
      inner ℝ (0 : ℝ) (augSnd E w)
  rw [inner_add_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change (inner ℝ (augFst E P) (fderiv ℝ (fun x ↦ f (x, u)) (augFst E z) (augFst E w)) +
      inner ℝ (augSnd E P) (0 : ℝ)) +
      (inner ℝ (augFst E P) (0 : E) +
        inner ℝ (augSnd E P) (fderiv ℝ (fun x ↦ C (x, u)) (augFst E z) (augFst E w))) = _
  rw [inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    gradient, InnerProductSpace.toDual_symm_apply, inner_zero_right, inner_zero_right,
    inner_zero_left, real_inner_eq_re_inner]
  simp [mul_comm]

private lemma controlTraj_augField_eq [CompleteSpace E] {f : E × U → E} {C : E × U → ℝ}
    {M_f L_f M_C L_C S : ℝ} (hS : 0 ≤ S) (hf : Dynamics.IsRegularControlField f M_f L_f)
    (hf_aug : Dynamics.IsRegularControlField (augField f C) (M_f + M_C) (L_f + L_C))
    (hC_cont : Continuous C) (hC_bd : ∀ x u, |C (x, u)| ≤ M_C)
    (x₀ : E) (u : Dynamics.EkelandControl 0 S U) :
    ∀ t ∈ Set.Icc 0 S,
      Dynamics.controlTraj hf_aug hS (WithLp.toLp 2 (x₀, 0)) u t =
        WithLp.toLp 2 (Dynamics.controlTraj hf hS x₀ u t,
          ∫ s in (0 : ℝ)..t, C (Dynamics.controlTraj hf hS x₀ u s, u.rep s)) := by
  let x := Dynamics.controlTraj hf hS x₀ u
  have hx_cont : ContinuousOn x (Set.Icc 0 S) := Dynamics.continuousOn_controlTraj hf hS x₀ u
  have hC_int : IntegrableOn (fun s ↦ C (x s, u.rep s)) (Set.Icc 0 S) := by
    refine (integrableOn_const (C := M_C) (hs := measure_Icc_lt_top.ne)).mono'
      (hC_cont.comp_aestronglyMeasurable
        ((hx_cont.aestronglyMeasurable measurableSet_Icc).prodMk u.aestronglyMeasurable_rep)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    rw [Real.norm_eq_abs]; exact hC_bd (x s) (u.rep s)
  have hf_int : IntegrableOn (fun s ↦ f (x s, u.rep s)) (Set.Icc 0 S) :=
    (hf.isCaratheodoryLipschitzOn_control hS u.aestronglyMeasurable_rep).integrableOn_comp hx_cont
  let z : ℝ → AugState E := fun t ↦ WithLp.toLp 2 (x t, ∫ s in (0 : ℝ)..t, C (x s, u.rep s))
  have hy_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, C (x s, u.rep s)) (Set.Icc 0 S) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hS ▸ hC_int)
    rwa [uIcc_of_le hS] at h
  have hz_cont : ContinuousOn z (Set.Icc 0 S) :=
    (augEquiv E).continuous.comp_continuousOn (hx_cont.prodMk hy_cont)
  have hz_sol : ∀ t ∈ Set.Icc 0 S,
      z t = WithLp.toLp 2 (x₀, 0) + ∫ s in (0 : ℝ)..t, augField f C (z s, u.rep s) := by
    intro t ht
    have hfi : IntervalIntegrable (fun s ↦ f (x s, u.rep s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hf_int.mono_set (Icc_subset_Icc_right ht.2))
    have hCi : IntervalIntegrable (fun s ↦ C (x s, u.rep s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hC_int.mono_set (Icc_subset_Icc_right ht.2))
    have hfi_inl : IntervalIntegrable (fun s ↦ augInl E (f (x s, u.rep s))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((augInl E).integrable_comp (hf_int.mono_set (Icc_subset_Icc_right ht.2)))
    have hCi_inr : IntervalIntegrable (fun s ↦ augInr E (C (x s, u.rep s))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((augInr E).integrable_comp (hC_int.mono_set (Icc_subset_Icc_right ht.2)))
    have hint_eq : (∫ s in (0 : ℝ)..t, augField f C (z s, u.rep s)) =
        augInl E (∫ s in (0 : ℝ)..t, f (x s, u.rep s)) +
          augInr E (∫ s in (0 : ℝ)..t, C (x s, u.rep s)) := by
      simp_rw [augField_eq_add]
      change (∫ s in (0 : ℝ)..t, augInl E (f (x s, u.rep s)) + augInr E (C (x s, u.rep s))) = _
      rw [intervalIntegral.integral_add hfi_inl hCi_inr,
        (augInl E).intervalIntegral_comp_comm hfi, (augInr E).intervalIntegral_comp_comm hCi]
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
    rw [hint_eq]
    ext
    · simpa [x, z, augInl, augInr, augEquiv] using
        Dynamics.controlTraj_eq_add_intervalIntegral hf hS x₀ u t ht
    · simp [z, augInl, augInr, augEquiv]
  exact fun t ht ↦
    (Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_aug hS hz_cont hz_sol ht).symm

end AugmentedStateHelpers

/-- **Free-Horizon Autonomous Lagrange Pontryagin Maximum Principle.**
For a regular autonomous $C^1$ controlled vector field `f : E × U → E` on a compact
pseudometrizable control space `U` and a continuous running cost `C : E × U → ℝ` that is $C^1$ in
state with jointly continuous bounded state derivative, if `(t_f, u_bar)` (`0 < t_f`) transfers
`x_i` to `x_f` and minimizes `∫ t in 0..S, C (x t, u.rep t)` over all `0 < S` and admissible
controls `u` transferring `x_i` to `x_f`, then there exist a multiplier `lam ≥ 0` and an absolutely
continuous costate `p : ℝ → E` on `[0, t_f]` satisfying nontriviality `lam + ‖p t_f‖ ≠ 0`, the
backward integral and a.e. differential adjoint equations, a.e. vanishing Hamiltonian along `u_bar`,
everywhere nonpositive Hamiltonian on `[0, t_f] × U`, and pointwise attainment of zero maximum on
`[0, t_f]`. -/
theorem pontryagin_freeHorizon_lagrange {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U] [PseudoMetrizableSpace U] [CompactSpace U]
    {f : E × U → E} {C : E × U → ℝ} {M_f L_f M_C L_C t_f : ℝ}
    (ht_f : 0 < t_f) (hf : Dynamics.IsRegularControlField f M_f L_f)
    (hC_cont : Continuous C) (hC_diff : ∀ u, ContDiff ℝ 1 (fun x ↦ C (x, u)))
    (hC_fderiv_cont : Continuous (fun q : E × U ↦ fderiv ℝ (fun x ↦ C (x, q.2)) q.1))
    (hC_bd : ∀ x u, |C (x, u)| ≤ M_C)
    (hC_lip : ∀ x u, ‖fderiv ℝ (fun y ↦ C (y, u)) x‖ ≤ L_C)
    (x_i x_f : E) (u_bar : Dynamics.EkelandControl 0 t_f U)
    (hx_f : Dynamics.controlTraj hf ht_f.le x_i u_bar t_f = x_f)
    (h_opt : ∀ (S : ℝ) (hS : 0 < S) (u : Dynamics.EkelandControl 0 S U),
      Dynamics.controlTraj hf hS.le x_i u S = x_f →
        (∫ t in (0 : ℝ)..t_f,
          C (Dynamics.controlTraj hf ht_f.le x_i u_bar t, u_bar.rep t)) ≤
        ∫ t in (0 : ℝ)..S,
          C (Dynamics.controlTraj hf hS.le x_i u t, u.rep t)) :
    let x_bar := Dynamics.controlTraj hf ht_f.le x_i u_bar
    ∃ (lam : ℝ) (p : ℝ → E),
      0 ≤ lam ∧ lam + ‖p t_f‖ ≠ 0 ∧ AbsolutelyContinuousOnInterval p 0 t_f ∧
      (∀ t ∈ Set.Icc 0 t_f,
        p t = p t_f + ∫ s in t..t_f,
          gradient (fun r ↦ controlHamiltonian f C lam r (p s) (u_bar.rep s)) (x_bar s)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 t_f),
        HasDerivAt p
          (-gradient (fun r ↦ controlHamiltonian f C lam r (p t) (u_bar.rep t)) (x_bar t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 t_f),
        controlHamiltonian f C lam (x_bar t) (p t) (u_bar.rep t) = 0) ∧
      (∀ t ∈ Set.Icc 0 t_f, ∀ δ : U, controlHamiltonian f C lam (x_bar t) (p t) δ ≤ 0) ∧
      (∀ t ∈ Set.Icc 0 t_f, ∃ δ : U, controlHamiltonian f C lam (x_bar t) (p t) δ = 0) := by
  intro x_bar
  have : FiniteDimensional ℝ (AugState E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toLinearEquiv.finiteDimensional
  have hf_aug := isRegularControlField_augField hf (u_bar.rep 0) hC_cont hC_diff
    hC_fderiv_cont hC_bd hC_lip
  let z₀ : AugState E := WithLp.toLp 2 (x_i, 0)
  let φ : AugState E → ℝ := augSnd E
  have hgrad_φ : ∀ z : AugState E, gradient φ z = WithLp.toLp 2 (0, 1) := fun z ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, (augSnd E).fderiv, WithLp.prod_inner_apply]
    change augSnd E w = inner ℝ (0 : E) (augFst E w) + inner ℝ (1 : ℝ) (augSnd E w); simp
  let S₂ : Set (AugState E) := WithLp.ofLp ⁻¹' (({x_f} : Set E) ×ˢ (Set.univ : Set ℝ))
  let K : Set (WithLp 2 (AugState E × AugState E)) := WithLp.ofLp ⁻¹' (({z₀} : Set _) ×ˢ S₂)
  have hS₂_closed : IsClosed S₂ :=
    (isClosed_singleton.prod isClosed_univ).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).continuous
  have hK_closed : IsClosed K :=
    (isClosed_singleton.prod hS₂_closed).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ (AugState E) (AugState E)).continuous
  have hz_bar := controlTraj_augField_eq ht_f.le hf hf_aug hC_cont hC_bd x_i u_bar
  have h_feas : WithLp.toLp 2 (Dynamics.controlTraj hf_aug ht_f.le z₀ u_bar 0,
      Dynamics.controlTraj hf_aug ht_f.le z₀ u_bar t_f) ∈ K := by
    refine ⟨Dynamics.controlTraj_initial hf_aug ht_f.le z₀ u_bar, ?_⟩
    rw [hz_bar t_f (right_mem_Icc.mpr ht_f.le)]; exact ⟨hx_f, trivial⟩
  have h_mayer_opt : ∀ (S : ℝ) (hS : 0 < S) (w₀ : AugState E)
      (u : Dynamics.EkelandControl 0 S U),
      WithLp.toLp 2 (w₀, Dynamics.controlTraj hf_aug hS.le w₀ u S) ∈ K →
        φ (Dynamics.controlTraj hf_aug ht_f.le z₀ u_bar t_f) ≤
          φ (Dynamics.controlTraj hf_aug hS.le w₀ u S) := by
    rintro S hS _ u ⟨rfl, hterm⟩
    have hterm' : Dynamics.controlTraj hf_aug hS.le z₀ u S ∈ S₂ := hterm
    rw [controlTraj_augField_eq hS.le hf hf_aug hC_cont hC_bd x_i u S (right_mem_Icc.mpr hS.le)]
      at hterm' ⊢
    rw [hz_bar t_f (right_mem_Icc.mpr ht_f.le)]
    exact h_opt S hS u hterm'.1
  obtain ⟨lam, P, hlam_nn, hnontriv_P, hP_ac, hP_sol, htrans, hH_ae, hH_le, hH_att⟩ :=
    Dynamics.pontryagin_maximum_principle_freeHorizon ht_f hf_aug (augSnd E).contDiff hK_closed
      z₀ u_bar h_feas h_mayer_opt
  have hP_cont : ContinuousOn P (Set.Icc 0 t_f) :=
    hP_ac.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
  have hsnd_tf : augSnd E (P t_f) = -lam := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans
    have h2 := (VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.mp htrans.2).2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff, hgrad_φ] at h2
    change -(augSnd E (P t_f)) - lam * 1 = 0 at h2; linarith
  have hadj_int : IntegrableOn
      (fun s ↦ (Dynamics.controlJacobian hf_aug ht_f.le z₀ u_bar s).adjoint (P s))
      (Set.Icc 0 t_f) := by
    have hcar := ODE.isCaratheodoryLipschitzOn_neg_adjoint ht_f.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf_aug ht_f.le z₀ u_bar)
      (Dynamics.integrableOn_norm_controlJacobian hf_aug ht_f.le z₀ u_bar)
      (integrableOn_zero (μ := volume))
    exact (hcar.integrableOn_comp hP_cont).neg.congr (Eventually.of_forall fun _ ↦ by simp)
  have hadj_formula : ∀ s ∈ Set.Icc 0 t_f,
      (Dynamics.controlJacobian hf_aug ht_f.le z₀ u_bar s).adjoint (P s) =
        WithLp.toLp 2 ((Dynamics.controlJacobian hf ht_f.le x_i u_bar s).adjoint (augFst E (P s)) +
          (augSnd E (P s)) • gradient (fun x ↦ C (x, u_bar.rep s)) (x_bar s), 0) := fun s hs ↦ by
    rw [Dynamics.controlJacobian_def, Dynamics.controlJacobian_def,
      adjoint_fderiv_augField hf hC_diff _ (P s) (u_bar.rep s), hz_bar s hs]; rfl
  have hsnd_const : ∀ t ∈ Set.Icc 0 t_f, augSnd E (P t) = -lam := fun t ht ↦ by
    have h_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hadj_int.mono_set (Icc_subset_Icc_left ht.1))
    have h1 := congrArg (augSnd E) (hP_sol t ht)
    rw [map_add, ← (augSnd E).intervalIntegral_comp_comm h_i, hsnd_tf] at h1
    have h0 : (∫ s in t..t_f,
        augSnd E ((Dynamics.controlJacobian hf_aug ht_f.le z₀ u_bar s).adjoint (P s))) = 0 :=
      intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs_u ↦ by
        rw [uIoc_of_le ht.2] at hs_u; rw [hadj_formula s ⟨ht.1.trans hs_u.1.le, hs_u.2⟩]; rfl)
    rwa [h0, add_zero] at h1
  let p : ℝ → E := fun t ↦ augFst E (P t)
  have hnontriv : lam + ‖p t_f‖ ≠ 0 := fun h0 ↦ hnontriv_P (by
    have hlam0 : lam = 0 := by linarith [norm_nonneg (p t_f)]
    have hptf0 : p t_f = 0 := norm_eq_zero.mp (by linarith)
    have hPtf0 : P t_f = 0 := (augEquiv E).symm.injective (Prod.ext hptf0
      (by change augSnd E (P t_f) = 0; rw [hsnd_tf, hlam0, neg_zero]))
    rw [hlam0, hPtf0, norm_zero, add_zero])
  have hp_sol : ∀ t ∈ Set.Icc 0 t_f, p t = p t_f + ∫ s in t..t_f,
      gradient (fun r ↦ controlHamiltonian f C lam r (p s) (u_bar.rep s)) (x_bar s) := by
    intro t ht
    have h_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hadj_int.mono_set (Icc_subset_Icc_left ht.1))
    have h1 := congrArg (augFst E) (hP_sol t ht)
    rw [map_add, ← (augFst E).intervalIntegral_comp_comm h_i] at h1
    refine h1.trans (congrArg (p t_f + ·) (intervalIntegral.integral_congr fun s hs_u ↦ ?_))
    rw [uIcc_of_le ht.2] at hs_u; have hs : s ∈ Set.Icc 0 t_f := ⟨ht.1.trans hs_u.1, hs_u.2⟩
    rw [hadj_formula s hs, hsnd_const s hs, neg_smul, ← sub_eq_add_neg,
      gradient_controlHamiltonian_state lam (x_bar s) (p s) (u_bar.rep s)
        (hf.differentiable_state (u_bar.rep s) (x_bar s))
        ((hC_diff (u_bar.rep s)).differentiable one_ne_zero (x_bar s))]; rfl
  have hgradH_int : IntegrableOn
      (fun s ↦ gradient (fun r ↦ controlHamiltonian f C lam r (p s) (u_bar.rep s)) (x_bar s))
      (Set.Icc 0 t_f) := by
    refine ((augFst E).integrable_comp hadj_int).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [hadj_formula s hs, hsnd_const s hs, neg_smul, ← sub_eq_add_neg,
      gradient_controlHamiltonian_state lam (x_bar s) (p s) (u_bar.rep s)
        (hf.differentiable_state (u_bar.rep s) (x_bar s))
        ((hC_diff (u_bar.rep s)).differentiable one_ne_zero (x_bar s))]; rfl
  obtain ⟨hp_ac, hp_ae_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      ht_f.le hgradH_int.neg).mpr fun t ht ↦ by
        simp only [Pi.neg_apply, intervalIntegral.integral_neg, sub_neg_eq_add]; exact hp_sol t ht
  have hH_ident : ∀ t ∈ Set.Icc 0 t_f, ∀ δ : U,
      inner ℝ (P t) (augField f C (Dynamics.controlTraj hf_aug ht_f.le z₀ u_bar t, δ)) =
        controlHamiltonian f C lam (x_bar t) (p t) δ := fun t ht δ ↦ by
    rw [hz_bar t ht, augField, WithLp.prod_inner_apply, controlHamiltonian_apply]
    change inner ℝ (p t) (f (x_bar t, δ)) + inner ℝ (augSnd E (P t)) (C (x_bar t, δ)) = _
    rw [hsnd_const t ht, real_inner_eq_re_inner]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
  refine ⟨lam, p, hlam_nn, hnontriv, hp_ac, hp_sol, hp_ae_deriv, ?_,
    fun t ht δ ↦ (hH_ident t ht δ) ▸ hH_le t ht δ,
    fun t ht ↦ let ⟨δ, hδ⟩ := hH_att t ht; ⟨δ, (hH_ident t ht δ).symm.trans hδ⟩⟩
  filter_upwards [hH_ae, ae_restrict_mem measurableSet_Icc] with t ht_eq ht
  rwa [← hH_ident t ht (u_bar.rep t)]

/-- **Normal Rescaling of the Free-Horizon Lagrange Pontryagin Maximum Principle.**
Whenever a multiplier pair `(lam, p)` from `pontryagin_freeHorizon_lagrange` is normal (`0 < lam`),
the rescaled costate `p_norm := fun t ↦ lam⁻¹ • p t` satisfies the normal (`λ = 1`) adjoint
integral and a.e. differential equations, a.e. vanishing normal Hamiltonian along `u_bar`,
pointwise nonpositivity `normalControlHamiltonian f C (x_bar t) (p_norm t) δ ≤ 0`, pointwise
attainment of `0`, and `maxNormalHamiltonian f C (x_bar t) (p_norm t) = 0` on `[0, t_f]`. -/
theorem pontryagin_freeHorizon_lagrange_normal {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace U]
    {f : E × U → E} {C : E × U → ℝ} {M_f L_f L_C t_f lam : ℝ}
    (ht_f : 0 < t_f) (hlam : 0 < lam) (hf : Dynamics.IsRegularControlField f M_f L_f)
    (hC_diff : ∀ u, ContDiff ℝ 1 (fun x ↦ C (x, u)))
    (hC_fderiv_cont : Continuous (fun q : E × U ↦ fderiv ℝ (fun x ↦ C (x, q.2)) q.1))
    (hC_lip : ∀ x u, ‖fderiv ℝ (fun y ↦ C (y, u)) x‖ ≤ L_C)
    (x_i : E) (u_bar : Dynamics.EkelandControl 0 t_f U) {p : ℝ → E}
    (hp_ac : AbsolutelyContinuousOnInterval p 0 t_f)
    (hp_sol : ∀ t ∈ Set.Icc 0 t_f, p t = p t_f + ∫ s in t..t_f,
      gradient (fun r ↦ controlHamiltonian f C lam r (p s) (u_bar.rep s))
        (Dynamics.controlTraj hf ht_f.le x_i u_bar s))
    (hH_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 t_f),
      controlHamiltonian f C lam (Dynamics.controlTraj hf ht_f.le x_i u_bar t) (p t)
        (u_bar.rep t) = 0)
    (hH_le : ∀ t ∈ Set.Icc 0 t_f, ∀ δ : U,
      controlHamiltonian f C lam (Dynamics.controlTraj hf ht_f.le x_i u_bar t) (p t) δ ≤ 0)
    (hH_att : ∀ t ∈ Set.Icc 0 t_f, ∃ δ : U,
      controlHamiltonian f C lam (Dynamics.controlTraj hf ht_f.le x_i u_bar t) (p t) δ = 0) :
    let x_bar := Dynamics.controlTraj hf ht_f.le x_i u_bar
    let p_norm : ℝ → E := fun t ↦ lam⁻¹ • p t
    AbsolutelyContinuousOnInterval p_norm 0 t_f ∧
    (∀ t ∈ Set.Icc 0 t_f, p_norm t = p_norm t_f + ∫ s in t..t_f,
      gradient (fun r ↦ normalControlHamiltonian f C r (p_norm s) (u_bar.rep s)) (x_bar s)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 t_f), HasDerivAt p_norm
      (-gradient (fun r ↦ normalControlHamiltonian f C r (p_norm t) (u_bar.rep t)) (x_bar t)) t) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 t_f),
      normalControlHamiltonian f C (x_bar t) (p_norm t) (u_bar.rep t) = 0) ∧
    (∀ t ∈ Set.Icc 0 t_f, ∀ δ : U, normalControlHamiltonian f C (x_bar t) (p_norm t) δ ≤ 0) ∧
    (∀ t ∈ Set.Icc 0 t_f,
      (∃ δ : U, normalControlHamiltonian f C (x_bar t) (p_norm t) δ = 0) ∧
        maxNormalHamiltonian f C (x_bar t) (p_norm t) = 0) := by
  intro x_bar p_norm
  have hscale_H : ∀ (r : E) (t : ℝ) (δ : U), normalControlHamiltonian f C r (p_norm t) δ =
      lam⁻¹ * controlHamiltonian f C lam r (p t) δ := fun r t δ ↦ by
    simp only [p_norm, normalControlHamiltonian_apply, controlHamiltonian_apply,
      real_inner_smul_left]; field_simp [hlam.ne']
  have hscale_grad : ∀ s : ℝ,
      gradient (fun r ↦ normalControlHamiltonian f C r (p_norm s) (u_bar.rep s)) (x_bar s) =
        lam⁻¹ • gradient (fun r ↦ controlHamiltonian f C lam r (p s) (u_bar.rep s)) (x_bar s) :=
    fun s ↦ by
      have hdf := hf.differentiable_state (u_bar.rep s) (x_bar s)
      have hdC := (hC_diff (u_bar.rep s)).differentiable one_ne_zero (x_bar s)
      simp_rw [normalControlHamiltonian_def]
      rw [gradient_controlHamiltonian_state 1 (x_bar s) (p_norm s) (u_bar.rep s) hdf hdC,
        gradient_controlHamiltonian_state lam (x_bar s) (p s) (u_bar.rep s) hdf hdC,
        map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have hp_cont : ContinuousOn p (Set.Icc 0 t_f) :=
    hp_ac.continuousOn.mono (by rw [uIcc_of_le ht_f.le])
  have hx_cont : ContinuousOn x_bar (Set.Icc 0 t_f) :=
    Dynamics.continuousOn_controlTraj hf ht_f.le x_i u_bar
  have hadj_x_int : IntegrableOn
      (fun s ↦ (Dynamics.controlJacobian hf ht_f.le x_i u_bar s).adjoint (p s))
      (Set.Icc 0 t_f) := by
    have hcar := ODE.isCaratheodoryLipschitzOn_neg_adjoint ht_f.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf ht_f.le x_i u_bar)
      (Dynamics.integrableOn_norm_controlJacobian hf ht_f.le x_i u_bar)
      (integrableOn_zero (μ := volume))
    exact (hcar.integrableOn_comp hp_cont).neg.congr (Eventually.of_forall fun _ ↦ by simp)
  have hgradC_int : IntegrableOn
      (fun s ↦ gradient (fun x ↦ C (x, u_bar.rep s)) (x_bar s)) (Set.Icc 0 t_f) := by
    let gC : E × U → E := fun q ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x ↦ C (x, q.2)) q.1)
    have hgC_cont : Continuous gC :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp hC_fderiv_cont
    refine (integrableOn_const (C := L_C) (hs := measure_Icc_lt_top.ne)).mono'
      (hgC_cont.comp_aestronglyMeasurable
        ((hx_cont.aestronglyMeasurable measurableSet_Icc).prodMk u_bar.aestronglyMeasurable_rep)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    rw [gradient, LinearIsometryEquiv.norm_map]; exact hC_lip (x_bar s) (u_bar.rep s)
  have hgrad_norm_int : IntegrableOn
      (fun s ↦ gradient (fun r ↦ normalControlHamiltonian f C r (p_norm s) (u_bar.rep s)) (x_bar s))
      (Set.Icc 0 t_f) :=
    ((hadj_x_int.sub (hgradC_int.smul lam)).smul lam⁻¹).congr (Eventually.of_forall fun s ↦ by
      dsimp only [Pi.smul_apply, Pi.sub_apply]
      rw [hscale_grad s, gradient_controlHamiltonian_state lam (x_bar s) (p s) (u_bar.rep s)
        (hf.differentiable_state (u_bar.rep s) (x_bar s))
        ((hC_diff (u_bar.rep s)).differentiable one_ne_zero (x_bar s))]; rfl)
  have hp_norm_sol : ∀ t ∈ Set.Icc 0 t_f, p_norm t = p_norm t_f + ∫ s in t..t_f,
      gradient (fun r ↦ normalControlHamiltonian f C r (p_norm s) (u_bar.rep s)) (x_bar s) := by
    intro t ht; change lam⁻¹ • p t = lam⁻¹ • p t_f + _
    rw [hp_sol t ht, smul_add, ← intervalIntegral.integral_smul]
    exact congrArg (lam⁻¹ • p t_f + ·)
      (intervalIntegral.integral_congr fun s _ ↦ (hscale_grad s).symm)
  obtain ⟨hp_norm_ac, hp_norm_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      ht_f.le hgrad_norm_int.neg).mpr fun t ht ↦ by
        simp only [Pi.neg_apply, intervalIntegral.integral_neg, sub_neg_eq_add]
        exact hp_norm_sol t ht
  have hnorm_le : ∀ t ∈ Set.Icc 0 t_f, ∀ δ : U,
      normalControlHamiltonian f C (x_bar t) (p_norm t) δ ≤ 0 := fun t ht δ ↦ by
    rw [hscale_H]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlam.le) (hH_le t ht δ)
  refine ⟨hp_norm_ac, hp_norm_sol, hp_norm_deriv,
    hH_ae.mono fun t ht0 ↦ by rw [hscale_H, ht0, mul_zero], hnorm_le, fun t ht ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := hH_att t ht
  have hδ0 : normalControlHamiltonian f C (x_bar t) (p_norm t) δ = 0 := by
    rw [hscale_H, hδ, mul_zero]
  refine ⟨⟨δ, hδ0⟩, ?_⟩
  rw [maxNormalHamiltonian_def]
  exact le_antisymm (csSup_le ⟨0, δ, hδ0⟩ fun _ ⟨δ', he⟩ ↦ he ▸ hnorm_le t ht δ')
    (le_csSup ⟨0, fun _ ⟨δ', he⟩ ↦ he ▸ hnorm_le t ht δ'⟩ ⟨δ, hδ0⟩)

/-- **Abnormal-Extremal Counterexample to Unconditional `λ = 1` Normal PMP.**
On `ℝ²` with compact control set `U = [-1, 1]`, controlled vector field
`f((x, y), δ) = (1, x² + δ²)`, strictly positive smooth running cost `C((x, y), δ) = 2 + δ ≥ 1`,
initial state `(0, 0)`, and terminal state `(1, 1 / 3)`, the trajectory `(t_f = 1, r̄(t) =
(t, t³ / 3), δ̂(t) = 0)` is the unique admissible `C¹` trajectory with continuous control and hence
globally optimal, yet at `t = 0` no costate `p₀ : ℝ²` maximizes `normalControlHamiltonian` at
`δ = 0` over `U = [-1, 1]`; in particular, no costate curve `p : ℝ → ℝ²` satisfies normal (`λ = 1`)
Hamiltonian maximization on `[0, 1]`. -/
theorem normal_pmp_multiplier_one_counterexample :
    let U := Set.Icc (-1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) × U → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ WithLp.toLp 2 ![1, q.1 0 ^ 2 + (q.2 : ℝ) ^ 2]
    let C : EuclideanSpace ℝ (Fin 2) × U → ℝ := fun q ↦ 2 + (q.2 : ℝ)
    let x_i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x_f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 3]
    let r_bar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 3 / 3]
    let δ_zero : U := ⟨0, by norm_num, by norm_num⟩
    (∀ q : EuclideanSpace ℝ (Fin 2) × U, 1 ≤ C q) ∧
    ContDiff ℝ ∞ r_bar ∧ r_bar 0 = x_i ∧ r_bar 1 = x_f ∧
    (∀ t : ℝ, HasDerivAt r_bar (f (r_bar t, δ_zero)) t) ∧
    (∀ (t_f : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ → U),
      0 < t_f → ContDiffOn ℝ 1 r (Set.Icc 0 t_f) → ContinuousOn δ (Set.Icc 0 t_f) →
      r 0 = x_i → r t_f = x_f →
      (∀ t ∈ Set.Ioo 0 t_f, HasDerivAt r (f (r t, δ t)) t) →
      t_f = 1 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, r t = r_bar t ∧ δ t = δ_zero) ∧
        (∫ t in (0 : ℝ)..1, C (r_bar t, δ_zero)) ≤ ∫ t in (0 : ℝ)..t_f, C (r t, δ t)) ∧
    (∀ p₀ : EuclideanSpace ℝ (Fin 2), ∃ δ : U,
      normalControlHamiltonian f C (r_bar 0) p₀ δ_zero <
        normalControlHamiltonian f C (r_bar 0) p₀ δ) ∧
    ¬ ∃ p : ℝ → EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ δ : U,
        normalControlHamiltonian f C (r_bar t) (p t) δ ≤
          normalControlHamiltonian f C (r_bar t) (p t) δ_zero := by
  intro U f C x_i x_f r_bar δ_zero
  let eL := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let toLpCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    eL.symm.toLinearMap.toContinuousLinearMap
  have hr_bar_cd : ContDiff ℝ ∞ r_bar :=
    toLpCLM.contDiff.comp (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> [exact contDiff_id; exact (contDiff_id.pow 3).div_const 3])
  have hcube : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ τ ^ 3 / 3) (s ^ 2) s := fun s ↦
    ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by ring)
  have hcube_cont : Continuous (fun τ : ℝ ↦ τ ^ 3 / 3) := (continuous_pow 3).div_const 3
  have hr_bar_deriv : ∀ t : ℝ, HasDerivAt r_bar (f (r_bar t, δ_zero)) t := fun t ↦ by
    have hpi : HasDerivAt (fun s : ℝ ↦ ![s, s ^ 3 / 3]) ![1, t ^ 2] t :=
      hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hasDerivAt_id' t; exact hcube t]
    exact (toLpCLM.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv
      (by ext i; fin_cases i <;> simp [f, r_bar, δ_zero, toLpCLM, eL])
  have huniq : ∀ (t_f : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ → U),
      0 < t_f → ContDiffOn ℝ 1 r (Set.Icc 0 t_f) → ContinuousOn δ (Set.Icc 0 t_f) →
      r 0 = x_i → r t_f = x_f → (∀ t ∈ Set.Ioo 0 t_f, HasDerivAt r (f (r t, δ t)) t) →
      t_f = 1 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, r t = r_bar t ∧ δ t = δ_zero) ∧
        (∫ t in (0 : ℝ)..1, C (r_bar t, δ_zero)) ≤ ∫ t in (0 : ℝ)..t_f, C (r t, δ t) := by
    intro t_f r δ ht_f hr hδ hr0 hrf hode
    let pr₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let pr₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hr0_coord : ∀ t ∈ Set.Icc 0 t_f, r t 0 = t := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [hr0]; rfl
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (f := fun s ↦ pr₀ (r s)) (f' := fun _ ↦ (1 : ℝ))
          (pr₀.continuous.comp_continuousOn (hr.continuousOn.mono (Icc_subset_Icc_right ht.2)))
          (fun s hs ↦ pr₀.hasFDerivAt.comp_hasDerivAt s (hode s ⟨hs.1, hs.2.trans_le ht.2⟩))
          intervalIntegrable_const
        have hr00 : pr₀ (r 0) = 0 := by rw [hr0]; rfl
        have hrt0 : pr₀ (r t) = r t 0 := rfl
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hr00, hrt0, sub_zero]
          at hftc
        exact hftc.symm
    have htf_eq : t_f = 1 := by
      have h1 := hr0_coord t_f (right_mem_Icc.mpr ht_f.le); rw [hrf] at h1; exact h1.symm
    subst htf_eq
    let g : ℝ → ℝ := fun s ↦ (δ s : ℝ) ^ 2
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_subtype_val.comp_continuousOn hδ).pow 2
    have hg_int_zero : ∫ s in (0 : ℝ)..1, g s = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (f := fun s ↦ pr₁ (r s) - s ^ 3 / 3)
        ((pr₁.continuous.comp_continuousOn hr.continuousOn).sub hcube_cont.continuousOn)
        (fun s hs ↦ (((pr₁.hasFDerivAt.comp_hasDerivAt s (hode s hs)).sub (hcube s)).congr_deriv
          (by change (r s 0) ^ 2 + (δ s : ℝ) ^ 2 - s ^ 2 = g s
              rw [hr0_coord s (Ioo_subset_Icc_self hs)]; ring)))
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hg_cont).intervalIntegrable
      have h1 : pr₁ (r 1) = 1 / 3 := by rw [hrf]; rfl
      have h0 : pr₁ (r 0) = 0 := by rw [hr0]; rfl
      linarith [hftc, show (1 : ℝ) ^ 3 / 3 = 1 / 3 by norm_num,
        show (0 : ℝ) ^ 3 / 3 = 0 by norm_num]
    have hδ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, δ t = δ_zero := fun t ht ↦ by
      by_contra hne
      have hgt_pos : 0 < g t := sq_pos_of_ne_zero fun h0 ↦ hne (Subtype.ext h0)
      obtain ⟨η, hη, hnhd⟩ := Metric.continuousWithinAt_iff.mp (hg_cont t ht) (g t / 2)
        (half_pos hgt_pos)
      let a' : ℝ := max 0 (t - η / 2); let b' : ℝ := min 1 (t + η / 2)
      have ha'0 : 0 ≤ a' := le_max_left _ _; have hb'1 : b' ≤ 1 := min_le_left _ _
      have hab' : a' < b' :=
        lt_min (max_lt zero_lt_one (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith))
      have hlow : ∀ s ∈ Set.Icc a' b', g t / 2 ≤ g s := fun s hs ↦ by
        have hlt := hnhd ⟨ha'0.trans hs.1, hs.2.trans hb'1⟩ (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right 0 (t - η / 2), hs.1],
            by linarith [min_le_right 1 (t + η / 2), hs.2]⟩)
        rw [Real.dist_eq, abs_lt] at hlt; linarith [hlt.1]
      have hint_g : ∀ c d, c ∈ Set.Icc (0 : ℝ) 1 → d ∈ Set.Icc (0 : ℝ) 1 → c ≤ d →
          IntervalIntegrable g volume c d := fun c d hc hd hcd ↦
        (uIcc_of_le hcd ▸ (hg_cont.mono (Icc_subset_Icc hc.1 hd.2))).intervalIntegrable
      have hi1 := hint_g 0 a' ⟨le_rfl, zero_le_one⟩ ⟨ha'0, hab'.le.trans hb'1⟩ ha'0
      have hi2 := hint_g a' b' ⟨ha'0, hab'.le.trans hb'1⟩ ⟨ha'0.trans hab'.le, hb'1⟩ hab'.le
      have hi3 := hint_g b' 1 ⟨ha'0.trans hab'.le, hb'1⟩ ⟨zero_le_one, le_rfl⟩ hb'1
      have hsplit : (∫ s in (0 : ℝ)..1, g s) =
          (∫ s in (0 : ℝ)..a', g s) + (∫ s in a'..b', g s) + ∫ s in b'..1, g s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..a', g s :=
        intervalIntegral.integral_nonneg ha'0 fun s _ ↦ sq_nonneg (δ s : ℝ)
      have hnn3 : 0 ≤ ∫ s in b'..1, g s :=
        intervalIntegral.integral_nonneg hb'1 fun s _ ↦ sq_nonneg (δ s : ℝ)
      have hmid : (b' - a') * (g t / 2) ≤ ∫ s in a'..b', g s := by
        simpa only [intervalIntegral.integral_const, smul_eq_mul] using
          intervalIntegral.integral_mono_on hab'.le intervalIntegrable_const hi2 hlow
      have hpos_mid : 0 < (b' - a') * (g t / 2) := mul_pos (sub_pos.mpr hab') (half_pos hgt_pos)
      linarith
    have hr1_coord : ∀ t ∈ Set.Icc (0 : ℝ) 1, r t 1 = t ^ 3 / 3 := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [hr0]; norm_num; rfl
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (f := fun s ↦ pr₁ (r s) - s ^ 3 / 3)
          (((pr₁.continuous.comp_continuousOn hr.continuousOn).sub hcube_cont.continuousOn).mono
            (Icc_subset_Icc_right ht.2))
          (fun s hs ↦ by
            have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
            exact ((pr₁.hasFDerivAt.comp_hasDerivAt s
              (hode s ⟨hs.1, hs.2.trans_le ht.2⟩)).sub (hcube s)).congr_deriv (by
                change (r s 0) ^ 2 + (δ s : ℝ) ^ 2 - s ^ 2 = 0
                rw [hr0_coord s hs1, hδ_eq s hs1]; simp [δ_zero]))
          intervalIntegrable_const
        have h0 : pr₁ (r 0) = 0 := by rw [hr0]; rfl
        have hrt1 : pr₁ (r t) = r t 1 := rfl
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, h0, hrt1,
          zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hftc
        linarith
    have hr_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, r t = r_bar t := fun t ht ↦ by
      ext i; fin_cases i <;> [exact hr0_coord t ht; exact hr1_coord t ht]
    refine ⟨rfl, fun t ht ↦ ⟨hr_eq t ht, hδ_eq t ht⟩, le_of_eq (intervalIntegral.integral_congr
      fun t ht ↦ ?_)⟩
    rw [uIcc_of_le zero_le_one] at ht; rw [hr_eq t ht, hδ_eq t ht]
  have hp_fail : ∀ p₀ : EuclideanSpace ℝ (Fin 2), ∃ δ : U,
      normalControlHamiltonian f C (r_bar 0) p₀ δ_zero <
        normalControlHamiltonian f C (r_bar 0) p₀ δ := fun p₀ ↦ by
    let ε : ℝ := min (1 / 2) (1 / (2 * |p₀ 1| + 2))
    have hden_pos : 0 < 2 * |p₀ 1| + 2 := by positivity
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos one_pos hden_pos)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_inv : ε ≤ 1 / (2 * |p₀ 1| + 2) := min_le_right _ _
    let δ_eps : U := ⟨-ε, by linarith, by linarith⟩
    refine ⟨δ_eps, ?_⟩
    have hinner : ∀ a b : ℝ, inner ℝ p₀ (WithLp.toLp 2 ![a, b]) = p₀ 0 * a + p₀ 1 * b :=
      fun a b ↦ by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    simp only [normalControlHamiltonian_apply, f, C, r_bar, δ_zero, δ_eps]
    change inner ℝ p₀ (WithLp.toLp 2 ![1, (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2]) - (2 + 0) <
      inner ℝ p₀ (WithLp.toLp 2 ![1, (0 : ℝ) ^ 2 + (-ε) ^ 2]) - (2 + -ε)
    rw [hinner, hinner]
    have hmul : ε * (2 * |p₀ 1| + 2) ≤ 1 := (le_div_iff₀ hden_pos).mp hε_inv
    nlinarith [neg_le_abs (p₀ 1)]
  exact ⟨fun q ↦ by dsimp only [C]; linarith [q.2.2.1], hr_bar_cd,
    by ext i; fin_cases i <;> simp [r_bar, x_i],
    by ext i; fin_cases i <;> simp [r_bar, x_f],
    hr_bar_deriv, huniq, hp_fail, fun ⟨p, hp⟩ ↦ by
      obtain ⟨δ, hlt⟩ := hp_fail (p 0)
      exact hlt.not_ge (hp 0 ⟨le_rfl, zero_le_one⟩ δ)⟩

end FreeHorizonLagrangePMP

end Papers.arxiv_1101_1537
