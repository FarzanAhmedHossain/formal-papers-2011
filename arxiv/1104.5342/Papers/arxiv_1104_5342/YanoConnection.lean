module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5342.Connections

import all Papers.arxiv_1104_5342.Connections
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Torsion of the `4`-Parameter Family and the Yano-Type Connection

Formalization of the second part of Section 2 of Marta Teofilova's paper (`arXiv:1104.5342v1`):
- the torsion formula `g(T'(u, v), w) = Q(u, v, w) - Q(v, u, w)` for `∇' = ∇ + Q`,
- the explicit torsion tensor Eq. (2.9) of the `4`-parameter family of almost `φ`-connections
  on `𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆`-manifolds,
- sufficient condition (`s₁ = s₄ = 0`, `s₂ = 1 / 4`, `s₃ = -3 / 4`) and nondegenerate `iff`
  characterization for vanishing torsion of the `4`-parameter family,
- the symmetric almost `φ`-connection of Yano type (Theorem 2.3, Eq. (2.10)).

## Main declarations

In `Papers.«arxiv-1104.5342»`:
- `torsion_connectionOfDeformation_apply`, `metric_torsion_connectionOfDeformation`.
- `fourParamConnection_def`, `fourParamConnection_apply`, `fourParamConnection_torsion_eq`,
  `torsion_fourParamConnection_eq_zero_of`, `isTorsionFree_fourParamConnection_of`,
  `isTorsionFree_fourParamConnection_iff_of_nondegenerate`,
  `torsion_fourParamConnection_eq_zero_iff_of_nondegenerate`.
- `yanoDeformation`, `yanoDeformation_def`, `yanoDeformation_apply`, `contMDiff_yanoDeformation`.
- `yanoConnection`, `yanoConnection_def`, `instContMDiffCovariantDerivative_yanoConnection`,
  `yanoConnection_apply_tensorF`, `yanoConnection_apply`,
  `isAlmostPhiConnection_yanoConnection`, `isTorsionFree_yanoConnection`,
  `torsion_yanoConnection_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 2, Eq. (2.9), the
  torsion-free parameter characterization (`main.tex:425–427`), and Theorem 2.3 (Eq. (2.10)).
-/

public section

open TauCeti TauCeti.Manifold Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

section TorsionFourParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- Pointwise evaluation of the torsion tensor of `∇' = ∇ + Q` in terms of `deformationEndo`. -/
theorem torsion_connectionOfDeformation_apply
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) :
    (connectionOfDeformation S Q).torsion x u v =
      deformationEndo S Q x v u - deformationEndo S Q x u v := by
  rw [CovariantDerivative.torsion_apply_eq_extend]
  have hu : extend E u x = u := extend_apply_self ..
  have hv : extend E v x = v := extend_apply_self ..
  have hcov : S.cov (extend E v) x u - S.cov (extend E u) x v =
      mlieBracket I (extend E u) (extend E v) x := by
    have h := S.cov.torsion_eq_zero_iff.mp S.isLeviCivitaConnection.torsion
      (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E v)
    simpa only [hu, hv] using h
  rw [hu, hv, connectionOfDeformation_apply, connectionOfDeformation_apply, hu, hv, ← hcov]
  abel

/-- Metric pairing of the torsion tensor of `∇' = ∇ + Q`:
`g(T'(u, v), w) = Q(u, v, w) - Q(v, u, w)`. -/
theorem metric_torsion_connectionOfDeformation
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v w : TangentSpace I x) :
    S.metric x ((connectionOfDeformation S Q).torsion x u v) w = Q x u v w - Q x v u w := by
  rw [torsion_connectionOfDeformation_apply, map_sub, sub_apply,
    metric_deformationEndo, metric_deformationEndo]

/-- Definitional identity relating `fourParamConnection` to `connectionOfDeformation`. -/
theorem fourParamConnection_def (s₁ s₂ s₃ s₄ : ℝ) :
    fourParamConnection S s₁ s₂ s₃ s₄ =
      connectionOfDeformation S (fourParamDeformation S s₁ s₂ s₃ s₄) := by
  rfl

@[simp, grind =]
theorem fourParamConnection_apply (s₁ s₂ s₃ s₄ : ℝ) (Y : Π y : M, TangentSpace I y)
    (x : M) (u : TangentSpace I x) :
    fourParamConnection S s₁ s₂ s₃ s₄ Y x u =
      S.cov Y x u + deformationEndo S (fourParamDeformation S s₁ s₂ s₃ s₄) x (Y x) u := by
  rw [fourParamConnection_def, connectionOfDeformation_apply]

private lemma tensorF_φ_right_eq (x : M) (a b c : TangentSpace I x) :
    S.tensorF x a b (S.φ x c) =
      -S.tensorF x a (S.φ x b) c + S.η x b * S.tensorF x a (S.φ x c) (S.ξ x) +
        S.η x c * S.tensorF x a (S.φ x b) (S.ξ x) := by
  have h := S.tensorF_φ_φ x a (S.φ x b) c
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul, S.η_φ, zero_mul, sub_zero,
    S.tensorF_comm_right x a (S.ξ x) (S.φ x c)] at h
  linarith

/-- Explicit formula for the torsion tensor of the `4`-parameter family of almost
`φ`-connections on any normal almost contact B-metric manifold with closed `η`. -/
theorem fourParamConnection_torsion_eq (hS : IsNormal S ∧ IsClosedEta S)
    (s₁ s₂ s₃ s₄ : ℝ) (x : M) (u v w : TangentSpace I x) :
    S.metric x ((fourParamConnection S s₁ s₂ s₃ s₄).torsion x u v) w =
      s₁ * (S.tensorF x v u w - S.tensorF x u v w +
        S.tensorF x (S.φ x v) (S.φ x u) w - S.tensorF x (S.φ x u) (S.φ x v) w) +
      ((1 - 4 * s₂) / 2) * (S.tensorF x u (S.φ x v) w - S.tensorF x v (S.φ x u) w) -
      s₄ * (S.tensorF x u w (S.ξ x) * S.η x v - S.tensorF x v w (S.ξ x) * S.η x u) -
      (1 - s₂ + s₃) * (S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v -
        S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u) := by
  rw [fourParamConnection_def, metric_torsion_connectionOfDeformation,
    fourParamDeformation_apply, fourParamDeformation_apply]
  have hcη : ∀ a b, S.tensorF x a (S.φ x b) (S.ξ x) = S.tensorF x b (S.φ x a) (S.ξ x) :=
    (isClosedEta_iff_tensorF S).1 hS.2 x
  have hN : nijenhuis03 S x u v w = 0 := (isNormal_iff_nijenhuis03 S).1 hS.1 x u v w
  rw [nijenhuis03_eq_tensorF, hcη u v] at hN
  have hφu : S.tensorF x u v (S.φ x w) =
      -S.tensorF x u (S.φ x v) w + S.η x v * S.tensorF x u (S.φ x w) (S.ξ x) +
        S.η x w * S.tensorF x u (S.φ x v) (S.ξ x) :=
    tensorF_φ_right_eq S x u v w
  have hφv : S.tensorF x v u (S.φ x w) =
      -S.tensorF x v (S.φ x u) w + S.η x u * S.tensorF x v (S.φ x w) (S.ξ x) +
        S.η x w * S.tensorF x v (S.φ x u) (S.ξ x) :=
    tensorF_φ_right_eq S x v u w
  have hdiff : S.tensorF x (S.φ x v) u w - S.tensorF x (S.φ x u) v w =
      S.tensorF x u (S.φ x v) w - S.tensorF x v (S.φ x u) w -
        (S.η x v * S.tensorF x u (S.φ x w) (S.ξ x) -
          S.η x u * S.tensorF x v (S.φ x w) (S.ξ x)) := by
    rw [hφu, hφv, hcη u v] at hN
    linarith
  have hηc := hcη u v
  linear_combination -s₂ * hdiff + ((1 / 2 : ℝ) * S.η x w) * hηc

/-- On any normal almost contact B-metric manifold with closed `η`, the `4`-parameter connection
with `s₁ = 0`, `s₂ = 1 / 4`, `s₃ = -3 / 4`, and `s₄ = 0` has vanishing torsion tensor. -/
theorem torsion_fourParamConnection_eq_zero_of (hS : IsNormal S ∧ IsClosedEta S)
    {s₁ s₂ s₃ s₄ : ℝ} (hs₁ : s₁ = 0) (hs₂ : s₂ = 1 / 4) (hs₃ : s₃ = -3 / 4) (hs₄ : s₄ = 0) :
    (fourParamConnection S s₁ s₂ s₃ s₄).torsion = 0 := by
  ext x u v
  refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
  change S.metric x ((fourParamConnection S s₁ s₂ s₃ s₄).torsion x u v) w = 0
  rw [fourParamConnection_torsion_eq S hS s₁ s₂ s₃ s₄ x u v w, hs₁, hs₂, hs₃, hs₄]
  ring

/-- On any normal almost contact B-metric manifold with closed `η`, the `4`-parameter connection
with `s₁ = 0`, `s₂ = 1 / 4`, `s₃ = -3 / 4`, and `s₄ = 0` is torsion-free. -/
theorem isTorsionFree_fourParamConnection_of (hS : IsNormal S ∧ IsClosedEta S)
    {s₁ s₂ s₃ s₄ : ℝ} (hs₁ : s₁ = 0) (hs₂ : s₂ = 1 / 4) (hs₃ : s₃ = -3 / 4) (hs₄ : s₄ = 0) :
    (fourParamConnection S s₁ s₂ s₃ s₄).IsTorsionFree :=
  (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
    (torsion_fourParamConnection_eq_zero_of S hS hs₁ hs₂ hs₃ hs₄)

/-- When the four torsion tensor components of the `4`-parameter family are linearly independent
on `S`, `fourParamConnection S s₁ s₂ s₃ s₄` is torsion-free if and only if
`s₁ = 0`, `s₂ = 1 / 4`, `s₃ = -3 / 4`, and `s₄ = 0`. -/
theorem isTorsionFree_fourParamConnection_iff_of_nondegenerate
    (hS : IsNormal S ∧ IsClosedEta S)
    (hIndep : ∀ a₁ a₂ a₃ a₄ : ℝ,
      (∀ (x : M) (u v w : TangentSpace I x),
        a₁ * (S.tensorF x v u w - S.tensorF x u v w +
          S.tensorF x (S.φ x v) (S.φ x u) w - S.tensorF x (S.φ x u) (S.φ x v) w) +
        a₂ * (S.tensorF x u (S.φ x v) w - S.tensorF x v (S.φ x u) w) +
        a₃ * (S.tensorF x u w (S.ξ x) * S.η x v - S.tensorF x v w (S.ξ x) * S.η x u) +
        a₄ * (S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v -
          S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u) = 0) →
      a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0)
    (s₁ s₂ s₃ s₄ : ℝ) :
    (fourParamConnection S s₁ s₂ s₃ s₄).IsTorsionFree ↔
      s₁ = 0 ∧ s₂ = 1 / 4 ∧ s₃ = -3 / 4 ∧ s₄ = 0 := by
  constructor
  · intro htf
    have htor : (fourParamConnection S s₁ s₂ s₃ s₄).torsion = 0 :=
      (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1 htf
    have hcomb : ∀ (x : M) (u v w : TangentSpace I x),
        s₁ * (S.tensorF x v u w - S.tensorF x u v w +
          S.tensorF x (S.φ x v) (S.φ x u) w - S.tensorF x (S.φ x u) (S.φ x v) w) +
        ((1 - 4 * s₂) / 2) * (S.tensorF x u (S.φ x v) w - S.tensorF x v (S.φ x u) w) +
        (-s₄) * (S.tensorF x u w (S.ξ x) * S.η x v - S.tensorF x v w (S.ξ x) * S.η x u) +
        (-(1 - s₂ + s₃)) * (S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v -
          S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u) = 0 := by
      intro x u v w
      have h0 : S.metric x ((fourParamConnection S s₁ s₂ s₃ s₄).torsion x u v) w = 0 := by
        rw [htor]; simp
      rw [fourParamConnection_torsion_eq S hS s₁ s₂ s₃ s₄ x u v w] at h0
      linarith
    obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := hIndep s₁ ((1 - 4 * s₂) / 2) (-s₄) (-(1 - s₂ + s₃)) hcomb
    exact ⟨ha₁, by linarith, by linarith, by linarith⟩
  · rintro ⟨hs₁, hs₂, hs₃, hs₄⟩
    exact isTorsionFree_fourParamConnection_of S hS hs₁ hs₂ hs₃ hs₄

/-- Equivalent bundled-torsion form of `isTorsionFree_fourParamConnection_iff_of_nondegenerate`. -/
theorem torsion_fourParamConnection_eq_zero_iff_of_nondegenerate
    (hS : IsNormal S ∧ IsClosedEta S)
    (hIndep : ∀ a₁ a₂ a₃ a₄ : ℝ,
      (∀ (x : M) (u v w : TangentSpace I x),
        a₁ * (S.tensorF x v u w - S.tensorF x u v w +
          S.tensorF x (S.φ x v) (S.φ x u) w - S.tensorF x (S.φ x u) (S.φ x v) w) +
        a₂ * (S.tensorF x u (S.φ x v) w - S.tensorF x v (S.φ x u) w) +
        a₃ * (S.tensorF x u w (S.ξ x) * S.η x v - S.tensorF x v w (S.ξ x) * S.η x u) +
        a₄ * (S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v -
          S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u) = 0) →
      a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0)
    (s₁ s₂ s₃ s₄ : ℝ) :
    (fourParamConnection S s₁ s₂ s₃ s₄).torsion = 0 ↔
      s₁ = 0 ∧ s₂ = 1 / 4 ∧ s₃ = -3 / 4 ∧ s₄ = 0 := by
  rw [← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
  exact isTorsionFree_fourParamConnection_iff_of_nondegenerate S hS hIndep s₁ s₂ s₃ s₄

end TorsionFourParam

section Yano

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- Deformation tensor `Q` of the Yano-type symmetric almost `φ`-connection, obtained from the
`4`-parameter deformation tensor at `(s₁, s₂, s₃, s₄) = (0, 1 / 4, -3 / 4, 0)`. -/
def yanoDeformation :
    ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  fourParamDeformation S 0 (1 / 4) (-3 / 4) 0

/-- Definitional equality relating `yanoDeformation` to `fourParamDeformation`. -/
theorem yanoDeformation_def :
    yanoDeformation S = fourParamDeformation S 0 (1 / 4) (-3 / 4) 0 := by
  rfl

@[simp, grind =]
theorem yanoDeformation_apply (x : M) (u v w : TangentSpace I x) :
    yanoDeformation S x u v w =
      (1 / 4 : ℝ) * (2 * S.tensorF x u (S.φ x v) w + S.tensorF x v (S.φ x u) w -
        S.tensorF x (S.φ x v) u w + 2 * S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w -
        3 * S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u -
        4 * S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v) := by
  rw [yanoDeformation_def, fourParamDeformation_apply]
  ring

/-- Smoothness of `yanoDeformation`. -/
theorem contMDiff_yanoDeformation [T2Space M] :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (yanoDeformation S x)) := by
  intro _ _ _ _ _ _
  simpa only [yanoDeformation_def] using contMDiff_fourParamDeformation S 0 (1 / 4) (-3 / 4) 0

/-- The Yano-type linear connection on an almost contact B-metric manifold, defined as the
`4`-parameter connection at `(s₁, s₂, s₃, s₄) = (0, 1 / 4, -3 / 4, 0)`. -/
def yanoConnection :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  fourParamConnection S 0 (1 / 4) (-3 / 4) 0

/-- Definitional equality relating `yanoConnection` to `fourParamConnection`. -/
theorem yanoConnection_def :
    yanoConnection S = fourParamConnection S 0 (1 / 4) (-3 / 4) 0 := by
  rfl

/-- Smoothness of `yanoConnection`. -/
instance instContMDiffCovariantDerivative_yanoConnection [T2Space M] :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative (yanoConnection S) ∞ :=
  instContMDiffCovariantDerivative_fourParamConnection S 0 (1 / 4) (-3 / 4) 0

/-- Explicit formula for `yanoConnection` expressing the `∇η` term via `F(u, φ Y, ξ)` without
differentiability assumptions on `Y`. -/
theorem yanoConnection_apply_tensorF (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) :
    yanoConnection S Y x u =
      S.cov Y x u + (1 / 4 : ℝ) •
        ((2 : ℝ) • S.covDerivPhi x u (S.φ x (Y x)) +
          S.covDerivPhi x (Y x) (S.φ x u) -
          S.covDerivPhi x (S.φ x (Y x)) u +
          (2 * S.tensorF x u (S.φ x (Y x)) (S.ξ x)) • S.ξ x -
          (3 * S.η x u) • S.cov S.ξ x (Y x) -
          (4 * S.η x (Y x)) • S.cov S.ξ x u) := by
  rw [yanoConnection_def, fourParamConnection_apply, ← yanoDeformation_def]
  refine congrArg (S.cov Y x u + ·) (sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_))
  change S.metric x (deformationEndo S (yanoDeformation S) x (Y x) u -
    (1 / 4 : ℝ) • ((2 : ℝ) • S.covDerivPhi x u (S.φ x (Y x)) +
      S.covDerivPhi x (Y x) (S.φ x u) -
      S.covDerivPhi x (S.φ x (Y x)) u +
      (2 * S.tensorF x u (S.φ x (Y x)) (S.ξ x)) • S.ξ x -
      (3 * S.η x u) • S.cov S.ξ x (Y x) -
      (4 * S.η x (Y x)) • S.cov S.ξ x u)) w = 0
  rw [map_sub, sub_apply, metric_deformationEndo, yanoDeformation_apply]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ← S.tensorF_apply_eq, S.metric_ξ_apply, ← S.tensorF_φ_left_ξ]
  ring

/-- Explicit formula for `yanoConnection` on a vector field `Y` differentiable at `x`:
`∇'_u Y = ∇_u Y + (1 / 4) • (2(∇_u φ)(φ Y) + (∇_Y φ)(φ u) - (∇_{φ Y} φ)u + 2(∇_u η)Y · ξ`
`- 3η(u) ∇_Y ξ - 4η(Y) ∇_u ξ)`. -/
theorem yanoConnection_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    yanoConnection S Y x u =
      S.cov Y x u + (1 / 4 : ℝ) •
        ((2 : ℝ) • S.covDerivPhi x u (S.φ x (Y x)) +
          S.covDerivPhi x (Y x) (S.φ x u) -
          S.covDerivPhi x (S.φ x (Y x)) u +
          (2 * (mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u))) • S.ξ x -
          (3 * S.η x u) • S.cov S.ξ x (Y x) -
          (4 * S.η x (Y x)) • S.cov S.ξ x u) := by
  rw [yanoConnection_apply_tensorF, S.covDerivEta_eq_tensorF hY u]

/-- On any normal almost contact B-metric manifold with closed `η`, `yanoConnection S` is an
almost `φ`-connection (`∇' φ = 0`). -/
theorem isAlmostPhiConnection_yanoConnection (hS : IsNormal S ∧ IsClosedEta S) :
    IsAlmostPhiConnection S (yanoConnection S) := by
  rw [yanoConnection_def]
  exact isAlmostPhiConnection_fourParamConnection S hS 0 (1 / 4) (-3 / 4) 0

/-- On any normal almost contact B-metric manifold with closed `η`, `yanoConnection S` is
torsion-free (symmetric). -/
theorem isTorsionFree_yanoConnection (hS : IsNormal S ∧ IsClosedEta S) :
    (yanoConnection S).IsTorsionFree := by
  rw [yanoConnection_def]
  exact isTorsionFree_fourParamConnection_of S hS rfl rfl rfl rfl

/-- On any normal almost contact B-metric manifold with closed `η`, the bundled torsion tensor of
`yanoConnection S` vanishes. -/
theorem torsion_yanoConnection_eq_zero (hS : IsNormal S ∧ IsClosedEta S) :
    (yanoConnection S).torsion = 0 :=
  (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1
    (isTorsionFree_yanoConnection S hS)

end Yano

end Papers.arxiv_1104_5342
