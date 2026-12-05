module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5342.AssociatedNijenhuis

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Almost `φ`-Connections, `10`-Parameter Family, and `4`-Parameter Reduction

Formalization of the first part of Section 2 of Marta Teofilova's paper (`arXiv:1104.5342v1`):
- deformation tensors `Q` and connections `∇' = ∇ + Q` (Eq. (2.1)),
- almost `φ`-connections (Eq. (2.2)),
- the `10`-parameter family of almost `φ`-connections (Theorem 2.1, Eq. (2.3)),
- reduction to the `4`-parameter family on `𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆` (Corollary 2.1, Eq. (2.4)).

## Main declarations

In `Papers.«arxiv-1104.5342»`:
- `deformationEndo`, `connectionOfDeformation`, `metric_deformationEndo`,
  `metric_connectionOfDeformation_sub`, `contMDiff_deformationEndo`,
  `contMDiffCovariantDerivative_connectionOfDeformation`.
- `IsAlmostPhiConnection`, `isAlmostPhiConnection_connectionOfDeformation_iff`.
- `tenParamDeformation`, `tenParamConnection`, `contMDiff_tenParamDeformation`,
  `isAlmostPhiConnection_tenParamConnection`.
- `fourParamDeformation`, `fourParamConnection`, `contMDiff_fourParamDeformation`,
  `tenParamDeformation_eq_fourParamDeformation`, `isAlmostPhiConnection_fourParamConnection`.

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 2, Eq. (2.1),
  Eq. (2.2), Theorem 2.1 (Eq. (2.3)), and Corollary 2.1 (Eq. (2.4)).
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

open TauCeti TauCeti.Manifold

section DeformationConnections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- Endomorphism-valued `1`-form `A(y, u) = (Q(u, y, ·))♯` corresponding to a `(0, 3)`
deformation tensor `Q`, so that `(∇ + A)_u Y = ∇_u Y + Q(u, Y)`. -/
def deformationEndo
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun y := LinearMap.toContinuousLinearMap
        { toFun u := S.metric.sharp x (Q x u y).toLinearMap
          map_add' u₁ u₂ := by
            have h : (Q x (u₁ + u₂) y).toLinearMap =
                (Q x u₁ y).toLinearMap + (Q x u₂ y).toLinearMap := by ext z; simp
            rw [h, map_add]
          map_smul' r u := by
            have h : (Q x (r • u) y).toLinearMap = r • (Q x u y).toLinearMap := by ext z; simp
            rw [h, map_smul]; rfl }
      map_add' y₁ y₂ := by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply]
        have h : (Q x u (y₁ + y₂)).toLinearMap =
            (Q x u y₁).toLinearMap + (Q x u y₂).toLinearMap := by ext z; simp
        rw [h, map_add]
      map_smul' r y := by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, RingHom.id_apply]
        have h : (Q x u (r • y)).toLinearMap = r • (Q x u y).toLinearMap := by ext z; simp
        rw [h, map_smul] }

theorem deformationEndo_def
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (y u : TangentSpace I x) :
    deformationEndo S Q x y u = S.metric.sharp x (Q x u y).toLinearMap := by
  simp only [deformationEndo, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

@[simp, grind =]
theorem metric_deformationEndo
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (y u z : TangentSpace I x) :
    S.metric x (deformationEndo S Q x y u) z = Q x u y z := by
  rw [deformationEndo_def, S.metric.apply_sharp_apply]
  rfl

/-- Linear connection `∇' = ∇ + Q` associated with a `(0, 3)` deformation tensor `Q`. -/
def connectionOfDeformation
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  S.cov.addOneForm (deformationEndo S Q)

theorem connectionOfDeformation_apply
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    connectionOfDeformation S Q Y x u = S.cov Y x u + deformationEndo S Q x (Y x) u := by
  rw [connectionOfDeformation, CovariantDerivative.addOneForm_apply, add_apply]

/-- Eq. (2.1): `g(∇'_u Y - ∇_u Y, z) = Q(u, Y, z)`. -/
theorem metric_connectionOfDeformation_sub
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (Y : Π y : M, TangentSpace I y) (x : M) (u z : TangentSpace I x) :
    S.metric x (connectionOfDeformation S Q Y x u - S.cov Y x u) z = Q x u (Y x) z := by
  rw [connectionOfDeformation_apply, add_sub_cancel_left, metric_deformationEndo]

/-- Smoothness of `deformationEndo S Q` when `Q` is `C^∞`. -/
theorem contMDiff_deformationEndo [T2Space M]
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hQ : let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          x (Q x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
        (deformationEndo S Q x)) := by
  refine contMDiff_bilinearEndo (deformationEndo S Q) fun {Y U} hY hU ↦ ?_
  have hQcov : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (Q x (U x) (Y x))) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Z hZ x ↦ ?_
    have hZ' : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Q y (U y) (Y y) (Z y)) := by
      have h1 := ((hQ.clm_bundle_apply hU).clm_bundle_apply hY).clm_bundle_apply hZ
      exact fun y ↦ (contMDiffAt_totalSpace_iff.mp (h1 y)).2
    exact (contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, hZ' x⟩).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)
  have hsharp := S.metric.contMDiff_sharp le_rfl hQcov
  exact hsharp.congr fun x ↦
    congrArg (TotalSpace.mk' E x) (deformationEndo_def S Q x (Y x) (U x)).symm

/-- Smoothness of `connectionOfDeformation S Q` when `Q` is `C^∞`. -/
theorem contMDiffCovariantDerivative_connectionOfDeformation [T2Space M]
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hQ : let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          x (Q x))) :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative (connectionOfDeformation S Q) ∞ :=
  contMDiffCovariantDerivative_addOneForm S.cov (deformationEndo S Q)
    (contMDiff_deformationEndo S Q hQ)

end DeformationConnections

section AlmostPhi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- A linear connection `∇'` is an **almost `φ`-connection** if `∇' φ = 0`, i.e.
`∇'_u (φ Y) = φ (∇'_u Y)` for all locally differentiable vector fields `Y`. -/
def IsAlmostPhiConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ {Y : Π y : M, TangentSpace I y} {x : M},
    MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
      cov (fun y ↦ S.φ y (Y y)) x u = S.φ x (cov Y x u)

theorem isAlmostPhiConnection_def
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsAlmostPhiConnection S cov ↔
      ∀ {Y : Π y : M, TangentSpace I y} {x : M},
        MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
          cov (fun y ↦ S.φ y (Y y)) x u = S.φ x (cov Y x u) :=
  Iff.rfl

@[simp, grind =]
theorem isAlmostPhiConnection_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsAlmostPhiConnection S cov ↔
      ∀ {Y : Π y : M, TangentSpace I y} {x : M},
        MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
          cov (fun y ↦ S.φ y (Y y)) x u = S.φ x (cov Y x u) :=
  Iff.rfl

/-- Eq. (2.2): `∇' = ∇ + Q` is an almost `φ`-connection iff
`F(x, y, z) = Q(x, y, φ z) - Q(x, φ y, z)`. -/
theorem isAlmostPhiConnection_connectionOfDeformation_iff
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsAlmostPhiConnection S (connectionOfDeformation S Q) ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.tensorF x u v w = Q x u v (S.φ x w) - Q x u (S.φ x v) w := by
  constructor
  · intro h x u v w
    let Y := extend E v
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
    have hYv : Y x = v := extend_apply_self ..
    have hEq := congrArg (fun q ↦ S.metric x q w) (h hY u)
    simp only [connectionOfDeformation_apply, map_add, add_apply, S.metric_φ_apply,
      metric_deformationEndo, hYv] at hEq
    have hF : S.tensorF x u v w =
        S.metric x (S.cov (fun y ↦ S.φ y (Y y)) x u) w -
          S.metric x (S.cov Y x u) (S.φ x w) := by
      rw [← hYv, S.tensorF_apply hY u w, map_sub, sub_apply, S.metric_φ_apply]
    linarith
  · intro h Y x hY u
    refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
    change S.metric x (connectionOfDeformation S Q (fun y ↦ S.φ y (Y y)) x u -
      S.φ x (connectionOfDeformation S Q Y x u)) w = 0
    rw [map_sub, sub_apply]
    simp only [connectionOfDeformation_apply, map_add, add_apply, S.metric_φ_apply,
      metric_deformationEndo]
    have hF : S.tensorF x u (Y x) w =
        S.metric x (S.cov (fun y ↦ S.φ y (Y y)) x u) w -
          S.metric x (S.cov Y x u) (S.φ x w) := by
      rw [S.tensorF_apply hY u w, map_sub, sub_apply, S.metric_φ_apply]
    linarith [h x u (Y x) w]

private def mkTrilinear {x : M}
    (f : TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ)
    (ha1 : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hs1 : ∀ (r : ℝ) u v w, f (r • u) v w = r * f u v w)
    (ha2 : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hs2 : ∀ (r : ℝ) u v w, f u (r • v) w = r * f u v w)
    (ha3 : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hs3 : ∀ (r : ℝ) u v w, f u v (r • w) = r * f u v w) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun v := LinearMap.toContinuousLinearMap
            { toFun w := f u v w
              map_add' := ha3 u v
              map_smul' := fun r w ↦ by
                simpa only [smul_eq_mul, RingHom.id_apply] using hs3 r u v w }
          map_add' v₁ v₂ := by
            ext w; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, add_apply, ha2]
          map_smul' r v := by
            ext w; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, smul_apply, smul_eq_mul, RingHom.id_apply, hs2] }
      map_add' u₁ u₂ := by
        ext v w; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, add_apply, ha1]
      map_smul' r u := by
        ext v w; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, smul_apply, smul_eq_mul, RingHom.id_apply, hs1] }

omit [IsManifold I ∞ M] in
@[simp]
private theorem mkTrilinear_apply {x : M}
    (f : TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ)
    (ha1 : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hs1 : ∀ (r : ℝ) u v w, f (r • u) v w = r * f u v w)
    (ha2 : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hs2 : ∀ (r : ℝ) u v w, f u (r • v) w = r * f u v w)
    (ha3 : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hs3 : ∀ (r : ℝ) u v w, f u v (r • w) = r * f u v w)
    (u v w : TangentSpace I x) :
    mkTrilinear (I := I) f ha1 hs1 ha2 hs2 ha3 hs3 u v w = f u v w := by
  simp only [mkTrilinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

private def tenParamB0 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
    S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v

private def tenParamB1 (x : M) (u v w : TangentSpace I x) : ℝ :=
  S.tensorF x v u w + S.tensorF x (S.φ x v) (S.φ x u) w -
    S.tensorF x v u (S.ξ x) * S.η x w -
    S.tensorF x (S.φ x v) (S.φ x u) (S.ξ x) * S.η x w -
    S.tensorF x v w (S.ξ x) * S.η x u - S.tensorF x (S.ξ x) u w * S.η x v +
    S.η x u * S.η x v * S.leeFormOmega x w

private def tenParamB3 (x : M) (u v w : TangentSpace I x) : ℝ :=
  S.tensorF x v (S.φ x u) w - S.tensorF x (S.φ x v) u w -
    S.tensorF x v (S.φ x u) (S.ξ x) * S.η x w +
    S.tensorF x (S.φ x v) u (S.ξ x) * S.η x w -
    S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u -
    S.tensorF x (S.ξ x) (S.φ x u) w * S.η x v +
    S.η x u * S.η x v * S.leeFormOmega x (S.φ x w)

private def tenParamB5 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (S.tensorF x (S.φ x v) w (S.ξ x) + S.tensorF x v (S.φ x w) (S.ξ x) -
    S.η x v * S.leeFormOmega x (S.φ x w)) * S.η x u

private def tenParamB7 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (S.tensorF x (S.φ x v) (S.φ x w) (S.ξ x) - S.tensorF x v w (S.ξ x) +
    S.η x v * S.leeFormOmega x w) * S.η x u

private def tenParamRaw (x : M) (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ)
    (u v w : TangentSpace I x) : ℝ :=
  tenParamB0 S x u v w + t₁ * tenParamB1 S x u v w + t₂ * tenParamB1 S x u w v +
    t₃ * tenParamB3 S x u v w + t₄ * tenParamB3 S x u w v +
    t₅ * tenParamB5 S x u v w + t₆ * tenParamB5 S x u w v +
    t₇ * tenParamB7 S x u v w + t₈ * tenParamB7 S x u w v +
    t₉ * S.leeFormOmega x u * S.η x v * S.η x w +
    t₁₀ * S.leeFormOmega x (S.φ x u) * S.η x v * S.η x w

/-- Deformation tensor `Q` of the `10`-parameter family of almost `φ`-connections (Eq. (2.3)). -/
def tenParamDeformation (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  mkTrilinear (I := I) (tenParamRaw S x t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀)
    (fun u₁ u₂ v w ↦ by
      simp only [tenParamRaw, tenParamB0, tenParamB1, tenParamB3, tenParamB5, tenParamB7,
        map_add, LinearMap.add_apply]; ring)
    (fun r u v w ↦ by
      simp only [tenParamRaw, tenParamB0, tenParamB1, tenParamB3, tenParamB5, tenParamB7,
        map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ w ↦ by
      simp only [tenParamRaw, tenParamB0, tenParamB1, tenParamB3, tenParamB5, tenParamB7,
        map_add, LinearMap.add_apply]; ring)
    (fun r u v w ↦ by
      simp only [tenParamRaw, tenParamB0, tenParamB1, tenParamB3, tenParamB5, tenParamB7,
        map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun u v w₁ w₂ ↦ by
      simp only [tenParamRaw, tenParamB0, tenParamB1, tenParamB3, tenParamB5, tenParamB7,
        map_add, LinearMap.add_apply]; ring)
    (fun r u v w ↦ by
      simp only [tenParamRaw, tenParamB0, tenParamB1, tenParamB3, tenParamB5, tenParamB7,
        map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

theorem tenParamDeformation_def (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w =
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
          S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v +
        t₁ * (S.tensorF x v u w + S.tensorF x (S.φ x v) (S.φ x u) w -
          S.tensorF x v u (S.ξ x) * S.η x w -
          S.tensorF x (S.φ x v) (S.φ x u) (S.ξ x) * S.η x w -
          S.tensorF x v w (S.ξ x) * S.η x u - S.tensorF x (S.ξ x) u w * S.η x v +
          S.η x u * S.η x v * S.leeFormOmega x w) +
        t₂ * (S.tensorF x w u v + S.tensorF x (S.φ x w) (S.φ x u) v -
          S.tensorF x w u (S.ξ x) * S.η x v -
          S.tensorF x (S.φ x w) (S.φ x u) (S.ξ x) * S.η x v -
          S.tensorF x w v (S.ξ x) * S.η x u - S.tensorF x (S.ξ x) u v * S.η x w +
          S.η x u * S.η x w * S.leeFormOmega x v) +
        t₃ * (S.tensorF x v (S.φ x u) w - S.tensorF x (S.φ x v) u w -
          S.tensorF x v (S.φ x u) (S.ξ x) * S.η x w +
          S.tensorF x (S.φ x v) u (S.ξ x) * S.η x w -
          S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u -
          S.tensorF x (S.ξ x) (S.φ x u) w * S.η x v +
          S.η x u * S.η x v * S.leeFormOmega x (S.φ x w)) +
        t₄ * (S.tensorF x w (S.φ x u) v - S.tensorF x (S.φ x w) u v -
          S.tensorF x w (S.φ x u) (S.ξ x) * S.η x v +
          S.tensorF x (S.φ x w) u (S.ξ x) * S.η x v -
          S.tensorF x w (S.φ x v) (S.ξ x) * S.η x u -
          S.tensorF x (S.ξ x) (S.φ x u) v * S.η x w +
          S.η x u * S.η x w * S.leeFormOmega x (S.φ x v)) +
        t₅ * (S.tensorF x (S.φ x v) w (S.ξ x) + S.tensorF x v (S.φ x w) (S.ξ x) -
          S.η x v * S.leeFormOmega x (S.φ x w)) * S.η x u +
        t₆ * (S.tensorF x (S.φ x w) v (S.ξ x) + S.tensorF x w (S.φ x v) (S.ξ x) -
          S.leeFormOmega x (S.φ x v) * S.η x w) * S.η x u +
        t₇ * (S.tensorF x (S.φ x v) (S.φ x w) (S.ξ x) - S.tensorF x v w (S.ξ x) +
          S.η x v * S.leeFormOmega x w) * S.η x u +
        t₈ * (S.tensorF x (S.φ x w) (S.φ x v) (S.ξ x) - S.tensorF x w v (S.ξ x) +
          S.leeFormOmega x v * S.η x w) * S.η x u +
        t₉ * S.leeFormOmega x u * S.η x v * S.η x w +
        t₁₀ * S.leeFormOmega x (S.φ x u) * S.η x v * S.η x w := by
  simp only [tenParamDeformation, mkTrilinear_apply, tenParamRaw, tenParamB0, tenParamB1,
    tenParamB3, tenParamB5, tenParamB7]
  ring

@[simp, grind =]
theorem tenParamDeformation_apply (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w =
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
          S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v +
        t₁ * (S.tensorF x v u w + S.tensorF x (S.φ x v) (S.φ x u) w -
          S.tensorF x v u (S.ξ x) * S.η x w -
          S.tensorF x (S.φ x v) (S.φ x u) (S.ξ x) * S.η x w -
          S.tensorF x v w (S.ξ x) * S.η x u - S.tensorF x (S.ξ x) u w * S.η x v +
          S.η x u * S.η x v * S.leeFormOmega x w) +
        t₂ * (S.tensorF x w u v + S.tensorF x (S.φ x w) (S.φ x u) v -
          S.tensorF x w u (S.ξ x) * S.η x v -
          S.tensorF x (S.φ x w) (S.φ x u) (S.ξ x) * S.η x v -
          S.tensorF x w v (S.ξ x) * S.η x u - S.tensorF x (S.ξ x) u v * S.η x w +
          S.η x u * S.η x w * S.leeFormOmega x v) +
        t₃ * (S.tensorF x v (S.φ x u) w - S.tensorF x (S.φ x v) u w -
          S.tensorF x v (S.φ x u) (S.ξ x) * S.η x w +
          S.tensorF x (S.φ x v) u (S.ξ x) * S.η x w -
          S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u -
          S.tensorF x (S.ξ x) (S.φ x u) w * S.η x v +
          S.η x u * S.η x v * S.leeFormOmega x (S.φ x w)) +
        t₄ * (S.tensorF x w (S.φ x u) v - S.tensorF x (S.φ x w) u v -
          S.tensorF x w (S.φ x u) (S.ξ x) * S.η x v +
          S.tensorF x (S.φ x w) u (S.ξ x) * S.η x v -
          S.tensorF x w (S.φ x v) (S.ξ x) * S.η x u -
          S.tensorF x (S.ξ x) (S.φ x u) v * S.η x w +
          S.η x u * S.η x w * S.leeFormOmega x (S.φ x v)) +
        t₅ * (S.tensorF x (S.φ x v) w (S.ξ x) + S.tensorF x v (S.φ x w) (S.ξ x) -
          S.η x v * S.leeFormOmega x (S.φ x w)) * S.η x u +
        t₆ * (S.tensorF x (S.φ x w) v (S.ξ x) + S.tensorF x w (S.φ x v) (S.ξ x) -
          S.leeFormOmega x (S.φ x v) * S.η x w) * S.η x u +
        t₇ * (S.tensorF x (S.φ x v) (S.φ x w) (S.ξ x) - S.tensorF x v w (S.ξ x) +
          S.η x v * S.leeFormOmega x w) * S.η x u +
        t₈ * (S.tensorF x (S.φ x w) (S.φ x v) (S.ξ x) - S.tensorF x w v (S.ξ x) +
          S.leeFormOmega x v * S.η x w) * S.η x u +
        t₉ * S.leeFormOmega x u * S.η x v * S.η x w +
        t₁₀ * S.leeFormOmega x (S.φ x u) * S.η x v * S.η x w :=
  tenParamDeformation_def S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w

private lemma tenParamDeformation_eq_blocks (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w =
      tenParamB0 S x u v w + t₁ * tenParamB1 S x u v w + t₂ * tenParamB1 S x u w v +
        t₃ * tenParamB3 S x u v w + t₄ * tenParamB3 S x u w v +
        t₅ * tenParamB5 S x u v w + t₆ * tenParamB5 S x u w v +
        t₇ * tenParamB7 S x u v w + t₈ * tenParamB7 S x u w v +
        t₉ * S.leeFormOmega x u * S.η x v * S.η x w +
        t₁₀ * S.leeFormOmega x (S.φ x u) * S.η x v * S.η x w := by
  simp only [tenParamDeformation, mkTrilinear_apply, tenParamRaw]

/-- Smoothness of `tenParamDeformation`. -/
theorem contMDiff_tenParamDeformation [T2Space M]
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x)) :=
  contMDiff_trilinearForm (tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀)
    fun {X Y Z} hX hY hZ ↦ by
      have hF {A B C : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A))
          (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :=
        contMDiff_tensorF_apply S hA hB hC
      have hω {A : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A)) :=
        contMDiff_leeFormOmega_apply S hA
      have hη {A : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A)) := S.contMDiff_η_apply hA
      have hφ {A : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A)) := S.contMDiff_φ_apply hA
      have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
      have hk0 : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ tenParamB0 S x (X x) (Y x) (Z x)) :=
        ((contMDiff_const (c := (1 / 2 : ℝ))).mul ((hF hX (hφ hY) hZ).add
          ((hF hX (hφ hY) hξ).mul (hη hZ)))).sub ((hF hX (hφ hZ) hξ).mul (hη hY))
      have hk12 : ∀ {A B C : Π x : M, TangentSpace I x},
          CMDiff ∞ (T% A) → CMDiff ∞ (T% B) → CMDiff ∞ (T% C) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ tenParamB1 S x (A x) (B x) (C x)) := fun hA hB hC ↦
        (((((((hF hB hA hC).add (hF (hφ hB) (hφ hA) hC)).sub
          ((hF hB hA hξ).mul (hη hC))).sub
          ((hF (hφ hB) (hφ hA) hξ).mul (hη hC))).sub
          ((hF hB hC hξ).mul (hη hA))).sub
          ((hF hξ hA hC).mul (hη hB))).add
          (((hη hA).mul (hη hB)).mul (hω hC)))
      have hk34 : ∀ {A B C : Π x : M, TangentSpace I x},
          CMDiff ∞ (T% A) → CMDiff ∞ (T% B) → CMDiff ∞ (T% C) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ tenParamB3 S x (A x) (B x) (C x)) := fun hA hB hC ↦
        (((((((hF hB (hφ hA) hC).sub (hF (hφ hB) hA hC)).sub
          ((hF hB (hφ hA) hξ).mul (hη hC))).add
          ((hF (hφ hB) hA hξ).mul (hη hC))).sub
          ((hF hB (hφ hC) hξ).mul (hη hA))).sub
          ((hF hξ (hφ hA) hC).mul (hη hB))).add
          (((hη hA).mul (hη hB)).mul (hω (hφ hC))))
      have hk56 : ∀ {B C : Π x : M, TangentSpace I x},
          CMDiff ∞ (T% B) → CMDiff ∞ (T% C) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ tenParamB5 S x (X x) (B x) (C x)) := fun hB hC ↦
        ((((hF (hφ hB) hC hξ).add (hF hB (hφ hC) hξ)).sub
          ((hη hB).mul (hω (hφ hC)))).mul (hη hX))
      have hk78 : ∀ {B C : Π x : M, TangentSpace I x},
          CMDiff ∞ (T% B) → CMDiff ∞ (T% C) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ tenParamB7 S x (X x) (B x) (C x)) := fun hB hC ↦
        ((((hF (hφ hB) (hφ hC) hξ).sub (hF hB hC hξ)).add
          ((hη hB).mul (hω hC))).mul (hη hX))
      have hk9 : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
          t₉ * S.leeFormOmega x (X x) * S.η x (Y x) * S.η x (Z x)) :=
        (((contMDiff_const (c := t₉)).mul (hω hX)).mul (hη hY)).mul (hη hZ)
      have hk10 : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
          t₁₀ * S.leeFormOmega x (S.φ x (X x)) * S.η x (Y x) * S.η x (Z x)) :=
        (((contMDiff_const (c := t₁₀)).mul (hω (hφ hX))).mul (hη hY)).mul (hη hZ)
      have htot :=
        (((((((((hk0.add ((contMDiff_const (c := t₁)).mul (hk12 hX hY hZ))).add
          ((contMDiff_const (c := t₂)).mul (hk12 hX hZ hY))).add
          ((contMDiff_const (c := t₃)).mul (hk34 hX hY hZ))).add
          ((contMDiff_const (c := t₄)).mul (hk34 hX hZ hY))).add
          ((contMDiff_const (c := t₅)).mul (hk56 hY hZ))).add
          ((contMDiff_const (c := t₆)).mul (hk56 hZ hY))).add
          ((contMDiff_const (c := t₇)).mul (hk78 hY hZ))).add
          ((contMDiff_const (c := t₈)).mul (hk78 hZ hY))).add
          hk9).add hk10
      exact htot.congr fun x ↦ by
        simp only [tenParamDeformation_eq_blocks, Pi.add_apply, Pi.mul_apply]

/-- The `10`-parameter family of almost `φ`-connections `∇'` from Theorem 2.1. -/
def tenParamConnection (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  connectionOfDeformation S (tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀)

/-- Smoothness of `tenParamConnection`. -/
instance instContMDiffCovariantDerivative_tenParamConnection [T2Space M]
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative
      (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) ∞ :=
  contMDiffCovariantDerivative_connectionOfDeformation S _
    (contMDiff_tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀)

private lemma tensorF_φ_φ_eq (x : M) (a b c : TangentSpace I x) :
    S.tensorF x a (S.φ x b) (S.φ x c) =
      S.tensorF x a b c - S.tensorF x a (S.ξ x) c * S.η x b -
        S.tensorF x a b (S.ξ x) * S.η x c := by
  have h := S.tensorF_φ_φ x a b c
  linarith

private lemma tensorF_φ_apply_φ_fst (x : M) (a b c : TangentSpace I x) :
    S.tensorF x (S.φ x (S.φ x a)) b c =
      -S.tensorF x a b c + S.η x a * S.tensorF x (S.ξ x) b c := by
  simp only [S.φ_apply_φ, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul]

private lemma tensorF_φ_apply_φ_left (x : M) (a b c : TangentSpace I x) :
    S.tensorF x a (S.φ x (S.φ x b)) c =
      -S.tensorF x a b c + S.η x b * S.tensorF x a (S.ξ x) c := by
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul]

private lemma tensorF_φ_apply_φ_right (x : M) (a b c : TangentSpace I x) :
    S.tensorF x a b (S.φ x (S.φ x c)) =
      -S.tensorF x a b c + S.η x c * S.tensorF x a b (S.ξ x) := by
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul]

private lemma tensorF_φ_right_eq_neg_φ_left (x : M) (a b c : TangentSpace I x) :
    S.tensorF x a b (S.φ x c) =
      -S.tensorF x a (S.φ x b) c + S.η x b * S.tensorF x a (S.ξ x) (S.φ x c) +
        S.η x c * S.tensorF x a (S.φ x b) (S.ξ x) := by
  have h := tensorF_φ_φ_eq S x a (S.φ x b) c
  rw [tensorF_φ_apply_φ_left, S.η_φ, mul_zero, sub_zero] at h
  linarith

private lemma tenParamB0_id (x : M) (u v w : TangentSpace I x) :
    tenParamB0 S x u v (S.φ x w) - tenParamB0 S x u (S.φ x v) w = S.tensorF x u v w := by
  dsimp only [tenParamB0]
  have h1 := tensorF_φ_φ_eq S x u v w
  have h2 := tensorF_φ_apply_φ_left S x u v w
  have h3 := tensorF_φ_apply_φ_left S x u v (S.ξ x)
  have h4 := tensorF_φ_apply_φ_left S x u w (S.ξ x)
  rw [S.tensorF_ξ_ξ, mul_zero, add_zero] at h3 h4
  have hc : S.tensorF x u (S.ξ x) w = S.tensorF x u w (S.ξ x) := S.tensorF_comm_right ..
  simp only [S.η_φ]
  rw [h1, h2, h3, h4, hc]
  ring

private lemma tenParamB1_id (x : M) (a b c : TangentSpace I x) :
    tenParamB1 S x a b (S.φ x c) - tenParamB1 S x a (S.φ x b) c = 0 := by
  dsimp only [tenParamB1]
  have h1 := tensorF_φ_right_eq_neg_φ_left S x b a c
  have h2 := tensorF_φ_φ_eq S x (S.φ x b) a c
  have h3 := tensorF_φ_apply_φ_fst S x b (S.φ x a) c
  have h4 := tensorF_φ_apply_φ_fst S x b (S.φ x a) (S.ξ x)
  have h5 := tensorF_φ_right_eq_neg_φ_left S x (S.ξ x) a c
  have hc1 : S.tensorF x b (S.ξ x) (S.φ x c) = S.tensorF x b (S.φ x c) (S.ξ x) :=
    S.tensorF_comm_right ..
  have hc2 : S.tensorF x (S.φ x b) (S.ξ x) c = S.tensorF x (S.φ x b) c (S.ξ x) :=
    S.tensorF_comm_right ..
  have hω : S.tensorF x (S.ξ x) (S.ξ x) (S.φ x c) = S.leeFormOmega x (S.φ x c) :=
    (S.leeFormOmega_apply ..).symm
  simp only [S.η_φ]
  rw [h1, h2, h3, h4, h5, hc1, hc2, hω]
  ring

private lemma tenParamB3_id (x : M) (a b c : TangentSpace I x) :
    tenParamB3 S x a b (S.φ x c) - tenParamB3 S x a (S.φ x b) c = 0 := by
  dsimp only [tenParamB3]
  have h1 := tensorF_φ_φ_eq S x b a c
  have h2 := tensorF_φ_right_eq_neg_φ_left S x (S.φ x b) a c
  have h3 := tensorF_φ_φ_eq S x (S.ξ x) a c
  have h4 := tensorF_φ_apply_φ_fst S x b a c
  have h5 := tensorF_φ_apply_φ_fst S x b a (S.ξ x)
  have h6 := tensorF_φ_apply_φ_left S x b c (S.ξ x)
  rw [S.tensorF_ξ_ξ, mul_zero, add_zero] at h6
  have hω2 : S.leeFormOmega x (S.φ x (S.φ x c)) = -S.leeFormOmega x c := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, S.leeFormOmega_ξ, smul_zero, add_zero]
  have hc1 : S.tensorF x b (S.ξ x) c = S.tensorF x b c (S.ξ x) := S.tensorF_comm_right ..
  have hc2 : S.tensorF x (S.φ x b) (S.ξ x) (S.φ x c) =
      S.tensorF x (S.φ x b) (S.φ x c) (S.ξ x) := S.tensorF_comm_right ..
  have hωc : S.tensorF x (S.ξ x) (S.ξ x) c = S.leeFormOmega x c := (S.leeFormOmega_apply ..).symm
  simp only [S.η_φ]
  rw [h1, h2, h3, h4, h5, h6, hω2, hc1, hc2, hωc]
  ring

private lemma tenParamB5_id (x : M) (a b c : TangentSpace I x) :
    tenParamB5 S x a b (S.φ x c) - tenParamB5 S x a (S.φ x b) c = 0 := by
  dsimp only [tenParamB5]
  have h1 := tensorF_φ_apply_φ_left S x b c (S.ξ x)
  rw [S.tensorF_ξ_ξ, mul_zero, add_zero] at h1
  have h3 := tensorF_φ_apply_φ_fst S x b c (S.ξ x)
  have hc : S.tensorF x (S.ξ x) c (S.ξ x) = S.leeFormOmega x c := by
    rw [S.tensorF_comm_right, ← S.leeFormOmega_apply]
  have hω2 : S.leeFormOmega x (S.φ x (S.φ x c)) = -S.leeFormOmega x c := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, S.leeFormOmega_ξ, smul_zero, add_zero]
  simp only [S.η_φ]
  rw [h1, h3, hω2, hc]
  ring

private lemma tenParamB7_id (x : M) (a b c : TangentSpace I x) :
    tenParamB7 S x a b (S.φ x c) - tenParamB7 S x a (S.φ x b) c = 0 := by
  dsimp only [tenParamB7]
  have h1 := tensorF_φ_apply_φ_left S x (S.φ x b) c (S.ξ x)
  rw [S.tensorF_ξ_ξ, mul_zero, add_zero] at h1
  have h2 := tensorF_φ_apply_φ_fst S x b (S.φ x c) (S.ξ x)
  have hc : S.tensorF x (S.ξ x) (S.φ x c) (S.ξ x) = S.leeFormOmega x (S.φ x c) := by
    rw [S.tensorF_comm_right, ← S.leeFormOmega_apply]
  simp only [S.η_φ]
  rw [h1, h2, hc]
  ring

/-- **Theorem 2.1**: for every tuple `(t₁, ..., t₁₀) ∈ ℝ¹⁰`, `tenParamConnection`
is an almost `φ`-connection (`∇' φ = 0`). -/
theorem isAlmostPhiConnection_tenParamConnection (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    IsAlmostPhiConnection S (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) := by
  rw [tenParamConnection, isAlmostPhiConnection_connectionOfDeformation_iff]
  intro x u v w
  have hk0 := tenParamB0_id S x u v w
  have hk1 := tenParamB1_id S x u v w
  have hk2 := tenParamB1_id S x u w v
  have hk3 := tenParamB3_id S x u v w
  have hk4 := tenParamB3_id S x u w v
  have hk5 := tenParamB5_id S x u v w
  have hk6 := tenParamB5_id S x u w v
  have hk7 := tenParamB7_id S x u v w
  have hk8 := tenParamB7_id S x u w v
  simp only [tenParamDeformation_eq_blocks, S.η_φ, mul_zero, zero_mul]
  linear_combination -hk0 - t₁ * hk1 + t₂ * hk2 - t₃ * hk3 + t₄ * hk4 -
    t₅ * hk5 + t₆ * hk6 - t₇ * hk7 + t₈ * hk8

/-- Deformation tensor `Q` of the `4`-parameter family (Eq. (2.4)) on
`𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆`-manifolds. -/
def fourParamDeformation (s₁ s₂ s₃ s₄ : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  mkTrilinear (I := I)
    (fun u v w ↦
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
          S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v +
        s₁ * (S.tensorF x v u w + S.tensorF x (S.φ x v) (S.φ x u) w) +
        s₂ * (S.tensorF x v (S.φ x u) w - S.tensorF x (S.φ x v) u w) +
        s₃ * S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u +
        s₄ * S.tensorF x v w (S.ξ x) * S.η x u)
    (fun u₁ u₂ v w ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun r u v w ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ w ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun r u v w ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun u v w₁ w₂ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun r u v w ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

theorem fourParamDeformation_def (s₁ s₂ s₃ s₄ : ℝ) (x : M) (u v w : TangentSpace I x) :
    fourParamDeformation S s₁ s₂ s₃ s₄ x u v w =
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
          S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v +
        s₁ * (S.tensorF x v u w + S.tensorF x (S.φ x v) (S.φ x u) w) +
        s₂ * (S.tensorF x v (S.φ x u) w - S.tensorF x (S.φ x v) u w) +
        s₃ * S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u +
        s₄ * S.tensorF x v w (S.ξ x) * S.η x u :=
  mkTrilinear_apply (I := I) _ _ _ _ _ _ _ u v w

@[simp, grind =]
theorem fourParamDeformation_apply (s₁ s₂ s₃ s₄ : ℝ) (x : M) (u v w : TangentSpace I x) :
    fourParamDeformation S s₁ s₂ s₃ s₄ x u v w =
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
          S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v +
        s₁ * (S.tensorF x v u w + S.tensorF x (S.φ x v) (S.φ x u) w) +
        s₂ * (S.tensorF x v (S.φ x u) w - S.tensorF x (S.φ x v) u w) +
        s₃ * S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u +
        s₄ * S.tensorF x v w (S.ξ x) * S.η x u :=
  fourParamDeformation_def S s₁ s₂ s₃ s₄ x u v w

/-- Smoothness of `fourParamDeformation`. -/
theorem contMDiff_fourParamDeformation [T2Space M] (s₁ s₂ s₃ s₄ : ℝ) :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (fourParamDeformation S s₁ s₂ s₃ s₄ x)) :=
  contMDiff_trilinearForm (fourParamDeformation S s₁ s₂ s₃ s₄) fun {X Y Z} hX hY hZ ↦ by
    have hF {A B C : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A))
        (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :=
      contMDiff_tensorF_apply S hA hB hC
    have hη {A : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A)) := S.contMDiff_η_apply hA
    have hφ {A : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A)) := S.contMDiff_φ_apply hA
    have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
    have htot :=
      ((((((contMDiff_const (c := (1 / 2 : ℝ))).mul
        ((hF hX (hφ hY) hZ).add ((hF hX (hφ hY) hξ).mul (hη hZ)))).sub
        ((hF hX (hφ hZ) hξ).mul (hη hY))).add
        ((contMDiff_const (c := s₁)).mul ((hF hY hX hZ).add (hF (hφ hY) (hφ hX) hZ)))).add
        ((contMDiff_const (c := s₂)).mul ((hF hY (hφ hX) hZ).sub (hF (hφ hY) hX hZ)))).add
        (((contMDiff_const (c := s₃)).mul (hF hY (hφ hZ) hξ)).mul (hη hX))).add
        (((contMDiff_const (c := s₄)).mul (hF hY hZ hξ)).mul (hη hX))
    exact htot.congr fun x ↦ by
      simp only [fourParamDeformation_apply, Pi.add_apply, Pi.mul_apply]

/-- The `4`-parameter family of almost `φ`-connections (Eq. (2.4)) on
`𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆`-manifolds. -/
def fourParamConnection (s₁ s₂ s₃ s₄ : ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  connectionOfDeformation S (fourParamDeformation S s₁ s₂ s₃ s₄)

/-- Smoothness of `fourParamConnection`. -/
instance instContMDiffCovariantDerivative_fourParamConnection [T2Space M]
    (s₁ s₂ s₃ s₄ : ℝ) :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative
      (fourParamConnection S s₁ s₂ s₃ s₄) ∞ :=
  contMDiffCovariantDerivative_connectionOfDeformation S _
    (contMDiff_fourParamDeformation S s₁ s₂ s₃ s₄)

/-- **Corollary 2.1** (Eq. (2.4)): on any normal almost contact B-metric manifold with closed
`η`, the `10`-parameter deformation tensor Eq. (2.3) reduces to the `4`-parameter tensor
Eq. (2.4) with `s₁ = t₁ + t₂`, `s₂ = t₃ + t₄`, `s₃ = 2(t₅ + t₆) - t₃ - t₄`, and
`s₄ = -t₁ - t₂ - 2(t₇ + t₈)`. -/
theorem tenParamDeformation_eq_fourParamDeformation (hS : IsNormal S ∧ IsClosedEta S)
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M) (u v w : TangentSpace I x) :
    tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w =
      fourParamDeformation S (t₁ + t₂) (t₃ + t₄) (2 * (t₅ + t₆) - t₃ - t₄)
        (-t₁ - t₂ - 2 * (t₇ + t₈)) x u v w := by
  obtain ⟨hξ, hω, hanti⟩ := isNormal_and_isClosedEta_implies_tensorF_ξ S hS
  have hcomm := hS.1.tensorF_apply_ξ_comm x
  have hcη := (isClosedEta_iff_tensorF S).1 hS.2 x
  have hφ_swap : ∀ a b, S.tensorF x (S.φ x a) b (S.ξ x) = S.tensorF x a (S.φ x b) (S.ξ x) :=
    fun a b ↦ by rw [hcomm (S.φ x a) b, hcη b a]
  have hN03 := (isNormal_iff_nijenhuis03 S).1 hS.1
  have hN_sym1 : S.tensorF x w u v + S.tensorF x (S.φ x w) (S.φ x u) v =
      S.tensorF x v u w + S.tensorF x (S.φ x v) (S.φ x u) w := by
    have h0 := hN03 x v w (S.φ x u)
    rw [nijenhuis03_eq_tensorF, S.η_φ, mul_zero, mul_zero, sub_zero, add_zero,
      S.tensorF_comm_right x (S.φ x v) w (S.φ x u),
      S.tensorF_comm_right x (S.φ x w) v (S.φ x u),
      S.tensorF_comm_right x v w (S.φ x (S.φ x u)),
      S.tensorF_comm_right x w v (S.φ x (S.φ x u)),
      tensorF_φ_apply_φ_left, tensorF_φ_apply_φ_left, S.tensorF_comm_right x v (S.ξ x) w,
      S.tensorF_comm_right x w (S.ξ x) v, hcomm v w] at h0
    linarith
  have hN_sym2 : S.tensorF x w (S.φ x u) v - S.tensorF x (S.φ x w) u v =
      S.tensorF x v (S.φ x u) w - S.tensorF x (S.φ x v) u w := by
    have h0 := hN03 x v w u
    rw [nijenhuis03_eq_tensorF, S.tensorF_comm_right x (S.φ x v) w u,
      S.tensorF_comm_right x (S.φ x w) v u, S.tensorF_comm_right x v w (S.φ x u),
      S.tensorF_comm_right x w v (S.φ x u), hcη v w] at h0
    linarith
  simp only [tenParamDeformation_apply, fourParamDeformation_apply, hξ, hω, LinearMap.zero_apply,
    hanti, hφ_swap, hcomm, hcη, mul_zero, zero_mul, sub_zero, add_zero]
  rw [hN_sym1, hN_sym2]
  ring

/-- Every connection in the `4`-parameter family (Eq. (2.4)) on a
`𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆`-manifold is an almost `φ`-connection (`∇' φ = 0`). -/
theorem isAlmostPhiConnection_fourParamConnection (hS : IsNormal S ∧ IsClosedEta S)
    (s₁ s₂ s₃ s₄ : ℝ) :
    IsAlmostPhiConnection S (fourParamConnection S s₁ s₂ s₃ s₄) := by
  have heq : fourParamDeformation S s₁ s₂ s₃ s₄ =
      tenParamDeformation S s₁ 0 s₂ 0 ((s₃ + s₂) / 2) 0 (-(s₁ + s₄) / 2) 0 0 0 := by
    ext x u v w
    rw [tenParamDeformation_eq_fourParamDeformation S hS]
    ring_nf
  change IsAlmostPhiConnection S
    (connectionOfDeformation S (fourParamDeformation S s₁ s₂ s₃ s₄))
  rw [heq]
  exact isAlmostPhiConnection_tenParamConnection S s₁ 0 s₂ 0 ((s₃ + s₂) / 2) 0
    (-(s₁ + s₄) / 2) 0 0 0

end AlmostPhi

end Papers.arxiv_1104_5342

