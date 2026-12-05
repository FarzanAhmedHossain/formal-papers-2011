module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Contact.BMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smoothness of Fundamental Tensor, Lee Forms, and Perturbed Connections

Smoothness regularity lemmas for the structural tensors (`∇φ`, `F`, `ω`, `θ`, `θ_full`, `θ^*`)
and connection perturbations `∇ + A` on `TauCeti.Manifold.AlmostContactBMetricStructure`,
supporting the formalization of Marta Teofilova's paper (`arXiv:1104.5342v1`).

## Main declarations

In `Papers.«arxiv-1104.5342»`:
- `covDerivPhiCLM`, `contMDiff_covDerivPhiCLM`, `contMDiff_covDerivPhi_apply`,
  `mdifferentiableAt_covDerivPhi_apply`.
- `tensorFCLM`, `contMDiff_tensorFCLM`, `contMDiff_tensorF_apply`,
  `mdifferentiableAt_tensorF_apply`.
- `leeFormOmegaCLM`, `contMDiff_leeFormOmegaCLM`, `contMDiff_leeFormOmega_apply`,
  `mdifferentiableAt_leeFormOmega_apply`.
- `leeFormThetaCLM`, `leeFormThetaFullCLM`, `leeFormThetaStarCLM`, with global `ContMDiff`
  and pointwise `MDiffAt` evaluation lemmas.
- `contMDiff_trilinearForm`, `contMDiff_bilinearEndo`, `mdifferentiableAt_covector_apply`.
- `contMDiffCovariantDerivative_addOneForm`, `isTorsionFree_addOneForm_iff`,
  `curvatureTensor_addOneForm_apply`.

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 1 (smoothness of
  structural tensors) and Section 2–3 (`addOneForm` connection and curvature identities).
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

open TauCeti TauCeti.Manifold

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- Reusable smoothness criterion for sections of `Hom(TM, Hom(TM, TM))`. -/
theorem contMDiff_bilinearEndo [T2Space M]
    (T : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hT : ∀ {X Y : Π x : M, TangentSpace I x},
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% fun x ↦ T x (X x) (Y x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
        (T x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Y hY ↦ ?_
  exact hT hX hY

/-- Reusable smoothness criterion for sections of `Hom(TM, Hom(TM, Hom(TM, ℝ)))`. -/
theorem contMDiff_trilinearForm [T2Space M]
    (T : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hT : ∀ {X Y Z : Π x : M, TangentSpace I x},
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ T x (X x) (Y x) (Z x))) :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (T x)) := by
  intro _ _ _ _ _ _
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Y hY ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Z hZ x ↦ ?_
  exact (contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, hT hX hY hZ x⟩).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ rfl)

omit [FiniteDimensional ℝ E] in
/-- Evaluating a smooth covector field at a vector field differentiable at `x` yields a function
differentiable at `x`. -/
theorem mdifferentiableAt_covector_apply
    {α : ∀ y : M, TangentSpace I y →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    {Z : Π y : M, TangentSpace I y} {x : M} (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ α y (Z y)) x := by
  have h := ((hα x).mdifferentiableAt (by simp)).clm_bundle_apply hZ
  have h2 := ((trivializationAt ℝ (Bundle.Trivial M ℝ) x).mdifferentiableAt_section_iff I _
    (mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x)).mp h
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)

/-- The covariant derivative `∇φ` packaged as a continuous bilinear map at each point `x : M`. -/
def covDerivPhiCLM (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  S.cov.hom S.cov S.φCLM x

theorem covDerivPhiCLM_def (x : M) :
    covDerivPhiCLM S x = S.cov.hom S.cov S.φCLM x := by rfl

@[simp, grind =]
theorem covDerivPhiCLM_apply (x : M) (u v : TangentSpace I x) :
    covDerivPhiCLM S x u v = S.covDerivPhi x u v := by
  rw [covDerivPhiCLM_def, S.covDerivPhi_def]; rfl

/-- The covariant derivative `∇φ` is a `C^∞` section of `Hom(TM, Hom(TM, TM))`. -/
theorem contMDiff_covDerivPhiCLM [T2Space M] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
        (covDerivPhiCLM S x)) :=
  CovariantDerivative.contMDiff_hom S.cov S.cov S.contMDiff_φ

/-- Evaluating `∇φ` on two smooth vector fields gives a smooth vector field. -/
theorem contMDiff_covDerivPhi_apply [T2Space M] {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun x ↦ S.covDerivPhi x (X x) (Y x)) := by
  have h := ((contMDiff_covDerivPhiCLM S).clm_bundle_apply hX).clm_bundle_apply hY
  exact h.congr fun x ↦ congrArg (TotalSpace.mk' E x) (covDerivPhiCLM_apply S x (X x) (Y x)).symm

/-- Evaluating `∇φ` on two vector fields differentiable at `x` gives a vector field
differentiable at `x`. -/
theorem mdifferentiableAt_covDerivPhi_apply [T2Space M] {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% fun y ↦ S.covDerivPhi y (X y) (Y y)) x := by
  have h := (((contMDiff_covDerivPhiCLM S x).mdifferentiableAt (by simp)).clm_bundle_apply
    hX).clm_bundle_apply hY
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    congrArg (TotalSpace.mk' E y) (covDerivPhiCLM_apply S y (X y) (Y y)).symm)

/-- The fundamental `(0, 3)`-tensor `F` packaged as a continuous trilinear map at each `x : M`. -/
def tensorFCLM (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun v := S.metric x (S.covDerivPhi x u v)
          map_add' v₁ v₂ := by simp only [map_add]
          map_smul' r v := by simp only [map_smul, RingHom.id_apply] }
      map_add' u₁ u₂ := by
        ext v w
        simp only [map_add, LinearMap.add_apply, add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' r u := by
        ext v w
        simp only [map_smul, LinearMap.smul_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply] }

@[simp, grind =]
theorem tensorFCLM_apply (x : M) (u v w : TangentSpace I x) :
    tensorFCLM S x u v w = S.tensorF x u v w := by
  simp only [tensorFCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    S.tensorF_apply_eq]

/-- The fundamental tensor `F` is a `C^∞` section of the iterated Hom bundle. -/
theorem contMDiff_tensorFCLM [T2Space M] :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (tensorFCLM S x)) :=
  contMDiff_trilinearForm (tensorFCLM S) fun {X Y Z} hX hY hZ ↦ by
    have hfg := (S.metric.contMDiff.clm_bundle_apply
      (contMDiff_covDerivPhi_apply S hX hY)).clm_bundle_apply hZ
    intro x
    have hx := (contMDiffAt_totalSpace_iff.mp (hfg x)).2
    exact hx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [tensorFCLM_apply, S.tensorF_apply_eq]; rfl)

/-- Evaluating `F` on three smooth vector fields gives a smooth real-valued function. -/
theorem contMDiff_tensorF_apply [T2Space M] {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.tensorF x (X x) (Y x) (Z x)) := by
  have hfg := (S.metric.contMDiff.clm_bundle_apply
    (contMDiff_covDerivPhi_apply S hX hY)).clm_bundle_apply hZ
  intro x
  have hx := (contMDiffAt_totalSpace_iff.mp (hfg x)).2
  exact hx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [S.tensorF_apply_eq]; rfl)

/-- Evaluating `F` on three vector fields differentiable at `x` gives a function differentiable
at `x`. -/
theorem mdifferentiableAt_tensorF_apply [T2Space M] {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ S.tensorF y (X y) (Y y) (Z y)) x := by
  have heq : (fun y ↦ S.tensorF y (X y) (Y y) (Z y)) =
      fun y ↦ S.metric y (S.covDerivPhi y (X y) (Y y)) (Z y) :=
    funext fun y ↦ S.tensorF_apply_eq y (X y) (Y y) (Z y)
  rw [heq]
  exact S.metric.mdifferentiableAt_apply (mdifferentiableAt_covDerivPhi_apply S hX hY) hZ

/-- The Lee `1`-form `ω` packaged as a continuous covector at each point. -/
def leeFormOmegaCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (S.leeFormOmega x)

@[simp, grind =]
theorem leeFormOmegaCLM_apply (x : M) (z : TangentSpace I x) :
    leeFormOmegaCLM S x z = S.leeFormOmega x z := by rfl

/-- The Lee `1`-form `ω` is a `C^∞` section of `T^* M`. -/
theorem contMDiff_leeFormOmegaCLM [T2Space M] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (leeFormOmegaCLM S x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Z hZ ↦ ?_
  have h := contMDiff_tensorF_apply S S.contMDiff_ξ S.contMDiff_ξ hZ
  intro x
  exact (contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, h x⟩).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp; rfl)

/-- Evaluating `ω` on a smooth vector field gives a smooth function. -/
theorem contMDiff_leeFormOmega_apply [T2Space M] {Z : Π x : M, TangentSpace I x}
    (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormOmega x (Z x)) := fun x ↦
  (contMDiffAt_totalSpace_iff.mp ((contMDiff_leeFormOmegaCLM S).clm_bundle_apply hZ x)).2

/-- Evaluating `ω` on a vector field differentiable at `x` gives a function differentiable
at `x`. -/
theorem mdifferentiableAt_leeFormOmega_apply [T2Space M] {Z : Π y : M, TangentSpace I y} {x : M}
    (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ S.leeFormOmega y (Z y)) x :=
  mdifferentiableAt_covector_apply (contMDiff_leeFormOmegaCLM S) hZ

/-- The horizontal Lee `1`-form `θ` packaged as a continuous covector at each point. -/
def leeFormThetaCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (S.leeFormTheta x)

@[simp, grind =]
theorem leeFormThetaCLM_apply (x : M) (z : TangentSpace I x) :
    leeFormThetaCLM S x z = S.leeFormTheta x z := by rfl

/-- The full-trace Lee `1`-form `θ_full` packaged as a continuous covector at each point. -/
def leeFormThetaFullCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (S.leeFormThetaFull x)

@[simp, grind =]
theorem leeFormThetaFullCLM_apply (x : M) (z : TangentSpace I x) :
    leeFormThetaFullCLM S x z = S.leeFormThetaFull x z := by rfl

/-- The associated Lee `1`-form `θ^*` packaged as a continuous covector at each point. -/
def leeFormThetaStarCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (S.leeFormThetaStar x)

@[simp, grind =]
theorem leeFormThetaStarCLM_apply (x : M) (z : TangentSpace I x) :
    leeFormThetaStarCLM S x z = S.leeFormThetaStar x z := by rfl

private theorem contMDiff_horizProj_apply {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.horizProj x (X x)) := by
  have h := hX.sub_section ((S.contMDiff_η_apply hX).smul_section S.contMDiff_ξ)
  exact h.congr fun x ↦ congrArg (TotalSpace.mk' E x) (by rw [S.horizProj_apply]; rfl)

private theorem contMDiff_leeForm_traces_apply [T2Space M] {Z : Π x : M, TangentSpace I x}
    (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormTheta x (Z x)) ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormThetaFull x (Z x)) ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormThetaStar x (Z x)) := by
  have hpt : ∀ x₀ : M,
      ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormTheta x (Z x)) x₀ ∧
      ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormThetaFull x (Z x)) x₀ ∧
      ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormThetaStar x (Z x)) x₀ := by
    intro x₀
    let e := trivializationAt E (TangentSpace I) x₀
    let b := Module.finBasis ℝ E
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E _ x₀
    have hnhds : e.baseSet ∈ 𝓝 x₀ := e.open_baseSet.mem_nhds hx₀
    obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp hnhds
    let X : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
      fun i ↦ (ρ : M → ℝ) • e.localFrame b i
    have hX (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (X i)) :=
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
        (e.contMDiffOn_localFrame_baseSet ∞ b i)
    let α : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y →L[ℝ] ℝ :=
      fun i y ↦ ρ y • (e.localFrameCoeff I b i y).toContinuousLinearMap
    have hα (i : Fin (Module.finrank ℝ E)) :
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α i y)) := by
      refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun W hW ↦ ?_
      intro y
      refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩
      by_cases hy : y ∈ e.baseSet
      · exact ((ρ.contMDiff y).mul
          (contMDiffAt_localFrameCoeff b hy (hW y) i)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by simp [α, smul_eq_mul])
      · have hnot : y ∉ _root_.tsupport ρ := fun hm ↦ hy (hρ hm)
        have h0 : (fun z ↦ α i z (W z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
          simp [α, hz]
        exact contMDiffAt_const.congr_of_eventuallyEq h0
    let D : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
      fun i y ↦ S.metric.sharp y (α i y)
    have hD (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (D i)) :=
      S.metric.contMDiff_sharp le_rfl (hα i)
    have hV : {y | ρ y = 1} ∩ e.baseSet ∈ 𝓝 x₀ :=
      Filter.inter_mem ρ.eventuallyEq_one hnhds
    have hframe : ∀ᶠ y in 𝓝 x₀, ∃ hy : y ∈ e.baseSet,
        (∀ j, X j y = e.basisAt b hy j) ∧
        (∀ i j, (S.metric y).toBilinForm (e.basisAt b hy i) (D j y) =
          if i = j then 1 else 0) := by
      filter_upwards [hV] with y ⟨hρy, hy⟩
      refine ⟨hy, fun j ↦ ?_, fun i j ↦ ?_⟩
      · have h1 : (ρ : M → ℝ) y = 1 := hρy
        simp [X, h1, e.localFrame_apply_of_mem_baseSet b hy]
      · rw [ContinuousLinearMap.toBilinForm_apply, S.metric.apply_comm, S.metric.apply_sharp_apply]
        have h1 : (ρ : M → ℝ) y = 1 := hρy
        simp only [α, h1, one_smul]
        change (e.localFrameCoeff I b j y) (e.basisAt b hy i) = if i = j then 1 else 0
        rw [TauCeti.Manifold.localFrameCoeff_basisAt b hy j i]; simp only [eq_comm]
    have hEqTheta : (fun y ↦ S.leeFormTheta y (Z y)) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ i, S.tensorF y (S.horizProj y (X i y)) (S.horizProj y (D i y)) (Z y) := by
      filter_upwards [hframe] with y ⟨hy, hX_eq, hd⟩
      rw [S.leeFormTheta_def]
      convert (LinearMap.BilinForm.metricTrace_eq_sum_of_dual (S.metric.symm y)
        (S.metric.nondegenerate y) _ (e.basisAt b hy) (fun j ↦ D j y) hd) using 2 with i _
      simp [hX_eq]
    have hEqThetaFull : (fun y ↦ S.leeFormThetaFull y (Z y)) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ i, S.tensorF y (X i y) (D i y) (Z y) := by
      filter_upwards [hframe] with y ⟨hy, hX_eq, hd⟩
      rw [S.leeFormThetaFull_def]
      convert (LinearMap.BilinForm.metricTrace_eq_sum_of_dual (S.metric.symm y)
        (S.metric.nondegenerate y) _ (e.basisAt b hy) (fun j ↦ D j y) hd) using 2 with i _
      simp [hX_eq]
    have hEqThetaStar : (fun y ↦ S.leeFormThetaStar y (Z y)) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ i, S.tensorF y (X i y) (S.φ y (D i y)) (Z y) := by
      filter_upwards [hframe] with y ⟨hy, hX_eq, hd⟩
      rw [S.leeFormThetaStar_def]
      convert (LinearMap.BilinForm.metricTrace_eq_sum_of_dual (S.metric.symm y)
        (S.metric.nondegenerate y) _ (e.basisAt b hy) (fun j ↦ D j y) hd) using 2 with i _
      simp [hX_eq]
    refine ⟨?_, ?_, ?_⟩
    · refine (ContMDiffAt.sum fun i _ ↦ (contMDiff_tensorF_apply S
        (contMDiff_horizProj_apply S (hX i)) (contMDiff_horizProj_apply S (hD i))
        hZ) x₀).congr_of_eventuallyEq hEqTheta
    · refine (ContMDiffAt.sum fun i _ ↦
        (contMDiff_tensorF_apply S (hX i) (hD i) hZ) x₀).congr_of_eventuallyEq hEqThetaFull
    · refine (ContMDiffAt.sum fun i _ ↦
        (contMDiff_tensorF_apply S (hX i) (S.contMDiff_φ_apply (hD i)) hZ) x₀).congr_of_eventuallyEq
          hEqThetaStar
  exact ⟨fun x ↦ (hpt x).1, fun x ↦ (hpt x).2.1, fun x ↦ (hpt x).2.2⟩

/-- The horizontal Lee `1`-form `θ` is a `C^∞` section of `T^* M`. -/
theorem contMDiff_leeFormThetaCLM [T2Space M] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (leeFormThetaCLM S x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff _).2 fun _Z hZ x ↦
    contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, (contMDiff_leeForm_traces_apply S hZ).1 x⟩

/-- The full-trace Lee `1`-form `θ_full` is a `C^∞` section of `T^* M`. -/
theorem contMDiff_leeFormThetaFullCLM [T2Space M] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (leeFormThetaFullCLM S x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff _).2 fun _Z hZ x ↦
    contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, (contMDiff_leeForm_traces_apply S hZ).2.1 x⟩

/-- The associated Lee `1`-form `θ^*` is a `C^∞` section of `T^* M`. -/
theorem contMDiff_leeFormThetaStarCLM [T2Space M] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (leeFormThetaStarCLM S x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff _).2 fun _Z hZ x ↦
    contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, (contMDiff_leeForm_traces_apply S hZ).2.2 x⟩

/-- Evaluating `θ` on a smooth vector field gives a smooth function. -/
theorem contMDiff_leeFormTheta_apply [T2Space M] {Z : Π x : M, TangentSpace I x}
    (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormTheta x (Z x)) :=
  (contMDiff_leeForm_traces_apply S hZ).1

/-- Evaluating `θ` on a vector field differentiable at `x` gives a function differentiable
at `x`. -/
theorem mdifferentiableAt_leeFormTheta_apply [T2Space M] {Z : Π y : M, TangentSpace I y} {x : M}
    (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ S.leeFormTheta y (Z y)) x :=
  mdifferentiableAt_covector_apply (contMDiff_leeFormThetaCLM S) hZ

/-- Evaluating `θ^*` on a smooth vector field gives a smooth function. -/
theorem contMDiff_leeFormThetaStar_apply [T2Space M] {Z : Π x : M, TangentSpace I x}
    (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormThetaStar x (Z x)) :=
  (contMDiff_leeForm_traces_apply S hZ).2.2

/-- Evaluating `θ^*` on a vector field differentiable at `x` gives a function differentiable
at `x`. -/
theorem mdifferentiableAt_leeFormThetaStar_apply [T2Space M] {Z : Π y : M, TangentSpace I y}
    {x : M} (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ S.leeFormThetaStar y (Z y)) x :=
  mdifferentiableAt_covector_apply (contMDiff_leeFormThetaStarCLM S) hZ

omit [FiniteDimensional ℝ E] in
/-- Perturbing a `C^∞` tangent covariant derivative by a `C^∞` endomorphism-valued `1`-form
produces a `C^∞` covariant derivative. -/
theorem contMDiffCovariantDerivative_addOneForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x (A x))) :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative (cov.addOneForm A) ∞ :=
  ⟨{ contMDiff := fun {σ} hσ ↦
      ((_root_.CovariantDerivative.ContMDiffCovariantDerivative.contMDiff (cov := cov)
        (k := ∞)).contMDiff hσ).add_section
        (hA.contMDiffOn.clm_bundle_apply (hσ.of_le (by simp))) }⟩

/-- `S.cov.addOneForm A` is torsion-free iff `A` is symmetric in its two tangent arguments. -/
theorem isTorsionFree_addOneForm_iff
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    (S.cov.addOneForm A).IsTorsionFree ↔
      ∀ (x : M) (u v : TangentSpace I x), A x u v = A x v u := by
  constructor
  · intro ht x u v
    let X := extend E u
    let Y := extend E v
    have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
    have hX0 : X x = u := extend_apply_self ..
    have hY0 : Y x = v := extend_apply_self ..
    have h1 := ((CovariantDerivative.isTorsionFree_iff _).1 ht) hX hY
    have h2 := S.cov.torsion_eq_zero_iff.mp S.isLeviCivitaConnection.torsion hX hY
    simp only [CovariantDerivative.addOneForm_apply, add_apply, hX0, hY0] at h1
    simp only [hX0, hY0] at h2
    rw [← h2] at h1
    have hsub : A x v u - A x u v = 0 := by
      have := sub_eq_zero.mpr h1
      abel_nf at this ⊢
      exact this
    exact (sub_eq_zero.mp hsub).symm
  · exact fun hA ↦ CovariantDerivative.isTorsionFree_addOneForm
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero S.cov).mpr
        S.isLeviCivitaConnection.torsion) hA

/-- Curvature formula for a perturbed connection `S.cov.addOneForm A` on smooth sections
`X, Y, Z`. -/
theorem curvatureTensor_addOneForm_apply [T2Space M]
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative (S.cov.addOneForm A) ∞]
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (x : M)
    (hAX : MDiffAt (T% fun y ↦ A y (Z y) (X y)) x)
    (hAY : MDiffAt (T% fun y ↦ A y (Z y) (Y y)) x) :
    (S.cov.addOneForm A).curvatureTensor x (X x) (Y x) (Z x) =
      S.cov.curvatureTensor x (X x) (Y x) (Z x) +
        (S.cov (fun y ↦ A y (Z y) (Y y)) x (X x) - A x (S.cov Z x (X x)) (Y x) -
          A x (Z x) (S.cov Y x (X x))) -
        (S.cov (fun y ↦ A y (Z y) (X y)) x (Y x) - A x (S.cov Z x (Y x)) (X x) -
          A x (Z x) (S.cov X x (Y x))) +
        (A x (A x (Z x) (Y x)) (X x) - A x (A x (Z x) (X x)) (Y x)) := by
  have hX' : MDiffAt (T% X) x := hX.mdifferentiable (by simp) x
  have hY' : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  have hXZ : MDiffAt (T% fun y ↦ S.cov Z y (X y)) x :=
    (_root_.CovariantDerivative.contMDiff_apply S.cov hX hZ).mdifferentiable (by simp) x
  have hYZ : MDiffAt (T% fun y ↦ S.cov Z y (Y y)) x :=
    (_root_.CovariantDerivative.contMDiff_apply S.cov hY hZ).mdifferentiable (by simp) x
  rw [(S.cov.addOneForm A).curvatureTensor_apply x hX hY hZ,
    CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero S.cov
      S.isLeviCivitaConnection.torsion A hX' hY' hXZ hYZ hAX hAY,
    ← S.cov.curvatureTensor_apply x hX hY hZ]

end Smoothness

end Papers.arxiv_1104_5342
