module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5342.Smoothness
public import PaperLib.Geometry.Contact.BMetricGMG
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Nijenhuis Tensors, Normality, Closed `η`, and GMG Classification

Formalization of the first half of Section 1 of Marta Teofilova's paper (`arXiv:1104.5342v1`):
- the Nijenhuis tensor `N`, normality (`N = 0`), closedness of `η` (`dη = 0`), and the
  characterization `(IsNormal S ∧ IsClosedEta S) ↔ S.IsInGMGClassSet {0, 1, 3, 4, 5}`.

## Main declarations

In `Papers.«arxiv-1104.5342»`:
- **Nijenhuis tensor (`(1, 2)` and `(0, 3)`)**:
  `nijenhuisTensor`, `nijenhuisTensor_eq_mlieBracket`, `nijenhuis03`, `nijenhuis03_eq_tensorF`,
  `contMDiff_nijenhuisTensor`, `contMDiff_nijenhuis03`.
- **Normality (`N = 0`), closed `η` (`dη = 0`), and GMG characterization**:
  `IsNormal`, `IsNormal.leeFormOmega_eq_zero`, `IsNormal.tensorF_apply_ξ_comm`,
  `IsNormal.tensorF_φ_φ_ξ`, `etaForm`, `IsClosedEta`, `isClosedEta_iff_metric_cov_ξ`,
  `isClosedEta_iff_tensorF`, `isNormal_and_isClosedEta_iff_isInGMGClassSet`,
  `isNormal_and_isClosedEta_implies_tensorF_ξ`, `isNormal_and_isClosedEta_of_isF4`,
  `isNormal_and_isClosedEta_of_isF5`.

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 1 (Preliminaries),
  Eqs. (1.4) and (1.5), and the characterization of `N = dη = 0`.
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

open TauCeti TauCeti.Manifold

section Nijenhuis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- The **Nijenhuis `(1, 2)`-tensor** of an almost contact B-metric structure:
`N(u, v) = (∇_{φ u} φ) v - (∇_{φ v} φ) u - φ((∇_u φ) v) + φ((∇_v φ) u)
  + (g(∇_u ξ, v) - g(∇_v ξ, u)) ξ`. -/
def nijenhuisTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    LinearMap.mk₂ ℝ (fun u v ↦
      S.covDerivPhi x (S.φ x u) v - S.covDerivPhi x (S.φ x v) u -
        S.φ x (S.covDerivPhi x u v) + S.φ x (S.covDerivPhi x v u) +
        (S.metric x (S.cov S.ξ x u) v - S.metric x (S.cov S.ξ x v) u) • S.ξ x)
      (fun u₁ u₂ v ↦ by
        simp only [map_add, LinearMap.add_apply, add_apply, add_smul, sub_smul]; module)
      (fun r u v ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul, smul_sub, smul_add,
          ← mul_smul]; module)
      (fun u v₁ v₂ ↦ by
        simp only [map_add, LinearMap.add_apply, add_apply, add_smul, sub_smul]; module)
      (fun r u v ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul, smul_sub, smul_add,
          ← mul_smul]; module)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

theorem nijenhuisTensor_def (x : M) (u v : TangentSpace I x) :
    nijenhuisTensor S x u v =
      S.covDerivPhi x (S.φ x u) v - S.covDerivPhi x (S.φ x v) u -
        S.φ x (S.covDerivPhi x u v) + S.φ x (S.covDerivPhi x v u) +
        (S.metric x (S.cov S.ξ x u) v - S.metric x (S.cov S.ξ x v) u) • S.ξ x := by
  simp [nijenhuisTensor]

@[simp, grind =]
theorem nijenhuisTensor_apply (x : M) (u v : TangentSpace I x) :
    nijenhuisTensor S x u v =
      S.covDerivPhi x (S.φ x u) v - S.covDerivPhi x (S.φ x v) u -
        S.φ x (S.covDerivPhi x u v) + S.φ x (S.covDerivPhi x v u) +
        (S.metric x (S.cov S.ξ x u) v - S.metric x (S.cov S.ξ x v) u) • S.ξ x :=
  nijenhuisTensor_def S x u v

theorem nijenhuisTensor_antisymm (x : M) (u v : TangentSpace I x) :
    nijenhuisTensor S x u v = -nijenhuisTensor S x v u := by
  rw [nijenhuisTensor_apply, nijenhuisTensor_apply]; module

theorem nijenhuisTensor_self (x : M) (u : TangentSpace I x) :
    nijenhuisTensor S x u u = 0 := by
  rw [nijenhuisTensor_apply]; simp

/-- Smoothness of `nijenhuisTensor` as a section of `Hom(TM, Hom(TM, TM))`. -/
theorem contMDiff_nijenhuisTensor [T2Space M] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
        (nijenhuisTensor S x)) :=
  contMDiff_bilinearEndo (nijenhuisTensor S) fun {X Y} hX hY ↦ by
    have h1 := contMDiff_covDerivPhi_apply S (S.contMDiff_φ_apply hX) hY
    have h2 := contMDiff_covDerivPhi_apply S (S.contMDiff_φ_apply hY) hX
    have h3 := S.contMDiff_φ_apply (contMDiff_covDerivPhi_apply S hX hY)
    have h4 := S.contMDiff_φ_apply (contMDiff_covDerivPhi_apply S hY hX)
    have hcovξ : CMDiff ∞ (T% fun x ↦ S.cov S.ξ x (X x)) :=
      _root_.CovariantDerivative.contMDiff_apply S.cov hX S.contMDiff_ξ
    have hcovξY : CMDiff ∞ (T% fun x ↦ S.cov S.ξ x (Y x)) :=
      _root_.CovariantDerivative.contMDiff_apply S.cov hY S.contMDiff_ξ
    have hs1 : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.metric x (S.cov S.ξ x (X x)) (Y x)) := fun x ↦
      (contMDiffAt_totalSpace_iff.mp ((S.metric.contMDiff.clm_bundle_apply hcovξ).clm_bundle_apply
        hY x)).2
    have hs2 : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.metric x (S.cov S.ξ x (Y x)) (X x)) := fun x ↦
      (contMDiffAt_totalSpace_iff.mp ((S.metric.contMDiff.clm_bundle_apply hcovξY).clm_bundle_apply
        hX x)).2
    have h5 := (hs1.sub hs2).smul_section S.contMDiff_ξ
    have htot := (((h1.sub_section h2).sub_section h3).add_section h4).add_section h5
    exact htot.congr fun x ↦ congrArg (TotalSpace.mk' E x) (by simp; rfl)

/-- The Nijenhuis tensor agrees with the classical Lie-bracket formula
`φ² [X, Y] + [φ X, φ Y] - φ [φ X, Y] - φ [X, φ Y] + (dη)(X, Y) ξ`. -/
theorem nijenhuisTensor_eq_mlieBracket {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    nijenhuisTensor S x (X x) (Y x) =
      S.φ x (S.φ x (mlieBracket I X Y x)) +
        mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x -
        S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
        S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x) +
        (mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
          mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x)) • S.ξ x := by
  have ht {U V : Π y : M, TangentSpace I y} {z : M}
      (hU : MDiffAt (T% U) z) (hV : MDiffAt (T% V) z) :
      S.cov V z (U z) - S.cov U z (V z) = mlieBracket I U V z :=
    (S.cov.torsion_eq_zero_iff.mp S.isLeviCivitaConnection.torsion) hU hV
  have hφX : MDiffAt (T% fun y ↦ S.φ y (X y)) x := S.mdifferentiableAt_φ_apply hX
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hbrXY : mlieBracket I X Y x = S.cov Y x (X x) - S.cov X x (Y x) := (ht hX hY).symm
  have hbrφXφY : mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x =
      S.cov (fun y ↦ S.φ y (Y y)) x (S.φ x (X x)) -
        S.cov (fun y ↦ S.φ y (X y)) x (S.φ x (Y x)) := (ht hφX hφY).symm
  have hbrφXY : mlieBracket I (fun y ↦ S.φ y (X y)) Y x =
      S.cov Y x (S.φ x (X x)) - S.cov (fun y ↦ S.φ y (X y)) x (Y x) := (ht hφX hY).symm
  have hbrXφY : mlieBracket I X (fun y ↦ S.φ y (Y y)) x =
      S.cov (fun y ↦ S.φ y (Y y)) x (X x) - S.cov X x (S.φ x (Y x)) := (ht hX hφY).symm
  have hη1 := S.covDerivEta_eq hY (X x)
  have hη2 := S.covDerivEta_eq hX (Y x)
  have hdp1 := S.covDerivPhi_apply hY (S.φ x (X x))
  have hdp2 := S.covDerivPhi_apply hX (S.φ x (Y x))
  have hdp3 := S.covDerivPhi_apply hY (X x)
  have hdp4 := S.covDerivPhi_apply hX (Y x)
  rw [nijenhuisTensor_apply, hdp1, hdp2, hdp3, hdp4, hbrXY, hbrφXφY, hbrφXY, hbrXφY]
  have hηbr : mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) -
      S.η x (S.cov Y x (X x) - S.cov X x (Y x)) =
      S.metric x (S.cov S.ξ x (X x)) (Y x) - S.metric x (S.cov S.ξ x (Y x)) (X x) := by
    rw [map_sub]; linarith
  rw [hηbr, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub]
  abel

/-- The `(0, 3)`-Nijenhuis tensor `N(u, v, w) = g(N(u, v), w)`. -/
def nijenhuis03 (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun v := S.metric x (nijenhuisTensor S x u v)
          map_add' v₁ v₂ := by simp only [map_add]
          map_smul' r v := by simp only [map_smul, RingHom.id_apply] }
      map_add' u₁ u₂ := by
        ext v w
        simp only [map_add, add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' r u := by
        ext v w
        simp only [map_smul, smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply] }

theorem nijenhuis03_def (x : M) (u v w : TangentSpace I x) :
    nijenhuis03 S x u v w = S.metric x (nijenhuisTensor S x u v) w := by
  simp only [nijenhuis03, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

@[simp, grind =]
theorem nijenhuis03_apply (x : M) (u v w : TangentSpace I x) :
    nijenhuis03 S x u v w = S.metric x (nijenhuisTensor S x u v) w :=
  nijenhuis03_def S x u v w

/-- Expression of the `(0, 3)`-Nijenhuis tensor in terms of `F`:
`N(u, v, w) = F(φ u, v, w) - F(φ v, u, w) - F(u, v, φ w) + F(v, u, φ w)
  + F(u, φ v, ξ) η(w) - F(v, φ u, ξ) η(w)`. -/
theorem nijenhuis03_eq_tensorF (x : M) (u v w : TangentSpace I x) :
    nijenhuis03 S x u v w =
      S.tensorF x (S.φ x u) v w - S.tensorF x (S.φ x v) u w -
        S.tensorF x u v (S.φ x w) + S.tensorF x v u (S.φ x w) +
        S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w -
        S.tensorF x v (S.φ x u) (S.ξ x) * S.η x w := by
  rw [nijenhuis03_apply, nijenhuisTensor_apply]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.metric_φ_apply, ← S.tensorF_apply_eq, ← S.tensorF_φ_left_ξ]
  ring

theorem nijenhuis03_antisymm_left (x : M) (u v w : TangentSpace I x) :
    nijenhuis03 S x u v w = -nijenhuis03 S x v u w := by
  rw [nijenhuis03_apply, nijenhuis03_apply, nijenhuisTensor_antisymm, map_neg, neg_apply]

/-- Smoothness of `nijenhuis03` as a section of the trilinear Hom bundle. -/
theorem contMDiff_nijenhuis03 [T2Space M] :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (nijenhuis03 S x)) :=
  contMDiff_trilinearForm (nijenhuis03 S) fun {X Y Z} hX hY hZ x ↦ by
    have hN := ((contMDiff_nijenhuisTensor S).clm_bundle_apply hX).clm_bundle_apply hY
    have h1 := (contMDiffAt_totalSpace_iff.mp
      ((S.metric.contMDiff.clm_bundle_apply hN).clm_bundle_apply hZ x)).2
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)

/-- An almost contact B-metric manifold is **normal** if `N = 0` everywhere. -/
def IsNormal : Prop := ∀ (x : M) (u v : TangentSpace I x), nijenhuisTensor S x u v = 0

theorem isNormal_def :
    IsNormal S ↔ ∀ (x : M) (u v : TangentSpace I x), nijenhuisTensor S x u v = 0 := Iff.rfl

@[simp, grind =]
theorem isNormal_iff :
    IsNormal S ↔ ∀ (x : M) (u v : TangentSpace I x), nijenhuisTensor S x u v = 0 := Iff.rfl

/-- Normality is equivalent to vanishing of the `(0, 3)`-Nijenhuis tensor. -/
theorem isNormal_iff_nijenhuis03 :
    IsNormal S ↔ ∀ (x : M) (u v w : TangentSpace I x), nijenhuis03 S x u v w = 0 :=
  ⟨fun h x u v w ↦ by rw [nijenhuis03_apply, h x u v, map_zero, zero_apply],
   fun h x u v ↦ (S.metric.nondegenerate x).1 _ fun w ↦ h x u v w⟩

/-- On any normal almost contact B-metric manifold, `ω = 0`. -/
theorem IsNormal.leeFormOmega_eq_zero {S : AlmostContactBMetricStructure I M} (hN : IsNormal S)
    (x : M) : S.leeFormOmega x = 0 := by
  ext z
  have h0 := (isNormal_iff_nijenhuis03 S).1 hN x (S.ξ x) (S.φ x z) (S.ξ x)
  rw [nijenhuis03_eq_tensorF, S.φ_ξ, S.φ_apply_φ, S.η_ξ, mul_one] at h0
  simp only [map_zero, LinearMap.zero_apply, map_add, map_neg, map_smul, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, S.tensorF_ξ_ξ, mul_zero,
    add_zero, sub_zero, mul_one, neg_zero] at h0
  rw [S.leeFormOmega_apply, S.tensorF_comm_right x (S.ξ x) (S.ξ x) z, LinearMap.zero_apply]
  linarith

/-- On any normal almost contact B-metric manifold, `F(u, v, ξ) = F(v, u, ξ)`. -/
theorem IsNormal.tensorF_apply_ξ_comm {S : AlmostContactBMetricStructure I M} (hN : IsNormal S)
    (x : M) (u v : TangentSpace I x) :
    S.tensorF x u v (S.ξ x) = S.tensorF x v u (S.ξ x) := by
  have hω : ∀ z, S.tensorF x (S.ξ x) z (S.ξ x) = 0 := fun z ↦ by
    rw [S.tensorF_comm_right, ← S.leeFormOmega_apply, hN.leeFormOmega_eq_zero x,
      LinearMap.zero_apply]
  have hA : ∀ a b, S.tensorF x (S.φ x a) b (S.ξ x) + S.tensorF x a (S.φ x b) (S.ξ x) =
      S.tensorF x (S.φ x b) a (S.ξ x) + S.tensorF x b (S.φ x a) (S.ξ x) := fun a b ↦ by
    have h0 := (isNormal_iff_nijenhuis03 S).1 hN x a b (S.ξ x)
    rw [nijenhuis03_eq_tensorF, S.φ_ξ, S.η_ξ, mul_one, mul_one] at h0
    have ha : S.tensorF x a b 0 = 0 := map_zero _
    have hb : S.tensorF x b a 0 = 0 := map_zero _
    rw [ha, hb] at h0; linarith
  have hB : S.tensorF x (S.φ x u) (S.φ x v) (S.ξ x) - S.tensorF x (S.φ x v) (S.φ x u) (S.ξ x) =
      S.tensorF x u v (S.ξ x) - S.tensorF x v u (S.ξ x) := by
    have h1 := hA (S.φ x u) v
    rw [S.φ_apply_φ] at h1
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul, hω, S.tensorF_ξ_ξ, mul_zero, add_zero] at h1
    linarith
  have hC : ∀ a b, S.tensorF x (S.φ x a) (S.φ x b) (S.ξ x) + S.tensorF x a b (S.ξ x) -
      S.tensorF x (S.ξ x) a b = 0 := fun a b ↦ by
    have h0 := (isNormal_iff_nijenhuis03 S).1 hN x a (S.ξ x) (S.φ x b)
    rw [nijenhuis03_eq_tensorF, S.φ_ξ, S.η_φ, mul_zero, mul_zero, sub_zero, add_zero,
      S.φ_apply_φ, S.tensorF_comm_right x (S.φ x a) (S.ξ x) (S.φ x b)] at h0
    simp only [map_zero, LinearMap.zero_apply, sub_zero, map_add, map_neg, map_smul,
      smul_eq_mul, S.tensorF_ξ_ξ, mul_zero, add_zero] at h0
    rw [hω, mul_zero, add_zero, S.tensorF_comm_right x a (S.ξ x) b] at h0
    linarith
  have hCu := hC u v
  have hCv := hC v u
  rw [S.tensorF_comm_right x (S.ξ x) v u] at hCv
  linarith

/-- On any normal almost contact B-metric manifold,
`F(φ u, φ v, ξ) = F(ξ, u, v) - F(u, v, ξ)`. -/
theorem IsNormal.tensorF_φ_φ_ξ {S : AlmostContactBMetricStructure I M} (hN : IsNormal S)
    (x : M) (u v : TangentSpace I x) :
    S.tensorF x (S.φ x u) (S.φ x v) (S.ξ x) =
      S.tensorF x (S.ξ x) u v - S.tensorF x u v (S.ξ x) := by
  have h0 := (isNormal_iff_nijenhuis03 S).1 hN x u (S.ξ x) (S.φ x v)
  have hω : S.tensorF x (S.ξ x) u (S.ξ x) = 0 := by
    rw [S.tensorF_comm_right, ← S.leeFormOmega_apply, hN.leeFormOmega_eq_zero x,
      LinearMap.zero_apply]
  rw [nijenhuis03_eq_tensorF, S.φ_ξ, S.η_φ, mul_zero, mul_zero, sub_zero, add_zero,
    S.φ_apply_φ, S.tensorF_comm_right x (S.φ x u) (S.ξ x) (S.φ x v)] at h0
  simp only [map_zero, LinearMap.zero_apply, sub_zero, map_add, map_neg, map_smul,
    smul_eq_mul, S.tensorF_ξ_ξ, mul_zero, add_zero] at h0
  rw [hω, mul_zero, add_zero, S.tensorF_comm_right x u (S.ξ x) v] at h0
  linarith

/-- The contact `1`-form `η` viewed as a `1`-form (`RoughForm I M ℝ 1`). -/
def etaForm (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (S.ηCLM x)

/-- The `1`-form `η` is **closed** if its exterior derivative `dη` vanishes everywhere. -/
def IsClosedEta : Prop := ∀ x : M, TauCeti.mextDeriv (etaForm S) x = 0

theorem isClosedEta_def : IsClosedEta S ↔ ∀ x : M, TauCeti.mextDeriv (etaForm S) x = 0 := Iff.rfl

@[simp, grind =]
theorem isClosedEta_iff : IsClosedEta S ↔ ∀ x : M, TauCeti.mextDeriv (etaForm S) x = 0 := Iff.rfl

/-- Closedness of `η` is equivalent to symmetry of `g(∇_· ξ, ·)`. -/
theorem isClosedEta_iff_metric_cov_ξ :
    IsClosedEta S ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.metric x (S.cov S.ξ x u) v = S.metric x (S.cov S.ξ x v) u := by
  have hη : ∀ x : M, MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (S.ηCLM y)) x :=
    fun x ↦ (S.contMDiff_ηCLM x).mdifferentiableAt (by simp)
  have hhom : ∀ (x : M) (u v : TangentSpace I x),
      S.cov.hom (CovariantDerivative.trivial ℝ) S.ηCLM x u v = S.metric x (S.cov S.ξ x u) v := by
    intro x u v
    let Y := extend E v
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
    have hYv : Y x = v := extend_apply_self ..
    rw [← hYv, S.cov.hom_apply (CovariantDerivative.trivial ℝ) (hη x) hY u]
    simp only [CovariantDerivative.trivial_apply, S.ηCLM_apply]
    exact S.covDerivEta_eq hY u
  refine forall_congr' fun x ↦ ?_
  have h := S.cov.mextDeriv_ofSubsingleton_eq_zero_iff (α := S.ηCLM)
    (congrFun S.isLeviCivitaConnection.torsion x) (hη x)
  change TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0 (S.ηCLM y)) x = 0 ↔ _
  simpa only [hhom] using h

/-- Closedness of `η` is equivalent to symmetry of `(u, v) ↦ F(u, φ v, ξ)`. -/
theorem isClosedEta_iff_tensorF :
    IsClosedEta S ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.tensorF x u (S.φ x v) (S.ξ x) = S.tensorF x v (S.φ x u) (S.ξ x) := by
  rw [isClosedEta_iff_metric_cov_ξ]
  simp only [S.tensorF_φ_left_ξ]

/-! #### Equivalence between `(IsNormal ∧ IsClosedEta)` and `𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆` -/

private lemma horizProj_φ (x : M) (u : TangentSpace I x) :
    S.horizProj x (S.φ x u) = S.φ x u :=
  (S.toAlmostContact x).horizProj_φ u

private lemma horizProj_horizProj (x : M) (u : TangentSpace I x) :
    S.horizProj x (S.horizProj x u) = S.horizProj x u :=
  (S.toAlmostContact x).horizProj_horizProj u

private lemma horizProj_φ_φ (x : M) (u : TangentSpace I x) :
    S.horizProj x (S.φ x (S.φ x u)) = -S.horizProj x u := by
  rw [horizProj_φ, S.φ_apply_φ, S.horizProj_apply]; abel

private lemma sum_gmgComponent_eq_add (x : M) (a b c : TangentSpace I x) :
    S.gmgComponent 0 x a b c + S.gmgComponent 1 x a b c + S.gmgComponent 2 x a b c +
      S.gmgComponent 3 x a b c + S.gmgComponent 4 x a b c + S.gmgComponent 5 x a b c +
      S.gmgComponent 6 x a b c + S.gmgComponent 7 x a b c + S.gmgComponent 8 x a b c +
      S.gmgComponent 9 x a b c + S.gmgComponent 10 x a b c = S.tensorF x a b c := by
  have hsum := S.sum_gmgComponent_eq_tensorF x a b c
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  change S.gmgComponent 0 x a b c + (S.gmgComponent 1 x a b c + (S.gmgComponent 2 x a b c +
    (S.gmgComponent 3 x a b c + (S.gmgComponent 4 x a b c + (S.gmgComponent 5 x a b c +
    (S.gmgComponent 6 x a b c + (S.gmgComponent 7 x a b c + (S.gmgComponent 8 x a b c +
    (S.gmgComponent 9 x a b c + S.gmgComponent 10 x a b c))))))))) = S.tensorF x a b c at hsum
  linarith

private theorem horiz_nijenhuis_eq_gmg2 (x : M) (u v w : TangentSpace I x) :
    let fh := fun a b c ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c)
    4 * S.gmgComponent 2 x u v w =
      (fh (S.φ x u) (S.horizProj x v) (S.φ x w) -
          fh (S.φ x v) (S.horizProj x u) (S.φ x w) -
          fh (S.horizProj x u) (S.horizProj x v) (S.φ x (S.φ x w)) +
          fh (S.horizProj x v) (S.horizProj x u) (S.φ x (S.φ x w))) +
        (fh (S.φ x u) (S.horizProj x w) (S.φ x v) -
          fh (S.φ x w) (S.horizProj x u) (S.φ x v) -
          fh (S.horizProj x u) (S.horizProj x w) (S.φ x (S.φ x v)) +
          fh (S.horizProj x w) (S.horizProj x u) (S.φ x (S.φ x v))) := by
  intro fh
  have hcomm (a b c : TangentSpace I x) : fh a b c = fh a c b := by
    simp only [fh, S.tensorF_comm_right]
  have hφφ (a b c : TangentSpace I x) : fh a (S.φ x b) (S.φ x c) = fh a b c := by
    have h := S.tensorF_φ_φ x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c)
    rw [S.η_horizProj, S.η_horizProj, zero_mul, zero_mul, sub_zero, sub_zero, S.φ_horizProj,
      S.φ_horizProj] at h
    simp only [fh, horizProj_φ, h]
  have hφ_in (a b c : TangentSpace I x) : fh a b (S.φ x (S.φ x c)) = -fh a b c := by
    simp only [fh, horizProj_φ_φ, map_neg]
  have hswap1 : fh (S.φ x u) (S.horizProj x w) (S.φ x v) =
      fh (S.φ x u) (S.φ x v) (S.horizProj x w) := hcomm _ _ _
  have hswap2 : fh (S.φ x u) (S.φ x v) (S.horizProj x w) =
      -fh (S.φ x u) (S.horizProj x v) (S.φ x w) := by
    have h := hφφ (S.φ x u) v (S.φ x w)
    rw [hφ_in] at h
    simp only [fh, horizProj_φ, horizProj_horizProj] at h ⊢
    linarith
  have hv1 : fh (S.horizProj x v) (S.horizProj x u) (S.φ x (S.φ x w)) = -fh v w u := by
    rw [hφ_in, hcomm]; simp only [fh, horizProj_horizProj]
  have hw1 : fh (S.horizProj x w) (S.horizProj x u) (S.φ x (S.φ x v)) = -fh w u v := by
    rw [hφ_in]; simp only [fh, horizProj_horizProj]
  have hu1 : fh (S.horizProj x u) (S.horizProj x v) (S.φ x (S.φ x w)) = -fh u v w := by
    rw [hφ_in]; simp only [fh, horizProj_horizProj]
  have hu2 : fh (S.horizProj x u) (S.horizProj x w) (S.φ x (S.φ x v)) = -fh u w v := by
    rw [hφ_in]; simp only [fh, horizProj_horizProj]
  rw [S.gmgComponent_two, hswap1, hswap2, hu1, hu2, hv1, hw1, hcomm u w v]
  simp only [fh, horizProj_φ, horizProj_horizProj]
  rw [S.tensorF_comm_right x (S.φ x v) (S.φ x w) (S.horizProj x u)]
  ring

private lemma horiz_tensorF_ξ_eq_345 (S : AlmostContactBMetricStructure I M)
    (hS : S.IsInGMGClassSet {0, 1, 3, 4, 5}) (x : M) (a b : TangentSpace I x) :
    S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) =
      S.gmgComponent 3 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) +
      S.gmgComponent 4 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) +
      S.gmgComponent 5 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) := by
  have hS' := (S.isInGMGClassSet_iff _).1 hS
  have hsum := sum_gmgComponent_eq_add S x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  have hc0 : S.gmgComponent 0 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) = 0 := by
    rw [S.gmgComponent_zero]; simp
  have hc2 := hS' 2 (by decide) x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  have hc1 : S.gmgComponent 1 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) = 0 := by
    rw [S.gmgComponent_one, hc0, hc2, S.horizProj_ξ, map_zero, zero_sub, sub_zero, neg_zero]
  have hc6 := hS' 6 (by decide) x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  have hc7 := hS' 7 (by decide) x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  have hc8 := hS' 8 (by decide) x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  have hc9 := hS' 9 (by decide) x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  have hc10 := hS' 10 (by decide) x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  linarith

/-- A normal almost contact B-metric manifold with closed `η` lies in the GMG class
`𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆`, and conversely. -/
theorem isNormal_and_isClosedEta_iff_isInGMGClassSet :
    (IsNormal S ∧ IsClosedEta S) ↔ S.IsInGMGClassSet {0, 1, 3, 4, 5} := by
  constructor
  · rintro ⟨hN, hc⟩
    have hξcomm := hN.tensorF_apply_ξ_comm
    have hcF := (isClosedEta_iff_tensorF S).1 hc
    have hanti : ∀ (x : M) (u v : TangentSpace I x),
        S.tensorF x (S.φ x u) (S.φ x v) (S.ξ x) = -S.tensorF x u v (S.ξ x) := fun x u v ↦ by
      have h1 := hcF x (S.φ x u) v
      rw [S.φ_apply_φ, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, smul_eq_mul, S.tensorF_ξ_ξ, mul_zero, add_zero] at h1
      rw [h1, hξcomm x u v]
    have hξleft : ∀ (x : M) (u v : TangentSpace I x), S.tensorF x (S.ξ x) u v = 0 := fun x u v ↦ by
      have h := hN.tensorF_φ_φ_ξ x u v; rw [hanti x u v] at h; linarith
    have hN03 := (isNormal_iff_nijenhuis03 S).1 hN
    rw [S.isInGMGClassSet_iff]
    intro k hk x u v w
    have h58 : S.gmgComponent 6 x u v w = 0 ∧ S.gmgComponent 7 x u v w = 0 ∧
        S.gmgComponent 8 x u v w = 0 := by
      have hsymm : ∀ a b, S.tensorF x (S.horizProj x b) (S.horizProj x a) (S.ξ x) =
          S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) :=
        fun a b ↦ hξcomm x (S.horizProj x b) (S.horizProj x a)
      have hφ : ∀ a b, S.tensorF x (S.horizProj x (S.φ x a)) (S.horizProj x (S.φ x b)) (S.ξ x) =
          -S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) := fun a b ↦ by
        rw [horizProj_φ, horizProj_φ, ← S.φ_horizProj x a, ← S.φ_horizProj x b, hanti]
      refine ⟨?_, ?_, ?_⟩
      · rw [S.gmgComponent_six, hφ u v, hφ v u, hφ u w, hφ w u, hsymm u v, hsymm u w]; ring
      · rw [S.gmgComponent_seven, hφ u v, hφ v u, hφ u w, hφ w u, hsymm u v, hsymm u w]; ring
      · rw [S.gmgComponent_eight, hφ u v, hφ v u, hφ u w, hφ w u, hsymm u v, hsymm u w]; ring
    fin_cases k
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · change S.gmgComponent 2 x u v w = 0
      have heq := horiz_nijenhuis_eq_gmg2 S x u v w
      have h1 := hN03 x (S.horizProj x u) (S.horizProj x v) (S.φ x w)
      have h2 := hN03 x (S.horizProj x u) (S.horizProj x w) (S.φ x v)
      rw [nijenhuis03_eq_tensorF, S.η_φ, mul_zero, mul_zero, sub_zero, add_zero,
        S.φ_horizProj, S.φ_horizProj] at h1 h2
      have hsum : 4 * S.gmgComponent 2 x u v w = 0 := by
        rw [heq]; dsimp only
        simp only [horizProj_φ, horizProj_horizProj] at h1 h2 ⊢
        linarith
      linarith
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact h58.1
    · exact h58.2.1
    · exact h58.2.2
    · exact (S.gmgComponent_nine_and_ten_eq_zero_iff.mpr hξleft x u v w).1
    · exact (S.gmgComponent_nine_and_ten_eq_zero_iff.mpr hξleft x u v w).2
  · intro hS
    have hsub910 : S.IsInGMGClassSet (Finset.erase (Finset.erase Finset.univ 10) 9) :=
      hS.mono (by decide)
    have hξleft := (S.isInGMGClassSet_erase_ten_erase_nine_iff).1 hsub910
    have h678 : ∀ (x : M) (u v : TangentSpace I x),
        S.tensorF x u v (S.ξ x) = S.tensorF x v u (S.ξ x) ∧
        S.tensorF x (S.φ x u) (S.φ x v) (S.ξ x) = -S.tensorF x u v (S.ξ x) := by
      intro x u v
      have hF_horiz : ∀ a b, S.tensorF x a b (S.ξ x) =
          S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) := fun a b ↦ by
        conv_lhs => rw [← S.horizProj_add_smul_ξ x a, ← S.horizProj_add_smul_ξ x b]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hξleft, S.tensorF_ξ_ξ, mul_zero, add_zero]
      have h345_symm : ∀ a b,
          S.gmgComponent 3 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) +
          S.gmgComponent 4 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) +
          S.gmgComponent 5 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) =
          S.gmgComponent 3 x (S.horizProj x b) (S.horizProj x a) (S.ξ x) +
          S.gmgComponent 4 x (S.horizProj x b) (S.horizProj x a) (S.ξ x) +
          S.gmgComponent 5 x (S.horizProj x b) (S.horizProj x a) (S.ξ x) := fun a b ↦ by
        simp only [S.gmgComponent_three, S.gmgComponent_four, S.gmgComponent_five, S.η_ξ,
          S.η_horizProj, mul_one, mul_zero, add_zero, S.φ_horizProj,
          horizProj_horizProj, S.metric.apply_comm, S.metric_φ_apply]
        ring
      have hφ2 (p : TangentSpace I x) : S.φ x (S.φ x p) = -S.horizProj x p := by
        rw [S.φ_apply_φ, S.horizProj_apply]; abel
      have h345_anti : ∀ a b,
          S.gmgComponent 3 x (S.horizProj x (S.φ x a)) (S.horizProj x (S.φ x b)) (S.ξ x) +
          S.gmgComponent 4 x (S.horizProj x (S.φ x a)) (S.horizProj x (S.φ x b)) (S.ξ x) +
          S.gmgComponent 5 x (S.horizProj x (S.φ x a)) (S.horizProj x (S.φ x b)) (S.ξ x) =
          -(S.gmgComponent 3 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) +
            S.gmgComponent 4 x (S.horizProj x a) (S.horizProj x b) (S.ξ x) +
            S.gmgComponent 5 x (S.horizProj x a) (S.horizProj x b) (S.ξ x)) := fun a b ↦ by
        have hmab : S.metric x (S.φ x a) (S.horizProj x b) =
            S.metric x (S.horizProj x a) (S.φ x (S.horizProj x b)) := by
          rw [← S.φ_horizProj x a, S.metric_φ_apply]
        simp only [S.gmgComponent_three, S.gmgComponent_four, S.gmgComponent_five, S.η_ξ,
          S.η_horizProj, S.η_φ, mul_one, mul_zero, add_zero, horizProj_φ,
          horizProj_horizProj, hφ2, map_neg, LinearMap.neg_apply, neg_apply,
          S.metric_φ_φ', S.φ_horizProj, hmab, neg_neg]
        ring
      constructor
      · rw [hF_horiz u v, hF_horiz v u, horiz_tensorF_ξ_eq_345 S hS x u v,
          horiz_tensorF_ξ_eq_345 S hS x v u, h345_symm u v]
      · rw [hF_horiz (S.φ x u) (S.φ x v), hF_horiz u v,
          horiz_tensorF_ξ_eq_345 S hS x (S.φ x u) (S.φ x v),
          horiz_tensorF_ξ_eq_345 S hS x u v, h345_anti u v]
    have hc : IsClosedEta S := (isClosedEta_iff_tensorF S).2 fun x u v ↦ by
      have h1 := (h678 x u (S.φ x v)).2
      rw [S.φ_apply_φ, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, smul_eq_mul, S.tensorF_ξ_ξ, mul_zero, add_zero] at h1
      have h2 := (h678 x (S.φ x u) v).1
      linarith
    have hN : IsNormal S := (isNormal_iff_nijenhuis03 S).2 fun x u v w ↦ by
      let Nhor := fun p q r ↦
        S.tensorF x (S.φ x p) (S.horizProj x q) (S.horizProj x r) -
        S.tensorF x (S.φ x q) (S.horizProj x p) (S.horizProj x r) -
        S.tensorF x (S.horizProj x p) (S.horizProj x q) (S.φ x r) +
        S.tensorF x (S.horizProj x q) (S.horizProj x p) (S.φ x r)
      have hP (a b c : TangentSpace I x) : Nhor a b (S.φ x c) + Nhor a c (S.φ x b) = 0 := by
        have hc2 := (S.isInGMGClassSet_iff _).1 hS 2 (by decide) x a b c
        have heq := horiz_nijenhuis_eq_gmg2 S x a b c
        rw [hc2, mul_zero] at heq
        simpa only [Nhor, horizProj_φ, horizProj_horizProj] using heq.symm
      have hφ2 (a : TangentSpace I x) : S.φ x (S.φ x a) = -S.horizProj x a := by
        rw [S.φ_apply_φ, S.horizProj_apply]; abel
      have hφ3 (a : TangentSpace I x) : S.φ x (S.φ x (S.φ x a)) = -S.φ x a := by
        rw [S.φ_apply_φ, S.η_φ, zero_smul, add_zero]
      have hN_φφ (p q r : TangentSpace I x) : Nhor p (S.φ x q) (S.φ x r) = Nhor p q r := by
        have hF1 : S.tensorF x (S.φ x p) (S.φ x q) (S.φ x r) =
            S.tensorF x (S.φ x p) (S.horizProj x q) (S.horizProj x r) := by
          have h := S.tensorF_φ_φ x (S.φ x p) (S.horizProj x q) (S.horizProj x r)
          rw [S.η_horizProj, S.η_horizProj, zero_mul, zero_mul, sub_zero, sub_zero,
            S.φ_horizProj, S.φ_horizProj] at h
          exact h
        have hF3 : S.tensorF x (S.horizProj x p) (S.φ x q) (S.horizProj x r) =
            -S.tensorF x (S.horizProj x p) (S.horizProj x q) (S.φ x r) := by
          have h := S.tensorF_φ_φ x (S.horizProj x p) (S.φ x q) (S.horizProj x r)
          rw [S.η_φ, S.η_horizProj, zero_mul, zero_mul, sub_zero, sub_zero, S.φ_horizProj,
            hφ2, map_neg, LinearMap.neg_apply] at h
          linarith
        simp only [Nhor, horizProj_φ, hφ2, map_neg, LinearMap.neg_apply, hF1, hF3]
        ring
      have hN_skew (p q r : TangentSpace I x) : Nhor p q r = -Nhor q p r := by
        simp only [Nhor]; ring
      have hN_φ2 (a b c : TangentSpace I x) : Nhor a b (S.φ x (S.φ x c)) = -Nhor a b c := by
        simp only [Nhor, horizProj_φ_φ, hφ3, map_neg]; ring
      have hNhor_zero : Nhor u v w = 0 := by
        have h1 := hP u v (S.φ x w)
        have h2 := hP w u (S.φ x v)
        have h3 := hP v w (S.φ x u)
        rw [hN_φ2, hN_φφ, hN_skew u w v] at h1
        rw [hN_φ2, hN_φφ, hN_skew w v u] at h2
        rw [hN_φ2, hN_φφ, hN_skew v u w] at h3
        linarith
      rw [nijenhuis03_eq_tensorF]
      conv_lhs =>
        rw [← S.horizProj_add_smul_ξ x u, ← S.horizProj_add_smul_ξ x v,
          ← S.horizProj_add_smul_ξ x w]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        S.φ_ξ, S.η_ξ, S.η_horizProj, S.φ_horizProj, smul_zero, add_zero, zero_add, hξleft,
        S.tensorF_ξ_ξ, mul_zero]
      have hφ_shift (a b : TangentSpace I x) :
          S.tensorF x (S.φ x a) (S.horizProj x b) (S.ξ x) =
            S.tensorF x (S.horizProj x a) (S.φ x b) (S.ξ x) := by
        have h := (h678 x (S.horizProj x a) (S.φ x b)).2
        rw [S.φ_horizProj, hφ2, map_neg, LinearMap.neg_apply] at h
        linarith
      have hr (a b : TangentSpace I x) :
          S.tensorF x a (S.ξ x) b = S.tensorF x a b (S.ξ x) :=
        S.tensorF_comm_right x a (S.ξ x) b
      have h1 := (h678 x (S.φ x u) (S.horizProj x v)).1
      have h2 := (h678 x (S.φ x v) (S.horizProj x u)).1
      have huw := hφ_shift u w
      have hvw := hφ_shift v w
      simp only [Nhor] at hNhor_zero
      simp only [hr, h1, h2, huw, hvw]
      linarith
    exact ⟨hN, hc⟩

/-- On a normal almost contact B-metric manifold with closed `η`, `F(ξ, ·, ·) = 0`, `ω = 0`,
and `F(φ u, φ v, ξ) = -F(u, v, ξ)`. -/
theorem isNormal_and_isClosedEta_implies_tensorF_ξ (h : IsNormal S ∧ IsClosedEta S) :
    (∀ (x : M) (v w : TangentSpace I x), S.tensorF x (S.ξ x) v w = 0) ∧
      (∀ x : M, S.leeFormOmega x = 0) ∧
      (∀ (x : M) (u v : TangentSpace I x),
        S.tensorF x (S.φ x u) (S.φ x v) (S.ξ x) = -S.tensorF x u v (S.ξ x)) := by
  have h1 := (isNormal_and_isClosedEta_iff_isInGMGClassSet S).1 h
  have h910 := (S.isInGMGClassSet_erase_ten_erase_nine_iff).1 (h1.mono (by decide))
  refine ⟨h910, fun x ↦ h.1.leeFormOmega_eq_zero x, fun x u v ↦ ?_⟩
  rw [h.1.tensorF_φ_φ_ξ, h910, zero_sub]

/-- Any `𝓕₄`-manifold is normal and has closed `η`. -/
theorem isNormal_and_isClosedEta_of_isF4 (hn : 1 ≤ S.halfDim) (h4 : S.IsF4) :
    IsNormal S ∧ IsClosedEta S :=
  (isNormal_and_isClosedEta_iff_isInGMGClassSet S).2
    (AlmostContactBMetricStructure.IsInGMGClassSet.mono (by decide)
      ((S.isGMGBasicClass_def 3).1 ((S.isF4_iff_isGMGBasicClass_three hn).1 h4)))

/-- Any `𝓕₅`-manifold is normal and has closed `η`. -/
theorem isNormal_and_isClosedEta_of_isF5 (hn : 1 ≤ S.halfDim) (h5 : S.IsF5) :
    IsNormal S ∧ IsClosedEta S :=
  (isNormal_and_isClosedEta_iff_isInGMGClassSet S).2
    (AlmostContactBMetricStructure.IsInGMGClassSet.mono (by decide)
      ((S.isGMGBasicClass_def 4).1 ((S.isF5_iff_isGMGBasicClass_four hn).1 h5)))

end Nijenhuis

end Papers.arxiv_1104_5342
