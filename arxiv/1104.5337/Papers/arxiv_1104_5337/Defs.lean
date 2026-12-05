module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Complex connections on
   conformal Kähler manifolds with Norden metric", arXiv:1104.5337 (v1),
   https://arxiv.org/abs/1104.5337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Complex.NordenConformal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Complex Connections on Conformal Kähler Manifolds with Norden Metric: Core Definitions

Core definitions from Section 3 of Marta Teofilova, *"Complex connections on conformal Kähler
manifolds with Norden metric"* (`arXiv:1104.5337v1`): almost complex connections (Definition 3.1),
natural connections (Definition 3.2), the eight-parameter deformation tensor `Q` (eq. `(3.2)`) and
complex connections `∇'` (eq. `(3.1)`), the symmetric four-parameter subfamily `∇''` (eq. `(3.5)`)
and Yano connection, the natural two-parameter subfamily `∇'''` (eq. `(3.7)`) and `B`-connection,
the canonical semi-symmetric metric connection `∇⁰` (eq. `(3.8)`), smoothness of `∇'`, Theorem 3.1
that every `∇'` is almost complex on a `𝒲₁`-manifold (eqs. `(3.1)`–`(3.2)`), and the lowered
`(0, 4)`-curvature tensors `R'` and `R⁰`.

## Main declarations

- `Papers.arxiv_1104_5337.ComplexCoeff`, `symmCoeff`, `yanoCoeff`, `naturalCoeff`,
  `canonicalBCoeff`, `canon0Coeff`, `teofilova2009Coeff`.
- `Papers.arxiv_1104_5337.covDerivJOf`, `IsAlmostComplexConnection`, `IsNaturalConnection`,
  `isNaturalConnection_iff_metrics`.
- `Papers.arxiv_1104_5337.deformationTensor`, `deformationTensorFlip`, `complexConnection`,
  `symmConnection`, `yanoConnection`, `naturalConnection`, `canonicalBConnection`,
  `canonConnection0`.
- `Papers.arxiv_1104_5337.contMDiffCovariantDerivative_complexConnection`,
  `isAlmostComplexConnection_complexConnection`, `isAlmostComplexConnection_teofilova2009`,
  `complexCurvTensor4`, `canonCurvTensor4`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Norden Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_1104_5337

/-! ### 1. Coefficient Families for the Eight-Parameter Family -/

/-- Eight real parameters `(λ₁, …, λ₈)` indexing the family of complex connections `(3.2)`. -/
@[ext] structure ComplexCoeff where
  /-- Parameter `λ₁`. -/
  lam1 : ℝ
  /-- Parameter `λ₂`. -/
  lam2 : ℝ
  /-- Parameter `λ₃`. -/
  lam3 : ℝ
  /-- Parameter `λ₄`. -/
  lam4 : ℝ
  /-- Parameter `λ₅`. -/
  lam5 : ℝ
  /-- Parameter `λ₆`. -/
  lam6 : ℝ
  /-- Parameter `λ₇`. -/
  lam7 : ℝ
  /-- Parameter `λ₈`. -/
  lam8 : ℝ

/-- Four-parameter symmetric specialization `∇''` (eq. `(3.5)`):
`λ₁ = -λ₄ = λ₅ = μ₁`, `λ₂ = λ₆ = λ₃ - 1/2 = μ₂`, `λ₇ = μ₃`, `λ₈ = μ₄`. -/
def symmCoeff (mu1 mu2 mu3 mu4 : ℝ) : ComplexCoeff where
  lam1 := mu1
  lam2 := mu2
  lam3 := mu2 + 1 / 2
  lam4 := -mu1
  lam5 := mu1
  lam6 := mu2
  lam7 := mu3
  lam8 := mu4

@[simp] theorem symmCoeff_lam1 (mu1 mu2 mu3 mu4 : ℝ) :
    (symmCoeff mu1 mu2 mu3 mu4).lam1 = mu1 := by rfl
@[simp] theorem symmCoeff_lam2 (mu1 mu2 mu3 mu4 : ℝ) :
    (symmCoeff mu1 mu2 mu3 mu4).lam2 = mu2 := by rfl
@[simp] theorem symmCoeff_lam3 (mu1 mu2 mu3 mu4 : ℝ) :
    (symmCoeff mu1 mu2 mu3 mu4).lam3 = mu2 + 1 / 2 := by rfl
@[simp] theorem symmCoeff_lam4 (mu1 mu2 mu3 mu4 : ℝ) :
    (symmCoeff mu1 mu2 mu3 mu4).lam4 = -mu1 := by rfl
@[simp] theorem symmCoeff_lam5 (mu1 mu2 mu3 mu4 : ℝ) :
    (symmCoeff mu1 mu2 mu3 mu4).lam5 = mu1 := by rfl
@[simp] theorem symmCoeff_lam6 (mu1 mu2 mu3 mu4 : ℝ) :
    (symmCoeff mu1 mu2 mu3 mu4).lam6 = mu2 := by rfl
@[simp] theorem symmCoeff_lam7 (mu1 mu2 mu3 mu4 : ℝ) :
    (symmCoeff mu1 mu2 mu3 mu4).lam7 = mu3 := by rfl
@[simp] theorem symmCoeff_lam8 (mu1 mu2 mu3 mu4 : ℝ) :
    (symmCoeff mu1 mu2 mu3 mu4).lam8 = mu4 := by rfl

/-- The Yano connection parameters: `μ₁ = μ₃ = 0`, `μ₄ = -μ₂ = 1/4`. -/
def yanoCoeff : ComplexCoeff := symmCoeff 0 (-1 / 4) 0 (1 / 4)

theorem yanoCoeff_def : yanoCoeff = symmCoeff 0 (-1 / 4) 0 (1 / 4) := by rfl

/-- Two-parameter natural specialization `∇'''` (eq. `(3.7)`):
`λ₁ = λ₂ = λ₃ = λ₄ = 0`, `λ₈ = -λ₆ = s`, `λ₇ = -λ₅ = t`. -/
def naturalCoeff (s t : ℝ) : ComplexCoeff where
  lam1 := 0
  lam2 := 0
  lam3 := 0
  lam4 := 0
  lam5 := -t
  lam6 := -s
  lam7 := t
  lam8 := s

@[simp] theorem naturalCoeff_lam1 (s t : ℝ) : (naturalCoeff s t).lam1 = 0 := by rfl
@[simp] theorem naturalCoeff_lam2 (s t : ℝ) : (naturalCoeff s t).lam2 = 0 := by rfl
@[simp] theorem naturalCoeff_lam3 (s t : ℝ) : (naturalCoeff s t).lam3 = 0 := by rfl
@[simp] theorem naturalCoeff_lam4 (s t : ℝ) : (naturalCoeff s t).lam4 = 0 := by rfl
@[simp] theorem naturalCoeff_lam5 (s t : ℝ) : (naturalCoeff s t).lam5 = -t := by rfl
@[simp] theorem naturalCoeff_lam6 (s t : ℝ) : (naturalCoeff s t).lam6 = -s := by rfl
@[simp] theorem naturalCoeff_lam7 (s t : ℝ) : (naturalCoeff s t).lam7 = t := by rfl
@[simp] theorem naturalCoeff_lam8 (s t : ℝ) : (naturalCoeff s t).lam8 = s := by rfl

/-- The canonical connection / `B`-connection parameters: `s = 1/4`, `t = 0`. -/
def canonicalBCoeff : ComplexCoeff := naturalCoeff (1 / 4) 0

theorem canonicalBCoeff_def : canonicalBCoeff = naturalCoeff (1 / 4) 0 := by rfl

/-- The canonical semi-symmetric metric connection `∇⁰` parameters: `s = 0`, `t = 0`. -/
def canon0Coeff : ComplexCoeff := naturalCoeff 0 0

theorem canon0Coeff_def : canon0Coeff = naturalCoeff 0 0 := by rfl

/-- Two-parameter complex connection family with `λ₁ = λ₄`, `λ₃ = -λ₂`, `λ₅ = λ₇ = 0`,
`λ₈ = -λ₆ = 1/4`. -/
def teofilova2009Coeff (lam1 lam2 : ℝ) : ComplexCoeff where
  lam1 := lam1
  lam2 := lam2
  lam3 := -lam2
  lam4 := lam1
  lam5 := 0
  lam6 := -1 / 4
  lam7 := 0
  lam8 := 1 / 4

@[simp] theorem teofilova2009Coeff_lam1 (lam1 lam2 : ℝ) :
    (teofilova2009Coeff lam1 lam2).lam1 = lam1 := by rfl
@[simp] theorem teofilova2009Coeff_lam2 (lam1 lam2 : ℝ) :
    (teofilova2009Coeff lam1 lam2).lam2 = lam2 := by rfl
@[simp] theorem teofilova2009Coeff_lam3 (lam1 lam2 : ℝ) :
    (teofilova2009Coeff lam1 lam2).lam3 = -lam2 := by rfl
@[simp] theorem teofilova2009Coeff_lam4 (lam1 lam2 : ℝ) :
    (teofilova2009Coeff lam1 lam2).lam4 = lam1 := by rfl
@[simp] theorem teofilova2009Coeff_lam5 (lam1 lam2 : ℝ) :
    (teofilova2009Coeff lam1 lam2).lam5 = 0 := by rfl
@[simp] theorem teofilova2009Coeff_lam6 (lam1 lam2 : ℝ) :
    (teofilova2009Coeff lam1 lam2).lam6 = -1 / 4 := by rfl
@[simp] theorem teofilova2009Coeff_lam7 (lam1 lam2 : ℝ) :
    (teofilova2009Coeff lam1 lam2).lam7 = 0 := by rfl
@[simp] theorem teofilova2009Coeff_lam8 (lam1 lam2 : ℝ) :
    (teofilova2009Coeff lam1 lam2).lam8 = 1 / 4 := by rfl

/-! ### 2. Almost Complex and Natural Connections -/

section Connections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The covariant derivative `∇' J` of a smooth almost complex structure `J` with respect to an
arbitrary connection `cov'`, as `(u, v) ↦ (∇'_u J) v`. -/
def covDerivJOf (J : SmoothAlmostComplexStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov'.hom cov' J.toEndomorphism x

theorem covDerivJOf_def (J : SmoothAlmostComplexStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    covDerivJOf J cov' x = cov'.hom cov' J.toEndomorphism x := by rfl

theorem covDerivJOf_apply (J : SmoothAlmostComplexStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    covDerivJOf J cov' x u (Y x) = cov' (fun y ↦ J y (Y y)) x u - J x (cov' Y x u) :=
  cov'.hom_apply cov' ((J.toEndomorphism.contMDiff x).mdifferentiableAt (by simp)) hY u

theorem covDerivJOf_apply_extend (J : SmoothAlmostComplexStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) :
    covDerivJOf J cov' x u v =
      cov' (fun y ↦ J y (extend E v y)) x u - J x (cov' (extend E v) x u) :=
  cov'.hom_apply_eq_extend cov' ((J.toEndomorphism.contMDiff x).mdifferentiableAt (by simp)) u v

theorem covDerivJOf_eq_covDerivJ (S : AlmostComplexNordenStructure I M) (x : M)
    (u v : TangentSpace I x) :
    covDerivJOf S.toAlmostComplex S.cov x u v = S.covDerivJ x u v := by
  rw [covDerivJOf_def, ← S.covDerivJCLM_def, S.covDerivJCLM_apply]

theorem covDerivJOf_addOneForm (J : SmoothAlmostComplexStructure I M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    covDerivJOf J (cov.addOneForm A) x u v =
      covDerivJOf J cov x u v + A x (J x v) u - J x (A x v u) := by
  rw [covDerivJOf_apply_extend, covDerivJOf_apply_extend,
    CovariantDerivative.addOneForm_apply, CovariantDerivative.addOneForm_apply,
    add_apply, add_apply, extend_apply_self]
  dsimp only
  rw [map_add]
  abel

/-- A linear connection `∇'` on `(M, J)` is **almost complex** if `∇' J = 0`. -/
def IsAlmostComplexConnection (J : SmoothAlmostComplexStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), covDerivJOf J cov' x u v = 0

theorem isAlmostComplexConnection_def (J : SmoothAlmostComplexStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsAlmostComplexConnection J cov' =
      ∀ (x : M) (u v : TangentSpace I x), covDerivJOf J cov' x u v = 0 := by rfl

@[simp, grind =] theorem isAlmostComplexConnection_iff
    (J : SmoothAlmostComplexStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsAlmostComplexConnection J cov' ↔
      ∀ (x : M) (u v : TangentSpace I x), covDerivJOf J cov' x u v = 0 := Iff.rfl

theorem isAlmostComplexConnection_iff_apply (J : SmoothAlmostComplexStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsAlmostComplexConnection J cov' ↔
      ∀ ⦃Y : Π y : M, TangentSpace I y⦄ ⦃x : M⦄, MDiffAt (T% Y) x →
        ∀ u : TangentSpace I x, cov' (fun y ↦ J y (Y y)) x u = J x (cov' Y x u) := by
  refine ⟨fun h Y x hY u ↦ ?_, fun h x u v ↦ ?_⟩
  · have h0 := h x u (Y x)
    rw [covDerivJOf_apply J cov' hY u, sub_eq_zero] at h0
    exact h0
  · rw [covDerivJOf_apply_extend, h (mdifferentiableAt_extend I E v) u, sub_self]

/-- A linear connection `∇'` on an almost complex Norden manifold `(M, J, g)` is **natural**
if `∇' J = 0` and `∇' g = 0`. -/
def IsNaturalConnection (S : AlmostComplexNordenStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  IsAlmostComplexConnection S.toAlmostComplex cov' ∧ S.metric.IsMetricCompatible cov'

theorem isNaturalConnection_def (S : AlmostComplexNordenStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsNaturalConnection S cov' =
      (IsAlmostComplexConnection S.toAlmostComplex cov' ∧ S.metric.IsMetricCompatible cov') := by
  rfl

@[simp, grind =] theorem isNaturalConnection_iff (S : AlmostComplexNordenStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsNaturalConnection S cov' ↔
      IsAlmostComplexConnection S.toAlmostComplex cov' ∧ S.metric.IsMetricCompatible cov' :=
  Iff.rfl

/-- Characterization of natural connections via compatibility with both `g` and `g̃`:
`∇' J = 0` and `∇' g = 0` iff `∇' g = 0` and `∇' g̃ = 0`. -/
theorem isNaturalConnection_iff_metrics (S : AlmostComplexNordenStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsNaturalConnection S cov' ↔
      S.metric.IsMetricCompatible cov' ∧ S.associatedMetric.IsMetricCompatible cov' := by
  rw [isNaturalConnection_iff, isAlmostComplexConnection_iff_apply]
  refine ⟨fun ⟨hJ, hg⟩ ↦ ⟨hg,
      (ContMDiffNondegenerateMetric.isMetricCompatible_def
        (g := S.associatedMetric) (cov := cov')).mpr fun x Y Z hY hZ u ↦ ?_⟩,
      fun ⟨hg, hgt⟩ ↦ ⟨fun Y x hY u ↦ ?_, hg⟩⟩
  · have heq : (fun y ↦ S.associatedMetric y (Y y) (Z y)) =
        fun y ↦ S.metric y (Y y) (S.toAlmostComplex y (Z y)) :=
      funext fun y ↦ by rw [S.associatedMetric_apply, S.J_apply]
    have hJZ : MDiffAt (T% fun y ↦ S.toAlmostComplex y (Z y)) x := by
      simpa only [S.J_apply] using S.mdifferentiableAt_J_apply hZ
    rw [heq, hg.mvfderiv_eq hY hJZ u, hJ hZ u]
    simp only [S.associatedMetric_apply, S.J_apply]
  · refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
    let W := extend E w
    have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
    have hw : W x = w := extend_apply_self ..
    have heq : (fun y ↦ S.associatedMetric y (W y) (Y y)) =
        fun y ↦ S.metric y (W y) (S.J y (Y y)) :=
      funext fun y ↦ S.associatedMetric_apply y (W y) (Y y)
    have h1 := hgt.mvfderiv_eq hW hY u
    have h2 := hg.mvfderiv_eq hW (S.mdifferentiableAt_J_apply hY) u
    rw [heq] at h1
    rw [h1] at h2
    simp only [S.associatedMetric_apply, S.J_apply, hw] at h2
    change S.metric x (cov' (fun y ↦ S.toAlmostComplex y (Y y)) x u -
      S.toAlmostComplex x (cov' Y x u)) w = 0
    rw [S.metric.apply_comm x _ w, map_sub]
    change S.metric x w (cov' (fun y ↦ S.toAlmostComplex y (Y y)) x u) -
      S.metric x w (S.toAlmostComplex x (cov' Y x u)) = 0
    have h2' : S.metric x (cov' W x u) (S.toAlmostComplex x (Y x)) +
        S.metric x w (S.toAlmostComplex x (cov' Y x u)) =
        S.metric x (cov' W x u) (S.toAlmostComplex x (Y x)) +
          S.metric x w (cov' (fun y ↦ S.toAlmostComplex y (Y y)) x u) := by
      simpa only [← S.J_apply] using h2
    linarith

/-! ### 3. Deformation Tensor `Q` and Eight-Parameter Complex Connections `∇'` -/

private def qLinRight (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M)
    (u : TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y ↦
      (1 / (2 * (S.halfDim : ℝ))) •
          (S.leeFormTheta x (S.J x y) • u - S.metric x u y • S.J x (S.leeVector x)) +
        (1 / (S.halfDim : ℝ)) •
          (c.lam1 • (S.leeFormTheta x u • y) +
            c.lam2 • (S.leeFormTheta x u • S.J x y) +
            c.lam3 • (S.leeFormTheta x (S.J x u) • y) +
            c.lam4 • (S.leeFormTheta x (S.J x u) • S.J x y) +
            c.lam5 • (S.leeFormTheta x y • u - S.leeFormTheta x (S.J x y) • S.J x u) +
            c.lam6 • (S.leeFormTheta x y • S.J x u + S.leeFormTheta x (S.J x y) • u) +
            c.lam7 • (S.metric x u y • S.leeVector x -
              S.metric x u (S.J x y) • S.J x (S.leeVector x)) +
            c.lam8 • (S.metric x u (S.J x y) • S.leeVector x +
              S.metric x u y • S.J x (S.leeVector x)))
    map_add' := fun y₁ y₂ ↦ by
      simp only [map_add, add_smul, smul_add, sub_eq_add_neg, neg_add]
      abel
    map_smul' := fun r y ↦ by
      simp only [map_smul, smul_eq_mul, smul_add, smul_sub, smul_smul, RingHom.id_apply]
      module
  }

/-- The eight-parameter deformation tensor `Q(u, y)` defined in `(3.2)` (`main.tex:291-299`). -/
def deformationTensor (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap {
    toFun := qLinRight S c x
    map_add' := fun u₁ u₂ ↦ by
      ext y
      simp only [qLinRight, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, add_apply, map_add, add_smul, smul_add, sub_eq_add_neg, neg_add]
      abel
    map_smul' := fun r u ↦ by
      ext y
      simp only [qLinRight, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, smul_apply, map_smul, smul_eq_mul, smul_add, smul_sub, smul_smul,
        RingHom.id_apply]
      module
  }

@[simp, grind =] theorem deformationTensor_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u y : TangentSpace I x) :
    deformationTensor S c x u y =
      (1 / (2 * (S.halfDim : ℝ))) •
          (S.leeFormTheta x (S.J x y) • u - S.metric x u y • S.J x (S.leeVector x)) +
        (1 / (S.halfDim : ℝ)) •
          (c.lam1 • (S.leeFormTheta x u • y) +
            c.lam2 • (S.leeFormTheta x u • S.J x y) +
            c.lam3 • (S.leeFormTheta x (S.J x u) • y) +
            c.lam4 • (S.leeFormTheta x (S.J x u) • S.J x y) +
            c.lam5 • (S.leeFormTheta x y • u - S.leeFormTheta x (S.J x y) • S.J x u) +
            c.lam6 • (S.leeFormTheta x y • S.J x u + S.leeFormTheta x (S.J x y) • u) +
            c.lam7 • (S.metric x u y • S.leeVector x -
              S.metric x u (S.J x y) • S.J x (S.leeVector x)) +
            c.lam8 • (S.metric x u (S.J x y) • S.leeVector x +
              S.metric x u y • S.J x (S.leeVector x))) := by
  rfl

/-- The argument-swapped bilinear map `v ↦ u ↦ Q_x(u, v)` used in `CovariantDerivative.addOneForm`
without requiring `IsNormableSpace` on `TangentSpace I x`. -/
def deformationTensorFlip (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦
      LinearMap.toContinuousLinearMap {
        toFun := fun u ↦ deformationTensor S c x u v
        map_add' := fun u₁ u₂ ↦ by simp
        map_smul' := fun r u ↦ by simp
      }
    map_add' := fun v₁ v₂ ↦ by
      ext u
      exact map_add (deformationTensor S c x u) v₁ v₂
    map_smul' := fun r v ↦ by
      ext u
      exact map_smul (deformationTensor S c x u) r v
  }

@[simp, grind =] theorem deformationTensorFlip_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (v u : TangentSpace I x) :
    deformationTensorFlip S c x v u = deformationTensor S c x u v := by
  rfl

/-- Smoothness of `x ↦ Q_x(U x, V x)` on any set `s` for smooth local sections `U, V`. -/
theorem contMDiffOn_deformationTensor_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) {s : Set M} {U V : Π x : M, TangentSpace I x}
    (hU : CMDiff[s] ∞ (T% U)) (hV : CMDiff[s] ∞ (T% V)) :
    CMDiff[s] ∞ (T% fun x ↦ deformationTensor S c x (U x) (V x)) := by
  have hJU : CMDiff[s] ∞ (T% fun x ↦ S.J x (U x)) :=
    (S.contMDiff_J.contMDiffOn.clm_bundle_apply hU).congr fun x _ ↦
      congrArg (TotalSpace.mk' E x) ((S.J_apply x (U x)).trans (S.JCLM_apply x (U x)).symm)
  have hJV : CMDiff[s] ∞ (T% fun x ↦ S.J x (V x)) :=
    (S.contMDiff_J.contMDiffOn.clm_bundle_apply hV).congr fun x _ ↦
      congrArg (TotalSpace.mk' E x) ((S.J_apply x (V x)).trans (S.JCLM_apply x (V x)).symm)
  have hΩ : CMDiff[s] ∞ (T% S.leeVector) := S.contMDiff_leeVector.contMDiffOn
  have hJΩ : CMDiff[s] ∞ (T% fun x ↦ S.J x (S.leeVector x)) :=
    (S.contMDiff_J_apply S.contMDiff_leeVector).contMDiffOn
  have hθ (W : Π x : M, TangentSpace I x) (hW : CMDiff[s] ∞ (T% W)) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ S.leeFormTheta x (W x)) s := fun x hx ↦ by
    simpa [S.leeFormThetaCLM_apply] using
      (contMDiffWithinAt_totalSpace_iff.mp
        ((S.contMDiff_leeFormThetaCLM.contMDiffOn.clm_bundle_apply hW) x hx)).2
  have hg (W₁ W₂ : Π x : M, TangentSpace I x)
      (hW₁ : CMDiff[s] ∞ (T% W₁)) (hW₂ : CMDiff[s] ∞ (T% W₂)) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ S.metric x (W₁ x) (W₂ x)) s := fun x hx ↦ by
    simpa using (contMDiffWithinAt_totalSpace_iff.mp
      (((S.metric.contMDiff.contMDiffOn.clm_bundle_apply hW₁).clm_bundle_apply hW₂) x hx)).2
  have hθU := hθ U hU
  have hθV := hθ V hV
  have hθJU := hθ _ hJU
  have hθJV := hθ _ hJV
  have hgUV := hg U V hU hV
  have hgUJV := hg U _ hU hJV
  have hterm0 : CMDiff[s] ∞ (T% fun x ↦
      (1 / (2 * (S.halfDim : ℝ))) •
        (S.leeFormTheta x (S.J x (V x)) • U x -
          S.metric x (U x) (V x) • S.J x (S.leeVector x))) :=
    contMDiffOn_const.smul_section ((hθJV.smul_section hU).sub_section (hgUV.smul_section hJΩ))
  have hterm1 : CMDiff[s] ∞ (T% fun x ↦
      c.lam1 • (S.leeFormTheta x (U x) • V x) +
        c.lam2 • (S.leeFormTheta x (U x) • S.J x (V x)) +
        c.lam3 • (S.leeFormTheta x (S.J x (U x)) • V x) +
        c.lam4 • (S.leeFormTheta x (S.J x (U x)) • S.J x (V x))) :=
    (((contMDiffOn_const.smul_section (hθU.smul_section hV)).add_section
      (contMDiffOn_const.smul_section (hθU.smul_section hJV))).add_section
      (contMDiffOn_const.smul_section (hθJU.smul_section hV))).add_section
      (contMDiffOn_const.smul_section (hθJU.smul_section hJV))
  have hterm56 : CMDiff[s] ∞ (T% fun x ↦
      c.lam5 • (S.leeFormTheta x (V x) • U x - S.leeFormTheta x (S.J x (V x)) • S.J x (U x)) +
        c.lam6 • (S.leeFormTheta x (V x) • S.J x (U x) +
          S.leeFormTheta x (S.J x (V x)) • U x)) :=
    (contMDiffOn_const.smul_section
      ((hθV.smul_section hU).sub_section (hθJV.smul_section hJU))).add_section
      (contMDiffOn_const.smul_section
        ((hθV.smul_section hJU).add_section (hθJV.smul_section hU)))
  have hterm78 : CMDiff[s] ∞ (T% fun x ↦
      c.lam7 • (S.metric x (U x) (V x) • S.leeVector x -
          S.metric x (U x) (S.J x (V x)) • S.J x (S.leeVector x)) +
        c.lam8 • (S.metric x (U x) (S.J x (V x)) • S.leeVector x +
          S.metric x (U x) (V x) • S.J x (S.leeVector x))) :=
    (contMDiffOn_const.smul_section
      ((hgUV.smul_section hΩ).sub_section (hgUJV.smul_section hJΩ))).add_section
      (contMDiffOn_const.smul_section
        ((hgUJV.smul_section hΩ).add_section (hgUV.smul_section hJΩ)))
  have hcN : ContMDiffOn I 𝓘(ℝ) ∞ (fun _ : M ↦ (1 / (S.halfDim : ℝ))) s := contMDiffOn_const
  have hall : CMDiff[s] ∞ (T% fun x ↦
      ((1 / (2 * (S.halfDim : ℝ))) •
          (S.leeFormTheta x (S.J x (V x)) • U x -
            S.metric x (U x) (V x) • S.J x (S.leeVector x))) +
        (1 / (S.halfDim : ℝ)) •
          ((c.lam1 • (S.leeFormTheta x (U x) • V x) +
              c.lam2 • (S.leeFormTheta x (U x) • S.J x (V x)) +
              c.lam3 • (S.leeFormTheta x (S.J x (U x)) • V x) +
              c.lam4 • (S.leeFormTheta x (S.J x (U x)) • S.J x (V x))) +
            (c.lam5 • (S.leeFormTheta x (V x) • U x -
                S.leeFormTheta x (S.J x (V x)) • S.J x (U x)) +
              c.lam6 • (S.leeFormTheta x (V x) • S.J x (U x) +
                S.leeFormTheta x (S.J x (V x)) • U x)) +
            (c.lam7 • (S.metric x (U x) (V x) • S.leeVector x -
                S.metric x (U x) (S.J x (V x)) • S.J x (S.leeVector x)) +
              c.lam8 • (S.metric x (U x) (S.J x (V x)) • S.leeVector x +
                S.metric x (U x) (V x) • S.J x (S.leeVector x))))) :=
    hterm0.add_section (hcN.smul_section ((hterm1.add_section hterm56).add_section hterm78))
  exact hall.congr fun x _ ↦ by
    refine congrArg (TotalSpace.mk' E x) ?_
    rw [deformationTensor_apply]
    abel

/-- Smoothness of `x ↦ Q_x(U x, V x)` for smooth vector fields `U, V`. -/
theorem contMDiff_deformationTensor_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) {U V : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% fun x ↦ deformationTensor S c x (U x) (V x)) :=
  contMDiffOn_univ.mp (contMDiffOn_deformationTensor_apply S c hU.contMDiffOn hV.contMDiffOn)

/-- The eight-parameter complex connection `∇'_x y = ∇_x y + Q(x, y)` from `(3.1)` (`main.tex:285`).
-/
def complexConnection (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  S.cov.addOneForm (deformationTensorFlip S c)

theorem complexConnection_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) :
    complexConnection S c = S.cov.addOneForm (deformationTensorFlip S c) := by rfl

@[simp, grind =] theorem complexConnection_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    complexConnection S c Y x u = S.cov Y x u + deformationTensor S c x u (Y x) := by
  rw [complexConnection_def, CovariantDerivative.addOneForm_apply, add_apply,
    deformationTensorFlip_apply]

/-- Smoothness (`C^∞`) of every complex connection `complexConnection S c`. -/
theorem contMDiffCovariantDerivative_complexConnection (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) : (complexConnection S c).ContMDiffCovariantDerivative ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hcov : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.cov σ x)) Set.univ :=
    S.instContMDiffCovariantDerivative.contMDiff.contMDiff hσ
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (deformationTensorFlip S c x (σ x))) Set.univ := by
    rw [contMDiffOn_univ]
    intro x₀
    let e := trivializationAt E (TangentSpace I) x₀
    let b := Module.finBasis ℝ E
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have hL (j : Fin (Module.finrank ℝ E)) :
        CMDiff[e.baseSet] ∞ (T% (e.localFrame b j)) := e.contMDiffOn_localFrame_baseSet ∞ b j
    have hlocal : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z)
          y (deformationTensorFlip S c y (σ y))) e.baseSet := by
      refine contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e) b contMDiffOn_id
        (fun y hy ↦ ⟨hy, hy⟩) (A := fun y ↦ deformationTensorFlip S c y (σ y)) fun j ↦ ?_
      exact (contMDiffOn_deformationTensor_apply S c (hL j)
        (hσ.mono (Set.subset_univ _))).congr fun y _ ↦
          congrArg (TotalSpace.mk' E y) (deformationTensorFlip_apply ..)
    exact (hlocal.contMDiffAt (e.open_baseSet.mem_nhds hx₀)).contMDiffWithinAt
  have hsum := hcov.add_section hhom
  refine hsum.congr fun x _ ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E) x) ?_
  symm
  rw [complexConnection_def, CovariantDerivative.addOneForm_apply]
  rfl

scoped instance instContMDiffCovariantDerivativeComplexConnection
    (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) :
    (complexConnection S c).ContMDiffCovariantDerivative ∞ :=
  contMDiffCovariantDerivative_complexConnection S c

/-- The four-parameter family of complex symmetric connections `∇''` (eq. `(3.5)`). -/
def symmConnection (S : AlmostComplexNordenStructure I M) (mu1 mu2 mu3 mu4 : ℝ) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  complexConnection S (symmCoeff mu1 mu2 mu3 mu4)

theorem symmConnection_def (S : AlmostComplexNordenStructure I M) (mu1 mu2 mu3 mu4 : ℝ) :
    symmConnection S mu1 mu2 mu3 mu4 = complexConnection S (symmCoeff mu1 mu2 mu3 mu4) := by rfl

scoped instance instContMDiffCovariantDerivativeSymmConnection
    (S : AlmostComplexNordenStructure I M) (mu1 mu2 mu3 mu4 : ℝ) :
    (symmConnection S mu1 mu2 mu3 mu4).ContMDiffCovariantDerivative ∞ := by
  rw [symmConnection_def]
  exact contMDiffCovariantDerivative_complexConnection S (symmCoeff mu1 mu2 mu3 mu4)

@[simp, grind =] theorem symmConnection_apply (S : AlmostComplexNordenStructure I M)
    (mu1 mu2 mu3 mu4 : ℝ) (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    symmConnection S mu1 mu2 mu3 mu4 Y x u =
      S.cov Y x u +
        (1 / (2 * (S.halfDim : ℝ))) •
          (S.leeFormTheta x (S.J x (Y x)) • u + S.leeFormTheta x (S.J x u) • Y x -
            S.metric x u (Y x) • S.J x (S.leeVector x)) +
        (1 / (S.halfDim : ℝ)) •
          (mu1 • (S.leeFormTheta x u • Y x + S.leeFormTheta x (Y x) • u -
              S.leeFormTheta x (S.J x u) • S.J x (Y x) -
              S.leeFormTheta x (S.J x (Y x)) • S.J x u) +
            mu2 • (S.leeFormTheta x (S.J x u) • Y x + S.leeFormTheta x (S.J x (Y x)) • u +
              S.leeFormTheta x u • S.J x (Y x) + S.leeFormTheta x (Y x) • S.J x u) +
            mu3 • (S.metric x u (Y x) • S.leeVector x -
              S.metric x u (S.J x (Y x)) • S.J x (S.leeVector x)) +
            mu4 • (S.metric x u (S.J x (Y x)) • S.leeVector x +
              S.metric x u (Y x) • S.J x (S.leeVector x))) := by
  rw [symmConnection_def, complexConnection_apply, deformationTensor_apply]
  simp only [symmCoeff_lam1, symmCoeff_lam2, symmCoeff_lam3, symmCoeff_lam4, symmCoeff_lam5,
    symmCoeff_lam6, symmCoeff_lam7, symmCoeff_lam8]
  have h12 : (1 / (S.halfDim : ℝ)) * (1 / 2 : ℝ) = 1 / (2 * (S.halfDim : ℝ)) := by ring
  module

/-- The Yano connection (eq. `(3.5)` with `μ₁ = μ₃ = 0`, `μ₄ = -μ₂ = 1/4`). -/
def yanoConnection (S : AlmostComplexNordenStructure I M) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  complexConnection S yanoCoeff

theorem yanoConnection_def (S : AlmostComplexNordenStructure I M) :
    yanoConnection S = complexConnection S yanoCoeff := by rfl

/-- The two-parameter family of natural connections `∇'''` (eq. `(3.7)`). -/
def naturalConnection (S : AlmostComplexNordenStructure I M) (s t : ℝ) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  complexConnection S (naturalCoeff s t)

theorem naturalConnection_def (S : AlmostComplexNordenStructure I M) (s t : ℝ) :
    naturalConnection S s t = complexConnection S (naturalCoeff s t) := by rfl

scoped instance instContMDiffCovariantDerivativeNaturalConnection
    (S : AlmostComplexNordenStructure I M) (s t : ℝ) :
    (naturalConnection S s t).ContMDiffCovariantDerivative ∞ := by
  rw [naturalConnection_def]
  exact contMDiffCovariantDerivative_complexConnection S (naturalCoeff s t)

@[simp, grind =] theorem naturalConnection_apply (S : AlmostComplexNordenStructure I M)
    (s t : ℝ) (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    naturalConnection S s t Y x u =
      S.cov Y x u +
        ((1 - 2 * s) / (2 * (S.halfDim : ℝ))) •
          (S.leeFormTheta x (S.J x (Y x)) • u - S.metric x u (Y x) • S.J x (S.leeVector x)) +
        (1 / (S.halfDim : ℝ)) •
          (s • (S.metric x u (S.J x (Y x)) • S.leeVector x - S.leeFormTheta x (Y x) • S.J x u) +
            t • (S.metric x u (Y x) • S.leeVector x -
              S.metric x u (S.J x (Y x)) • S.J x (S.leeVector x) -
              S.leeFormTheta x (Y x) • u + S.leeFormTheta x (S.J x (Y x)) • S.J x u)) := by
  rw [naturalConnection_def, complexConnection_apply, deformationTensor_apply]
  simp only [naturalCoeff_lam1, naturalCoeff_lam2, naturalCoeff_lam3, naturalCoeff_lam4,
    naturalCoeff_lam5, naturalCoeff_lam6, naturalCoeff_lam7, naturalCoeff_lam8]
  have h12 : (1 - 2 * s) / (2 * (S.halfDim : ℝ)) =
      1 / (2 * (S.halfDim : ℝ)) + (1 / (S.halfDim : ℝ)) * (-s) := by ring
  rw [h12]
  module

/-- The canonical connection / `B`-connection (eq. `(3.7)` with `s = 1/4`, `t = 0`). -/
def canonicalBConnection (S : AlmostComplexNordenStructure I M) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  complexConnection S canonicalBCoeff

theorem canonicalBConnection_def (S : AlmostComplexNordenStructure I M) :
    canonicalBConnection S = complexConnection S canonicalBCoeff := by rfl

/-- The canonical semi-symmetric metric connection `∇⁰` (eq. `(3.8)`, `s = 0`, `t = 0`). -/
def canonConnection0 (S : AlmostComplexNordenStructure I M) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  complexConnection S canon0Coeff

theorem canonConnection0_def (S : AlmostComplexNordenStructure I M) :
    canonConnection0 S = complexConnection S canon0Coeff := by rfl

scoped instance instContMDiffCovariantDerivativeCanonConnection0
    (S : AlmostComplexNordenStructure I M) :
    (canonConnection0 S).ContMDiffCovariantDerivative ∞ := by
  rw [canonConnection0_def]
  exact contMDiffCovariantDerivative_complexConnection S canon0Coeff

@[simp, grind =] theorem canonConnection0_apply (S : AlmostComplexNordenStructure I M)
    (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    canonConnection0 S Y x u =
      S.cov Y x u +
        (1 / (2 * (S.halfDim : ℝ))) •
          (S.leeFormTheta x (S.J x (Y x)) • u -
            S.metric x u (Y x) • S.J x (S.leeVector x)) := by
  rw [canonConnection0_def, canon0Coeff, ← naturalConnection_def, naturalConnection_apply]
  simp only [mul_zero, sub_zero, zero_smul, add_zero, smul_zero]

/-! ### 4. Theorem 3.1 (Eqs. `(3.1)`–`(3.2)`, `main.tex:279-308`): `∇'` is Almost Complex -/

/-- **Theorem 3.1 (`main.tex:279-308`)**: On a `𝒲₁`-manifold with Norden metric (`dim M = 2n ≥ 2`),
every connection `∇'` in the eight-parameter family `(3.1)`–`(3.2)` is almost complex (`∇' J = 0`).
-/
theorem isAlmostComplexConnection_complexConnection (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim) (c : ComplexCoeff) :
    IsAlmostComplexConnection S.toAlmostComplex (complexConnection S c) := by
  intro x u v
  refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
  change S.metric x (covDerivJOf S.toAlmostComplex (complexConnection S c) x u v) w = 0
  rw [complexConnection_def, covDerivJOf_addOneForm, covDerivJOf_eq_covDerivJ, map_sub, map_add,
    sub_apply, add_apply]
  have hJ : ∀ t : TangentSpace I x,
      (fun y ↦ ⇑(S.toAlmostComplex.toEndomorphism y)) x t = S.J x t := fun t ↦ (S.J_apply x t).symm
  simp only [hJ, S.metric_J_apply, ← S.tensorF_apply_eq]
  simp only [deformationTensorFlip_apply, deformationTensor_apply, S.J_apply_J,
    map_add, map_sub, map_smul, map_neg, add_apply, sub_apply, smul_apply, neg_apply,
    smul_eq_mul, S.metric_J_J, S.metric_J_apply, S.metric_leeVector_apply]
  have hw1 : (2 * (S.halfDim : ℝ)) * S.tensorF x u v w =
      S.metric x u v * S.leeFormTheta x w +
        S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
        S.metric x u w * S.leeFormTheta x v +
        S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v) := S.isW1_iff.mp hW1 x u v w
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hF : S.tensorF x u v w =
      (1 / (2 * (S.halfDim : ℝ))) *
        (S.metric x u v * S.leeFormTheta x w +
          S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
          S.metric x u w * S.leeFormTheta x v +
          S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v)) := by
    field_simp [hn0]
    linarith
  rw [hF]
  ring

/-- **Remark (`main.tex:310-313`)**: every connection in the two-parameter family
`teofilova2009Coeff lam1 lam2` is almost complex on any `𝒲₁`-manifold (`2n ≥ 2`). -/
theorem isAlmostComplexConnection_teofilova2009 (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim) (lam1 lam2 : ℝ) :
    IsAlmostComplexConnection S.toAlmostComplex
      (complexConnection S (teofilova2009Coeff lam1 lam2)) :=
  isAlmostComplexConnection_complexConnection S hW1 hn (teofilova2009Coeff lam1 lam2)

/-! ### 5. Lowered `(0, 4)`-Curvature Tensors `R'` and `R⁰` -/

section Curvature
variable [T2Space M]
open scoped Papers.arxiv_1104_5337

/-- The lowered `(0, 4)`-curvature tensor `R'(x, y, z, u) = g(R^{∇'}(x, y) z, u)` of `∇'`. -/
def complexCurvTensor4 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  S.metric.riemannTensor (complexConnection S c) x

theorem complexCurvTensor4_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    complexCurvTensor4 S c x = S.metric.riemannTensor (complexConnection S c) x := by rfl

@[simp, grind =] theorem complexCurvTensor4_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v w z : TangentSpace I x) :
    complexCurvTensor4 S c x u v w z =
      S.metric x ((complexConnection S c).curvatureTensor x u v w) z := by
  rw [complexCurvTensor4_def, S.metric.riemannTensor_apply]

/-- The lowered `(0, 4)`-curvature tensor `R⁰(x, y, z, u) = g(R^{∇⁰}(x, y) z, u)` of `∇⁰`. -/
def canonCurvTensor4 (S : AlmostComplexNordenStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  complexCurvTensor4 S canon0Coeff x

theorem canonCurvTensor4_def (S : AlmostComplexNordenStructure I M) (x : M) :
    canonCurvTensor4 S x = complexCurvTensor4 S canon0Coeff x := by rfl

@[simp, grind =] theorem canonCurvTensor4_apply (S : AlmostComplexNordenStructure I M)
    (x : M) (u v w z : TangentSpace I x) :
    canonCurvTensor4 S x u v w z =
      S.metric x ((canonConnection0 S).curvatureTensor x u v w) z := by
  rw [canonCurvTensor4_def, complexCurvTensor4_apply]
  congr 2

end Curvature
end Connections
end Papers.arxiv_1104_5337
