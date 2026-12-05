module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Complex connections on
   conformal Kähler manifolds with Norden metric", arXiv:1104.5337 (v1),
   https://arxiv.org/abs/1104.5337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5337.Conformal
public import Papers.arxiv_1104_5337.LieExample

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Literal Statement Counterexamples and Six-Dimensional Joint Non-Vacuity (`arXiv:1104.5337v1`)

Formalizes literal disproof theorems for the source paper's unconditioned "only if"
statements and Section 5 computational slips, together with an explicit six-dimensional joint
non-vacuity witness on `ℂ × ℂ × ℂ`:

- Explicit flat Kähler Norden models `flatNorden2` on `ℂ`, `conformalNorden2` (`2D` conformal
  Kähler Norden with non-vanishing Lee form `θ ≠ 0`), and `flatNorden4` on `ℂ × ℂ`.
- Literal disproofs of Theorem 3.2 (`main.tex:338-343`) and Theorem 3.3 (`main.tex:390-395`) in
  dimension `2` (`disproof_symm_only_if_dim2`, `disproof_natural_only_if_dim2`) and on Kähler
  Norden manifolds (`disproof_symm_only_if_kahler`, `disproof_natural_only_if_kahler`).
- Literal disproofs of Theorem 3.4 (`main.tex:549`) and Corollary 3.1 (`main.tex:587`) "only if"
  claims on the 4D conformal Kähler Norden Lie group `Semidirect4 1 0` (`disproof_thm1_only_if`,
  `disproof_cor_only_if`).
- Literal disproofs of the Section 5 typos in eqs. `(5.5)` and `(5.9)`, `S₁ = S₂ = S₃ = 0`, and
  Proposition 5.2 (`main.tex:774`, `831`, `842`, `845`): `disproof_lie_nabla1_e2_e3_typo`,
  `disproof_lie_nabla01_e4_e4_typo`, `disproof_lie_S1_S2_S3_nonzero`,
  `disproof_lie_eightParam_not_flat`.
- Explicit 6D non-flat Kähler Norden manifold `nordenK6` on `ℂ × ℂ × ℂ` and its conformal
  transformation `conformalNorden6` by a quadratic pluriharmonic factor `conformalFactor6`,
  establishing `nonvacuity_sixDim_conformalKahler` (`halfDim = 3`, `IsConformalKahlerNorden`,
  `θ ≠ 0`, `θ(Ω) = 36`, `θ(J Ω) = -144`, `R⁰ ≠ 0`, and pointwise linear independence of all six
  bilinear forms `{∇θ, ∇θ ∘ J, θ ⊗ θ - θ* ⊗ θ*, S₃, g, g̃}` at `0`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Norden Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_1104_5337

/-! ### 1. Flat Connections and Model Norden Manifolds (`2D` and `4D`) -/

section FlatModels

private def flatCov (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    CovariantDerivative 𝓘(ℝ, F) F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) where
  toFun Y x :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun y : F ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)) x)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ ↦ by
        let f₁ : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (σ y)
        let f₂ : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (σ' y)
        have h1 : DifferentiableAt ℝ f₁ x :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ
        have h2 : DifferentiableAt ℝ f₂ x :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ'
        have hsum : (fun y : F ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y ((σ + σ') y)) =
            f₁ + f₂ := funext fun y ↦ map_add _ _ _
        refine ContinuousLinearMap.ext fun v ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective ?_
        simp only [add_apply, map_add, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, hsum,
          fderiv_add h1 h2]
        rfl
      leibniz := fun {σ g x} hσ hg _ ↦ by
        let f₁ : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (σ y)
        have h1 : DifferentiableAt ℝ f₁ x :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ
        have h2 : DifferentiableAt ℝ g x := hg.differentiableAt
        have hsm : (fun y : F ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y ((g • σ) y)) =
            g • f₁ := funext fun y ↦ map_smul _ _ _
        refine ContinuousLinearMap.ext fun v ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, TauCeti.mvfderiv_eq_fderiv_apply,
          hsm, fderiv_smul h2 h1]
        rfl }

private theorem flatCov_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : Π x : F, TangentSpace 𝓘(ℝ, F) x) (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x (flatCov F Y x v) =
      fderiv ℝ (fun y : F ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)) x
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem isTorsionFree_flatCov (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (flatCov F).IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x _ _
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  have hbr := congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (V := X) (W := Y)) x
  rw [map_sub, flatCov_apply, flatCov_apply, hbr]
  exact (congrFun (VectorField.lieBracket_eq (𝕜 := ℝ) (V := X) (W := Y)) x).symm

private theorem isMetricCompatible_flatCov_const {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g₀ : F →L[ℝ] F →L[ℝ] ℝ)
    (hg : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F))
    (hge : ∀ x (u v : TangentSpace 𝓘(ℝ, F) x),
      hg x u v = g₀ (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v)) :
    hg.IsMetricCompatible (flatCov F) := by
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  let Yf : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)
  let Zf : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Z y)
  have hY' : DifferentiableAt ℝ Yf x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
  have hZ' : DifferentiableAt ℝ Zf x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ
  have heq : (fun y ↦ hg y (Y y) (Z y)) = fun y ↦ g₀ (Yf y) (Zf y) := funext fun y ↦ hge y _ _
  have hdf : HasFDerivAt (fun y ↦ g₀ (Yf y) (Zf y))
      ((g₀ (Yf x)).comp (fderiv ℝ Zf x) + (g₀.comp (fderiv ℝ Yf x)).flip (Zf x)) x :=
    (g₀.hasFDerivAt.comp x hY'.hasFDerivAt).clm_apply hZ'.hasFDerivAt
  rw [heq, TauCeti.mvfderiv_eq_fderiv_apply,
    show fderiv ℝ (fun y ↦ g₀ (Yf y) (Zf y)) x v =
      fderiv ℝ (fun y ↦ g₀ (Yf y) (Zf y)) x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) from rfl,
    hdf.fderiv, hge x, hge x, flatCov_apply, flatCov_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply]
  dsimp only [Yf, Zf]
  abel

private theorem contMDiff_bilin_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g₀ : F →L[ℝ] F →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ)
        x g₀) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := F) (V := TangentSpace 𝓘(ℝ, F)) (F₂ := F →L[ℝ] ℝ)
    (W := fun y ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) (c := fun _ ↦ g₀) fun a x _ hx₂ ↦ ?_
  apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ := g₀ u
  change ((trivializationAt (F →L[ℝ] ℝ)
      (fun y ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only; rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

private theorem isKahlerNorden_of_flat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (Jc : AlmostComplexStructure F) (JcCLM : F →L[ℝ] F)
    (hJc : ∀ v, JcCLM v = Jc v) (g₀ : F →L[ℝ] F →L[ℝ] ℝ)
    (hg_sym : g₀.toBilinForm.IsSymm) (hg_nd : g₀.toBilinForm.Nondegenerate)
    (hnorden : ∀ u v, g₀ (Jc u) (Jc v) = -g₀ u v) :
    let Jsm : SmoothAlmostComplexStructure 𝓘(ℝ, F) F := Jc.constSmooth
    let gm : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) :=
      ⟨⟨fun _ ↦ g₀, contMDiff_bilin_const g₀⟩, fun _ ↦ hg_sym, fun _ ↦ hg_nd⟩
    let S : AlmostComplexNordenStructure 𝓘(ℝ, F) F :=
      ⟨Jsm, gm, fun x u v ↦ by
        let u' := NormedSpace.fromTangentSpace x u
        let v' := NormedSpace.fromTangentSpace x v
        change g₀ (Jc.constSmooth x u') (Jc.constSmooth x v') = -g₀ u' v'
        rw [Jc.constSmooth_apply, Jc.constSmooth_apply]
        exact hnorden u' v'⟩
    S.IsKahlerNorden := by
  intro Jsm gm S
  have hlc : gm.IsLeviCivitaConnection (flatCov F) :=
    ⟨isMetricCompatible_flatCov_const g₀ gm fun _ _ _ ↦ rfl,
      (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp (isTorsionFree_flatCov F)⟩
  rw [AlmostComplexNordenStructure.isKahlerNorden_iff_covDerivJ_eq_zero]
  intro x u v
  let Y := FiberBundle.extend F v
  let Yf : F → F := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend 𝓘(ℝ, F) F v
  have hJY : MDiffAt (T% fun y ↦ S.J y (Y y)) x := S.mdifferentiableAt_J_apply hY
  have hY' : DifferentiableAt ℝ Yf x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
  have hJeq : (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (S.J y (Y y))) =
      fun y ↦ JcCLM (Yf y) := funext fun y ↦ by
    rw [S.J_apply, Jc.fromTangentSpace_constSmooth_apply, hJc]
  have hf_comp : fderiv ℝ (fun y ↦ JcCLM (Yf y)) x = JcCLM.comp (fderiv ℝ Yf x) :=
    (JcCLM.hasFDerivAt.comp x hY'.hasFDerivAt).fderiv
  rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective.eq_iff, map_zero,
    S.covDerivJ_apply_extend, map_sub, S.cov_def,
    gm.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc hJY u,
    gm.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc hY u, S.J_apply,
    flatCov_apply, Jc.fromTangentSpace_constSmooth_apply, ← hJc _, flatCov_apply, hJeq, hf_comp,
    ContinuousLinearMap.comp_apply, sub_self]

private def J2CLM : ℂ →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

private def J2AC : AlmostComplexStructure ℂ where
  toLinearMap := J2CLM.toLinearMap
  square_neg := LinearMap.ext fun v ↦ by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

private def g2CLM : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : ℂ ↦ (u * v).re)
    (fun _ _ _ ↦ by simp [add_mul])
    (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add])
    (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul]; ring)).toContinuousBilinearMap

private theorem g2CLM_apply (u v : ℂ) : g2CLM u v = (u * v).re := rfl

private theorem g2CLM_isSymm : g2CLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, g2CLM_apply, mul_comm]⟩

private theorem g2CLM_nondeg : g2CLM.toBilinForm.Nondegenerate := by
  have hsep : ∀ u : ℂ, (∀ v, g2CLM.toBilinForm u v = 0) → u = 0 := fun u hu ↦ by
    have h1 := hu 1; have h2 := hu Complex.I
    simp only [ContinuousLinearMap.toBilinForm_apply, g2CLM_apply, mul_one, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, zero_sub] at h1 h2
    exact Complex.ext (by simpa using h1) (by simpa using h2)
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (g2CLM_isSymm.eq v u).trans (hv u)⟩

/-- Flat `2D` Kähler Norden structure on `ℂ` with `J₀ z = i z` and `g₀(u, v) = Re(u v)`. -/
def flatNorden2 : AlmostComplexNordenStructure 𝓘(ℝ, ℂ) ℂ where
  toAlmostComplex := J2AC.constSmooth
  metric := ⟨⟨fun _ ↦ g2CLM, contMDiff_bilin_const g2CLM⟩, fun _ ↦ g2CLM_isSymm,
    fun _ ↦ g2CLM_nondeg⟩
  norden z u v := by
    let u' := NormedSpace.fromTangentSpace z u
    let v' := NormedSpace.fromTangentSpace z v
    change g2CLM (J2AC.constSmooth z u') (J2AC.constSmooth z v') = -g2CLM u' v'
    rw [J2AC.constSmooth_apply, J2AC.constSmooth_apply, g2CLM_apply, g2CLM_apply]
    change (Complex.I * u' * (Complex.I * v')).re = -(u' * v').re
    rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, Complex.neg_re]

@[simp, grind =] theorem flatNorden2_halfDim : flatNorden2.halfDim = 1 := by
  rw [AlmostComplexNordenStructure.halfDim_def]
  change Module.finrank ℝ ℂ / 2 = 1
  norm_num [Complex.finrank_real_complex]

@[simp, grind =] theorem flatNorden2_metric_apply (z : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) :
    flatNorden2.metric z u v =
      (NormedSpace.fromTangentSpace z u * NormedSpace.fromTangentSpace z v).re :=
  g2CLM_apply (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)

theorem flatNorden2_J_apply (z : ℂ) (u : TangentSpace 𝓘(ℝ, ℂ) z) :
    NormedSpace.fromTangentSpace z (flatNorden2.J z u) =
      Complex.I * NormedSpace.fromTangentSpace z u := by
  rw [flatNorden2.J_apply]
  exact J2AC.fromTangentSpace_constSmooth_apply z u

theorem flatNorden2_isKahlerNorden : flatNorden2.IsKahlerNorden :=
  isKahlerNorden_of_flat J2AC J2CLM (fun _ ↦ rfl) g2CLM g2CLM_isSymm g2CLM_nondeg fun u v ↦ by
    change (Complex.I * u * (Complex.I * v)).re = -(u * v).re
    rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, Complex.neg_re]

/-- Linear conformal factor `u₂(z) = Re(z)` on `ℂ`. -/
def conformalFactor2 (z : ℂ) : ℝ := z.re

theorem conformalFactor2_def (z : ℂ) : conformalFactor2 z = z.re := by rfl

@[simp, grind =] theorem conformalFactor2_apply (z : ℂ) : conformalFactor2 z = z.re := by rfl

theorem contMDiff_conformalFactor2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ conformalFactor2 :=
  Complex.reCLM.contDiff.contMDiff

theorem isPluriharmonic_conformalFactor2 :
    IsPluriharmonicFunction flatNorden2.toAlmostComplex conformalFactor2 := by
  rw [isPluriharmonicFunction_iff contMDiff_conformalFactor2]
  let A : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (-Complex.imCLM)
  have heq : compJForm flatNorden2.toAlmostComplex
      (duForm conformalFactor2 contMDiff_conformalFactor2) =
      (SmoothForm.const A : SmoothForm (modelWithCornersSelf ℝ ℂ) ℂ ℝ 1) := by
    ext z v
    rw [compJForm_apply, degreeOneEquiv_duForm, TauCeti.mvfderiv_eq_fderiv_apply,
      show conformalFactor2 = Complex.reCLM from rfl, Complex.reCLM.fderiv,
      ← flatNorden2.J_apply, SmoothForm.const_apply]
    change (NormedSpace.fromTangentSpace z (flatNorden2.J z (v 0))).re = _
    rw [flatNorden2_J_apply]
    simp [A]
  rw [heq]
  exact SmoothForm.isClosed_const A

/-- Explicit `2D` conformal Kähler Norden manifold `(ℂ, i, e^{2 Re z} g₀)` with non-vanishing Lee
form `θ ≠ 0`. -/
def conformalNorden2 : AlmostComplexNordenStructure 𝓘(ℝ, ℂ) ℂ :=
  conformalNordenStructure flatNorden2 conformalFactor2 contMDiff_conformalFactor2

theorem conformalNorden2_def :
    conformalNorden2 =
      conformalNordenStructure flatNorden2 conformalFactor2 contMDiff_conformalFactor2 := by
  rfl

@[simp, grind =] theorem conformalNorden2_halfDim : conformalNorden2.halfDim = 1 := by
  rw [conformalNorden2_def, conformalNordenStructure_halfDim, flatNorden2_halfDim]

theorem conformalNorden2_isConformalKahlerNorden : conformalNorden2.IsConformalKahlerNorden :=
  flatNorden2_isKahlerNorden.isConformalKahlerNorden.conformal_of_isPluriharmonic
    contMDiff_conformalFactor2 isPluriharmonic_conformalFactor2

theorem conformalNorden2_leeFormTheta_ne_zero : conformalNorden2.leeFormTheta (0 : ℂ) ≠ 0 := by
  intro h0
  let i0 : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (0 : ℂ)).symm Complex.I
  have hev := congrArg (fun f : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) →ₗ[ℝ] ℝ ↦ f i0) h0
  rw [conformalNorden2_def, conformal_leeFormTheta_eq,
    flatNorden2_isKahlerNorden.leeFormTheta_eq_zero, LinearMap.zero_apply, zero_add,
    flatNorden2_halfDim, TauCeti.mvfderiv_eq_fderiv_apply] at hev
  change (2 * ((1 : ℕ) : ℝ)) * fderiv ℝ (fun z : ℂ ↦ z.re) 0 (flatNorden2.J (0 : ℂ) i0) = 0 at hev
  rw [show (fun z : ℂ ↦ z.re) = Complex.reCLM from rfl, Complex.reCLM.fderiv] at hev
  change (2 * ((1 : ℕ) : ℝ)) *
      (NormedSpace.fromTangentSpace (0 : ℂ) (flatNorden2.J (0 : ℂ) i0)).re = 0 at hev
  rw [flatNorden2_J_apply, show NormedSpace.fromTangentSpace (0 : ℂ) i0 = Complex.I from rfl,
    Complex.I_mul_I] at hev
  norm_num at hev

private def J4CLM : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (ℂ × ℂ)).restrictScalars ℝ

private def J4AC : AlmostComplexStructure (ℂ × ℂ) where
  toLinearMap := J4CLM.toLinearMap
  square_neg := LinearMap.ext fun v ↦ by
    change (Complex.I * (Complex.I * v.1), Complex.I * (Complex.I * v.2)) = (-v.1, -v.2)
    simp [← mul_assoc]

private def g4CLM : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : ℂ × ℂ ↦ (u.1 * v.1 + u.2 * v.2).re)
    (fun _ _ _ ↦ by simp [add_mul]; ring)
    (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul, mul_assoc, Complex.add_re]; ring)
    (fun _ _ _ ↦ by simp [mul_add]; ring)
    (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul, mul_left_comm, Complex.add_re]; ring)
    ).toContinuousBilinearMap

private theorem g4CLM_apply (u v : ℂ × ℂ) : g4CLM u v = (u.1 * v.1 + u.2 * v.2).re := rfl

private theorem g4CLM_isSymm : g4CLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, g4CLM_apply, mul_comm u.1 v.1,
      mul_comm u.2 v.2]⟩

private theorem g4CLM_nondeg : g4CLM.toBilinForm.Nondegenerate := by
  have hsep : ∀ u : ℂ × ℂ, (∀ v, g4CLM.toBilinForm u v = 0) → u = 0 := fun u hu ↦ by
    have h1 := hu (1, 0)
    have h2 := hu (Complex.I, 0)
    have h3 := hu (0, 1)
    have h4 := hu (0, Complex.I)
    simp only [ContinuousLinearMap.toBilinForm_apply, g4CLM_apply, mul_one, mul_zero, add_zero,
      zero_add, Complex.mul_re, Complex.I_re, Complex.I_im, zero_sub] at h1 h2 h3 h4
    exact Prod.ext (Complex.ext (by simpa using h1) (by simpa using h2))
      (Complex.ext (by simpa using h3) (by simpa using h4))
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (g4CLM_isSymm.eq v u).trans (hv u)⟩

/-- Flat `4D` Kähler Norden structure on `ℂ × ℂ` (`θ = 0`). -/
def flatNorden4 : AlmostComplexNordenStructure 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) where
  toAlmostComplex := J4AC.constSmooth
  metric := ⟨⟨fun _ ↦ g4CLM, contMDiff_bilin_const g4CLM⟩, fun _ ↦ g4CLM_isSymm,
    fun _ ↦ g4CLM_nondeg⟩
  norden z u v := by
    let u' := NormedSpace.fromTangentSpace z u
    let v' := NormedSpace.fromTangentSpace z v
    change g4CLM (J4AC.constSmooth z u') (J4AC.constSmooth z v') = -g4CLM u' v'
    rw [J4AC.constSmooth_apply, J4AC.constSmooth_apply, g4CLM_apply, g4CLM_apply]
    change (Complex.I * u'.1 * (Complex.I * v'.1) + Complex.I * u'.2 * (Complex.I * v'.2)).re =
      -(u'.1 * v'.1 + u'.2 * v'.2).re
    rw [show Complex.I * u'.1 * (Complex.I * v'.1) + Complex.I * u'.2 * (Complex.I * v'.2) =
        -(u'.1 * v'.1 + u'.2 * v'.2) from by
      rw [mul_mul_mul_comm, mul_mul_mul_comm Complex.I u'.2, Complex.I_mul_I]; ring, Complex.neg_re]

@[simp, grind =] theorem flatNorden4_halfDim : flatNorden4.halfDim = 2 := by
  rw [AlmostComplexNordenStructure.halfDim_def]
  change Module.finrank ℝ (ℂ × ℂ) / 2 = 2
  rw [Module.finrank_prod, Complex.finrank_real_complex]

@[simp, grind =] theorem flatNorden4_metric_apply (z : ℂ × ℂ)
    (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ) z) :
    flatNorden4.metric z u v =
      ((NormedSpace.fromTangentSpace z u).1 * (NormedSpace.fromTangentSpace z v).1 +
        (NormedSpace.fromTangentSpace z u).2 * (NormedSpace.fromTangentSpace z v).2).re :=
  g4CLM_apply (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)

theorem flatNorden4_J_apply (z : ℂ × ℂ) (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) z) :
    NormedSpace.fromTangentSpace z (flatNorden4.J z u) =
      (Complex.I * (NormedSpace.fromTangentSpace z u).1,
        Complex.I * (NormedSpace.fromTangentSpace z u).2) := by
  rw [flatNorden4.J_apply]
  exact J4AC.fromTangentSpace_constSmooth_apply z u

theorem flatNorden4_isKahlerNorden : flatNorden4.IsKahlerNorden :=
  isKahlerNorden_of_flat J4AC J4CLM (fun _ ↦ rfl) g4CLM g4CLM_isSymm g4CLM_nondeg fun u v ↦ by
    change g4CLM (Complex.I * u.1, Complex.I * u.2) (Complex.I * v.1, Complex.I * v.2) = -g4CLM u v
    rw [g4CLM_apply, g4CLM_apply]
    rw [show Complex.I * u.1 * (Complex.I * v.1) + Complex.I * u.2 * (Complex.I * v.2) =
        -(u.1 * v.1 + u.2 * v.2) from by
      rw [mul_mul_mul_comm, mul_mul_mul_comm Complex.I u.2, Complex.I_mul_I]; ring, Complex.neg_re]

theorem flatNorden4_isConformalKahlerNorden : flatNorden4.IsConformalKahlerNorden :=
  flatNorden4_isKahlerNorden.isConformalKahlerNorden

end FlatModels

/-! ### 2. Literal Disproofs of Theorems 3.2–3.4, Corollary 3.1, and §5 Slips -/

section LiteralDisproofs

private theorem complexConnection_eq_cov_of_kahler {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {S : AlmostComplexNordenStructure I M} (hK : S.IsKahlerNorden)
    (c : ComplexCoeff) : complexConnection S c = S.cov := by
  ext Y x v
  have hθ (y : M) : S.leeFormTheta y = 0 := hK.leeFormTheta_eq_zero y
  have hΩ (y : M) : S.leeVector y = 0 :=
    (S.metric.nondegenerate y).1 _ fun w ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, S.metric_leeVector_apply, hθ y,
        LinearMap.zero_apply]
  rw [complexConnection_apply, deformationTensor_apply, hθ x, hΩ x]
  simp

private theorem isNaturalConnection_cov_of_kahler {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {S : AlmostComplexNordenStructure I M} (hK : S.IsKahlerNorden) :
    IsNaturalConnection S S.cov := by
  rw [isNaturalConnection_iff, isAlmostComplexConnection_iff]
  refine ⟨fun x u v ↦ ?_, S.isMetricCompatible⟩
  rw [covDerivJOf_eq_covDerivJ]
  exact (S.isKahlerNorden_iff_covDerivJ_eq_zero.mp hK) x u v

/-- Disproof of the literal Theorem 3.2 (`main.tex:338-343`) "only if" claim in dimension `2`:
on `conformalNorden2` (`2n = 2`), `λ₁ = -λ₄` and `λ₂ = λ₃ - 1/2` suffice for torsion-freeness even
when `λ₄ ≠ -λ₅` and `λ₂ ≠ λ₆`. -/
theorem disproof_symm_only_if_dim2 :
    ∃ (S : AlmostComplexNordenStructure 𝓘(ℝ, ℂ) ℂ),
      S.IsConformalKahlerNorden ∧ (∃ x : ℂ, S.leeFormTheta x ≠ 0) ∧
        ∃ c : ComplexCoeff, (complexConnection S c).torsion = 0 ∧
          ¬ (c.lam1 = -c.lam4 ∧ c.lam4 = -c.lam5 ∧ c.lam2 = c.lam6 ∧
            c.lam2 = c.lam3 - 1 / 2) := by
  refine ⟨conformalNorden2, conformalNorden2_isConformalKahlerNorden,
    ⟨0, conformalNorden2_leeFormTheta_ne_zero⟩,
    ⟨0, 0, 1 / 2, 0, 1, 0, 0, 0⟩, ?_, ?_⟩
  · rw [complexConnection_torsion_eq_zero_iff_of_halfDim_eq_one conformalNorden2
      conformalNorden2_halfDim ⟨0, conformalNorden2_leeFormTheta_ne_zero⟩]
    norm_num
  · rintro ⟨_, h45, _⟩; norm_num at h45

/-- Disproof of the literal Theorem 3.2 (`main.tex:338-343`) "only if" claim when `θ = 0`: on `4D`
flat Kähler Norden manifold `flatNorden4`, every `complexConnection` is torsion-free regardless of
the parameters `λᵢ`. -/
theorem disproof_symm_only_if_kahler :
    ∃ (S : AlmostComplexNordenStructure 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)),
      S.IsConformalKahlerNorden ∧ S.halfDim = 2 ∧
        ∃ c : ComplexCoeff, (complexConnection S c).torsion = 0 ∧
          ¬ (c.lam1 = -c.lam4 ∧ c.lam4 = -c.lam5 ∧ c.lam2 = c.lam6 ∧
            c.lam2 = c.lam3 - 1 / 2) := by
  refine ⟨flatNorden4, flatNorden4_isConformalKahlerNorden, flatNorden4_halfDim,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ?_, ?_⟩
  · rw [complexConnection_eq_cov_of_kahler flatNorden4_isKahlerNorden]
    exact flatNorden4.isLeviCivitaConnection.torsion
  · rintro ⟨_, _, _, h23⟩; norm_num at h23

/-- Disproof of the literal Theorem 3.3 (`main.tex:390-395`) "only if" claim in dimension `2`
(`θ ≠ 0`): on `conformalNorden2` (`2n = 2`), `c = ⟨-1, 0, 0, 1, 1, 0, 0, 0⟩` defines a natural
connection outside the higher-dimensional `2`-parameter subfamily. -/
theorem disproof_natural_only_if_dim2 :
    ∃ (S : AlmostComplexNordenStructure 𝓘(ℝ, ℂ) ℂ),
      S.IsConformalKahlerNorden ∧ (∃ x : ℂ, S.leeFormTheta x ≠ 0) ∧
        ∃ c : ComplexCoeff, IsNaturalConnection S (complexConnection S c) ∧
          ¬ (c.lam1 = 0 ∧ c.lam2 = 0 ∧ c.lam3 = 0 ∧ c.lam4 = 0 ∧
            c.lam7 = -c.lam5 ∧ c.lam8 = -c.lam6) := by
  refine ⟨conformalNorden2, conformalNorden2_isConformalKahlerNorden,
    ⟨0, conformalNorden2_leeFormTheta_ne_zero⟩,
    ⟨-1, 0, 0, 1, 1, 0, 0, 0⟩, ?_, ?_⟩
  · rw [isNaturalConnection_complexConnection_iff_of_halfDim_eq_one conformalNorden2
      conformalNorden2_isConformalKahlerNorden.isW1 conformalNorden2_halfDim
      ⟨0, conformalNorden2_leeFormTheta_ne_zero⟩]
    norm_num
  · rintro ⟨h1, _⟩; norm_num at h1

/-- Disproof of the literal Theorem 3.3 (`main.tex:390-395`) "only if" claim when `θ = 0`: on `4D`
flat Kähler Norden manifold `flatNorden4`, every `complexConnection` is natural regardless of the
parameters `λᵢ`. -/
theorem disproof_natural_only_if_kahler :
    ∃ (S : AlmostComplexNordenStructure 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)),
      S.IsConformalKahlerNorden ∧ S.halfDim = 2 ∧
        ∃ c : ComplexCoeff, IsNaturalConnection S (complexConnection S c) ∧
          ¬ (c.lam1 = 0 ∧ c.lam2 = 0 ∧ c.lam3 = 0 ∧ c.lam4 = 0 ∧
            c.lam7 = -c.lam5 ∧ c.lam8 = -c.lam6) := by
  refine ⟨flatNorden4, flatNorden4_isConformalKahlerNorden, flatNorden4_halfDim,
    ⟨1, 0, 0, 0, 0, 0, 0, 0⟩, ?_, ?_⟩
  · rw [complexConnection_eq_cov_of_kahler flatNorden4_isKahlerNorden]
    exact isNaturalConnection_cov_of_kahler flatNorden4_isKahlerNorden
  · rintro ⟨h1, _⟩; norm_num at h1

private theorem lieNorden_one_zero_theta_ne_zero :
    (lieNorden 1 0).leeFormTheta (1 : Semidirect4 1 0) ≠ 0 := fun hz ↦ by
  have h1 := (lieNorden_theta_components 1 0 (1 : Semidirect4 1 0)).1.2.1
  rw [hz, LinearMap.zero_apply] at h1
  norm_num at h1

/-- Disproof of the literal "only if" direction of Theorem 3.4 (`main.tex:549`) on the `4D`
conformal Kähler Norden Lie group `lieNorden 1 0` (`θ ≠ 0`, `∇θ = 0`): for
`c = ⟨0, 0, 0, 0, 1, 0, 1, 1/2⟩`, `R'` is Kähler curvature-like everywhere (`A₁ - A₂ = 0`), while
`λ₇ ≠ -λ₅`. -/
theorem disproof_thm1_only_if :
    ∃ (S : AlmostComplexNordenStructure 𝓘(ℝ, ℂ × ℂ) (Semidirect4 1 0)),
      S.IsConformalKahlerNorden ∧ S.halfDim = 2 ∧ (∃ x, S.leeFormTheta x ≠ 0) ∧
        ∃ c : ComplexCoeff,
          (∀ x, IsKahlerCurvatureLikeTensor (S.toAlmostComplex.almostComplexStructureAt x)
            (complexCurvTensor4 S c x)) ∧
          ¬ (c.lam7 = -c.lam5 ∧ c.lam8 = -c.lam6) := by
  let c : ComplexCoeff := ⟨0, 0, 0, 0, 1, 0, 1, 1 / 2⟩
  refine ⟨lieNorden 1 0, lieNorden_isConformalKahlerNorden 1 0, lieNorden_halfDim 1 0,
    ⟨1, lieNorden_one_zero_theta_ne_zero⟩, c, fun x ↦ ?_, ?_⟩
  · rw [isKahlerCurvatureLikeTensor_complexCurvTensor4_iff_span (lieNorden 1 0)
      (lieNorden_isConformalKahlerNorden 1 0) (by rw [lieNorden_halfDim]; norm_num)]
    refine ⟨0, 0, ?_⟩
    ext u v
    simp only [LinearMap.sub_apply, curvatureA1_apply, curvatureA2_apply,
      lieNorden_covDerivTheta_eq_zero, zero_apply, lieNorden_halfDim, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, zero_mul, add_zero, c]
    norm_num
  · rintro ⟨h75, _⟩; norm_num [c] at h75

/-- Disproof of the literal "only if" direction of Corollary 3.1 (`main.tex:587`) on the
`4D` conformal Kähler Norden Lie group `lieNorden 1 0` (`θ ≠ 0`): for
`c = ⟨0, 0, 0, 0, -1, 0, 1, 0⟩`, `R' = R⁰` identically (`R' = 0 = R⁰`), while `λ₅ ≠ 0` and
`λ₇ ≠ 0`. -/
theorem disproof_cor_only_if :
    ∃ (S : AlmostComplexNordenStructure 𝓘(ℝ, ℂ × ℂ) (Semidirect4 1 0)),
      S.IsConformalKahlerNorden ∧ S.halfDim = 2 ∧ (∃ x, S.leeFormTheta x ≠ 0) ∧
        ∃ c : ComplexCoeff,
          complexCurvTensor4 S c = canonCurvTensor4 S ∧
          ¬ (c.lam5 = 0 ∧ c.lam6 = 0 ∧ c.lam7 = 0 ∧ c.lam8 = 0) := by
  let c : ComplexCoeff := ⟨0, 0, 0, 0, -1, 0, 1, 0⟩
  refine ⟨lieNorden 1 0, lieNorden_isConformalKahlerNorden 1 0, lieNorden_halfDim 1 0,
    ⟨1, lieNorden_one_zero_theta_ne_zero⟩, c, ?_, ?_⟩
  · ext p u v w z
    rw [complexCurvTensor4_lieNorden_eq_zero_of_sixParam 1 0 (by norm_num [c]) (by norm_num [c]) p,
      canonCurvTensor4_lieNorden_eq_zero 1 0 p]
  · rintro ⟨h5, _⟩; norm_num [c] at h5

/-- Disproof of the eq. `(5.5)` slip at `main.tex:774` (`∇_{e₂} e₃ = μ e₁ + λ e₄` instead of
`μ e₂ + λ e₄`): at `1 : Semidirect4 1 1`, `∇_{e₂} e₃` equals `e₂ + e₄ ≠ e₁ + e₄`. -/
theorem disproof_lie_nabla1_e2_e3_typo :
    (lieNorden 1 1).cov (mulInvariantVectorField lieE₃) (1 : Semidirect4 1 1)
        (mulInvariantVectorField lieE₂ (1 : Semidirect4 1 1)) ≠
      mulInvariantVectorField ((1 : ℝ) • lieE₁ + (1 : ℝ) • lieE₄) (1 : Semidirect4 1 1) := by
  intro heq
  rw [lieNorden_cov_e2_e3, mulInvariantVectorField_one, mulInvariantVectorField_one] at heq
  have hg := congrArg (fun p ↦ lieMetric0CLM (lam := 1) (mu := 1) p lieE₁) heq
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    ← lieE_zero, ← lieE_one, ← lieE_three, lieMetric0CLM_lieE] at hg
  norm_num at hg; have hsq := lieEps_sq 0; rw [← hg] at hsq; norm_num at hsq

/-- Non-symmetry of `∇_{e₂} e₃` and `∇_{e₃} e₂` for `(λ, μ) ≠ (0, 0)` (`[e₂, e₃] ≠ 0`). -/
theorem lieNorden_cov_e2_e3_ne_e3_e2 {lam mu : ℝ} (hne : lam ≠ 0 ∨ mu ≠ 0)
    (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₃) x (mulInvariantVectorField lieE₂ x) ≠
      (lieNorden lam mu).cov (mulInvariantVectorField lieE₂) x
        (mulInvariantVectorField lieE₃ x) := by
  intro heq; rw [lieNorden_cov_e2_e3, lieNorden_cov_e3_e2] at heq
  have hp (v : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
      lieMetric0CLM (mu • lieE₂ + lam • lieE₄) v =
        lieMetric0CLM (-lam • lieE₁ + mu • lieE₃) v := by
    simpa only [lieNorden_def, leftInvariantAlmostComplexNorden_metric_mulInvariant] using
      congrArg (fun p ↦ (lieNorden lam mu).metric x p (mulInvariantVectorField v x)) heq
  have h1 := hp lieE₁; have h2 := hp lieE₂
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← lieE_zero, ← lieE_one,
    ← lieE_two, ← lieE_three, lieMetric0CLM_lieE] at h1 h2
  norm_num at h1 h2
  have hz (i) : lieEps i ≠ 0 := fun h ↦ by have := lieEps_sq i; rw [h] at this; norm_num at this
  exact hne.elim (fun h ↦ h (h1.resolve_right (hz 0))) (fun h ↦ h (h2.resolve_right (hz 1)))

/-- Disproof of the eq. `(5.9)` slip at `main.tex:831` (`∇⁰_{e₄} e₄ = -λ e₃` instead of
`μ e₃` / missing `∇⁰_{e₃} e₄ = -λ e₃`): at `1 : Semidirect4 1 1`, `∇⁰_{e₄} e₄ = e₃ ≠ -e₃`. -/
theorem disproof_lie_nabla01_e4_e4_typo :
    canonConnection0 (lieNorden 1 1) (mulInvariantVectorField lieE₄) (1 : Semidirect4 1 1)
        (mulInvariantVectorField lieE₄ (1 : Semidirect4 1 1)) ≠
      mulInvariantVectorField (-(1 : ℝ) • lieE₃) (1 : Semidirect4 1 1) := by
  intro heq
  rw [lieNorden_canon0_e4_e4, mulInvariantVectorField_one, mulInvariantVectorField_one] at heq
  have hg := congrArg (fun p ↦ lieMetric0CLM (lam := 1) (mu := 1) p lieE₃) heq
  simp only [map_smul, smul_apply, smul_eq_mul, ← lieE_two, lieMetric0CLM_lieE] at hg
  norm_num at hg; have hsq := lieEps_sq 2; have h2 : lieEps 2 = 0 := by linarith
  rw [h2] at hsq; norm_num at hsq

/-- Disproof of `S₁ = S₂ = S₃ = 0` at `main.tex:842` on `lieNorden 1 0`: for
`c = ⟨0, 0, 0, 0, 0, 0, 1, 0⟩`, all three tensors `S₁`, `S₂`, `S₃` are nonzero. -/
theorem disproof_lie_S1_S2_S3_nonzero :
    let c : ComplexCoeff := ComplexCoeff.mk 0 0 0 0 0 0 1 0
    curvatureS1 (lieNorden 1 0) c 1 ≠ 0 ∧
      curvatureS2 (lieNorden 1 0) c 1 ≠ 0 ∧
      curvatureS3 (lieNorden 1 0) 1 ≠ 0 :=
  ⟨lieNorden_curvatureS1_ne_zero (Or.inl one_ne_zero) one_ne_zero 1,
    lieNorden_curvatureS2_ne_zero (Or.inl one_ne_zero) (by norm_num) 1,
    lieNorden_curvatureS3_ne_zero (Or.inl one_ne_zero) 1⟩

/-- Disproof of the literal eight-parameter Proposition 5.2 (`main.tex:845`) on
`lieNorden 1 0`: `c = ⟨0, 0, 0, 0, 0, 0, 0, 1⟩` gives `R' ≠ 0`. -/
theorem disproof_lie_eightParam_not_flat :
    let c : ComplexCoeff := ComplexCoeff.mk 0 0 0 0 0 0 0 1
    complexCurvTensor4 (lieNorden 1 0) c 1 ≠ 0 :=
  lieNorden_complexCurvTensor4_ne_zero_example.2

end LiteralDisproofs

/-! ### 3. Six-Dimensional Joint Non-Vacuity Witness on `ℂ × ℂ × ℂ` -/

section SixDimNonVacuity

private def p6_1 : (ℂ × ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
private def p6_2 : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
private def p6_3 : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

private def J6CLM : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (ℂ × ℂ × ℂ)).restrictScalars ℝ

private def J6AC : AlmostComplexStructure (ℂ × ℂ × ℂ) where
  toLinearMap := J6CLM.toLinearMap
  square_neg := LinearMap.ext fun v ↦ by
    change (Complex.I * (Complex.I * v.1), Complex.I * (Complex.I * v.2.1),
      Complex.I * (Complex.I * v.2.2)) = (-v.1, -v.2.1, -v.2.2)
    simp [← mul_assoc]

private def g6ReCLM : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : ℂ × ℂ × ℂ ↦ (u.1 * v.1).re)
    (fun _ _ _ ↦ by simp [add_mul]) (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add])
    (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul]; ring)).toContinuousBilinearMap

private def g6ImCLM : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : ℂ × ℂ × ℂ ↦ (u.1 * v.1).im)
    (fun _ _ _ ↦ by simp [add_mul]) (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add])
    (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul]; ring)).toContinuousBilinearMap

private def g6PairCLM : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : ℂ × ℂ × ℂ ↦ (u.2.1 * v.2.1 + u.2.2 * v.2.2).re)
    (fun _ _ _ ↦ by simp [add_mul]; ring)
    (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul, mul_assoc, Complex.add_re]; ring)
    (fun _ _ _ ↦ by simp [mul_add]; ring)
    (fun (r : ℝ) _ _ ↦ by simp [Complex.real_smul, mul_left_comm, Complex.add_re]; ring)
    ).toContinuousBilinearMap

private def g6Form (z : ℂ × ℂ × ℂ) : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) →L[ℝ] ℝ :=
  (Complex.exp z.2.1).re • g6ReCLM - (Complex.exp z.2.1).im • g6ImCLM + g6PairCLM

private theorem g6Form_apply (z u v : ℂ × ℂ × ℂ) :
    g6Form z u v = (Complex.exp z.2.1 * u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2).re := by
  change (Complex.exp z.2.1).re * (u.1 * v.1).re - (Complex.exp z.2.1).im * (u.1 * v.1).im +
      (u.2.1 * v.2.1 + u.2.2 * v.2.2).re = _
  rw [add_assoc, ← Complex.mul_re, ← mul_assoc, ← Complex.add_re]

private theorem g6Form_contMDiff :
    ContMDiff 𝓘(ℝ, ℂ × ℂ × ℂ)
      (𝓘(ℝ, ℂ × ℂ × ℂ).prod 𝓘(ℝ, (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' ((ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) →L[ℝ] ℝ)
        (E := fun y : ℂ × ℂ × ℂ ↦
          TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) y →L[ℝ] ℝ)
        z (g6Form z)) := by
  have hexp : ContDiff ℝ ∞ (fun z : ℂ × ℂ × ℂ ↦ Complex.exp z.2.1) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp p6_2.contDiff
  have hre : ContMDiff 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ) ∞ (fun z : ℂ × ℂ × ℂ ↦ (Complex.exp z.2.1).re) :=
    (Complex.reCLM.contDiff.comp hexp).contMDiff
  have him : ContMDiff 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ) ∞ (fun z : ℂ × ℂ × ℂ ↦ (Complex.exp z.2.1).im) :=
    (Complex.imCLM.contDiff.comp hexp).contMDiff
  exact ((hre.smul_section (contMDiff_bilin_const g6ReCLM)).sub_section
    (him.smul_section (contMDiff_bilin_const g6ImCLM))).add_section
    (contMDiff_bilin_const g6PairCLM)

private theorem g6Form_isSymm (z : ℂ × ℂ × ℂ) : (g6Form z).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, g6Form_apply, mul_comm u.1 v.1,
      mul_comm u.2.1 v.2.1, mul_comm u.2.2 v.2.2, mul_assoc]⟩

private theorem g6Form_nondeg (z : ℂ × ℂ × ℂ) : (g6Form z).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : ℂ × ℂ × ℂ, (∀ v, (g6Form z).toBilinForm u v = 0) → u = 0 := fun u hu ↦ by
    have h1 := hu (Complex.exp (-z.2.1), 0, 0)
    have h2 := hu (Complex.I * Complex.exp (-z.2.1), 0, 0)
    have h3 := hu (0, 1, 0)
    have h4 := hu (0, Complex.I, 0)
    have h5 := hu (0, 0, 1)
    have h6 := hu (0, 0, Complex.I)
    simp only [ContinuousLinearMap.toBilinForm_apply, g6Form_apply, mul_zero, add_zero,
      zero_add] at h1 h2 h3 h4 h5 h6
    have hex : Complex.exp z.2.1 * Complex.exp (-z.2.1) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [show Complex.exp z.2.1 * u.1 * Complex.exp (-z.2.1) = u.1 by
      linear_combination u.1 * hex] at h1
    rw [show Complex.exp z.2.1 * u.1 * (Complex.I * Complex.exp (-z.2.1)) = Complex.I * u.1 by
      linear_combination (Complex.I * u.1) * hex] at h2
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub] at h2
    simp only [mul_one, Complex.mul_re, Complex.I_re, Complex.I_im] at h3 h4 h5 h6
    exact Prod.ext (Complex.ext (by simpa using h1) (by simpa using h2))
      (Prod.ext (Complex.ext (by simpa using h3) (by simpa using h4))
        (Complex.ext (by simpa using h5) (by simpa using h6)))
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (g6Form_isSymm z |>.eq v u).trans (hv u)⟩

/-- Explicit `6D` non-flat Kähler Norden manifold `(ℂ × ℂ × ℂ, J₀, g_K)` with
`g_K(z₁, z₂, z₃)(u, v) = Re(exp(z₂) u₁ v₁ + u₂ v₂ + u₃ v₃)`. -/
def nordenK6 : AlmostComplexNordenStructure 𝓘(ℝ, ℂ × ℂ × ℂ) (ℂ × ℂ × ℂ) where
  toAlmostComplex := J6AC.constSmooth
  metric := ⟨⟨g6Form, g6Form_contMDiff⟩, g6Form_isSymm, g6Form_nondeg⟩
  norden z u v := by
    let u' := NormedSpace.fromTangentSpace z u
    let v' := NormedSpace.fromTangentSpace z v
    change g6Form z (J6AC.constSmooth z u') (J6AC.constSmooth z v') = -g6Form z u' v'
    rw [J6AC.constSmooth_apply, J6AC.constSmooth_apply, g6Form_apply, g6Form_apply]
    change (Complex.exp z.2.1 * (Complex.I * u'.1) * (Complex.I * v'.1) +
        (Complex.I * u'.2.1) * (Complex.I * v'.2.1) +
        (Complex.I * u'.2.2) * (Complex.I * v'.2.2)).re =
      -(Complex.exp z.2.1 * u'.1 * v'.1 + u'.2.1 * v'.2.1 + u'.2.2 * v'.2.2).re
    rw [show Complex.exp z.2.1 * (Complex.I * u'.1) * (Complex.I * v'.1) +
        (Complex.I * u'.2.1) * (Complex.I * v'.2.1) +
        (Complex.I * u'.2.2) * (Complex.I * v'.2.2) =
        -(Complex.exp z.2.1 * u'.1 * v'.1 + u'.2.1 * v'.2.1 + u'.2.2 * v'.2.2) from by
      linear_combination (Complex.exp z.2.1 * u'.1 * v'.1 + u'.2.1 * v'.2.1 + u'.2.2 * v'.2.2) *
        Complex.I_mul_I, Complex.neg_re]

@[simp, grind =] theorem nordenK6_halfDim : nordenK6.halfDim = 3 := by
  rw [AlmostComplexNordenStructure.halfDim_def]
  change Module.finrank ℝ (ℂ × ℂ × ℂ) / 2 = 3
  rw [Module.finrank_prod, Module.finrank_prod, Complex.finrank_real_complex]

@[simp, grind =] theorem nordenK6_metric_apply (z : ℂ × ℂ × ℂ)
    (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z) :
    nordenK6.metric z u v =
      (Complex.exp z.2.1 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).1 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).1 +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).2.1 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).2.1 +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).2.2 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).2.2).re :=
  g6Form_apply z (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)

theorem nordenK6_J_apply (z : ℂ × ℂ × ℂ) (u : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) z (nordenK6.J z u) =
      (Complex.I * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).1,
        Complex.I * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).2.1,
        Complex.I * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).2.2) := by
  rw [nordenK6.J_apply]
  exact J6AC.fromTangentSpace_constSmooth_apply z u

private def gammaK0 (z : ℂ × ℂ × ℂ) : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) :=
  (LinearMap.mk₂ ℝ
    (fun u v : ℂ × ℂ × ℂ ↦
      ((u.1 * v.2.1 + u.2.1 * v.1) / 2, -(Complex.exp z.2.1 / 2) * u.1 * v.1, 0))
    (fun _ _ _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring)
    (fun (r : ℝ) _ _ ↦ by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Complex.real_smul] <;> ring)
    (fun _ _ _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring)
    (fun (r : ℝ) _ _ ↦ by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Complex.real_smul] <;> ring)
    ).toContinuousBilinearMap

private def gammaK (z : ℂ × ℂ × ℂ) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z →L[ℝ]
      TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z :=
  (LinearMap.mk₂ ℝ
    (fun u v : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z ↦
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
        (gammaK0 z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)))
    (fun _ _ _ ↦ by simp only [map_add, add_apply])
    (fun (r : ℝ) _ _ ↦ by simp only [map_smul, smul_apply])
    (fun _ _ _ ↦ by simp only [map_add]) (fun (r : ℝ) _ _ ↦ by simp only [map_smul])
    ).toContinuousBilinearMap

private theorem gammaK_apply (z : ℂ × ℂ × ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) z (gammaK z u v) =
      (((NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).1 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).2.1 +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).2.1 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).1) / 2,
        -(Complex.exp z.2.1 / 2) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).1 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).1, 0) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private def covK :
    CovariantDerivative 𝓘(ℝ, ℂ × ℂ × ℂ) (ℂ × ℂ × ℂ)
      (fun x : ℂ × ℂ × ℂ ↦ TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x) :=
  (flatCov (ℂ × ℂ × ℂ)).addOneForm gammaK

private theorem covK_apply (Y : Π y : ℂ × ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) y)
    (x : ℂ × ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x (covK Y x v) =
      fderiv ℝ (fun y : ℂ × ℂ × ℂ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)) x
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x (gammaK x (Y x) v) := by
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (flatCov (ℂ × ℂ × ℂ) Y x v + gammaK x (Y x) v) = _
  rw [map_add, flatCov_apply]

private theorem hasFDerivAt_complex_exp_p2 (x : ℂ × ℂ × ℂ) :
    HasFDerivAt (fun y : ℂ × ℂ × ℂ ↦ Complex.exp y.2.1)
      (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp x.2.1)).restrictScalars ℝ).comp p6_2)
      x :=
  ((Complex.hasDerivAt_exp x.2.1).hasFDerivAt.restrictScalars ℝ).comp x p6_2.hasFDerivAt

private theorem isLeviCivita_covK : nordenK6.metric.IsLeviCivitaConnection covK := by
  refine ⟨?_, ?_⟩
  · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro x Y Z hY hZ v
    let Yf : (ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ) := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)
    let Zf : (ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ) := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Z y)
    let v' : ℂ × ℂ × ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) x v
    have hY' : DifferentiableAt ℝ Yf x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ).mp hY
    have hZ' : DifferentiableAt ℝ Zf x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ).mp hZ
    have hY1 := p6_1.hasFDerivAt.comp x hY'.hasFDerivAt
    have hY2 := p6_2.hasFDerivAt.comp x hY'.hasFDerivAt
    have hY3 := p6_3.hasFDerivAt.comp x hY'.hasFDerivAt
    have hZ1 := p6_1.hasFDerivAt.comp x hZ'.hasFDerivAt
    have hZ2 := p6_2.hasFDerivAt.comp x hZ'.hasFDerivAt
    have hZ3 := p6_3.hasFDerivAt.comp x hZ'.hasFDerivAt
    have hC := (((hasFDerivAt_complex_exp_p2 x).mul hY1).mul hZ1).add
      ((hY2.mul hZ2).add (hY3.mul hZ3))
    have hR := Complex.reCLM.hasFDerivAt.comp x hC
    let gfun : (ℂ × ℂ × ℂ) → ℝ :=
      Complex.reCLM ∘
        ((((fun y ↦ Complex.exp y.2.1) * (p6_1 ∘ Yf)) * (p6_1 ∘ Zf)) +
          (((p6_2 ∘ Yf) * (p6_2 ∘ Zf)) + ((p6_3 ∘ Yf) * (p6_3 ∘ Zf))))
    have hfeq : (fun y ↦ nordenK6.metric y (Y y) (Z y)) = gfun := funext fun y ↦ by
      simp only [gfun, Function.comp_apply, Pi.add_apply, Pi.mul_apply, nordenK6_metric_apply,
        Complex.reCLM_apply, p6_1, p6_2, p6_3, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Yf, Zf, add_assoc]
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hfeq,
      show fderiv ℝ gfun x v = fderiv ℝ gfun x v' from rfl,
      hR.fderiv, nordenK6_metric_apply, nordenK6_metric_apply, covK_apply, covK_apply,
      gammaK_apply, gammaK_apply]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, p6_1, p6_2, p6_3, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply,
      Prod.fst_add, Prod.snd_add, Pi.mul_apply]
    dsimp only [Yf, Zf, v']
    rw [← Complex.add_re]; congr 1; ring
  · rw [← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
    refine CovariantDerivative.isTorsionFree_addOneForm (isTorsionFree_flatCov (ℂ × ℂ × ℂ))
      fun x u v ↦ ?_
    rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective.eq_iff, gammaK_apply, gammaK_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

private theorem nordenK6_cov_eq_covK
    {Y : Π y : ℂ × ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) y} {x : ℂ × ℂ × ℂ}
    (hY : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ).tangent (T% Y) x)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x) :
    nordenK6.cov Y x v = covK Y x v := by
  rw [nordenK6.cov_def]
  exact nordenK6.metric.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    isLeviCivita_covK hY v

theorem nordenK6_isKahlerNorden : nordenK6.IsKahlerNorden := by
  rw [nordenK6.isKahlerNorden_iff_covDerivJ_eq_zero]
  intro x u v
  let Y := FiberBundle.extend (ℂ × ℂ × ℂ) v
  let Yf : (ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ) := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)
  have hY : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ).tangent (T% Y) x :=
    mdifferentiableAt_extend 𝓘(ℝ, ℂ × ℂ × ℂ) (ℂ × ℂ × ℂ) v
  have hJY : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ).tangent
      (T% fun y ↦ nordenK6.J y (Y y)) x := nordenK6.mdifferentiableAt_J_apply hY
  have hY' : DifferentiableAt ℝ Yf x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ).mp hY
  have hJeq : (fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (nordenK6.J y (Y y))) =
      fun y ↦ J6CLM (Yf y) := funext fun y ↦ by rw [nordenK6_J_apply]; rfl
  have hf : fderiv ℝ (fun y ↦ J6CLM (Yf y)) x = J6CLM.comp (fderiv ℝ Yf x) :=
    (J6CLM.hasFDerivAt.comp x hY'.hasFDerivAt).fderiv
  rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective.eq_iff, map_zero,
    nordenK6.covDerivJ_apply_extend, map_sub]
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x (nordenK6.cov (fun y ↦ nordenK6.J y (Y y)) x u) -
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x (nordenK6.J x (nordenK6.cov Y x u)) = 0
  rw [nordenK6_cov_eq_covK hJY, nordenK6_cov_eq_covK hY, covK_apply, hJeq, hf,
    ContinuousLinearMap.comp_apply]
  have hJcov : NormedSpace.fromTangentSpace (𝕜 := ℝ) x (nordenK6.J x (covK Y x u)) =
      J6CLM (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (covK Y x u)) := by
    rw [nordenK6_J_apply]; rfl
  have hgam : NormedSpace.fromTangentSpace (𝕜 := ℝ) x (gammaK x (nordenK6.J x (Y x)) u) =
      J6CLM (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (gammaK x (Y x) u)) := by
    rw [gammaK_apply, nordenK6_J_apply, gammaK_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [J6CLM] <;> ring
  rw [hJcov, covK_apply, map_add, hgam, sub_self]

private def e6₁ : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).symm (1, 0, 0)
private def e6₂ : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).symm (0, 1, 0)
private def ie6₂ : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).symm (0, Complex.I, 0)
private def e6₃ : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).symm (0, 0, 1)
private def ie6₃ : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).symm (0, 0, Complex.I)

private theorem contMDiff_const_ts6 (v : ℂ × ℂ × ℂ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ).tangent ∞
      (T% (fun y : ℂ × ℂ × ℂ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
    (V := fun y : ℂ × ℂ × ℂ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)).2 contDiff_const

theorem nordenK6_curvTensor4_e1_e2_e1_e2 :
    nordenK6.curvTensor4 (0 : ℂ × ℂ × ℂ)
      ((1, 0, 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ))
      ((0, 1, 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ))
      ((1, 0, 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ))
      ((0, 1, 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) = 1 / 4 := by
  let X : Π y : ℂ × ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) y :=
    fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (1, 0, 0)
  let Y : Π y : ℂ × ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) y :=
    fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (0, 1, 0)
  have hX := contMDiff_const_ts6 (1, 0, 0)
  have hY := contMDiff_const_ts6 (0, 1, 0)
  have hX_md (y : ℂ × ℂ × ℂ) :
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ).tangent (T% X) y :=
    (hX.mdifferentiable (by simp)) y
  have hXc : (fun w : ℂ × ℂ × ℂ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) w (X w)) =
      fun _ ↦ (1, 0, 0) := funext fun w ↦ ContinuousLinearEquiv.apply_symm_apply _ _
  have hXY_eq : (fun y ↦ nordenK6.cov X y (Y y)) =
      fun y : ℂ × ℂ × ℂ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (1 / 2, 0, 0) :=
    funext fun y ↦ by
      rw [nordenK6_cov_eq_covK (hX_md y),
        ← (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective.eq_iff, covK_apply,
        ContinuousLinearEquiv.apply_symm_apply, hXc, fderiv_const_apply, zero_apply, zero_add,
        gammaK_apply]
      simp [X, Y, ContinuousLinearEquiv.apply_symm_apply]
  have hXX_eq : (fun y ↦ nordenK6.cov X y (X y)) =
      fun y : ℂ × ℂ × ℂ ↦
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (0, -(Complex.exp y.2.1 / 2), 0) :=
    funext fun y ↦ by
      rw [nordenK6_cov_eq_covK (hX_md y),
        ← (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective.eq_iff, covK_apply,
        ContinuousLinearEquiv.apply_symm_apply, hXc, fderiv_const_apply, zero_apply, zero_add,
        gammaK_apply]
      simp [X, ContinuousLinearEquiv.apply_symm_apply]
  have hXY_md : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ).tangent
      (T% fun y ↦ nordenK6.cov X y (Y y)) (0 : ℂ × ℂ × ℂ) := by
    rw [show (T% fun y ↦ nordenK6.cov X y (Y y)) =
        (T% fun y : ℂ × ℂ × ℂ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (1 / 2, 0, 0)) from
      funext fun y ↦ congrArg (TotalSpace.mk' (ℂ × ℂ × ℂ) y) (congrFun hXY_eq y)]
    exact ((contMDiff_const_ts6 (1 / 2, 0, 0)).mdifferentiable (by simp)) 0
  let dXX : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v : ℂ × ℂ × ℂ ↦ (((0 : ℂ), -(Complex.exp 0 / 2) * v.2.1, (0 : ℂ)) : ℂ × ℂ × ℂ)
        map_add' := fun _ _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp; ring
        map_smul' := fun (r : ℝ) _ ↦ by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Complex.real_smul]; ring }
  have hXX_diff : HasFDerivAt
      (fun y : ℂ × ℂ × ℂ ↦ (((0 : ℂ), -(Complex.exp y.2.1 / 2), (0 : ℂ)) : ℂ × ℂ × ℂ))
      dXX (0 : ℂ × ℂ × ℂ) := by
    have h0 : HasFDerivAt (fun _ : ℂ × ℂ × ℂ ↦ (0 : ℂ)) 0 (0 : ℂ × ℂ × ℂ) :=
      hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) (0 : ℂ × ℂ × ℂ)
    have h2 := (hasFDerivAt_complex_exp_p2 (0 : ℂ × ℂ × ℂ)).const_mul (-(1 / 2 : ℂ))
    rw [show (fun y : ℂ × ℂ × ℂ ↦ -(1 / 2 : ℂ) * Complex.exp y.2.1) =
        fun y ↦ -(Complex.exp y.2.1 / 2) from funext fun y ↦ by ring] at h2
    refine (h0.prodMk (h2.prodMk h0)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [dXX, p6_2, smul_eq_mul]
  have hXX_md : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ).tangent
      (T% fun y ↦ nordenK6.cov X y (X y)) (0 : ℂ × ℂ × ℂ) := by
    rw [show (T% fun y ↦ nordenK6.cov X y (X y)) =
        (T% fun y : ℂ × ℂ × ℂ ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (0, -(Complex.exp y.2.1 / 2), 0)) from
      funext fun y ↦ congrArg (TotalSpace.mk' (ℂ × ℂ × ℂ) y) (congrFun hXX_eq y)]
    refine TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ).mpr ?_
    rw [show (fun y : ℂ × ℂ × ℂ ↦ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
          (0, -(Complex.exp y.2.1 / 2), 0) : ℂ × ℂ × ℂ)) =
        fun y ↦ (0, -(Complex.exp y.2.1 / 2), 0) from
      funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y _]
    exact hXX_diff.differentiableAt
  have hbr : mlieBracket 𝓘(ℝ, ℂ × ℂ × ℂ) X Y (0 : ℂ × ℂ × ℂ) = 0 :=
    VectorField.mlieBracket_const_model_space (1, 0, 0) (0, 1, 0) 0
  change nordenK6.curvTensor4 0 (X 0) (Y 0) (X 0) (Y 0) = 1 / 4
  rw [nordenK6.curvTensor4_apply, nordenK6.cov.curvatureTensor_apply (0 : ℂ × ℂ × ℂ) hX hY hX,
    CovariantDerivative.curvatureOperator_apply, hbr, map_zero, sub_zero,
    nordenK6_cov_eq_covK hXY_md, nordenK6_cov_eq_covK hXX_md]
  have h1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)
      (covK (fun y ↦ nordenK6.cov X y (Y y)) 0 (X 0)) = ((0 : ℂ), -(1 / 4 : ℂ), (0 : ℂ)) := by
    have hXY_fn : (fun y : ℂ × ℂ × ℂ ↦
        NormedSpace.fromTangentSpace (𝕜 := ℝ) y (nordenK6.cov X y (Y y))) =
        fun _ ↦ (1 / 2, 0, 0) :=
      funext fun y ↦ by rw [congrFun hXY_eq y, ContinuousLinearEquiv.apply_symm_apply]
    rw [covK_apply, hXY_fn, fderiv_const_apply, zero_apply, zero_add, congrFun hXY_eq 0,
      gammaK_apply]
    simp [X, ContinuousLinearEquiv.apply_symm_apply, Complex.exp_zero]; ring
  have h2 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)
      (covK (fun y ↦ nordenK6.cov X y (X y)) 0 (Y 0)) = ((0 : ℂ), -(1 / 2 : ℂ), (0 : ℂ)) := by
    have hXX_fn : (fun y : ℂ × ℂ × ℂ ↦
        NormedSpace.fromTangentSpace (𝕜 := ℝ) y (nordenK6.cov X y (X y))) =
        fun y ↦ (0, -(Complex.exp y.2.1 / 2), 0) :=
      funext fun y ↦ by rw [congrFun hXX_eq y, ContinuousLinearEquiv.apply_symm_apply]
    rw [covK_apply, hXX_fn, hXX_diff.fderiv, congrFun hXX_eq 0, gammaK_apply]
    simp [dXX, Y, ContinuousLinearEquiv.apply_symm_apply, Complex.exp_zero]
  rw [nordenK6_metric_apply, map_sub, h1, h2]
  simp [Y, ContinuousLinearEquiv.apply_symm_apply]; norm_num

/-- Quadratic pluriharmonic conformal factor
`u₆(z₁, z₂, z₃) = Re(z₁² / 2 + z₁ z₂ + (1 - 2i) z₁ + z₂ + z₃)` on `ℂ × ℂ × ℂ`. -/
def conformalFactor6 (z : ℂ × ℂ × ℂ) : ℝ :=
  (z.1 ^ 2 / 2 + z.1 * z.2.1 + (1 - 2 * Complex.I) * z.1 + z.2.1 + z.2.2).re

theorem conformalFactor6_def (z : ℂ × ℂ × ℂ) :
    conformalFactor6 z =
      (z.1 ^ 2 / 2 + z.1 * z.2.1 + (1 - 2 * Complex.I) * z.1 + z.2.1 + z.2.2).re := by
  rfl

private def f6 (z : ℂ × ℂ × ℂ) : ℂ :=
  z.1 ^ 2 / 2 + z.1 * z.2.1 + (1 - 2 * Complex.I) * z.1 + z.2.1 + z.2.2

private def df6 (z : ℂ × ℂ × ℂ) : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (z.1 + z.2.1 + 1 - 2 * Complex.I) * w.1 + (z.1 + 1) * w.2.1 + w.2.2
      map_add' := fun w₁ w₂ ↦ by simp [mul_add]; ring
      map_smul' := fun (r : ℝ) w ↦ by simp [Complex.real_smul]; ring }

private theorem hasFDerivAt_f6 (z : ℂ × ℂ × ℂ) : HasFDerivAt f6 (df6 z) z := by
  have hp1 : HasFDerivAt (fun w : ℂ × ℂ × ℂ ↦ w.1) p6_1 z := p6_1.hasFDerivAt
  have hp2 : HasFDerivAt (fun w : ℂ × ℂ × ℂ ↦ w.2.1) p6_2 z := p6_2.hasFDerivAt
  have hp3 : HasFDerivAt (fun w : ℂ × ℂ × ℂ ↦ w.2.2) p6_3 z := p6_3.hasFDerivAt
  have hsum := ((((hp1.pow 2).const_mul (1 / 2 : ℂ)).add (hp1.mul hp2)).add
    (hp1.const_mul (1 - 2 * Complex.I : ℂ))).add (hp2.add hp3)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
    simp only [f6, Pi.add_apply, Pi.mul_apply]; ring)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro w
  simp [df6, p6_1, p6_2, p6_3, smul_eq_mul]; ring

private theorem contDiff_f6 : ContDiff ℝ ∞ f6 := by
  have h1 := p6_1.contDiff (n := ∞)
  have h2 := p6_2.contDiff (n := ∞)
  have h3 := p6_3.contDiff (n := ∞)
  exact (((((h1.pow 2).div_const (2 : ℂ)).add (h1.mul h2)).add
    ((contDiff_const (c := (1 - 2 * Complex.I : ℂ))).mul h1)).add h2).add h3

private theorem fderiv_conformalFactor6 (z w : ℂ × ℂ × ℂ) :
    fderiv ℝ conformalFactor6 z w = (df6 z w).re := by
  change fderiv ℝ (Complex.reCLM ∘ f6) z w = (df6 z w).re
  rw [(Complex.reCLM.hasFDerivAt.comp z (hasFDerivAt_f6 z)).fderiv]; rfl

private def im6 (z : ℂ × ℂ × ℂ) : ℝ := -(f6 z).im

private theorem fderiv_im6 (z w : ℂ × ℂ × ℂ) :
    fderiv ℝ im6 z w = -(df6 z w).im := by
  change fderiv ℝ ((-Complex.imCLM) ∘ f6) z w = -(df6 z w).im
  rw [((-Complex.imCLM).hasFDerivAt.comp z (hasFDerivAt_f6 z)).fderiv]; rfl

theorem contMDiff_conformalFactor6 :
    ContMDiff 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ) ∞ conformalFactor6 :=
  (Complex.reCLM.contDiff.comp contDiff_f6).contMDiff

private theorem contMDiff_im6 : ContMDiff 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ) ∞ im6 :=
  ((-Complex.imCLM).contDiff.comp contDiff_f6).contMDiff

theorem isPluriharmonic_conformalFactor6 :
    IsPluriharmonicFunction nordenK6.toAlmostComplex conformalFactor6 := by
  rw [isPluriharmonicFunction_iff contMDiff_conformalFactor6]
  have heq : compJForm nordenK6.toAlmostComplex
      (duForm conformalFactor6 contMDiff_conformalFactor6) = duForm im6 contMDiff_im6 := by
    ext z v
    rw [compJForm_apply, duForm_apply, degreeOneEquiv_duForm,
      TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
    change fderiv ℝ conformalFactor6 z
        ((fun x ↦ ⇑(nordenK6.toAlmostComplex.toEndomorphism x)) z (v 0)) =
      fderiv ℝ im6 z (NormedSpace.fromTangentSpace z (v 0))
    rw [← nordenK6.J_apply,
      show (nordenK6.J z (v 0) : ℂ × ℂ × ℂ) = NormedSpace.fromTangentSpace z (nordenK6.J z (v 0))
        from rfl,
      fderiv_conformalFactor6, fderiv_im6, nordenK6_J_apply]
    have hmul : df6 z (Complex.I * (NormedSpace.fromTangentSpace z (v 0)).1,
          Complex.I * (NormedSpace.fromTangentSpace z (v 0)).2.1,
          Complex.I * (NormedSpace.fromTangentSpace z (v 0)).2.2) =
        Complex.I * df6 z (NormedSpace.fromTangentSpace z (v 0)) := by
      simp only [df6, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [hmul, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub]
  rw [heq]
  exact isClosed_duForm im6 contMDiff_im6

/-- Explicit `6D` conformal Kähler Norden manifold `(ℂ × ℂ × ℂ, J₀, e^{2u₆} g_K)`. -/
def conformalNorden6 : AlmostComplexNordenStructure 𝓘(ℝ, ℂ × ℂ × ℂ) (ℂ × ℂ × ℂ) :=
  conformalNordenStructure nordenK6 conformalFactor6 contMDiff_conformalFactor6

theorem conformalNorden6_def :
    conformalNorden6 =
      conformalNordenStructure nordenK6 conformalFactor6 contMDiff_conformalFactor6 := by
  rfl

@[simp, grind =] theorem conformalNorden6_halfDim : conformalNorden6.halfDim = 3 := by
  rw [conformalNorden6_def, conformalNordenStructure_halfDim, nordenK6_halfDim]

theorem conformalNorden6_isConformalKahlerNorden : conformalNorden6.IsConformalKahlerNorden :=
  nordenK6_isKahlerNorden.isConformalKahlerNorden.conformal_of_isPluriharmonic
    contMDiff_conformalFactor6 isPluriharmonic_conformalFactor6

private theorem conformalFactor6_zero : conformalFactor6 (0 : ℂ × ℂ × ℂ) = 0 := by
  simp [conformalFactor6]

private theorem conformalNorden6_metric_zero
    (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) :
    conformalNorden6.metric (0 : ℂ × ℂ × ℂ) u v =
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) u).1 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) v).1 +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) u).2.1 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) v).2.1 +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) u).2.2 *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) v).2.2).re := by
  rw [conformalNorden6_def, conformalNordenStructure_metric, conformalMetric_apply,
    conformalFactor6_zero, mul_zero, Real.exp_zero, one_mul, nordenK6_metric_apply,
    Prod.snd_zero, Prod.fst_zero, Complex.exp_zero, one_mul]

private theorem conformalNorden6_J_apply (z : ℂ × ℂ × ℂ)
    (u : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) z (conformalNorden6.J z u) =
      (Complex.I * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).1,
        Complex.I * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).2.1,
        Complex.I * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).2.2) := by
  rw [conformalNorden6_def, conformalNordenStructure_J, nordenK6_J_apply]

private theorem conformalNorden6_theta_apply (z : ℂ × ℂ × ℂ)
    (w : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z) :
    conformalNorden6.leeFormTheta z w =
      6 * (Complex.I * df6 z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z w)).re := by
  rw [conformalNorden6_def, conformal_leeFormTheta_eq, nordenK6_isKahlerNorden.leeFormTheta_eq_zero,
    LinearMap.zero_apply, zero_add, nordenK6_halfDim, TauCeti.mvfderiv_eq_fderiv_apply,
    show fderiv ℝ conformalFactor6 z (nordenK6.J z w) =
      fderiv ℝ conformalFactor6 z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z (nordenK6.J z w))
      from rfl,
    fderiv_conformalFactor6]
  have hmul : df6 z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z (nordenK6.J z w)) =
      Complex.I * df6 z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z w) := by
    rw [nordenK6_J_apply]
    simp only [df6, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]; ring
  rw [hmul]; norm_num

private theorem conformalNorden6_leeVector_zero :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)
        (conformalNorden6.leeVector (0 : ℂ × ℂ × ℂ)) =
      (12 + 6 * Complex.I, 6 * Complex.I, 6 * Complex.I) := by
  rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).symm.injective.eq_iff,
    ContinuousLinearEquiv.symm_apply_apply, ← sub_eq_zero]
  refine (conformalNorden6.metric.nondegenerate (0 : ℂ × ℂ × ℂ)).1 _ fun w ↦ ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply, conformalNorden6.metric_leeVector_apply,
    conformalNorden6_theta_apply, conformalNorden6_metric_zero]
  simp only [df6, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, zero_add, mul_add, Complex.add_re, Complex.mul_re,
    Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
    ContinuousLinearEquiv.apply_symm_apply]
  ring

private theorem conformalNorden6_covDerivTheta_zero_apply
    (a b : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) :
    conformalNorden6.covDerivTheta (0 : ℂ × ℂ × ℂ) a b =
      6 * (Complex.I * ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) a).1 *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) b).1 +
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) a).2.1 *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) b).1 +
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) a).1 *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) b).2.1)).re -
        conformalNorden6.leeFormTheta (0 : ℂ × ℂ × ℂ)
          (gammaK (0 : ℂ × ℂ × ℂ) b a + fderiv ℝ conformalFactor6 (0 : ℂ × ℂ × ℂ) a • b +
            fderiv ℝ conformalFactor6 (0 : ℂ × ℂ × ℂ) b • a -
            nordenK6.metric (0 : ℂ × ℂ × ℂ) a b •
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).symm
                (1 - 2 * Complex.I, 1, 1))) := by
  let z₀ : ℂ × ℂ × ℂ := 0
  let B : Π y : ℂ × ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) y :=
    fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b)
  have hB : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ).tangent (T% B) z₀ :=
    ((contMDiff_const_ts6 _).mdifferentiable (by simp)) z₀
  have hBz : B z₀ = b := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀).symm_apply_apply b
  have hdu0 : duVector nordenK6.metric conformalFactor6 z₀ =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀).symm (1 - 2 * Complex.I, 1, 1) := by
    rw [← sub_eq_zero]; refine (nordenK6.metric.nondegenerate z₀).1 _ fun w ↦ ?_
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.toBilinForm_apply, metric_duVector_apply,
      TauCeti.mvfderiv_eq_fderiv_apply,
      show fderiv ℝ conformalFactor6 z₀ w =
        fderiv ℝ conformalFactor6 z₀ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ w) from rfl,
      fderiv_conformalFactor6, nordenK6_metric_apply]
    simp only [df6, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      z₀, Prod.fst_zero, Prod.snd_zero, Complex.exp_zero, one_mul, zero_add, Complex.add_re,
      Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      ContinuousLinearEquiv.apply_symm_apply]
  have hθ_fun : (fun y : ℂ × ℂ × ℂ ↦ conformalNorden6.leeFormTheta y (B y)) =
      fun y ↦ 6 * (Complex.I * df6 y (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b)).re :=
    funext fun y ↦ by dsimp only [B]; rw [conformalNorden6_theta_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  let b1 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b).1
  let b2 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b).2.1
  let L : (ℂ × ℂ × ℂ) →L[ℝ] ℝ := (6 : ℝ) • Complex.reCLM.comp
    ((((Complex.I * (b1 + b2)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp p6_1 +
      (((Complex.I * b1) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp p6_2)
  have hL : HasFDerivAt
      (fun y : ℂ × ℂ × ℂ ↦
        6 * (Complex.I * df6 y (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b)).re) L z₀ := by
    have heq : (fun y : ℂ × ℂ × ℂ ↦
          6 * (Complex.I * df6 y (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b)).re) =
        fun y ↦ L y + 6 * (Complex.I * ((1 - 2 * Complex.I) * b1 + b2 +
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b).2.2)).re := funext fun y ↦ by
      simp only [L, df6, p6_1, p6_2, b1, b2, smul_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      rw [← mul_add, ← Complex.add_re]; congr 2; ring
    rw [heq]; exact L.hasFDerivAt.add_const _
  have hcovB : conformalNorden6.cov B z₀ a =
      gammaK z₀ b a + fderiv ℝ conformalFactor6 z₀ a • b + fderiv ℝ conformalFactor6 z₀ b • a -
        nordenK6.metric z₀ a b •
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀).symm (1 - 2 * Complex.I, 1, 1) := by
    rw [conformalNorden6_def, conformalLeviCivita_eq_apply nordenK6 conformalFactor6
      contMDiff_conformalFactor6 hB a, nordenK6_cov_eq_covK hB]
    have hcov0 : covK B z₀ a = gammaK z₀ b a := by
      have hBc : (fun y : ℂ × ℂ × ℂ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (B y)) =
          fun _ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b :=
        funext fun y ↦ ContinuousLinearEquiv.apply_symm_apply _ _
      rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀).injective.eq_iff, covK_apply, hBc,
        fderiv_const_apply, zero_apply, zero_add, hBz]
    rw [hcov0, hdu0, hBz, TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  have hc := conformalNorden6.covDerivTheta_apply hB a
  change conformalNorden6.covDerivTheta z₀ a (B z₀) = _ at hc
  rw [hBz] at hc
  rw [hc, hθ_fun, TauCeti.mvfderiv_eq_fderiv_apply,
    show fderiv ℝ (fun y ↦ 6 * (Complex.I * df6 y
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b)).re) z₀ a =
      fderiv ℝ (fun y ↦ 6 * (Complex.I * df6 y
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ b)).re) z₀
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ a) from rfl,
    hL.fderiv, hcovB]
  have hLa : L (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ a) =
      6 * (Complex.I * ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ a).1 * b1 +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ a).2.1 * b1 +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀ a).1 * b2)).re := by
    simp only [L, p6_1, p6_2, b1, b2, smul_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply, smul_eq_mul]
    congr 2; ring
  rw [hLa]

private theorem sixDim_theta_zero (w : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) :
    conformalNorden6.leeFormTheta (0 : ℂ × ℂ × ℂ) w =
      6 * (2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) w).1.re -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) w).1.im -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) w).2.1.im -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) w).2.2.im) := by
  rw [conformalNorden6_theta_apply]
  simp only [df6, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, zero_add, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem sixDim_thetaStar_zero (w : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) :
    conformalNorden6.leeFormThetaStar (0 : ℂ × ℂ × ℂ) w =
      -6 * ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) w).1.re +
        2 * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) w).1.im +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) w).2.1.re +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) w).2.2.re) := by
  rw [conformalNorden6.leeFormThetaStar_apply, sixDim_theta_zero]
  have hJw := conformalNorden6_J_apply (0 : ℂ × ℂ × ℂ) w
  rw [congrArg Prod.fst hJw, congrArg (fun p ↦ p.2.1) hJw, congrArg (fun p ↦ p.2.2) hJw]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

private theorem sixDim_covDerivTheta_zero_eval
    (a b : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) :
    conformalNorden6.covDerivTheta (0 : ℂ × ℂ × ℂ) a b =
      6 * (Complex.I * ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) a).1 *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) b).1 +
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) a).2.1 *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) b).1 +
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) a).1 *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) b).2.1)).re -
        (conformalNorden6.leeFormTheta (0 : ℂ × ℂ × ℂ) (gammaK (0 : ℂ × ℂ × ℂ) b a) +
          ((df6 (0 : ℂ × ℂ × ℂ) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) a)).re *
              conformalNorden6.leeFormTheta (0 : ℂ × ℂ × ℂ) b +
            (df6 (0 : ℂ × ℂ × ℂ) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ) b)).re *
              conformalNorden6.leeFormTheta (0 : ℂ × ℂ × ℂ) a) -
          nordenK6.metric (0 : ℂ × ℂ × ℂ) a b * 24) := by
  rw [conformalNorden6_covDerivTheta_zero_apply, map_sub, map_add, map_add, map_smul, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hf1 : fderiv ℝ conformalFactor6 (0 : ℂ × ℂ × ℂ) a =
      (df6 0 (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 a)).re := fderiv_conformalFactor6 0 _
  have hf2 : fderiv ℝ conformalFactor6 (0 : ℂ × ℂ × ℂ) b =
      (df6 0 (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 b)).re := fderiv_conformalFactor6 0 _
  have h24 : conformalNorden6.leeFormTheta (0 : ℂ × ℂ × ℂ)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).symm (1 - 2 * Complex.I, 1, 1)) =
      24 := by rw [sixDim_theta_zero, ContinuousLinearEquiv.apply_symm_apply]; norm_num
  rw [hf1, hf2, h24]; ring

private theorem conformalNorden6_canonCurvTensor4_ne_zero :
    canonCurvTensor4 conformalNorden6 (0 : ℂ × ℂ × ℂ) ≠ 0 := by
  have hK_canon :
      canonCurvTensor4 nordenK6 (0 : ℂ × ℂ × ℂ) = nordenK6.curvTensor4 (0 : ℂ × ℂ × ℂ) := by
    have hc : complexConnection nordenK6 canon0Coeff = nordenK6.cov :=
      complexConnection_eq_cov_of_kahler nordenK6_isKahlerNorden canon0Coeff
    have hcurv :
        (complexConnection nordenK6 canon0Coeff).curvatureTensor (0 : ℂ × ℂ × ℂ) =
          nordenK6.cov.curvatureTensor (0 : ℂ × ℂ × ℂ) :=
      CovariantDerivative.curvatureTensor_congr _
        (fun σ _ q ↦ congrArg (fun D ↦ D σ q) hc) (0 : ℂ × ℂ × ℂ)
    ext u v w z
    rw [canonCurvTensor4_def, complexCurvTensor4_apply, nordenK6.curvTensor4_apply, hcurv]
  have he1 : e6₁ = ((1, 0, 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) := rfl
  have he2 : e6₂ = ((0, 1, 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) := rfl
  have hval : canonCurvTensor4 conformalNorden6 (0 : ℂ × ℂ × ℂ) e6₁ e6₂ e6₁ e6₂ = 1 / 4 := by
    rw [conformalNorden6_def, canonCurvTensor4_conformal_eq, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      conformalFactor6_zero, mul_zero, Real.exp_zero, one_mul, hK_canon, he1, he2]
    exact nordenK6_curvTensor4_e1_e2_e1_e2
  intro h0
  simp only [h0, LinearMap.zero_apply] at hval
  norm_num at hval

private theorem sixDim_linearIndependent :
    LinearIndependent ℝ
      (![(conformalNorden6.covDerivTheta (0 : ℂ × ℂ × ℂ)).toBilinForm,
        (conformalNorden6.covDerivTheta (0 : ℂ × ℂ × ℂ)).toBilinForm.compRight
          (conformalNorden6.J (0 : ℂ × ℂ × ℂ)),
        (conformalNorden6.leeFormTheta (0 : ℂ × ℂ × ℂ)).smulRight
            (conformalNorden6.leeFormTheta (0 : ℂ × ℂ × ℂ)) -
          (conformalNorden6.leeFormThetaStar (0 : ℂ × ℂ × ℂ)).smulRight
            (conformalNorden6.leeFormThetaStar (0 : ℂ × ℂ × ℂ)),
        curvatureS3 conformalNorden6 (0 : ℂ × ℂ × ℂ),
        (conformalNorden6.metric (0 : ℂ × ℂ × ℂ)).toBilinForm,
        associatedNordenMetric
          (conformalNorden6.toAlmostComplex.almostComplexStructureAt (0 : ℂ × ℂ × ℂ))
          (conformalNorden6.metric (0 : ℂ × ℂ × ℂ)).toBilinForm] :
        Fin 6 → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ))) := by
  refine Fintype.linearIndependent_iff.mpr fun w hsum ↦ ?_
  have hev (a b : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ)) :
      w 0 * ((conformalNorden6.covDerivTheta 0).toBilinForm a b) +
        (w 1 * ((conformalNorden6.covDerivTheta 0).toBilinForm.compRight
          (conformalNorden6.J 0) a b) +
        (w 2 * (((conformalNorden6.leeFormTheta 0).smulRight (conformalNorden6.leeFormTheta 0) -
          (conformalNorden6.leeFormThetaStar 0).smulRight
            (conformalNorden6.leeFormThetaStar 0)) a b) +
        (w 3 * (curvatureS3 conformalNorden6 0 a b) +
        (w 4 * ((conformalNorden6.metric 0).toBilinForm a b) +
        (w 5 * (associatedNordenMetric
          (conformalNorden6.toAlmostComplex.almostComplexStructureAt 0)
          (conformalNorden6.metric 0).toBilinForm a b) + 0))))) = 0 := by
    have h := congrArg
      (fun (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) (0 : ℂ × ℂ × ℂ))) ↦
        B a b) hsum
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
    exact h
  have hJe3 : conformalNorden6.J 0 e6₃ = ie6₃ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).injective (by
      rw [conformalNorden6_J_apply]
      simp only [e6₃, ie6₃, ContinuousLinearEquiv.apply_symm_apply, mul_zero, mul_one])
  have hJie3 : conformalNorden6.J 0 ie6₃ = -e6₃ := by rw [← hJe3, conformalNorden6.J_apply_J]
  have hJe2 : conformalNorden6.J 0 e6₂ = ie6₂ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ × ℂ)).injective (by
      rw [conformalNorden6_J_apply]
      simp only [e6₂, ie6₂, ContinuousLinearEquiv.apply_symm_apply, mul_zero, mul_one])
  have hJie2 : conformalNorden6.J 0 ie6₂ = -e6₂ := by rw [← hJe2, conformalNorden6.J_apply_J]
  have hθ_s (v : ℂ × ℂ × ℂ) : conformalNorden6.leeFormTheta 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm v) =
      6 * (2 * v.1.re - v.1.im - v.2.1.im - v.2.2.im) := by
    rw [sixDim_theta_zero, ContinuousLinearEquiv.apply_symm_apply]
  have hθs_s (v : ℂ × ℂ × ℂ) : conformalNorden6.leeFormThetaStar 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm v) =
      -6 * (v.1.re + 2 * v.1.im + v.2.1.re + v.2.2.re) := by
    rw [sixDim_thetaStar_zero, ContinuousLinearEquiv.apply_symm_apply]
  have hθ1 : conformalNorden6.leeFormTheta 0 e6₁ = 12 := by rw [e6₁, hθ_s]; norm_num
  have hθ2 : conformalNorden6.leeFormTheta 0 e6₂ = 0 := by rw [e6₂, hθ_s]; norm_num
  have hθi2 : conformalNorden6.leeFormTheta 0 ie6₂ = -6 := by rw [ie6₂, hθ_s]; norm_num
  have hθ3 : conformalNorden6.leeFormTheta 0 e6₃ = 0 := by rw [e6₃, hθ_s]; norm_num
  have hθi3 : conformalNorden6.leeFormTheta 0 ie6₃ = -6 := by rw [ie6₃, hθ_s]; norm_num
  have hθs1 : conformalNorden6.leeFormThetaStar 0 e6₁ = -6 := by rw [e6₁, hθs_s]; norm_num
  have hθs2 : conformalNorden6.leeFormThetaStar 0 e6₂ = -6 := by rw [e6₂, hθs_s]; norm_num
  have hθsi2 : conformalNorden6.leeFormThetaStar 0 ie6₂ = 0 := by rw [ie6₂, hθs_s]; norm_num
  have hθs3 : conformalNorden6.leeFormThetaStar 0 e6₃ = -6 := by rw [e6₃, hθs_s]; norm_num
  have hθsi3 : conformalNorden6.leeFormThetaStar 0 ie6₃ = 0 := by rw [ie6₃, hθs_s]; norm_num
  have hc23 : conformalNorden6.covDerivTheta 0 e6₂ e6₃ = 0 := by
    simp only [sixDim_covDerivTheta_zero_eval, sixDim_theta_zero, gammaK_apply, e6₂, e6₃, df6,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      nordenK6_metric_apply, ContinuousLinearEquiv.apply_symm_apply]; simp
  have hc2i3 : conformalNorden6.covDerivTheta 0 e6₂ ie6₃ = 6 := by
    simp only [sixDim_covDerivTheta_zero_eval, sixDim_theta_zero, gammaK_apply, e6₂, ie6₃, df6,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      nordenK6_metric_apply, ContinuousLinearEquiv.apply_symm_apply]; simp
  have hc12 : conformalNorden6.covDerivTheta 0 e6₁ e6₂ = -18 := by
    simp only [sixDim_covDerivTheta_zero_eval, sixDim_theta_zero, gammaK_apply, e6₁, e6₂, df6,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      nordenK6_metric_apply, ContinuousLinearEquiv.apply_symm_apply]; simp
    norm_num
  have hc1i2 : conformalNorden6.covDerivTheta 0 e6₁ ie6₂ = 3 := by
    simp only [sixDim_covDerivTheta_zero_eval, sixDim_theta_zero, gammaK_apply, e6₁, ie6₂, df6,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      nordenK6_metric_apply, ContinuousLinearEquiv.apply_symm_apply]; simp
    norm_num
  have hT3 (a b) : curvatureS3 conformalNorden6 0 a b =
      conformalNorden6.leeFormTheta 0 a * conformalNorden6.leeFormThetaStar 0 b +
        conformalNorden6.leeFormThetaStar 0 a * conformalNorden6.leeFormTheta 0 b := by
    rw [curvatureS3_apply]; simp [AlmostComplexNordenStructure.leeFormThetaStar_apply]
  have hm (u v : ℂ × ℂ × ℂ) :
      conformalNorden6.metric 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm v) =
        (u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2).re := by
    simp [conformalNorden6_metric_zero]
  have hm23 : conformalNorden6.metric 0 e6₂ e6₃ = 0 := by rw [e6₂, e6₃, hm]; simp
  have hm2i3 : conformalNorden6.metric 0 e6₂ ie6₃ = 0 := by rw [e6₂, ie6₃, hm]; simp
  have hm12 : conformalNorden6.metric 0 e6₁ e6₂ = 0 := by rw [e6₁, e6₂, hm]; simp
  have hm1i2 : conformalNorden6.metric 0 e6₁ ie6₂ = 0 := by rw [e6₁, ie6₂, hm]; simp
  have hm33 : conformalNorden6.metric 0 e6₃ e6₃ = 1 := by rw [e6₃, hm]; simp
  have hm3i3 : conformalNorden6.metric 0 e6₃ ie6₃ = 0 := by rw [e6₃, ie6₃, hm]; simp
  have eq1 := hev e6₂ e6₃; have eq2 := hev e6₂ ie6₃; have eq3 := hev e6₁ e6₂
  have eq4 := hev e6₁ ie6₂; have eq5 := hev e6₃ e6₃; have eq6 := hev e6₃ ie6₃
  simp only [LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.BilinForm.compRight_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    smul_eq_mul, hT3, associatedNordenMetric_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ← conformalNorden6.J_apply] at eq1 eq2 eq3 eq4 eq5 eq6
  rw [hJe3, hc23, hc2i3, hθ2, hθ3, hθs2, hθs3, hm23, hm2i3] at eq1
  simp only [hJie3, map_neg] at eq2
  rw [hc23, hc2i3, hθ2, hθi3, hθs2, hθsi3, hm2i3, hm23] at eq2
  rw [hJe2, hc12, hc1i2, hθ1, hθ2, hθs1, hθs2, hm12, hm1i2] at eq3
  simp only [hJie2, map_neg] at eq4
  rw [hc12, hc1i2, hθ1, hθi2, hθs1, hθsi2, hm1i2, hm12] at eq4
  rw [hJe3, hm33, hm3i3] at eq5
  simp only [hJie3, map_neg] at eq6; rw [hm3i3, hm33] at eq6
  have hw0 : w 0 = 0 := by linarith
  have hw1 : w 1 = 0 := by linarith
  have hw2 : w 2 = 0 := by linarith
  have hw3 : w 3 = 0 := by linarith
  rw [hw0, hw1, hw2, hw3] at eq5 eq6
  have hw4 : w 4 = 0 := by linarith
  have hw5 : w 5 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- **Six-dimensional joint non-vacuity witness**: `conformalNorden6` is a `6D` (`halfDim = 3`)
conformal Kähler Norden manifold at `0 : ℂ × ℂ × ℂ` satisfying simultaneously `θ ≠ 0`,
`θ(Ω) = 36 ≠ 0`, `θ(J Ω) = -144 ≠ 0`, `R⁰ ≠ 0`, and pointwise linear independence of the six
bilinear forms `{∇θ, ∇θ ∘ J, θ ⊗ θ - θ* ⊗ θ*, S₃, g, g̃}`. -/
theorem nonvacuity_sixDim_conformalKahler :
    let z₀ : ℂ × ℂ × ℂ := 0
    conformalNorden6.halfDim = 3 ∧
      conformalNorden6.IsConformalKahlerNorden ∧
      conformalNorden6.leeFormTheta z₀ ≠ 0 ∧
      conformalNorden6.leeFormTheta z₀ (conformalNorden6.leeVector z₀) = 36 ∧
      conformalNorden6.leeFormTheta z₀ (conformalNorden6.J z₀ (conformalNorden6.leeVector z₀)) =
        -144 ∧
      canonCurvTensor4 conformalNorden6 z₀ ≠ 0 ∧
      LinearIndependent ℝ
        (![(conformalNorden6.covDerivTheta z₀).toBilinForm,
          (conformalNorden6.covDerivTheta z₀).toBilinForm.compRight (conformalNorden6.J z₀),
          (conformalNorden6.leeFormTheta z₀).smulRight (conformalNorden6.leeFormTheta z₀) -
            (conformalNorden6.leeFormThetaStar z₀).smulRight (conformalNorden6.leeFormThetaStar z₀),
          curvatureS3 conformalNorden6 z₀,
          (conformalNorden6.metric z₀).toBilinForm,
          associatedNordenMetric (conformalNorden6.toAlmostComplex.almostComplexStructureAt z₀)
            (conformalNorden6.metric z₀).toBilinForm] :
          Fin 6 → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z₀)) := by
  intro z₀
  have hθΩ : conformalNorden6.leeFormTheta z₀ (conformalNorden6.leeVector z₀) = 36 := by
    rw [conformalNorden6_theta_apply, conformalNorden6_leeVector_zero]; norm_num [df6]
  have hθJΩ :
      conformalNorden6.leeFormTheta z₀ (conformalNorden6.J z₀ (conformalNorden6.leeVector z₀)) =
        -144 := by
    rw [conformalNorden6_theta_apply, conformalNorden6_J_apply, conformalNorden6_leeVector_zero]
    norm_num [df6]
  have hθ0 : conformalNorden6.leeFormTheta z₀ ≠ 0 := fun h ↦ by
    have hv := congrArg (fun f : TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) z₀ →ₗ[ℝ] ℝ ↦
      f (conformalNorden6.leeVector z₀)) h
    rw [LinearMap.zero_apply, hθΩ] at hv
    norm_num at hv
  exact ⟨conformalNorden6_halfDim, conformalNorden6_isConformalKahlerNorden, hθ0, hθΩ, hθJΩ,
    conformalNorden6_canonCurvTensor4_ne_zero, sixDim_linearIndependent⟩

end SixDimNonVacuity

end Papers.arxiv_1104_5337
