module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5342.F4F5Curvature

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Explicit Curved `𝓕₄⁰ ⊕ 𝓕₅⁰` Witness Manifold for Section 3

Explicit `5`-dimensional curved almost contact B-metric manifold `f4f5Witness` on `ℝ⁵` belonging
to `𝓕₄⁰ ⊕ 𝓕₅⁰` (`θ = 4η`, `θ^* = 4η`), witnessing Proposition 3.1 and Proposition 3.2 in Section 3
of Marta Teofilova's paper (`arXiv:1104.5342v1`):
- `f4f5Witness` is normal, has closed `η`, belongs to `𝓕₄⁰ ⊕ 𝓕₅⁰`, and lies in neither `𝓕₄`
  nor `𝓕₅` (`θ(ξ) = θ^*(ξ) = 4 ≠ 0`).
- Its Levi-Civita curvature `R` satisfies `R(e₀, e₂, e₂, e₀) = -2` and `R(e₀, e₂, e₃, e₁) = 0`,
  so `R` is NOT of `φ`-Kähler type.
- Every `4`-parameter almost `φ`-connection `∇'` has lowered curvature tensor `R'` of
  `φ`-Kähler type with `R'(e₀, e₂, e₂, e₀) = -1` (hence `R' ≠ 0` and `R' ≠ R`).

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 3 (`main.tex:450–565`),
  Proposition 3.1 (Eq. (3.4)), and Proposition 3.2 (Eq. (3.5)).
-/

public section

open TauCeti TauCeti.Manifold Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

/-! ### 1. Model-Space Smoothness and Koszul Helpers -/

section Helpers

private abbrev tc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i

private def coordT {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ] ℝ :=
  (coordCLM i).comp (tc x).toContinuousLinearMap

private lemma coordT_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) : coordT x i u = tc x u i := rfl
private def basisVec {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
private lemma basisVec_apply {d : ℕ} (i j : Fin d) :
    basisVec i j = if i = j then (1 : ℝ) else 0 := by simp [basisVec, PiLp.single_apply, eq_comm]
private def basisT {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x := (tc x).symm (basisVec i)
private lemma tc_basisT {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tc x (basisT x i) = basisVec i := rfl
private lemma contDiff_coord_id {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := (coordCLM i).contDiff
private lemma contDiff_coordT {d : ℕ}
    {X : Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x}
    (hX : CMDiff ∞ (T% X)) (i : Fin d) : ContDiff ℝ ∞ (fun x ↦ tc x (X x) i) :=
  (coordCLM i).contDiff.comp (contMDiff_vectorSpace_iff_contDiff.1 hX)

private lemma two_metric_cov_const_modelSpace {d : ℕ}
    (S : AlmostContactBMetricStructure
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x v₀ : EuclideanSpace ℝ (Fin d))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    2 * S.metric x (S.cov (fun y ↦ (tc y).symm v₀) x u) w =
      fderiv ℝ (fun y ↦ S.metric y ((tc y).symm v₀) ((tc y).symm (tc x w))) x (tc x u) +
      fderiv ℝ (fun y ↦ S.metric y ((tc y).symm (tc x w)) ((tc y).symm (tc x u))) x v₀ -
      fderiv ℝ (fun y ↦ S.metric y ((tc y).symm (tc x u)) ((tc y).symm v₀)) x (tc x w) := by
  let C (z₀ : EuclideanSpace ℝ (Fin d)) :
      Π y : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun y ↦ (tc y).symm z₀
  have hm (z₀ : EuclideanSpace ℝ (Fin d)) : MDiffAt (T% (C z₀)) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const z₀)
  have hk := S.isLeviCivitaConnection.two_apply_eq_koszul (hm (tc x u)) (hm v₀) (hm (tc x w))
  have hbr (a b : EuclideanSpace ℝ (Fin d)) :
      mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (C a) (C b) x = 0 :=
    mlieBracket_const_model_space a b x
  rw [ContMDiffNondegenerateMetric.koszul_apply, hbr, hbr, hbr] at hk
  have hfd (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f x z = fderiv ℝ f x (tc x z) := by
    rw [mvfderiv_eq_fderiv]; rfl
  rw [hfd, hfd, hfd] at hk
  simpa only [C, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
    map_zero, zero_apply, sub_zero, add_zero] using hk

end Helpers

/-! ### 2. Witness 4: Global Curved `𝓕₄⁰ ⊕ 𝓕₅⁰` Manifold on `ℝ⁵` -/

section WitnessF4F5

private def f4f5PhiCLM (p : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p :=
  (-(coordT p 1)).smulRight (basisT p 0) + (coordT p 0).smulRight (basisT p 1) +
    (-(coordT p 3)).smulRight (basisT p 2) + (coordT p 2).smulRight (basisT p 3)

private lemma f4f5PhiCLM_apply (p : EuclideanSpace ℝ (Fin 5))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    tc p (f4f5PhiCLM p u) = (-tc p u 1) • basisVec 0 + tc p u 0 • basisVec 1 +
      (-tc p u 3) • basisVec 2 + tc p u 2 • basisVec 3 := by
  simp [f4f5PhiCLM, coordT_apply, basisT, add_apply, ContinuousLinearMap.smulRight_apply]

private def f4f5MetricAt (p : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p →L[ℝ] ℝ :=
  (Real.exp (2 * p 4) * Real.cos (2 * p 4)) •
      ((coordT p 0).smulRight (coordT p 0) - (coordT p 1).smulRight (coordT p 1)) -
    (Real.exp (2 * p 4) * Real.sin (2 * p 4)) •
      ((coordT p 0).smulRight (coordT p 1) + (coordT p 1).smulRight (coordT p 0)) +
    (Real.exp (2 * p 4 + 2 * p 0) * Real.cos (2 * p 4 + 2 * p 1)) •
      ((coordT p 2).smulRight (coordT p 2) - (coordT p 3).smulRight (coordT p 3)) -
    (Real.exp (2 * p 4 + 2 * p 0) * Real.sin (2 * p 4 + 2 * p 1)) •
      ((coordT p 2).smulRight (coordT p 3) + (coordT p 3).smulRight (coordT p 2)) +
    (coordT p 4).smulRight (coordT p 4)

private lemma f4f5MetricAt_apply (p : EuclideanSpace ℝ (Fin 5))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    f4f5MetricAt p u v =
      Real.exp (2 * p 4) * Real.cos (2 * p 4) * (tc p u 0 * tc p v 0 - tc p u 1 * tc p v 1) -
      Real.exp (2 * p 4) * Real.sin (2 * p 4) * (tc p u 0 * tc p v 1 + tc p u 1 * tc p v 0) +
      Real.exp (2 * p 4 + 2 * p 0) * Real.cos (2 * p 4 + 2 * p 1) *
        (tc p u 2 * tc p v 2 - tc p u 3 * tc p v 3) -
      Real.exp (2 * p 4 + 2 * p 0) * Real.sin (2 * p 4 + 2 * p 1) *
        (tc p u 2 * tc p v 3 + tc p u 3 * tc p v 2) + tc p u 4 * tc p v 4 := by
  simp [f4f5MetricAt, coordT_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

private def f4f5Pointwise (p : EuclideanSpace ℝ (Fin 5)) :
    TauCeti.AlmostContactStructure (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) where
  φ := (f4f5PhiCLM p).toLinearMap; ξ := basisT p 4; η := (coordT p 4).toLinearMap
  η_ξ := by simp [coordT_apply, basisT, basisVec_apply]
  φ_apply_φ u := by
    apply (tc p).injective
    change tc p (f4f5PhiCLM p (f4f5PhiCLM p u)) = tc p (-u + coordT p 4 u • basisT p 4)
    ext i; fin_cases i <;> simp [f4f5PhiCLM_apply, coordT_apply, tc_basisT, basisVec_apply]

/-- Witness 4 (`f4f5Witness` on `ℝ⁵`): a global curved `5`-dimensional manifold in
`𝓕₄⁰ ⊕ 𝓕₅⁰` (`θ = 4η`, `θ^* = 4η`) witnessing Proposition 3.1 and Proposition 3.2. -/
def f4f5Witness :
    AlmostContactBMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) where
  toAlmostContact := f4f5Pointwise
  metric :=
    { toContMDiffSection :=
        ⟨f4f5MetricAt, (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX ↦
          (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Y hY x ↦ by
            have hb := (contDiff_const (c := (2 : ℝ))).mul (contDiff_coord_id (d := 5) 4)
            have ha := hb.exp
            have hc := (hb.add ((contDiff_const (c := (2 : ℝ))).mul (contDiff_coord_id 0))).exp
            have hd := hb.add ((contDiff_const (c := (2 : ℝ))).mul (contDiff_coord_id 1))
            have hq0 := ((contDiff_coordT hX 0).mul (contDiff_coordT hY 0)).sub
              ((contDiff_coordT hX 1).mul (contDiff_coordT hY 1))
            have hr0 := ((contDiff_coordT hX 0).mul (contDiff_coordT hY 1)).add
              ((contDiff_coordT hX 1).mul (contDiff_coordT hY 0))
            have hq1 := ((contDiff_coordT hX 2).mul (contDiff_coordT hY 2)).sub
              ((contDiff_coordT hX 3).mul (contDiff_coordT hY 3))
            have hr1 := ((contDiff_coordT hX 2).mul (contDiff_coordT hY 3)).add
              ((contDiff_coordT hX 3).mul (contDiff_coordT hY 2))
            have hcd : ContDiff ℝ ∞ (fun p ↦ f4f5MetricAt p (X p) (Y p)) := by
              rw [show (fun p ↦ f4f5MetricAt p (X p) (Y p)) = _ from
                funext fun p ↦ f4f5MetricAt_apply p (X p) (Y p)]
              exact (((((ha.mul hb.cos).mul hq0).sub ((ha.mul hb.sin).mul hr0)).add
                ((hc.mul hd.cos).mul hq1)).sub ((hc.mul hd.sin).mul hr1)).add
                ((contDiff_coordT hX 4).mul (contDiff_coordT hY 4))
            exact (contMDiffAt_totalSpace_iff.2
              ⟨contMDiffAt_id, hcd.contMDiff.contMDiffAt⟩).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ ↦ rfl)⟩
      symm p := ⟨fun u v ↦ by
        change f4f5MetricAt p u v = f4f5MetricAt p v u
        rw [f4f5MetricAt_apply, f4f5MetricAt_apply]; ring⟩
      nondegenerate p := by
        have hker : ∀ u, (∀ v, f4f5MetricAt p u v = 0) → u = 0 := by
          intro u hu
          have e0 := hu (basisT p 0); have e1 := hu (basisT p 1)
          have e2 := hu (basisT p 2); have e3 := hu (basisT p 3); have e4 := hu (basisT p 4)
          simp only [f4f5MetricAt_apply, tc_basisT, basisVec_apply, Fin.reduceEq,
            ite_true, ite_false] at e0 e1 e2 e3 e4
          set u' := tc p u
          have ha := Real.exp_ne_zero (2 * p 4); have hc := Real.exp_ne_zero (2 * p 4 + 2 * p 0)
          have hb := Real.sin_sq_add_cos_sq (2 * p 4)
          have hd := Real.sin_sq_add_cos_sq (2 * p 4 + 2 * p 1)
          have p01 : Real.cos (2 * p 4) * u' 0 - Real.sin (2 * p 4) * u' 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination e0)).resolve_left ha
          have p10 : Real.sin (2 * p 4) * u' 0 + Real.cos (2 * p 4) * u' 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e1)).resolve_left ha
          have hu0 : u' 0 = 0 := by
            linear_combination Real.cos (2 * p 4) * p01 + Real.sin (2 * p 4) * p10 - u' 0 * hb
          have hu1 : u' 1 = 0 := by
            linear_combination -Real.sin (2 * p 4) * p01 + Real.cos (2 * p 4) * p10 - u' 1 * hb
          have q23 : Real.cos (2 * p 4 + 2 * p 1) * u' 2 -
              Real.sin (2 * p 4 + 2 * p 1) * u' 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination e2)).resolve_left hc
          have q32 : Real.sin (2 * p 4 + 2 * p 1) * u' 2 +
              Real.cos (2 * p 4 + 2 * p 1) * u' 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e3)).resolve_left hc
          have hu2 : u' 2 = 0 := by
            linear_combination Real.cos (2 * p 4 + 2 * p 1) * q23 +
              Real.sin (2 * p 4 + 2 * p 1) * q32 - u' 2 * hd
          have hu3 : u' 3 = 0 := by
            linear_combination -Real.sin (2 * p 4 + 2 * p 1) * q23 +
              Real.cos (2 * p 4 + 2 * p 1) * q32 - u' 3 * hd
          have hu4 : u' 4 = 0 := by linarith
          apply (tc p).injective; ext i; fin_cases i <;> simp [u', hu0, hu1, hu2, hu3, hu4]
        refine ⟨fun u hu ↦ hker u fun v ↦ hu v, fun v hv ↦ hker v fun u ↦ ?_⟩
        rw [show f4f5MetricAt p v u = f4f5MetricAt p u v from by
          simp only [f4f5MetricAt_apply]; ring]
        exact hv u }
  contMDiff_ξ := contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  contMDiff_φ := (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX ↦
    contMDiff_vectorSpace_iff_contDiff.2 <| by
      change ContDiff ℝ ∞ (fun p ↦ tc p (f4f5PhiCLM p (X p)))
      rw [show (fun p ↦ tc p (f4f5PhiCLM p (X p))) = _ from
        funext fun p ↦ f4f5PhiCLM_apply p (X p)]
      exact ((((contDiff_coordT hX 1).neg.smul contDiff_const).add
        ((contDiff_coordT hX 0).smul contDiff_const)).add
        ((contDiff_coordT hX 3).neg.smul contDiff_const)).add
        ((contDiff_coordT hX 2).smul contDiff_const)
  metric_φ_φ p u v := by
    change f4f5MetricAt p (f4f5PhiCLM p u) (f4f5PhiCLM p v) =
      -f4f5MetricAt p u v + coordT p 4 u * coordT p 4 v
    simp only [f4f5MetricAt_apply, f4f5PhiCLM_apply, coordT_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, basisVec_apply, Fin.reduceEq, ite_true, ite_false]; ring

@[simp]
theorem halfDim_f4f5Witness : f4f5Witness.halfDim = 2 := by
  rw [AlmostContactBMetricStructure.halfDim_def, finrank_euclideanSpace]; norm_num

theorem one_le_halfDim_f4f5Witness : 1 ≤ f4f5Witness.halfDim := by
  rw [halfDim_f4f5Witness]; decide

@[simp]
theorem f4f5Witness_metric_apply (p : EuclideanSpace ℝ (Fin 5))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    f4f5Witness.metric p u v =
      Real.exp (2 * p 4) * Real.cos (2 * p 4) *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 0 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 0 -
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 1 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 1) -
        Real.exp (2 * p 4) * Real.sin (2 * p 4) *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 0 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 1 +
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 1 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 0) +
        Real.exp (2 * p 4 + 2 * p 0) * Real.cos (2 * p 4 + 2 * p 1) *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 2 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 2 -
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 3 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 3) -
        Real.exp (2 * p 4 + 2 * p 0) * Real.sin (2 * p 4 + 2 * p 1) *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 2 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 3 +
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 3 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 2) +
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 4 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 4 :=
  f4f5MetricAt_apply p u v

@[simp]
theorem f4f5Witness_φ_apply (p : EuclideanSpace ℝ (Fin 5))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p (f4f5Witness.φ p u) =
      (-tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 1) • EuclideanSpace.single 0 1 +
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 0 • EuclideanSpace.single 1 1 +
        (-tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 3) • EuclideanSpace.single 2 1 +
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 2 • EuclideanSpace.single 3 1 :=
  f4f5PhiCLM_apply p u

@[simp]
theorem f4f5Witness_ξ_apply (p : EuclideanSpace ℝ (Fin 5)) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p (f4f5Witness.ξ p) =
      EuclideanSpace.single 4 1 := by rfl

@[simp]
theorem f4f5Witness_η_apply (p : EuclideanSpace ℝ (Fin 5))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    f4f5Witness.η p u = tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 4 := by rfl

/-- `f4f5Witness` is normal (`N = 0`) and has closed contact form `η` (`dη = 0`). -/
theorem isNormal_and_isClosedEta_f4f5Witness :
    IsNormal f4f5Witness ∧ IsClosedEta f4f5Witness := by
  constructor
  · rw [isNormal_iff]; intro x u v
    let u' := tc x u; let v' := tc x v
    have hm (w' : EuclideanSpace ℝ (Fin 5)) :
        MDiffAt (T% fun y : EuclideanSpace ℝ (Fin 5) ↦ (tc y).symm w') x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const w')
    have hN := nijenhuisTensor_eq_mlieBracket f4f5Witness (hm u') (hm v')
    have hφ (w' : EuclideanSpace ℝ (Fin 5)) : (fun y ↦ f4f5Witness.φ y ((tc y).symm w')) =
        fun y ↦ (tc y).symm (tc x (f4f5Witness.φ x ((tc x).symm w'))) := funext fun y ↦ by
      apply (tc y).injective; simp [f4f5Witness_φ_apply]
    have hη (w' : EuclideanSpace ℝ (Fin 5)) :
        (fun y ↦ f4f5Witness.η y ((tc y).symm w')) = fun _ ↦ w' 4 := funext fun y ↦ by simp
    have hbr (a b : EuclideanSpace ℝ (Fin 5)) :
        mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
          (fun y ↦ (tc y).symm a) (fun y ↦ (tc y).symm b) x = 0 :=
      mlieBracket_const_model_space a b x
    change nijenhuisTensor f4f5Witness x u v = 0
    rw [hφ u', hφ v', hη u', hη v', mvfderiv_const, mvfderiv_const, hbr, hbr, hbr, hbr] at hN
    simpa [u', v'] using hN
  · rw [isClosedEta_iff_metric_cov_ξ]; intro x u v
    have hξ : f4f5Witness.ξ = fun y : EuclideanSpace ℝ (Fin 5) ↦ (tc y).symm (basisVec 4) := rfl
    have hc (z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x) :
        (fun y : EuclideanSpace ℝ (Fin 5) ↦ f4f5Witness.metric y ((tc y).symm (basisVec 4))
          ((tc y).symm (tc x z))) = fun _ ↦ tc x z 4 := funext fun y ↦ by
      simp [f4f5Witness_metric_apply, basisVec_apply]
    have hc' (z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x) :
        (fun y : EuclideanSpace ℝ (Fin 5) ↦ f4f5Witness.metric y ((tc y).symm (tc x z))
          ((tc y).symm (basisVec 4))) = fun _ ↦ tc x z 4 := funext fun y ↦ by
      rw [f4f5Witness.metric.apply_comm]; exact congrFun (hc z) y
    have h1 := two_metric_cov_const_modelSpace f4f5Witness x (basisVec 4) u v
    have h2 := two_metric_cov_const_modelSpace f4f5Witness x (basisVec 4) v u
    rw [hc v, hc' u, fderiv_const_apply, fderiv_const_apply] at h1
    rw [hc u, hc' v, fderiv_const_apply, fderiv_const_apply] at h2
    have hsym : (fun y : EuclideanSpace ℝ (Fin 5) ↦ f4f5Witness.metric y
        ((tc y).symm (tc x v)) ((tc y).symm (tc x u))) = fun y ↦ f4f5Witness.metric y
        ((tc y).symm (tc x u)) ((tc y).symm (tc x v)) := funext fun y ↦
      f4f5Witness.metric.apply_comm y _ _
    rw [← hξ] at h1 h2; rw [hsym] at h1
    simp only [zero_apply, sub_zero] at h1 h2; linarith

private def f4f5PhiVec (a : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  (-a 1) • basisVec 0 + a 0 • basisVec 1 + (-a 3) • basisVec 2 + a 2 • basisVec 3

private def f4f5B0 (p a b : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.exp (2 * p 4) * Real.cos (2 * p 4) * (a 0 * b 0 - a 1 * b 1) -
    Real.exp (2 * p 4) * Real.sin (2 * p 4) * (a 0 * b 1 + a 1 * b 0)

private def f4f5B1 (p a b : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.exp (2 * p 4 + 2 * p 0) * Real.cos (2 * p 4 + 2 * p 1) * (a 2 * b 2 - a 3 * b 3) -
    Real.exp (2 * p 4 + 2 * p 0) * Real.sin (2 * p 4 + 2 * p 1) * (a 2 * b 3 + a 3 * b 2)

private lemma f4f5Witness_fderiv_metric (p a b : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦
        f4f5Witness.metric y ((tc y).symm a) ((tc y).symm b))
      ((2 * f4f5B1 p a b) • coordCLM 0 + (2 * f4f5B1 p (f4f5PhiVec a) b) • coordCLM 1 +
        (2 * (f4f5B0 p a b + f4f5B1 p a b +
          f4f5B0 p (f4f5PhiVec a) b + f4f5B1 p (f4f5PhiVec a) b)) • coordCLM 4) p := by
  have h0 := (coordCLM (d := 5) 0).hasFDerivAt (x := p)
  have h1 := (coordCLM (d := 5) 1).hasFDerivAt (x := p)
  have h4 := (coordCLM (d := 5) 4).hasFDerivAt (x := p)
  have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 2 * y 4) ((2 : ℝ) • coordCLM 4) p :=
    (h4.const_mul 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.exp (2 * y 4))
      (Real.exp (2 * p 4) • (2 : ℝ) • coordCLM 4) p := hb.exp
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.exp (2 * y 4 + 2 * y 0))
      (Real.exp (2 * p 4 + 2 * p 0) • ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 0)) p :=
    (((h4.const_mul 2).add (h0.const_mul 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).exp
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 2 * y 4 + 2 * y 1)
      ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 1) p :=
    ((h4.const_mul 2).add (h1.const_mul 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have t1 := ((ha.mul hb.cos).mul_const (a 0 * b 0 - a 1 * b 1)).sub
    ((ha.mul hb.sin).mul_const (a 0 * b 1 + a 1 * b 0))
  have t2 := ((hc.mul hd.cos).mul_const (a 2 * b 2 - a 3 * b 3)).sub
    ((hc.mul hd.sin).mul_const (a 2 * b 3 + a 3 * b 2))
  refine (((t1.add t2).add (hasFDerivAt_const (a 4 * b 4) p)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, f4f5Witness_metric_apply]; ring
  · ext v; simp only [f4f5B0, f4f5B1, f4f5PhiVec, coordCLM, basisVec_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, add_apply, sub_apply, smul_apply, zero_apply,
      PiLp.proj_apply, Fin.reduceEq, ite_true, ite_false]; ring

private def f4f5Dz (p z a b : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  2 * f4f5B1 p a b * z 0 + 2 * f4f5B1 p (f4f5PhiVec a) b * z 1 +
    2 * (f4f5B0 p a b + f4f5B1 p a b +
      f4f5B0 p (f4f5PhiVec a) b + f4f5B1 p (f4f5PhiVec a) b) * z 4

private lemma f4f5B0_comm (p a b : EuclideanSpace ℝ (Fin 5)) :
    f4f5B0 p a b = f4f5B0 p b a := by simp only [f4f5B0]; ring
private lemma f4f5B1_comm (p a b : EuclideanSpace ℝ (Fin 5)) :
    f4f5B1 p a b = f4f5B1 p b a := by simp only [f4f5B1]; ring
private lemma f4f5B0_phi (p a b : EuclideanSpace ℝ (Fin 5)) :
    f4f5B0 p (f4f5PhiVec a) b = f4f5B0 p a (f4f5PhiVec b) := by
  simp only [f4f5B0, f4f5PhiVec, basisVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.reduceEq, ite_true, ite_false]; ring
private lemma f4f5B1_phi (p a b : EuclideanSpace ℝ (Fin 5)) :
    f4f5B1 p (f4f5PhiVec a) b = f4f5B1 p a (f4f5PhiVec b) := by
  simp only [f4f5B1, f4f5PhiVec, basisVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.reduceEq, ite_true, ite_false]; ring
private lemma f4f5B0_phi_phi (p a b : EuclideanSpace ℝ (Fin 5)) :
    f4f5B0 p (f4f5PhiVec a) (f4f5PhiVec b) = -f4f5B0 p a b := by
  simp only [f4f5B0, f4f5PhiVec, basisVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.reduceEq, ite_true, ite_false]; ring
private lemma f4f5B1_phi_phi (p a b : EuclideanSpace ℝ (Fin 5)) :
    f4f5B1 p (f4f5PhiVec a) (f4f5PhiVec b) = -f4f5B1 p a b := by
  simp only [f4f5B1, f4f5PhiVec, basisVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.reduceEq, ite_true, ite_false]; ring
private lemma f4f5B0_phi_sq (p a b : EuclideanSpace ℝ (Fin 5)) :
    f4f5B0 p (f4f5PhiVec (f4f5PhiVec a)) b = -f4f5B0 p a b := by rw [f4f5B0_phi, f4f5B0_phi_phi]
private lemma f4f5B1_phi_sq (p a b : EuclideanSpace ℝ (Fin 5)) :
    f4f5B1 p (f4f5PhiVec (f4f5PhiVec a)) b = -f4f5B1 p a b := by rw [f4f5B1_phi, f4f5B1_phi_phi]
private lemma f4f5_metric_eq_B (p : EuclideanSpace ℝ (Fin 5))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) : f4f5Witness.metric p u v =
      f4f5B0 p (tc p u) (tc p v) + f4f5B1 p (tc p u) (tc p v) + tc p u 4 * tc p v 4 := by
  simp only [f4f5Witness_metric_apply, f4f5B0, f4f5B1]; ring
private lemma f4f5_tc_φ (p : EuclideanSpace ℝ (Fin 5))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    tc p (f4f5Witness.φ p u) = f4f5PhiVec (tc p u) := by
  simp only [f4f5Witness_φ_apply, f4f5PhiVec, basisVec]

/-- Global formula for the fundamental tensor `F` of `f4f5Witness`. -/
theorem f4f5Witness_tensorF_apply (p : EuclideanSpace ℝ (Fin 5))
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    f4f5Witness.tensorF p u v w =
      -(f4f5Witness.metric p (f4f5Witness.φ p u) (f4f5Witness.φ p v) * f4f5Witness.η p w +
          f4f5Witness.metric p (f4f5Witness.φ p u) (f4f5Witness.φ p w) * f4f5Witness.η p v) -
        (f4f5Witness.metric p u (f4f5Witness.φ p v) * f4f5Witness.η p w +
          f4f5Witness.metric p u (f4f5Witness.φ p w) * f4f5Witness.η p v) := by
  let V : Π y : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y :=
    fun y ↦ (tc y).symm (tc p v)
  have hV : MDiffAt (T% V) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const (tc p v))
  have hφV : (fun y ↦ f4f5Witness.φ y (V y)) =
      fun y ↦ (tc y).symm (tc p (f4f5Witness.φ p v)) := funext fun y ↦ by
    apply (tc y).injective; simp [V, f4f5Witness_φ_apply]
  have hF : f4f5Witness.tensorF p u v w =
      f4f5Witness.metric p (f4f5Witness.cov (fun y ↦ f4f5Witness.φ y (V y)) p u) w -
        f4f5Witness.metric p (f4f5Witness.cov V p u) (f4f5Witness.φ p w) := by
    have hc := f4f5Witness.covDerivPhi_apply hV u
    rw [show V p = v from ContinuousLinearEquiv.symm_apply_apply _ v] at hc
    rw [f4f5Witness.tensorF_apply_eq, hc, map_sub, sub_apply, f4f5Witness.metric_φ_apply]
  have h1 := two_metric_cov_const_modelSpace f4f5Witness p (tc p (f4f5Witness.φ p v)) u w
  have h2 := two_metric_cov_const_modelSpace f4f5Witness p (tc p v) u (f4f5Witness.φ p w)
  rw [(f4f5Witness_fderiv_metric p _ _).fderiv, (f4f5Witness_fderiv_metric p _ _).fderiv,
    (f4f5Witness_fderiv_metric p _ _).fderiv] at h1 h2
  have heq1 : f4f5Witness.metric p
      (f4f5Witness.cov (fun y ↦ (tc y).symm (tc p (f4f5Witness.φ p v))) p u) w =
      (1 / 2 : ℝ) * (f4f5Dz p (tc p u) (tc p (f4f5Witness.φ p v)) (tc p w) +
        f4f5Dz p (tc p (f4f5Witness.φ p v)) (tc p w) (tc p u) -
        f4f5Dz p (tc p w) (tc p u) (tc p (f4f5Witness.φ p v))) := by
    simp only [add_apply, smul_apply, smul_eq_mul, coordCLM, PiLp.proj_apply] at h1
    dsimp only [f4f5Dz]; linarith
  have heq2 : f4f5Witness.metric p (f4f5Witness.cov (fun y ↦ (tc y).symm (tc p v)) p u)
      (f4f5Witness.φ p w) = (1 / 2 : ℝ) * (f4f5Dz p (tc p u) (tc p v) (tc p (f4f5Witness.φ p w)) +
        f4f5Dz p (tc p v) (tc p (f4f5Witness.φ p w)) (tc p u) -
        f4f5Dz p (tc p (f4f5Witness.φ p w)) (tc p u) (tc p v)) := by
    simp only [add_apply, smul_apply, smul_eq_mul, coordCLM, PiLp.proj_apply] at h2
    dsimp only [f4f5Dz]; linarith
  dsimp only [V] at hF; rw [hF, hφV, heq1, heq2]
  simp only [f4f5_metric_eq_B, f4f5_tc_φ, f4f5Witness_η_apply, f4f5Dz]
  set u' := tc p u; set v' := tc p v; set w' := tc p w
  have hφ0 (a) : f4f5PhiVec a 0 = -a 1 := by simp [f4f5PhiVec, basisVec_apply]
  have hφ1 (a) : f4f5PhiVec a 1 = a 0 := by simp [f4f5PhiVec, basisVec_apply]
  have hφ4 (a) : f4f5PhiVec a 4 = 0 := by simp [f4f5PhiVec, basisVec_apply]
  rw [hφ0 v', hφ0 w', hφ1 v', hφ1 w', hφ4 v', hφ4 w']
  simp only [f4f5B0_phi_sq, f4f5B1_phi_sq, f4f5B0_phi_phi, f4f5B1_phi_phi]
  simp only [f4f5B0_phi, f4f5B1_phi]
  rw [f4f5B0_comm p w' u', f4f5B1_comm p w' u', f4f5B0_comm p w' (f4f5PhiVec u'),
    f4f5B1_comm p w' (f4f5PhiVec u'), f4f5B0_phi p u' w', f4f5B1_phi p u' w']; ring

private lemma f4f5Witness_f45_and_lee :
    IsF4PlusF5 f4f5Witness ∧ (∀ x, f4f5Witness.leeFormTheta x (f4f5Witness.ξ x) = 4) ∧
      (∀ x, f4f5Witness.leeFormThetaStar x (f4f5Witness.ξ x) = 4) := by
  have h := isF4PlusF5_of_tensorF_eq f4f5Witness one_le_halfDim_f4f5Witness
    (c₁ := fun _ ↦ -1) (c₂ := fun _ ↦ -1) fun x u v w ↦ by rw [f4f5Witness_tensorF_apply]; ring
  refine ⟨h.1, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx := h.2.1 x; rw [halfDim_f4f5Witness] at hx; norm_num at hx; exact hx
  · have hx := h.2.2 x; rw [halfDim_f4f5Witness] at hx; norm_num at hx; exact hx

/-- `f4f5Witness` belongs to `𝓕₄ ⊕ 𝓕₅`. -/
theorem isF4PlusF5_f4f5Witness : IsF4PlusF5 f4f5Witness := f4f5Witness_f45_and_lee.1

/-- On `f4f5Witness`, `θ(ξ) = 4` everywhere. -/
theorem leeFormTheta_ξ_f4f5Witness :
    ∀ x, f4f5Witness.leeFormTheta x (f4f5Witness.ξ x) = 4 := f4f5Witness_f45_and_lee.2.1

/-- On `f4f5Witness`, `θ^*(ξ) = 4` everywhere. -/
theorem leeFormThetaStar_ξ_f4f5Witness :
    ∀ x, f4f5Witness.leeFormThetaStar x (f4f5Witness.ξ x) = 4 := f4f5Witness_f45_and_lee.2.2

/-- On `f4f5Witness`, `θ = 4η`. -/
theorem leeFormTheta_f4f5Witness (x : EuclideanSpace ℝ (Fin 5))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x) :
    f4f5Witness.leeFormTheta x v = 4 * f4f5Witness.η x v := by
  rw [isF4PlusF5_f4f5Witness.leeFormTheta_eq, leeFormTheta_ξ_f4f5Witness]

/-- On `f4f5Witness`, `θ^* = 4η`. -/
theorem leeFormThetaStar_f4f5Witness (x : EuclideanSpace ℝ (Fin 5))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x) :
    f4f5Witness.leeFormThetaStar x v = 4 * f4f5Witness.η x v := by
  rw [isF4PlusF5_f4f5Witness.leeFormThetaStar_eq, leeFormThetaStar_ξ_f4f5Witness]

/-- `f4f5Witness` does not lie in the basic class `𝓕₄` (`θ^*(ξ) = 4 ≠ 0`). -/
theorem not_isF4_f4f5Witness : ¬ f4f5Witness.IsF4 := by
  intro h4
  have hg := (f4f5Witness.isF4_iff_isGMGBasicClass_three one_le_halfDim_f4f5Witness).1 h4
  have h0 := f4f5Witness.leeFormThetaStar_ξ_eq_zero_of_gmgComponent_four one_le_halfDim_f4f5Witness
    0 ((f4f5Witness.isGMGBasicClass_iff 3).1 hg 4 (by decide) 0)
  linarith [leeFormThetaStar_ξ_f4f5Witness 0]

/-- `f4f5Witness` does not lie in the basic class `𝓕₅` (`θ(ξ) = 4 ≠ 0`). -/
theorem not_isF5_f4f5Witness : ¬ f4f5Witness.IsF5 := by
  intro h5
  have hg := (f4f5Witness.isF5_iff_isGMGBasicClass_four one_le_halfDim_f4f5Witness).1 h5
  have h0 := f4f5Witness.leeFormTheta_ξ_eq_zero_of_gmgComponent_three one_le_halfDim_f4f5Witness
    0 ((f4f5Witness.isGMGBasicClass_iff 4).1 hg 3 (by decide) 0)
  linarith [leeFormTheta_ξ_f4f5Witness 0]

private lemma isClosed_four_eta
    (α : ∀ y : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y →L[ℝ] ℝ)
    (hα_diff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 5)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
        (E := fun z : EuclideanSpace ℝ (Fin 5) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) z →L[ℝ] ℝ) y (α y)))
    (hα_eq : ∀ (y : EuclideanSpace ℝ (Fin 5))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y), α y u = 4 * f4f5Witness.η y u)
    (x : EuclideanSpace ℝ (Fin 5)) :
    TauCeti.mextDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y) ℝ (0 : Fin 1) (α y)) x = 0 := by
  have hα_at := (hα_diff x).mdifferentiableAt (by simp)
  rw [f4f5Witness.cov.mextDeriv_ofSubsingleton_eq_zero_iff
    (congrFun f4f5Witness.isLeviCivitaConnection.torsion x) hα_at]
  intro u v
  have hhom (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x) :
      f4f5Witness.cov.hom (CovariantDerivative.trivial ℝ) α x a b =
        4 * f4f5Witness.metric x (f4f5Witness.cov f4f5Witness.ξ x a) b := by
    let Y := extend (EuclideanSpace ℝ (Fin 5)) b
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend _ _ b
    have hYb : Y x = b := extend_apply_self ..
    have hmul : (fun y ↦ α y (Y y)) = fun y ↦ (4 : ℝ) • f4f5Witness.η y (Y y) :=
      funext fun y ↦ hα_eq y (Y y)
    rw [← hYb, f4f5Witness.cov.hom_apply (CovariantDerivative.trivial ℝ) hα_at hY a,
      CovariantDerivative.trivial_apply, hmul,
      mvfderiv_const_smul (f4f5Witness.mdifferentiableAt_η_apply hY) 4, smul_apply, smul_eq_mul,
      hα_eq x (f4f5Witness.cov Y x a), eq_add_of_sub_eq (f4f5Witness.covDerivEta_eq hY a), hYb]
    ring
  rw [hhom u v, hhom v u, (isClosedEta_iff_metric_cov_ξ f4f5Witness).1
    isNormal_and_isClosedEta_f4f5Witness.2 x u v]

/-- On `f4f5Witness`, the Lee `1`-form `θ` is closed (`dθ = 0`). -/
theorem isClosedTheta_f4f5Witness : IsClosedTheta f4f5Witness := by
  rw [isClosedTheta_iff, show thetaForm f4f5Witness = fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y)
        ℝ 0 (leeFormThetaCLM f4f5Witness y) from funext fun y ↦ thetaForm_def f4f5Witness y]
  exact isClosed_four_eta (leeFormThetaCLM f4f5Witness) (contMDiff_leeFormThetaCLM f4f5Witness)
    (fun y u ↦ by simp [leeFormTheta_f4f5Witness])

/-- On `f4f5Witness`, the associated Lee `1`-form `θ^*` is closed (`dθ^* = 0`). -/
theorem isClosedThetaStar_f4f5Witness : IsClosedThetaStar f4f5Witness := by
  rw [isClosedThetaStar_iff, show thetaStarForm f4f5Witness = fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y)
        ℝ 0 (leeFormThetaStarCLM f4f5Witness y) from funext fun y ↦ thetaStarForm_def f4f5Witness y]
  exact isClosed_four_eta (leeFormThetaStarCLM f4f5Witness)
    (contMDiff_leeFormThetaStarCLM f4f5Witness) (fun y u ↦ by simp [leeFormThetaStar_f4f5Witness])

/-- `f4f5Witness` belongs to `𝓕₄⁰ ⊕ 𝓕₅⁰`. -/
theorem isF4ZeroPlusF5Zero_f4f5Witness : IsF4ZeroPlusF5Zero f4f5Witness :=
  (isF4ZeroPlusF5Zero_iff f4f5Witness).2
    ⟨isF4PlusF5_f4f5Witness, isClosedTheta_f4f5Witness, isClosedThetaStar_f4f5Witness⟩

end WitnessF4F5

/-! ### 3. Curvature Separation at `x = 0` -/

section CurvatureWitness

private lemma f4f5_metric_cov_basis (j k l : Fin 5) (y : EuclideanSpace ℝ (Fin 5)) :
    f4f5Witness.metric y (f4f5Witness.cov (fun z ↦ basisT z k) y (basisT y j)) (basisT y l) =
      (1 / 2 : ℝ) * (f4f5Dz y (basisVec j) (basisVec k) (basisVec l) +
        f4f5Dz y (basisVec k) (basisVec l) (basisVec j) -
        f4f5Dz y (basisVec l) (basisVec j) (basisVec k)) := by
  have h := two_metric_cov_const_modelSpace f4f5Witness y (basisVec k) (basisT y j) (basisT y l)
  rw [(f4f5Witness_fderiv_metric y _ _).fderiv, (f4f5Witness_fderiv_metric y _ _).fderiv,
    (f4f5Witness_fderiv_metric y _ _).fderiv] at h
  simp only [f4f5Dz, basisT, ContinuousLinearEquiv.apply_symm_apply, add_apply, smul_apply,
    smul_eq_mul, coordCLM, PiLp.proj_apply] at h ⊢
  linarith

private lemma f4f5_metric_cov_zero_cov (j k l m : Fin 5) :
    f4f5Witness.metric 0 (f4f5Witness.cov (fun z ↦ basisT z k) 0 (basisT 0 j))
        (f4f5Witness.cov (fun z ↦ basisT z l) 0 (basisT 0 m)) =
      let g := fun (a : Fin 5) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0) ↦
        f4f5Witness.metric 0 u (basisT 0 a)
      let u := f4f5Witness.cov (fun z ↦ basisT z k) 0 (basisT 0 j)
      let v := f4f5Witness.cov (fun z ↦ basisT z l) 0 (basisT 0 m)
      g 0 u * g 0 v - g 1 u * g 1 v + g 2 u * g 2 v - g 3 u * g 3 v + g 4 u * g 4 v := by
  simp only [f4f5Witness_metric_apply, basisT, ContinuousLinearEquiv.apply_symm_apply,
    basisVec_apply, PiLp.zero_apply, mul_zero, add_zero, Real.exp_zero, Real.cos_zero,
    Real.sin_zero, one_mul, zero_mul, Fin.reduceEq, ite_true, ite_false]; ring

private lemma f4f5_loweredCurvature_cov_basis (i j k l : Fin 5) :
    loweredCurvature f4f5Witness f4f5Witness.cov 0
        (basisT 0 i) (basisT 0 j) (basisT 0 k) (basisT 0 l) =
      (fderiv ℝ (fun y ↦ f4f5Witness.metric y
          (f4f5Witness.cov (fun z ↦ basisT z k) y (basisT y j)) (basisT y l)) 0 (basisVec i) -
        f4f5Witness.metric 0 (f4f5Witness.cov (fun z ↦ basisT z k) 0 (basisT 0 j))
          (f4f5Witness.cov (fun z ↦ basisT z l) 0 (basisT 0 i))) -
      (fderiv ℝ (fun y ↦ f4f5Witness.metric y
          (f4f5Witness.cov (fun z ↦ basisT z k) y (basisT y i)) (basisT y l)) 0 (basisVec j) -
        f4f5Witness.metric 0 (f4f5Witness.cov (fun z ↦ basisT z k) 0 (basisT 0 i))
          (f4f5Witness.cov (fun z ↦ basisT z l) 0 (basisT 0 j))) := by
  let E (a : Fin 5) :
      Π y : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y :=
    fun y ↦ basisT y a
  have hE (a : Fin 5) : CMDiff ∞ (T% (E a)) := contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hEm (a : Fin 5) : MDiffAt (T% (E a)) 0 := (hE a).mdifferentiable (by simp) 0
  have hZk (a : Fin 5) : MDiffAt (T% fun y ↦ f4f5Witness.cov (E k) y (E a y)) 0 :=
    (_root_.CovariantDerivative.contMDiff_apply f4f5Witness.cov (hE a) (hE k)).mdifferentiable
      (by simp) 0
  have hm1 := f4f5Witness.isMetricCompatible.mvfderiv_eq (hZk j) (hEm l) (E i 0)
  have hm2 := f4f5Witness.isMetricCompatible.mvfderiv_eq (hZk i) (hEm l) (E j 0)
  have hfd (f : EuclideanSpace ℝ (Fin 5) → ℝ) (a : Fin 5) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) f 0 (E a 0) = fderiv ℝ f 0 (basisVec a) := by
    rw [mvfderiv_eq_fderiv]; rfl
  have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (E i) (E j) 0 = 0 :=
    mlieBracket_const_model_space (basisVec i) (basisVec j) 0
  rw [hfd] at hm1 hm2
  rw [loweredCurvature_apply, f4f5Witness.cov.curvatureTensor_apply 0 (hE i) (hE j) (hE k),
    CovariantDerivative.curvatureOperator_apply, hbr, map_zero, sub_zero, map_sub, sub_apply]
  change f4f5Witness.metric 0 (f4f5Witness.cov (fun y ↦ f4f5Witness.cov (E k) y (E j y)) 0
      (E i 0)) (E l 0) -
    f4f5Witness.metric 0 (f4f5Witness.cov (fun y ↦ f4f5Witness.cov (E k) y (E i y)) 0
      (E j 0)) (E l 0) = _
  linarith

private lemma f4f5_hasFDerivAt_exp_cos_zero :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦
        Real.exp (2 * y 4 + 2 * y 0) * Real.cos (2 * y 4 + 2 * y 1))
      ((2 : ℝ) • coordCLM 0 + (2 : ℝ) • coordCLM 4) 0 := by
  have h0 := (coordCLM (d := 5) 0).hasFDerivAt (x := 0)
  have h1 := (coordCLM (d := 5) 1).hasFDerivAt (x := 0)
  have h4 := (coordCLM (d := 5) 4).hasFDerivAt (x := 0)
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.exp (2 * y 4 + 2 * y 0))
      ((2 : ℝ) • coordCLM 0 + (2 : ℝ) • coordCLM 4) 0 := by
    have h1' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 2 * y 4 + 2 * y 0)
        ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 0) 0 :=
      ((h4.const_mul 2).add (h0.const_mul 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h1'.exp.congr_fderiv ?_; ext v; simp; ring
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.cos (2 * y 4 + 2 * y 1))
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) 0 := by
    have h1' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 2 * y 4 + 2 * y 1)
        ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 1) 0 :=
      ((h4.const_mul 2).add (h1.const_mul 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa [PiLp.zero_apply] using h1'.cos
  refine (hc.mul hd).congr_fderiv ?_; ext v; simp [PiLp.zero_apply]

/-- At `x = 0`, the Levi-Civita lowered curvature satisfies `R(e₀, e₂, e₂, e₀) = -2`. -/
theorem loweredCurvature_cov_f4f5Witness_0220 :
    loweredCurvature f4f5Witness f4f5Witness.cov 0
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 0 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 2 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 2 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm
          (EuclideanSpace.single 0 1)) = -2 := by
  change loweredCurvature f4f5Witness f4f5Witness.cov 0
      (basisT 0 0) (basisT 0 2) (basisT 0 2) (basisT 0 0) = -2
  rw [f4f5_loweredCurvature_cov_basis 0 2 2 0]
  have hf1 : (fun y : EuclideanSpace ℝ (Fin 5) ↦
      f4f5Witness.metric y (f4f5Witness.cov (fun z ↦ basisT z 2) y (basisT y 2)) (basisT y 0)) =
      -fun y ↦ Real.exp (2 * y 4 + 2 * y 0) * Real.cos (2 * y 4 + 2 * y 1) := funext fun y ↦ by
    rw [f4f5_metric_cov_basis]; simp [f4f5Dz, f4f5B0, f4f5B1, f4f5PhiVec, basisVec_apply]
  have hf2 : (fun y : EuclideanSpace ℝ (Fin 5) ↦
      f4f5Witness.metric y (f4f5Witness.cov (fun z ↦ basisT z 2) y (basisT y 0)) (basisT y 0)) =
      fun _ ↦ 0 := funext fun y ↦ by
    rw [f4f5_metric_cov_basis]; simp [f4f5Dz, f4f5B0, f4f5B1, f4f5PhiVec, basisVec_apply]
  rw [hf1, hf2, f4f5_hasFDerivAt_exp_cos_zero.neg.fderiv, fderiv_const_apply,
    f4f5_metric_cov_zero_cov, f4f5_metric_cov_zero_cov]
  simp only [f4f5_metric_cov_basis, f4f5Dz, f4f5B0, f4f5B1, f4f5PhiVec, basisVec,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.zero_apply, mul_zero, add_zero,
    Real.exp_zero, Real.cos_zero, Real.sin_zero, neg_apply, add_apply, smul_apply, smul_eq_mul,
    zero_apply, coordCLM, PiLp.proj_apply, Fin.reduceEq, ite_true, ite_false]; norm_num

/-- At `x = 0`, the Levi-Civita lowered curvature satisfies `R(e₀, e₂, e₃, e₁) = 0`. -/
theorem loweredCurvature_cov_f4f5Witness_0231 :
    loweredCurvature f4f5Witness f4f5Witness.cov 0
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 0 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 2 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 3 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm
          (EuclideanSpace.single 1 1)) = 0 := by
  change loweredCurvature f4f5Witness f4f5Witness.cov 0
      (basisT 0 0) (basisT 0 2) (basisT 0 3) (basisT 0 1) = 0
  rw [f4f5_loweredCurvature_cov_basis 0 2 3 1]
  have hf1 : (fun y : EuclideanSpace ℝ (Fin 5) ↦
      f4f5Witness.metric y (f4f5Witness.cov (fun z ↦ basisT z 3) y (basisT y 2)) (basisT y 1)) =
      fun y ↦ Real.exp (2 * y 4 + 2 * y 0) * Real.cos (2 * y 4 + 2 * y 1) := funext fun y ↦ by
    rw [f4f5_metric_cov_basis]; simp [f4f5Dz, f4f5B0, f4f5B1, f4f5PhiVec, basisVec_apply]
  have hf2 : (fun y : EuclideanSpace ℝ (Fin 5) ↦
      f4f5Witness.metric y (f4f5Witness.cov (fun z ↦ basisT z 3) y (basisT y 0)) (basisT y 1)) =
      fun _ ↦ 0 := funext fun y ↦ by
    rw [f4f5_metric_cov_basis]; simp [f4f5Dz, f4f5B0, f4f5B1, f4f5PhiVec, basisVec_apply]
  rw [hf1, hf2, f4f5_hasFDerivAt_exp_cos_zero.fderiv, fderiv_const_apply,
    f4f5_metric_cov_zero_cov, f4f5_metric_cov_zero_cov]
  simp only [f4f5_metric_cov_basis, f4f5Dz, f4f5B0, f4f5B1, f4f5PhiVec, basisVec,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.zero_apply, mul_zero, add_zero,
    Real.exp_zero, Real.cos_zero, Real.sin_zero, add_apply, smul_apply, smul_eq_mul,
    zero_apply, coordCLM, PiLp.proj_apply, Fin.reduceEq, ite_true, ite_false]; norm_num

/-- The Levi-Civita lowered curvature tensor of `f4f5Witness` is NOT of `φ`-Kähler type
(`R(e₀, e₂, φ e₂, φ e₀) = 0 ≠ 2 = -R(e₀, e₂, e₂, e₀)`). -/
theorem not_isPhiKahlerType_loweredCurvature_cov_f4f5Witness :
    ¬ IsPhiKahlerType f4f5Witness (loweredCurvature f4f5Witness f4f5Witness.cov) := by
  intro h
  have hφ0 : f4f5Witness.φ 0 (basisT 0 0) = basisT 0 1 := by
    apply (tc 0).injective; simp [basisT, f4f5Witness_φ_apply, basisVec]
  have hφ2 : f4f5Witness.φ 0 (basisT 0 2) = basisT 0 3 := by
    apply (tc 0).injective; simp [basisT, f4f5Witness_φ_apply, basisVec]
  have hpk := ((isPhiKahlerType_iff f4f5Witness _).1 h).2 0
    (basisT 0 0) (basisT 0 2) (basisT 0 2) (basisT 0 0)
  rw [hφ2, hφ0] at hpk
  have h0231 : loweredCurvature f4f5Witness f4f5Witness.cov 0
      (basisT 0 0) (basisT 0 2) (basisT 0 3) (basisT 0 1) = 0 :=
    loweredCurvature_cov_f4f5Witness_0231
  have h0220 : loweredCurvature f4f5Witness f4f5Witness.cov 0
      (basisT 0 0) (basisT 0 2) (basisT 0 2) (basisT 0 0) = -2 :=
    loweredCurvature_cov_f4f5Witness_0220
  linarith

/-- At `x = 0`, every `4`-parameter connection `fourParamConnection f4f5Witness s₁ s₂ s₃ s₄`
satisfies `R'(e₀, e₂, e₂, e₀) = -1`. -/
theorem loweredCurvature_fourParamConnection_f4f5Witness_0220 (s₁ s₂ s₃ s₄ : ℝ) :
    loweredCurvature f4f5Witness (fourParamConnection f4f5Witness s₁ s₂ s₃ s₄) 0
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 0 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 2 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm (EuclideanSpace.single 2 1))
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0).symm
          (EuclideanSpace.single 0 1)) = -1 := by
  have hdθ : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      (fun y ↦ f4f5Witness.leeFormTheta y (f4f5Witness.ξ y)) 0 (f4f5Witness.ξ 0) = 0 := by
    rw [show (fun y ↦ f4f5Witness.leeFormTheta y (f4f5Witness.ξ y)) = fun _ ↦ (4 : ℝ) from
      funext leeFormTheta_ξ_f4f5Witness, mvfderiv_const]; simp
  have hdθs : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      (fun y ↦ f4f5Witness.leeFormThetaStar y (f4f5Witness.ξ y)) 0 (f4f5Witness.ξ 0) = 0 := by
    rw [show (fun y ↦ f4f5Witness.leeFormThetaStar y (f4f5Witness.ξ y)) = fun _ ↦ (4 : ℝ) from
      funext leeFormThetaStar_ξ_f4f5Witness, mvfderiv_const]; simp
  rw [loweredCurvature_fourParamConnection_eq_of_isF4ZeroPlusF5Zero f4f5Witness
    isF4ZeroPlusF5Zero_f4f5Witness one_le_halfDim_f4f5Witness s₁ s₂ s₃ s₄,
    hdθ, hdθs, leeFormTheta_ξ_f4f5Witness 0, leeFormThetaStar_ξ_f4f5Witness 0,
    halfDim_f4f5Witness, loweredCurvature_cov_f4f5Witness_0220]
  simp only [piTensor1_apply, piTensor2_apply, piTensor3_apply, piTensor4_apply, piTensor5_apply,
    f4f5Witness_metric_apply, f4f5Witness_φ_apply, f4f5Witness_η_apply,
    ContinuousLinearEquiv.apply_symm_apply, PiLp.zero_apply, mul_zero, add_zero, Real.exp_zero,
    Real.cos_zero, Real.sin_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, Fin.reduceEq, ite_true, ite_false]; norm_num

/-- Every `4`-parameter almost `φ`-connection on `f4f5Witness` has lowered curvature tensor of
`φ`-Kähler type (Proposition 3.2 on a curved `𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold). -/
theorem isPhiKahlerType_loweredCurvature_fourParamConnection_f4f5Witness (s₁ s₂ s₃ s₄ : ℝ) :
    IsPhiKahlerType f4f5Witness
      (loweredCurvature f4f5Witness (fourParamConnection f4f5Witness s₁ s₂ s₃ s₄)) :=
  isPhiKahlerType_loweredCurvature_fourParamConnection_of_isF4ZeroPlusF5Zero f4f5Witness
    isF4ZeroPlusF5Zero_f4f5Witness one_le_halfDim_f4f5Witness s₁ s₂ s₃ s₄

/-- On `f4f5Witness`, the lowered curvature tensor of every `4`-parameter almost `φ`-connection is
genuinely distinct from the Levi-Civita curvature tensor (`-1 ≠ -2`). -/
theorem loweredCurvature_fourParamConnection_f4f5Witness_ne_cov (s₁ s₂ s₃ s₄ : ℝ) :
    loweredCurvature f4f5Witness (fourParamConnection f4f5Witness s₁ s₂ s₃ s₄) ≠
      loweredCurvature f4f5Witness f4f5Witness.cov := by
  intro h
  have h0 := congrArg (fun L ↦ L 0 (basisT 0 0) (basisT 0 2) (basisT 0 2) (basisT 0 0)) h
  dsimp only [basisT, basisVec] at h0
  rw [loweredCurvature_fourParamConnection_f4f5Witness_0220 s₁ s₂ s₃ s₄,
    loweredCurvature_cov_f4f5Witness_0220] at h0; norm_num at h0

/-- On `f4f5Witness`, the lowered curvature tensor of every `4`-parameter almost `φ`-connection is
non-zero (`R'(e₀, e₂, e₂, e₀) = -1 ≠ 0`). -/
theorem loweredCurvature_fourParamConnection_f4f5Witness_ne_zero (s₁ s₂ s₃ s₄ : ℝ) :
    loweredCurvature f4f5Witness (fourParamConnection f4f5Witness s₁ s₂ s₃ s₄) ≠ 0 := by
  intro h
  have h0 := congrArg (fun L ↦ L 0 (basisT 0 0) (basisT 0 2) (basisT 0 2) (basisT 0 0)) h
  dsimp only [basisT, basisVec] at h0
  rw [loweredCurvature_fourParamConnection_f4f5Witness_0220 s₁ s₂ s₃ s₄] at h0; norm_num at h0

end CurvatureWitness

end Papers.arxiv_1104_5342
