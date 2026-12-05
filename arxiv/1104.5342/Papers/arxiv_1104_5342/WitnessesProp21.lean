module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5342.YanoConnection
public import Papers.arxiv_1104_5342.NaturalConnections

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Explicit Witness Manifolds and Counterexamples for Section 2

Explicit almost contact B-metric manifolds witnessing the nondegeneracy hypotheses and
counterexamples to the unconditional claims in Section 1 and Section 2 of Marta Teofilova's paper
(`arXiv:1104.5342v1`):
- Cosymplectic counterexamples on `semidirectBMetric3 0` (`ℝ³`).
- Witness 1 (`sl2BMetric3` on `ℝ³`): satisfies `Ñ = 0` while failing `IsInGMGClassSet {2, 6}`.
- Witness 2 (`prop21Witness` on `ℝ³`): witnesses Proposition 2.1(i) and (ii) nondegeneracy.
- Witness 3 (`torsionWitness` on `ℝ⁵`): witnesses `T = 0` nondegeneracy and nontrivial Yano
  connection (`yanoDeformation ≠ 0`).

## Main declarations

In `Papers.«arxiv-1104.5342»`:
- `isNormal_and_isClosedEta_semidirectBMetric3_zero`,
  `isAlmostContactConnection_tenParamConnection_semidirectBMetric3_zero`,
  `isNaturalConnection_tenParamConnection_semidirectBMetric3_zero`,
  `isTorsionFree_fourParamConnection_semidirectBMetric3_zero`, `not_prop21_i_iff`,
  `not_prop21_ii_iff`, `not_f3_f7_natural_iff`, `not_torsionFree_fourParam_iff`.
- `sl2BMetric3`, `isAssociatedNijenhuisZero_sl2BMetric3`, `not_isInGMGClassSet_f3_f7_sl2BMetric3`,
  `not_isAssociatedNijenhuisZero_iff_f3_f7`.
- `prop21Witness`, `isAlmostContactConnection_tenParamConnection_iff_prop21Witness`,
  `isNaturalConnection_tenParamConnection_iff_prop21Witness`.
- `torsionWitness`, `isNormal_and_isClosedEta_torsionWitness`, `torsionIndep_torsionWitness`,
  `isTorsionFree_fourParamConnection_iff_torsionWitness`,
  `isAlmostPhiConnection_yanoConnection_torsionWitness`,
  `isTorsionFree_yanoConnection_torsionWitness`, `yanoDeformation_torsionWitness_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 1 (`main.tex:195–196`),
  Proposition 2.1 (`main.tex:350–363`), remarks (`main.tex:403–407`, `425–427`), Theorem 2.3.
-/

public section

open TauCeti TauCeti.Manifold Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

/-! ### 1. Shared Model-Space Smoothness and Koszul Helpers -/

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
    basisVec i j = if i = j then (1 : ℝ) else 0 := by
  simp [basisVec, PiLp.single_apply, eq_comm]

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

private lemma mlieBracket_const_tc {d : ℕ} (a b x : EuclideanSpace ℝ (Fin d)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y ↦ (tc y).symm a) (fun y ↦ (tc y).symm b) x = 0 :=
  mlieBracket_const_model_space a b x

private lemma contMDiff_endo_modelSpace {d : ℕ}
    (A : ∀ x : EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)
    (hA : ∀ {X : Π x : EuclideanSpace ℝ (Fin d),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x},
      CMDiff ∞ (T% X) → ContDiff ℝ ∞ (fun x ↦ tc x (A x (X x)))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (E := fun y : EuclideanSpace ℝ (Fin d) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) x (A x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX ↦
    contMDiff_vectorSpace_iff_contDiff.2 (hA (X := X) hX)

private lemma contMDiff_bilin_modelSpace {d : ℕ}
    (g : ∀ x : EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ] ℝ)
    (hg : ∀ {X Y : Π x : EuclideanSpace ℝ (Fin d),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x},
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ContDiff ℝ ∞ (fun x ↦ g x (X x) (Y x))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (E := fun y : EuclideanSpace ℝ (Fin d) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y →L[ℝ] ℝ) x (g x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Y hY x ↦ ?_
  exact (contMDiffAt_totalSpace_iff.2
    ⟨contMDiffAt_id, (hg (X := X) (Y := Y) hX hY).contMDiff.contMDiffAt⟩).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma two_metric_cov_modelSpace {d : ℕ}
    (S : AlmostContactBMetricStructure
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    {Y : Π y : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y}
    {x : EuclideanSpace ℝ (Fin d)} (hY : DifferentiableAt ℝ Y x)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    2 * S.metric x (S.cov Y x u) w =
      fderiv ℝ (fun y ↦ S.metric y (Y y) ((tc y).symm (tc x w))) x (tc x u) +
      fderiv ℝ (fun y ↦ S.metric y ((tc y).symm (tc x w)) ((tc y).symm (tc x u))) x
        (tc x (Y x)) -
      fderiv ℝ (fun y ↦ S.metric y ((tc y).symm (tc x u)) (Y y)) x (tc x w) +
      S.metric x ((tc x).symm (fderiv ℝ Y x (tc x u))) w +
      S.metric x ((tc x).symm (fderiv ℝ Y x (tc x w))) u := by
  let Cu : Π y : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun y ↦ (tc y).symm (tc x u)
  let Cw : Π y : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun y ↦ (tc y).symm (tc x w)
  have hCu : MDiffAt (T% Cu) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const (tc x u))
  have hCw : MDiffAt (T% Cw) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const (tc x w))
  have hY' : MDiffAt (T% Y) x := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hY
  have hk := S.isLeviCivitaConnection.two_apply_eq_koszul hCu hY' hCw
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hk
  have hbr1 : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Cu Y x =
      (tc x).symm (fderiv ℝ Y x (tc x u)) := mlieBracket_const_left_model_space (tc x u) Y x
  have hbr2 : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Cu Cw x = 0 :=
    mlieBracket_const_model_space (tc x u) (tc x w) x
  have hbr3 : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Y Cw x =
      -((tc x).symm (fderiv ℝ Y x (tc x w))) := mlieBracket_const_right_model_space Y (tc x w) x
  have hfd (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f x z = fderiv ℝ f x (tc x z) := by
    rw [mvfderiv_eq_fderiv]; rfl
  rw [hbr1, hbr2, hbr3, hfd, hfd, hfd] at hk
  simp only [Cu, Cw, map_zero, map_neg, zero_apply, neg_apply, sub_zero, sub_neg_eq_add] at hk
  exact hk

private lemma two_metric_cov_const_modelSpace {d : ℕ}
    (S : AlmostContactBMetricStructure
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x v₀ : EuclideanSpace ℝ (Fin d))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    2 * S.metric x (S.cov (fun y ↦ (tc y).symm v₀) x u) w =
      fderiv ℝ (fun y ↦ S.metric y ((tc y).symm v₀) ((tc y).symm (tc x w))) x (tc x u) +
      fderiv ℝ (fun y ↦ S.metric y ((tc y).symm (tc x w)) ((tc y).symm (tc x u))) x v₀ -
      fderiv ℝ (fun y ↦ S.metric y ((tc y).symm (tc x u)) ((tc y).symm v₀)) x (tc x w) := by
  let Y : Π y : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun y ↦ (tc y).symm v₀
  have hY : DifferentiableAt ℝ Y x := differentiableAt_const (c := v₀) (x := x)
  have h := two_metric_cov_modelSpace S hY u w
  have hfd : fderiv ℝ Y x = 0 := fderiv_const_apply v₀
  simpa only [Y, hfd, zero_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero,
    add_zero] using h

end Helpers

/-! ### 2. Cosymplectic Counterexamples via `semidirectBMetric3 0` -/

section CosymplecticCounterexamples

/-- `semidirectBMetric3 0` is cosymplectic, hence normal and has closed `η`. -/
theorem isNormal_and_isClosedEta_semidirectBMetric3_zero :
    IsNormal (semidirectBMetric3 0) ∧ IsClosedEta (semidirectBMetric3 0) :=
  (isNormal_and_isClosedEta_iff_isInGMGClassSet _).2
    (AlmostContactBMetricStructure.isInGMGClassSet_empty_semidirectBMetric3_zero.mono (by decide))

/-- On `semidirectBMetric3 0`, every `10`-parameter connection `tenParamConnection` is an almost
contact connection, refuting the unconditional `⇒` direction of Proposition 2.1(i). -/
theorem isAlmostContactConnection_tenParamConnection_semidirectBMetric3_zero
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    IsAlmostContactConnection (semidirectBMetric3 0)
      (tenParamConnection (semidirectBMetric3 0) t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) :=
  (isNaturalConnection_tenParamConnection_of_f3_f7 _
    (AlmostContactBMetricStructure.isInGMGClassSet_empty_semidirectBMetric3_zero.mono (by decide))
    t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀).isAlmostContactConnection

/-- On `semidirectBMetric3 0`, every `10`-parameter connection `tenParamConnection` is natural,
refuting the unconditional `⇒` directions of Proposition 2.1(ii) and `main.tex:403–407`. -/
theorem isNaturalConnection_tenParamConnection_semidirectBMetric3_zero
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    IsNaturalConnection (semidirectBMetric3 0)
      (tenParamConnection (semidirectBMetric3 0) t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) :=
  isNaturalConnection_tenParamConnection_of_f3_f7 _
    (AlmostContactBMetricStructure.isInGMGClassSet_empty_semidirectBMetric3_zero.mono (by decide))
    t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀

/-- On `semidirectBMetric3 0`, every `4`-parameter connection `fourParamConnection` is
torsion-free, refuting the unconditional `⇒` direction of `main.tex:425–427`. -/
theorem isTorsionFree_fourParamConnection_semidirectBMetric3_zero (s₁ s₂ s₃ s₄ : ℝ) :
    (fourParamConnection (semidirectBMetric3 0) s₁ s₂ s₃ s₄).IsTorsionFree := by
  have hcos := (AlmostContactBMetricStructure.isCosymplectic_iff (semidirectBMetric3 0)).1
    isCosymplectic_semidirectBMetric3_zero
  rw [CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
  ext x u v
  refine ((semidirectBMetric3 0).metric.nondegenerate x).1 _ fun w ↦ ?_
  change (semidirectBMetric3 0).metric x
    ((fourParamConnection (semidirectBMetric3 0) s₁ s₂ s₃ s₄).torsion x u v) w = 0
  rw [fourParamConnection_torsion_eq _ isNormal_and_isClosedEta_semidirectBMetric3_zero]
  simp [hcos]

/-- Refutation of the unconditional `⇒` direction of Proposition 2.1(i) (`main.tex:350–363`). -/
theorem not_prop21_i_iff :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [Nonempty M] (S : AlmostContactBMetricStructure I M), 1 ≤ S.halfDim →
      ∀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ,
        IsAlmostContactConnection S (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) ↔
          t₁ + t₂ - t₉ = 0 ∧ t₃ + t₄ - t₁₀ = 0 := by
  intro h
  have h0 := (h _ (by rw [halfDim_semidirectBMetric3]) 1 0 0 0 0 0 0 0 0 0).1
    (isAlmostContactConnection_tenParamConnection_semidirectBMetric3_zero 1 0 0 0 0 0 0 0 0 0)
  norm_num at h0

/-- Refutation of the unconditional `⇒` direction of Proposition 2.1(ii) (`main.tex:350–363`). -/
theorem not_prop21_ii_iff :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [Nonempty M] (S : AlmostContactBMetricStructure I M), 1 ≤ S.halfDim →
      ∀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ,
        IsNaturalConnection S (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) ↔
          t₁ + t₂ = 0 ∧ t₃ + t₄ = 0 ∧ t₅ + t₆ = 0 ∧ t₇ + t₈ = 0 ∧ t₉ = 0 ∧ t₁₀ = 0 := by
  intro h
  have h0 := (h _ (by rw [halfDim_semidirectBMetric3]) 1 0 0 0 0 0 0 0 0 0).1
    (isNaturalConnection_tenParamConnection_semidirectBMetric3_zero 1 0 0 0 0 0 0 0 0 0)
  norm_num at h0

/-- Refutation of the unconditional `⇒` direction of the `𝓕₃ ⊕ 𝓕₇` remark (`main.tex:403–407`). -/
theorem not_f3_f7_natural_iff :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [Nonempty M] (S : AlmostContactBMetricStructure I M),
      1 ≤ S.halfDim → S.IsInGMGClassSet {2, 6} →
      ∀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ,
        IsNaturalConnection S (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) ↔
          t₁ = -t₂ ∧ t₃ = -t₄ := by
  intro h
  have h37 : (semidirectBMetric3 0).IsInGMGClassSet {2, 6} :=
    AlmostContactBMetricStructure.isInGMGClassSet_empty_semidirectBMetric3_zero.mono (by decide)
  have h0 := (h _ (by rw [halfDim_semidirectBMetric3]) h37 1 0 0 0 0 0 0 0 0 0).1
    (isNaturalConnection_tenParamConnection_semidirectBMetric3_zero 1 0 0 0 0 0 0 0 0 0)
  norm_num at h0

/-- Refutation of the unconditional `⇒` direction of the torsion-free parameter remark
(`main.tex:425–427`). -/
theorem not_torsionFree_fourParam_iff :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [Nonempty M] (S : AlmostContactBMetricStructure I M),
      1 ≤ S.halfDim → IsNormal S ∧ IsClosedEta S →
      ∀ s₁ s₂ s₃ s₄ : ℝ,
        (fourParamConnection S s₁ s₂ s₃ s₄).IsTorsionFree ↔
          s₁ = 0 ∧ s₂ = 1 / 4 ∧ s₃ = -3 / 4 ∧ s₄ = 0 := by
  intro h
  have h0 := (h _ (by rw [halfDim_semidirectBMetric3])
      isNormal_and_isClosedEta_semidirectBMetric3_zero 0 0 0 0).1
    (isTorsionFree_fourParamConnection_semidirectBMetric3_zero 0 0 0 0)
  norm_num at h0

end CosymplecticCounterexamples

/-! ### 3. Witness 1 (`SL(2, ℝ)`): `Ñ = 0` Without Belonging to `𝓕₃ ⊕ 𝓕₇` -/

section WitnessSL2

private def sl2E0Vec (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sin (p 2) * Real.exp (p 1)) • basisVec 0 + Real.cos (p 2) • basisVec 1 +
    Real.sin (p 2) • basisVec 2

private def sl2E1Vec (_ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := basisVec 2

private def sl2E2Vec (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.cos (p 2) * Real.exp (p 1)) • basisVec 0 + (-Real.sin (p 2)) • basisVec 1 +
    Real.cos (p 2) • basisVec 2

private def sl2E0 (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p := (tc p).symm (sl2E0Vec p)

private def sl2E1 (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p := (tc p).symm (sl2E1Vec p)

private def sl2E2 (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p := (tc p).symm (sl2E2Vec p)

private def sl2A0 (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ] ℝ :=
  (Real.sin (p 2) * Real.exp (-p 1)) • coordT p 0 + Real.cos (p 2) • coordT p 1

private def sl2A1 (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ] ℝ :=
  coordT p 2 - Real.exp (-p 1) • coordT p 0

private def sl2Eta (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ] ℝ :=
  (Real.cos (p 2) * Real.exp (-p 1)) • coordT p 0 - Real.sin (p 2) • coordT p 1

private lemma sl2A0_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2A0 p u = Real.sin (p 2) * Real.exp (-p 1) * tc p u 0 + Real.cos (p 2) * tc p u 1 := by
  simp [sl2A0, coordT_apply, add_apply, smul_apply, smul_eq_mul, mul_assoc]

private lemma sl2A1_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2A1 p u = tc p u 2 - Real.exp (-p 1) * tc p u 0 := by
  simp [sl2A1, coordT_apply, sub_apply, smul_apply, smul_eq_mul]

private lemma sl2Eta_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2Eta p u = Real.cos (p 2) * Real.exp (-p 1) * tc p u 0 - Real.sin (p 2) * tc p u 1 := by
  simp [sl2Eta, coordT_apply, sub_apply, smul_apply, smul_eq_mul, mul_assoc]

private lemma sl2_frame_duals (p : EuclideanSpace ℝ (Fin 3)) :
    sl2A0 p (sl2E0 p) = 1 ∧ sl2A1 p (sl2E0 p) = 0 ∧ sl2Eta p (sl2E0 p) = 0 ∧
    sl2A0 p (sl2E1 p) = 0 ∧ sl2A1 p (sl2E1 p) = 1 ∧ sl2Eta p (sl2E1 p) = 0 ∧
    sl2A0 p (sl2E2 p) = 0 ∧ sl2A1 p (sl2E2 p) = 0 ∧ sl2Eta p (sl2E2 p) = 1 := by
  have hs := Real.sin_sq_add_cos_sq (p 2)
  have he : Real.exp (-p 1) * Real.exp (p 1) = 1 := by rw [← Real.exp_add]; simp
  simp only [sl2A0_apply, sl2A1_apply, sl2Eta_apply, sl2E0, sl2E1, sl2E2,
    ContinuousLinearEquiv.apply_symm_apply, sl2E0Vec, sl2E1Vec, sl2E2Vec, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, basisVec_apply, Fin.reduceEq, ite_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hs + Real.sin (p 2) ^ 2 * he
  · linear_combination -Real.sin (p 2) * he
  · linear_combination Real.cos (p 2) * Real.sin (p 2) * he
  · norm_num
  · norm_num
  · norm_num
  · linear_combination Real.sin (p 2) * Real.cos (p 2) * he
  · linear_combination -Real.cos (p 2) * he
  · linear_combination hs + Real.cos (p 2) ^ 2 * he

private lemma sl2_decomp (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    u = sl2A0 p u • sl2E0 p + sl2A1 p u • sl2E1 p + sl2Eta p u • sl2E2 p := by
  apply (tc p).injective
  have hs := Real.sin_sq_add_cos_sq (p 2)
  have he : Real.exp (-p 1) * Real.exp (p 1) = 1 := by rw [← Real.exp_add]; simp
  simp only [map_add, map_smul, sl2E0, sl2E1, sl2E2, ContinuousLinearEquiv.apply_symm_apply]
  ext i
  fin_cases i
  · suffices h0 : tc p u 0 =
        (Real.sin (p 2) * Real.exp (-p 1) * tc p u 0 + Real.cos (p 2) * tc p u 1) *
          (Real.sin (p 2) * Real.exp (p 1)) +
        (Real.cos (p 2) * Real.exp (-p 1) * tc p u 0 - Real.sin (p 2) * tc p u 1) *
          (Real.cos (p 2) * Real.exp (p 1)) by
      simpa [sl2A0_apply, sl2A1_apply, sl2Eta_apply, sl2E0Vec, sl2E1Vec, sl2E2Vec,
        basisVec_apply] using h0
    conv_lhs =>
      rw [← one_mul (tc p u 0), ← hs, ← mul_one (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2), ← he]
    ring
  · suffices h1 : tc p u 1 =
        (Real.sin (p 2) * Real.exp (-p 1) * tc p u 0 + Real.cos (p 2) * tc p u 1) *
          Real.cos (p 2) +
        (Real.cos (p 2) * Real.exp (-p 1) * tc p u 0 - Real.sin (p 2) * tc p u 1) *
          -Real.sin (p 2) by
      simpa [sl2A0_apply, sl2A1_apply, sl2Eta_apply, sl2E0Vec, sl2E1Vec, sl2E2Vec,
        basisVec_apply] using h1
    conv_lhs => rw [← one_mul (tc p u 1), ← hs]
    ring
  · suffices h2 : tc p u 2 =
        (Real.sin (p 2) * Real.exp (-p 1) * tc p u 0 + Real.cos (p 2) * tc p u 1) *
          Real.sin (p 2) +
        (tc p u 2 - Real.exp (-p 1) * tc p u 0) +
        (Real.cos (p 2) * Real.exp (-p 1) * tc p u 0 - Real.sin (p 2) * tc p u 1) *
          Real.cos (p 2) by
      simpa [sl2A0_apply, sl2A1_apply, sl2Eta_apply, sl2E0Vec, sl2E1Vec, sl2E2Vec,
        basisVec_apply] using h2
    have h2' : tc p u 2 = tc p u 2 + tc p u 0 * Real.exp (-p 1) *
        (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2 - 1) := by rw [hs, sub_self, mul_zero, add_zero]
    conv_lhs => rw [h2']
    ring

private def sl2Phi (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  (sl2A0 p).smulRight (sl2E1 p) - (sl2A1 p).smulRight (sl2E0 p)

private lemma sl2Phi_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2Phi p u = sl2A0 p u • sl2E1 p - sl2A1 p u • sl2E0 p := rfl

private def sl2Pointwise (p : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.AlmostContactStructure (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) where
  φ := (sl2Phi p).toLinearMap
  ξ := sl2E2 p
  η := (sl2Eta p).toLinearMap
  η_ξ := (sl2_frame_duals p).2.2.2.2.2.2.2.2
  φ_apply_φ u := by
    obtain ⟨a₀0, a₁0, η0, a₀1, a₁1, η1, _, _, η2⟩ := sl2_frame_duals p
    change sl2Phi p (sl2Phi p u) = -u + sl2Eta p u • sl2E2 p
    have h1 : sl2A0 p (sl2Phi p u) = -sl2A1 p u := by
      rw [sl2Phi_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, a₀1, a₀0]; ring
    have h2 : sl2A1 p (sl2Phi p u) = sl2A0 p u := by
      rw [sl2Phi_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, a₁1, a₁0]; ring
    rw [sl2Phi_apply, h1, h2]; conv_rhs => rw [sl2_decomp p u]
    simp only [map_add, map_smul, smul_eq_mul, η0, η1, η2]; module

private def sl2MetricAt (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ] ℝ :=
  (sl2A0 p).smulRight (sl2A0 p) - (sl2A1 p).smulRight (sl2A1 p) +
    (sl2Eta p).smulRight (sl2Eta p)

private lemma sl2MetricAt_apply (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2MetricAt p u v = sl2A0 p u * sl2A0 p v - sl2A1 p u * sl2A1 p v +
      sl2Eta p u * sl2Eta p v := rfl

private lemma sl2MetricAt_coord (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2MetricAt p u v =
      Real.exp (-p 1) * (tc p u 0 * tc p v 2 + tc p u 2 * tc p v 0) +
        tc p u 1 * tc p v 1 - tc p u 2 * tc p v 2 := by
  have hs := Real.sin_sq_add_cos_sq (p 2)
  rw [sl2MetricAt_apply, sl2A0_apply, sl2A0_apply, sl2A1_apply, sl2A1_apply,
    sl2Eta_apply, sl2Eta_apply]
  linear_combination (Real.exp (-p 1) ^ 2 * (tc p u 0 * tc p v 0) + tc p u 1 * tc p v 1) * hs

private lemma contDiff_sl2E0Vec : ContDiff ℝ ∞ sl2E0Vec := by
  have h1 := contDiff_coord_id (d := 3) 1; have h2 := contDiff_coord_id (d := 3) 2
  exact (((h2.sin.mul h1.exp).smul contDiff_const).add (h2.cos.smul contDiff_const)).add
    (h2.sin.smul contDiff_const)

private lemma contDiff_sl2E2Vec : ContDiff ℝ ∞ sl2E2Vec := by
  have h1 := contDiff_coord_id (d := 3) 1; have h2 := contDiff_coord_id (d := 3) 2
  exact (((h2.cos.mul h1.exp).smul contDiff_const).add (h2.sin.neg.smul contDiff_const)).add
    (h2.cos.smul contDiff_const)

private lemma contDiff_sl2A_apply
    {X : Π p : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p}
    (hX : CMDiff ∞ (T% X)) :
    ContDiff ℝ ∞ (fun p ↦ sl2A0 p (X p)) ∧ ContDiff ℝ ∞ (fun p ↦ sl2A1 p (X p)) ∧
      ContDiff ℝ ∞ (fun p ↦ sl2Eta p (X p)) := by
  have h1 := contDiff_coord_id (d := 3) 1; have h2 := contDiff_coord_id (d := 3) 2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sl2A0_apply] using
      ((h2.sin.mul h1.neg.exp).mul (contDiff_coordT hX 0)).add (h2.cos.mul (contDiff_coordT hX 1))
  · simpa only [sl2A1_apply] using
      (contDiff_coordT hX 2).sub (h1.neg.exp.mul (contDiff_coordT hX 0))
  · simpa only [sl2Eta_apply] using
      ((h2.cos.mul h1.neg.exp).mul (contDiff_coordT hX 0)).sub (h2.sin.mul (contDiff_coordT hX 1))

/-- Witness 1 (`SL(2, ℝ)` on `ℝ³`): satisfies `Ñ = 0` while failing `S ∈ 𝓕₃ ⊕ 𝓕₇`, refuting
`main.tex:195–196`. -/
def sl2BMetric3 :
    AlmostContactBMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toAlmostContact := sl2Pointwise
  metric :=
    { toContMDiffSection :=
        ⟨sl2MetricAt, contMDiff_bilin_modelSpace sl2MetricAt fun {X Y} hX hY ↦ by
          have ⟨ha0X, ha1X, hηX⟩ := contDiff_sl2A_apply hX
          have ⟨ha0Y, ha1Y, hηY⟩ := contDiff_sl2A_apply hY
          exact ((ha0X.mul ha0Y).sub (ha1X.mul ha1Y)).add (hηX.mul hηY)⟩
      symm p := ⟨fun u v ↦ by
        change sl2MetricAt p u v = sl2MetricAt p v u
        rw [sl2MetricAt_apply, sl2MetricAt_apply]; ring⟩
      nondegenerate p := by
        have hker : ∀ u, (∀ v, sl2MetricAt p u v = 0) → u = 0 := by
          intro u hu
          obtain ⟨a₀0, a₁0, η0, a₀1, a₁1, η1, a₀2, a₁2, η2⟩ := sl2_frame_duals p
          have h0 : sl2A0 p u = 0 := by
            simpa only [sl2MetricAt_apply, a₀0, a₁0, η0, mul_one, mul_zero, sub_zero, add_zero]
              using hu (sl2E0 p)
          have h1 : sl2A1 p u = 0 := by
            simpa only [sl2MetricAt_apply, a₀1, a₁1, η1, mul_zero, mul_one, zero_sub, add_zero,
              neg_eq_zero] using hu (sl2E1 p)
          have h2 : sl2Eta p u = 0 := by
            simpa only [sl2MetricAt_apply, a₀2, a₁2, η2, mul_zero, sub_self, zero_add, mul_one]
              using hu (sl2E2 p)
          rw [sl2_decomp p u, h0, h1, h2]; simp
        refine ⟨fun u hu ↦ hker u fun v ↦ hu v, fun v hv ↦ hker v fun u ↦ ?_⟩
        rw [sl2MetricAt_apply, mul_comm (sl2A0 p v), mul_comm (sl2A1 p v), mul_comm (sl2Eta p v)]
        exact hv u }
  contMDiff_ξ := contMDiff_vectorSpace_iff_contDiff.2 contDiff_sl2E2Vec
  contMDiff_φ := contMDiff_endo_modelSpace
    (fun p ↦ (sl2Pointwise p).φ.toContinuousLinearMap) fun {X} hX ↦ by
      have ⟨ha0, ha1, _⟩ := contDiff_sl2A_apply hX
      exact (ha0.smul contDiff_const).sub (ha1.smul contDiff_sl2E0Vec)
  metric_φ_φ p u v := by
    obtain ⟨a₀0, a₁0, η0, a₀1, a₁1, η1, _, _, _⟩ := sl2_frame_duals p
    change sl2MetricAt p (sl2Phi p u) (sl2Phi p v) = -sl2MetricAt p u v + sl2Eta p u * sl2Eta p v
    have h0 (w) : sl2A0 p (sl2Phi p w) = -sl2A1 p w := by simp [sl2Phi_apply, a₀1, a₀0]
    have h1 (w) : sl2A1 p (sl2Phi p w) = sl2A0 p w := by simp [sl2Phi_apply, a₁1, a₁0]
    have h2 (w) : sl2Eta p (sl2Phi p w) = 0 := by simp [sl2Phi_apply, η1, η0]
    rw [sl2MetricAt_apply, h0 u, h0 v, h1 u, h1 v, h2 u, h2 v, sl2MetricAt_apply]; ring

@[simp]
theorem sl2BMetric3_halfDim : sl2BMetric3.halfDim = 1 := by
  rw [AlmostContactBMetricStructure.halfDim_def, finrank_euclideanSpace]; norm_num

@[simp]
theorem sl2BMetric3_metric_apply (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2BMetric3.metric p u v =
      Real.exp (-p 1) *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 0 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v 2 +
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 2 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v 0) +
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 1 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v 1 -
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 2 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v 2 :=
  sl2MetricAt_coord p u v

@[simp]
theorem sl2BMetric3_η_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2BMetric3.η p u =
      Real.cos (p 2) * Real.exp (-p 1) *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 0 -
        Real.sin (p 2) * tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 1 :=
  sl2Eta_apply p u

private lemma sl2_ξ_apply_aux (p : EuclideanSpace ℝ (Fin 3)) :
    tc p (sl2BMetric3.ξ p) =
      (Real.cos (p 2) * Real.exp (p 1)) • EuclideanSpace.single 0 1 +
        (-Real.sin (p 2)) • EuclideanSpace.single 1 1 +
        Real.cos (p 2) • EuclideanSpace.single 2 1 := rfl

@[simp]
theorem sl2BMetric3_ξ_apply (p : EuclideanSpace ℝ (Fin 3)) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p (sl2BMetric3.ξ p) =
      (Real.cos (p 2) * Real.exp (p 1)) • EuclideanSpace.single 0 1 +
        (-Real.sin (p 2)) • EuclideanSpace.single 1 1 +
        Real.cos (p 2) • EuclideanSpace.single 2 1 := sl2_ξ_apply_aux p

private lemma sl2_frame_fderiv (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt sl2E0Vec
      ((Real.sin (p 2) * Real.exp (p 1)) • (coordCLM 1).smulRight (basisVec 0) +
        (Real.cos (p 2) * Real.exp (p 1)) • (coordCLM 2).smulRight (basisVec 0) +
        (-Real.sin (p 2)) • (coordCLM 2).smulRight (basisVec 1) +
        Real.cos (p 2) • (coordCLM 2).smulRight (basisVec 2)) p ∧
    HasFDerivAt sl2E2Vec
      ((Real.cos (p 2) * Real.exp (p 1)) • (coordCLM 1).smulRight (basisVec 0) +
        (-Real.sin (p 2) * Real.exp (p 1)) • (coordCLM 2).smulRight (basisVec 0) +
        (-Real.cos (p 2)) • (coordCLM 2).smulRight (basisVec 1) +
        (-Real.sin (p 2)) • (coordCLM 2).smulRight (basisVec 2)) p := by
  have h1 := (coordCLM (d := 3) 1).hasFDerivAt (x := p)
  have h2 := (coordCLM (d := 3) 2).hasFDerivAt (x := p)
  refine ⟨?_, ?_⟩
  · refine (((h2.sin.mul h1.exp).smul_const (basisVec 0)).add
      (h2.cos.smul_const (basisVec 1))).add (h2.sin.smul_const (basisVec 2)) |>.congr_fderiv ?_
    ext v i; fin_cases i <;> simp [coordCLM, basisVec_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  · refine (((h2.cos.mul h1.exp).smul_const (basisVec 0)).add
      (h2.sin.neg.smul_const (basisVec 1))).add (h2.cos.smul_const (basisVec 2)) |>.congr_fderiv ?_
    ext v i; fin_cases i <;> simp [coordCLM, basisVec_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

private lemma sl2_brackets (p : EuclideanSpace ℝ (Fin 3)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) sl2E0 sl2E1 p = -sl2E2 p ∧
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) sl2E0 sl2E2 p = -sl2E1 p ∧
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) sl2E1 sl2E2 p = -sl2E0 p := by
  have ⟨hd0, hd2⟩ := sl2_frame_fderiv p
  refine ⟨?_, ?_, ?_⟩
  · change mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) sl2E0 (fun _ ↦ basisVec 2) p = -sl2E2 p
    rw [VectorField.mlieBracket_const_right_model_space]; apply (tc p).injective
    change -(fderiv ℝ sl2E0Vec p (basisVec 2)) = -sl2E2Vec p; rw [hd0.fderiv]
    ext i; fin_cases i <;> simp [sl2E2Vec, coordCLM, basisVec_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  · rw [VectorField.mlieBracket_eq_lieBracket]; apply (tc p).injective
    change fderiv ℝ sl2E2Vec p (sl2E0Vec p) - fderiv ℝ sl2E0Vec p (sl2E2Vec p) = -sl2E1Vec p
    rw [hd2.fderiv, hd0.fderiv]; have hs := Real.sin_sq_add_cos_sq (p 2)
    ext i; fin_cases i <;> simp [sl2E0Vec, sl2E1Vec, sl2E2Vec, coordCLM, basisVec_apply,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    · ring
    · ring
    · linear_combination -hs
  · change mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ ↦ basisVec 2) sl2E2 p = -sl2E0 p
    rw [VectorField.mlieBracket_const_left_model_space]; apply (tc p).injective
    change fderiv ℝ sl2E2Vec p (basisVec 2) = -sl2E0Vec p; rw [hd2.fderiv]
    ext i; fin_cases i <;> simp [sl2E0Vec, coordCLM, basisVec_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private def sl2Frame (i : Fin 3) :
    Π p : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  match i.1 with | 0 => sl2E0 | 1 => sl2E1 | _ => sl2E2

private def sl2Brk (i j k : Fin 3) : ℝ :=
  if i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2 then -1
  else if i.1 = 1 ∧ j.1 = 0 ∧ k.1 = 2 then 1
  else if i.1 = 0 ∧ j.1 = 2 ∧ k.1 = 1 then 1
  else if i.1 = 2 ∧ j.1 = 0 ∧ k.1 = 1 then -1
  else if i.1 = 1 ∧ j.1 = 2 ∧ k.1 = 0 then -1
  else if i.1 = 2 ∧ j.1 = 1 ∧ k.1 = 0 then 1 else 0

private def sl2FVal (i j k : Fin 3) : ℝ :=
  if (i.1 = 0 ∧ j.1 = 0 ∧ k.1 = 2) ∨ (i.1 = 0 ∧ j.1 = 2 ∧ k.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 1 ∧ k.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 2 ∧ k.1 = 1) then -(1 / 2 : ℝ)
  else if (i.1 = 2 ∧ j.1 = 0 ∧ k.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1 ∧ k.1 = 1) then 1 else 0

private lemma sl2Frame_mdiff (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    MDiffAt (T% (sl2Frame i)) p := by
  fin_cases i
  · exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_sl2E0Vec |>.mdifferentiable
      (by simp) p
  · exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const |>.mdifferentiable
      (by simp) p
  · exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_sl2E2Vec |>.mdifferentiable
      (by simp) p

private lemma sl2Frame_metric (i j : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    sl2BMetric3.metric p (sl2Frame i p) (sl2Frame j p) =
      if i = j then (if i = 1 then (-1 : ℝ) else 1) else 0 := by
  obtain ⟨a₀0, a₁0, η0, a₀1, a₁1, η1, a₀2, a₁2, η2⟩ := sl2_frame_duals p
  change sl2MetricAt p (sl2Frame i p) (sl2Frame j p) = _
  fin_cases i <;> fin_cases j <;>
    simp [sl2Frame, sl2MetricAt_apply, a₀0, a₁0, η0, a₀1, a₁1, η1, a₀2, a₁2, η2]

private lemma sl2Frame_metric_bracket (i j k : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    sl2BMetric3.metric p
        (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (sl2Frame i) (sl2Frame j) p)
        (sl2Frame k p) = sl2Brk i j k := by
  obtain ⟨h01, h02, h12⟩ := sl2_brackets p
  have hF0 : sl2Frame ⟨0, by decide⟩ = sl2E0 := rfl
  have hF1 : sl2Frame ⟨1, by decide⟩ = sl2E1 := rfl
  have hF2 : sl2Frame ⟨2, by decide⟩ = sl2E2 := rfl
  fin_cases i <;> fin_cases j
  · rw [hF0, mlieBracket_self]; simp [sl2Brk]
  · rw [hF0, hF1, h01, map_neg, neg_apply]; change -sl2BMetric3.metric p (sl2Frame 2 p) _ = _
    rw [sl2Frame_metric]; fin_cases k <;> simp [sl2Brk]
  · rw [hF0, hF2, h02, map_neg, neg_apply]; change -sl2BMetric3.metric p (sl2Frame 1 p) _ = _
    rw [sl2Frame_metric]; fin_cases k <;> simp [sl2Brk]
  · rw [hF1, hF0, mlieBracket_swap_apply, h01, neg_neg]
    change sl2BMetric3.metric p (sl2Frame 2 p) _ = _
    rw [sl2Frame_metric]; fin_cases k <;> simp [sl2Brk]
  · rw [hF1, mlieBracket_self]; simp [sl2Brk]
  · rw [hF1, hF2, h12, map_neg, neg_apply]; change -sl2BMetric3.metric p (sl2Frame 0 p) _ = _
    rw [sl2Frame_metric]; fin_cases k <;> simp [sl2Brk]
  · rw [hF2, hF0, mlieBracket_swap_apply, h02, neg_neg]
    change sl2BMetric3.metric p (sl2Frame 1 p) _ = _
    rw [sl2Frame_metric]; fin_cases k <;> simp [sl2Brk]
  · rw [hF2, hF1, mlieBracket_swap_apply, h12, neg_neg]
    change sl2BMetric3.metric p (sl2Frame 0 p) _ = _
    rw [sl2Frame_metric]; fin_cases k <;> simp [sl2Brk]
  · rw [hF2, mlieBracket_self]; simp [sl2Brk]

private lemma sl2_metric_cov (i j k : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    sl2BMetric3.metric p (sl2BMetric3.cov (sl2Frame j) p (sl2Frame i p)) (sl2Frame k p) =
      (1 / 2 : ℝ) * (sl2Brk i j k - sl2Brk i k j - sl2Brk j k i) := by
  have hk := sl2BMetric3.isLeviCivitaConnection.two_apply_eq_koszul
    (sl2Frame_mdiff i p) (sl2Frame_mdiff j p) (sl2Frame_mdiff k p)
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hk
  have hc (a b : Fin 3) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y ↦ sl2BMetric3.metric y (sl2Frame a y) (sl2Frame b y)) p = 0 := by
    rw [show (fun y ↦ sl2BMetric3.metric y (sl2Frame a y) (sl2Frame b y)) =
        fun _ ↦ if a = b then (if a = 1 then (-1 : ℝ) else 1) else 0 from
      funext fun y ↦ sl2Frame_metric a b y]
    rw [mvfderiv_const]
  rw [hc j k, hc k i, hc i j] at hk
  simp only [zero_apply, add_zero, sub_zero, zero_add, sl2Frame_metric_bracket] at hk
  linarith

private lemma sl2_tensorF_frame (i j k : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    sl2BMetric3.tensorF p (sl2Frame i p) (sl2Frame j p) (sl2Frame k p) = sl2FVal i j k := by
  have hφ0 : (fun y ↦ sl2BMetric3.φ y (sl2Frame 0 y)) = sl2Frame 1 := funext fun y ↦ by
    obtain ⟨b0, b1, _⟩ := sl2_frame_duals y
    change sl2Phi y (sl2E0 y) = sl2E1 y; rw [sl2Phi_apply, b0, b1]; simp
  have hφ1 : (fun y ↦ sl2BMetric3.φ y (sl2Frame 1 y)) = -sl2Frame 0 := funext fun y ↦ by
    obtain ⟨_, _, _, b0, b1, _⟩ := sl2_frame_duals y
    change sl2Phi y (sl2E1 y) = -sl2E0 y; rw [sl2Phi_apply, b0, b1]; simp
  have hφ2 : (fun y ↦ sl2BMetric3.φ y (sl2Frame 2 y)) = 0 := funext fun y ↦ sl2BMetric3.φ_ξ y
  have hkφ0 : sl2BMetric3.φ p (sl2Frame 0 p) = sl2Frame 1 p := congrFun hφ0 p
  have hkφ1 : sl2BMetric3.φ p (sl2Frame 1 p) = -sl2Frame 0 p := congrFun hφ1 p
  have hkφ2 : sl2BMetric3.φ p (sl2Frame 2 p) = 0 := sl2BMetric3.φ_ξ p
  fin_cases j <;> (first
    | rw [show sl2Frame ⟨0, by decide⟩ = sl2Frame 0 from rfl,
        sl2BMetric3.tensorF_apply (sl2Frame_mdiff 0 p), hφ0, map_sub, sub_apply,
        sl2BMetric3.metric_φ_apply]
    | rw [show sl2Frame ⟨1, by decide⟩ = sl2Frame 1 from rfl,
        sl2BMetric3.tensorF_apply (sl2Frame_mdiff 1 p), hφ1,
        sl2BMetric3.cov.isCovariantDerivativeOnUniv.neg (sl2Frame_mdiff 0 p),
        neg_apply, map_sub, sub_apply, map_neg, neg_apply, sl2BMetric3.metric_φ_apply]
    | rw [show sl2Frame ⟨2, by decide⟩ = sl2Frame 2 from rfl,
        sl2BMetric3.tensorF_apply (sl2Frame_mdiff 2 p), hφ2, sl2BMetric3.cov.zero, Pi.zero_apply,
        zero_apply, map_sub, sub_apply, map_zero, zero_apply, sl2BMetric3.metric_φ_apply]) <;>
    fin_cases k <;> (first
      | rw [show sl2Frame ⟨0, by decide⟩ = sl2Frame 0 from rfl, hkφ0]
      | rw [show sl2Frame ⟨1, by decide⟩ = sl2Frame 1 from rfl, hkφ1, map_neg]
      | rw [show sl2Frame ⟨2, by decide⟩ = sl2Frame 2 from rfl, hkφ2, map_zero]) <;>
    (repeat rw [sl2_metric_cov]) <;> dsimp only <;> fin_cases i <;> norm_num [sl2FVal, sl2Brk]

private lemma sl2_tensorF_eq (p : EuclideanSpace ℝ (Fin 3))
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    sl2BMetric3.tensorF p u v w =
      -(1 / 2 : ℝ) * (sl2A0 p u * sl2A0 p v * sl2Eta p w +
          sl2A0 p u * sl2Eta p v * sl2A0 p w + sl2A1 p u * sl2A1 p v * sl2Eta p w +
          sl2A1 p u * sl2Eta p v * sl2A1 p w) +
        sl2Eta p u * (sl2A0 p v * sl2A0 p w + sl2A1 p v * sl2A1 p w) := by
  have hE : sl2E0 p = sl2Frame 0 p ∧ sl2E1 p = sl2Frame 1 p ∧ sl2E2 p = sl2Frame 2 p :=
    ⟨rfl, rfl, rfl⟩
  conv_lhs => rw [sl2_decomp p u, sl2_decomp p v, sl2_decomp p w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hE,
    sl2_tensorF_frame, sl2FVal, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

/-- `sl2BMetric3` satisfies `Ñ = 0` everywhere (`IsAssociatedNijenhuisZero`). -/
theorem isAssociatedNijenhuisZero_sl2BMetric3 : IsAssociatedNijenhuisZero sl2BMetric3 := by
  rw [isAssociatedNijenhuisZero_iff]
  intro p u v w
  obtain ⟨a₀0, a₁0, _, a₀1, a₁1, _, a₀2, a₁2, _⟩ := sl2_frame_duals p
  have hφ_a0 (z) : sl2A0 p (sl2BMetric3.φ p z) = -sl2A1 p z := by
    change sl2A0 p (sl2Phi p z) = _
    rw [sl2Phi_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, a₀1, a₀0]; ring
  have hφ_a1 (z) : sl2A1 p (sl2BMetric3.φ p z) = sl2A0 p z := by
    change sl2A1 p (sl2Phi p z) = _
    rw [sl2Phi_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, a₁1, a₁0]; ring
  have hξ : sl2BMetric3.ξ p = sl2E2 p := rfl
  simp only [associatedNijenhuis03_apply, sl2_tensorF_eq, hφ_a0, hφ_a1, sl2BMetric3.η_φ,
    show ∀ z, sl2Eta p z = sl2BMetric3.η p z from fun _ ↦ rfl, hξ, a₀2, a₁2]
  ring

/-- `sl2BMetric3` does NOT belong to `𝓕₃ ⊕ 𝓕₇` (`F(ξ, E₀, E₀) = 1 ≠ 0`). -/
theorem not_isInGMGClassSet_f3_f7_sl2BMetric3 : ¬ sl2BMetric3.IsInGMGClassSet {2, 6} := by
  intro h
  have hξ := ((isAssociatedNijenhuisZero_and_tensorF_ξ_iff_isInGMGClassSet sl2BMetric3).2 h).2
    0 (sl2E0 0) (sl2E0 0)
  obtain ⟨a₀0, a₁0, η0, _, _, _, a₀2, a₁2, η2⟩ := sl2_frame_duals 0
  rw [show sl2BMetric3.ξ 0 = sl2E2 0 from rfl, sl2_tensorF_eq, a₀0, a₁0, η0, a₀2, a₁2, η2] at hξ
  norm_num at hξ

/-- Refutation of `Ñ = 0 ↔ S ∈ 𝓕₃ ⊕ 𝓕₇` (`main.tex:195–196`). -/
theorem not_isAssociatedNijenhuisZero_iff_f3_f7 :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [Nonempty M] (S : AlmostContactBMetricStructure I M), 1 ≤ S.halfDim →
      (IsAssociatedNijenhuisZero S ↔ S.IsInGMGClassSet {2, 6}) := by
  intro h
  have hdim : 1 ≤ sl2BMetric3.halfDim := by rw [sl2BMetric3_halfDim]
  exact not_isInGMGClassSet_f3_f7_sl2BMetric3
    ((h sl2BMetric3 hdim).1 isAssociatedNijenhuisZero_sl2BMetric3)

end WitnessSL2

/-! ### 4. Witness 2: Nondegeneracy of Proposition 2.1(i) and (ii) -/

section WitnessProp21

private def prop21PhiCLM (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  (-(coordT p 1)).smulRight (basisT p 0) + (coordT p 0).smulRight (basisT p 1) +
    (p 2 • coordT p 1).smulRight (basisT p 2)

private lemma prop21PhiCLM_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    tc p (prop21PhiCLM p u) =
      (-tc p u 1) • basisVec 0 + tc p u 0 • basisVec 1 + (p 2 * tc p u 1) • basisVec 2 := by
  simp [prop21PhiCLM, coordT_apply, basisT, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

private def prop21EtaCLM (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ] ℝ := coordT p 2 + p 2 • coordT p 0

private lemma prop21EtaCLM_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    prop21EtaCLM p u = tc p u 2 + p 2 * tc p u 0 := by
  simp [prop21EtaCLM, coordT_apply, add_apply, smul_apply, smul_eq_mul]

private def prop21MetricAt (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p →L[ℝ] ℝ :=
  Real.exp (2 * p 0 + 2 * p 2) •
      ((coordT p 0).smulRight (coordT p 0) - (coordT p 1).smulRight (coordT p 1)) +
    (prop21EtaCLM p).smulRight (prop21EtaCLM p)

private lemma prop21MetricAt_apply (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    prop21MetricAt p u v =
      Real.exp (2 * p 0 + 2 * p 2) * (tc p u 0 * tc p v 0 - tc p u 1 * tc p v 1) +
        (tc p u 2 + p 2 * tc p u 0) * (tc p v 2 + p 2 * tc p v 0) := by
  simp [prop21MetricAt, prop21EtaCLM_apply, coordT_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private def prop21Pointwise (p : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.AlmostContactStructure (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) where
  φ := (prop21PhiCLM p).toLinearMap
  ξ := basisT p 2
  η := (prop21EtaCLM p).toLinearMap
  η_ξ := by simp [prop21EtaCLM_apply, basisT, basisVec_apply]
  φ_apply_φ u := by
    apply (tc p).injective
    change tc p (prop21PhiCLM p (prop21PhiCLM p u)) = tc p (-u + prop21EtaCLM p u • basisT p 2)
    ext i; fin_cases i <;>
      simp [prop21PhiCLM_apply, prop21EtaCLM_apply, tc_basisT, basisVec_apply]

/-- Witness 2 (`prop21Witness` on `ℝ³`): satisfies `ω_0 ≠ 0` and 4-component horizontal `Ñ`
linear independence, making both Proposition 2.1(i) and (ii) exact `↔` equivalences. -/
def prop21Witness :
    AlmostContactBMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toAlmostContact := prop21Pointwise
  metric :=
    { toContMDiffSection :=
        ⟨prop21MetricAt, contMDiff_bilin_modelSpace prop21MetricAt fun {X Y} hX hY ↦ by
          have h0 := contDiff_coord_id (d := 3) 0; have h2 := contDiff_coord_id (d := 3) 2
          have he := (((contDiff_const (c := (2 : ℝ))).mul h0).add
            ((contDiff_const (c := (2 : ℝ))).mul h2)).exp
          have hηX := (contDiff_coordT hX 2).add (h2.mul (contDiff_coordT hX 0))
          have hηY := (contDiff_coordT hY 2).add (h2.mul (contDiff_coordT hY 0))
          have hq := ((contDiff_coordT hX 0).mul (contDiff_coordT hY 0)).sub
            ((contDiff_coordT hX 1).mul (contDiff_coordT hY 1))
          rw [show (fun p ↦ prop21MetricAt p (X p) (Y p)) = _ from
            funext fun p ↦ prop21MetricAt_apply p (X p) (Y p)]
          exact (he.mul hq).add (hηX.mul hηY)⟩
      symm p := ⟨fun u v ↦ by
        change prop21MetricAt p u v = prop21MetricAt p v u
        rw [prop21MetricAt_apply, prop21MetricAt_apply]; ring⟩
      nondegenerate p := by
        have hker : ∀ u, (∀ v, prop21MetricAt p u v = 0) → u = 0 := by
          intro u hu
          have hv2 : tc p u 2 + p 2 * tc p u 0 = 0 := by
            simpa [prop21MetricAt_apply, tc_basisT, basisVec_apply] using hu (basisT p 2)
          have hv1 : Real.exp (2 * p 0 + 2 * p 2) * (-tc p u 1) = 0 := by
            simpa [prop21MetricAt_apply, tc_basisT, basisVec_apply] using hu (basisT p 1)
          have hu1 : tc p u 1 = 0 :=
            neg_eq_zero.mp ((mul_eq_zero.mp hv1).resolve_left (Real.exp_ne_zero _))
          have hu0 : tc p u 0 = 0 := by
            have := hu (basisT p 0 + (-p 2) • basisT p 2)
            simpa [prop21MetricAt_apply, tc_basisT, basisVec_apply] using this
          have hu2 : tc p u 2 = 0 := by rw [hu0, mul_zero, add_zero] at hv2; exact hv2
          apply (tc p).injective; ext i; fin_cases i <;> simp [hu0, hu1, hu2]
        refine ⟨fun u hu ↦ hker u fun v ↦ hu v, fun v hv ↦ hker v fun u ↦ ?_⟩
        rw [show prop21MetricAt p v u = prop21MetricAt p u v from by
          simp only [prop21MetricAt_apply]; ring]
        exact hv u }
  contMDiff_ξ := contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  contMDiff_φ := contMDiff_endo_modelSpace
    (fun p ↦ (prop21Pointwise p).φ.toContinuousLinearMap) fun {X} hX ↦ by
      have h2 := contDiff_coord_id (d := 3) 2
      change ContDiff ℝ ∞ (fun p ↦ tc p (prop21PhiCLM p (X p)))
      rw [show (fun p ↦ tc p (prop21PhiCLM p (X p))) = _ from
        funext fun p ↦ prop21PhiCLM_apply p (X p)]
      exact (((contDiff_coordT hX 1).neg.smul contDiff_const).add
        ((contDiff_coordT hX 0).smul contDiff_const)).add
        ((h2.mul (contDiff_coordT hX 1)).smul contDiff_const)
  metric_φ_φ p u v := by
    change prop21MetricAt p (prop21PhiCLM p u) (prop21PhiCLM p v) =
      -prop21MetricAt p u v + prop21EtaCLM p u * prop21EtaCLM p v
    simp only [prop21MetricAt_apply, prop21PhiCLM_apply, prop21EtaCLM_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, basisVec_apply, Fin.reduceEq, ite_true, ite_false]
    ring

@[simp]
theorem prop21Witness_halfDim : prop21Witness.halfDim = 1 := by
  rw [AlmostContactBMetricStructure.halfDim_def, finrank_euclideanSpace]; norm_num

@[simp]
theorem prop21Witness_metric_apply (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    prop21Witness.metric p u v =
      Real.exp (2 * p 0 + 2 * p 2) *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 0 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v 0 -
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 1 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v 1) +
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 2 +
          p 2 * tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 0) *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v 2 +
            p 2 * tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v 0) :=
  prop21MetricAt_apply p u v

@[simp]
theorem prop21Witness_φ_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p (prop21Witness.φ p u) =
      (-tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 1) • EuclideanSpace.single 0 1 +
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 0) • EuclideanSpace.single 1 1 +
        (p 2 * tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 1) •
          EuclideanSpace.single 2 1 :=
  prop21PhiCLM_apply p u

private lemma prop21_ξ_apply_aux (p : EuclideanSpace ℝ (Fin 3)) :
    tc p (prop21Witness.ξ p) = EuclideanSpace.single 2 1 := rfl

@[simp]
theorem prop21Witness_ξ_apply (p : EuclideanSpace ℝ (Fin 3)) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p (prop21Witness.ξ p) =
      EuclideanSpace.single 2 1 := prop21_ξ_apply_aux p

@[simp]
theorem prop21Witness_η_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    prop21Witness.η p u =
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 2 +
        p 2 * tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 0 :=
  prop21EtaCLM_apply p u

private lemma prop21_fderiv_metric_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        prop21Witness.metric y ((tc y).symm a) ((tc y).symm b))
      ((2 * (a 0 * b 0 - a 1 * b 1)) • coordCLM 0 +
        (2 * (a 0 * b 0 - a 1 * b 1) + (a 0 * b 2 + a 2 * b 0)) • coordCLM 2) 0 := by
  have h0 := (coordCLM (d := 3) 0).hasFDerivAt (x := 0)
  have h2 := (coordCLM (d := 3) 2).hasFDerivAt (x := 0)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 0 + 2 * y 2)
      ((2 : ℝ) • coordCLM 0 + (2 : ℝ) • coordCLM 2) 0 :=
    ((h0.const_mul (2 : ℝ)).add (h2.const_mul (2 : ℝ))).congr_fderiv (by ext v; simp)
  have hex : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (2 * y 0 + 2 * y 2))
      ((2 : ℝ) • coordCLM 0 + (2 : ℝ) • coordCLM 2) 0 := by
    simpa [one_smul, PiLp.zero_apply] using hlin.exp
  have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ a 2 + y 2 * a 0)
      (a 0 • coordCLM 2) 0 :=
    ((hasFDerivAt_const (a 2) (0 : EuclideanSpace ℝ (Fin 3))).add
      (h2.mul_const (a 0))).congr_fderiv (by ext v; simp)
  have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ b 2 + y 2 * b 0)
      (b 0 • coordCLM 2) 0 :=
    ((hasFDerivAt_const (b 2) (0 : EuclideanSpace ℝ (Fin 3))).add
      (h2.mul_const (b 0))).congr_fderiv (by ext v; simp)
  refine (((hex.mul_const (a 0 * b 0 - a 1 * b 1)).add (ha.mul hb)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [prop21Witness_metric_apply]
  · ext h; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.zero_apply]; ring

private lemma prop21_tensorF_zero (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0) :
    prop21Witness.tensorF 0 u v w =
      2 * tc 0 u 1 * (tc 0 v 0 * tc 0 w 0 + tc 0 v 1 * tc 0 w 1) +
        tc 0 u 0 * (tc 0 v 1 * tc 0 w 2 + tc 0 v 2 * tc 0 w 1) +
        tc 0 u 1 * (tc 0 v 0 * tc 0 w 2 + tc 0 v 2 * tc 0 w 0) +
        tc 0 u 2 * (tc 0 v 1 * tc 0 w 2 + tc 0 v 2 * tc 0 w 1) := by
  let v' := tc 0 v; let w' := tc 0 w
  let Yφ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ prop21Witness.φ y ((tc y).symm v')
  have hYφ_fderiv : HasFDerivAt Yφ (v' 1 • (coordCLM 2).smulRight (basisVec 2)) 0 := by
    have h2 := (coordCLM (d := 3) 2).hasFDerivAt (x := 0)
    have htot := (hasFDerivAt_const ((-v' 1) • basisVec (d := 3) 0 + v' 0 • basisVec 1)
      (0 : EuclideanSpace ℝ (Fin 3))).add ((h2.mul_const (v' 1)).smul_const (basisVec 2))
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · change Yφ y = _
      have hy : tc y (Yφ y) = (-v' 1) • basisVec 0 + v' 0 • basisVec 1 +
          (y 2 * v' 1) • basisVec 2 := by
        simp [Yφ, prop21Witness_φ_apply, basisVec]
      exact hy
    · ext h i; fin_cases i <;>
        simp [coordCLM, basisVec_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          smul_eq_mul, mul_comm]
  have hgφ_eq (b y : EuclideanSpace ℝ (Fin 3)) :
      prop21Witness.metric y (Yφ y) ((tc y).symm b) =
        Real.exp (2 * y 0 + 2 * y 2) * (-v' 1 * b 0 - v' 0 * b 1) := by
    simp only [Yφ, prop21Witness_metric_apply, prop21Witness_φ_apply,
      ContinuousLinearEquiv.apply_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.reduceEq, ite_true, ite_false]; ring
  have hgφ_fderiv (b : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun y ↦ prop21Witness.metric y (Yφ y) ((tc y).symm b))
        ((2 * (-v' 1 * b 0 - v' 0 * b 1)) • (coordCLM 0 + coordCLM 2)) 0 := by
    have h0 := (coordCLM (d := 3) 0).hasFDerivAt (x := 0)
    have h2 := (coordCLM (d := 3) 2).hasFDerivAt (x := 0)
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 0 + 2 * y 2)
        ((2 : ℝ) • coordCLM 0 + (2 : ℝ) • coordCLM 2) 0 :=
      ((h0.const_mul (2 : ℝ)).add (h2.const_mul (2 : ℝ))).congr_fderiv (by ext v; simp)
    refine ((hlin.exp.mul_const (-v' 1 * b 0 - v' 0 * b 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ hgφ_eq b y)).congr_fderiv ?_
    ext h
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero, add_zero,
      Real.exp_zero]
    ring
  have hgφ_fderiv' (b : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun y ↦ prop21Witness.metric y ((tc y).symm b) (Yφ y))
        ((2 * (-v' 1 * b 0 - v' 0 * b 1)) • (coordCLM 0 + coordCLM 2)) 0 :=
    (hgφ_fderiv b).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ prop21Witness.metric.apply_comm y _ (Yφ y))
  have h1 := two_metric_cov_modelSpace prop21Witness hYφ_fderiv.differentiableAt u w
  have h2 := two_metric_cov_const_modelSpace prop21Witness 0 v' u (prop21Witness.φ 0 w)
  let Vconst : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (tc y).symm v'
  have hVconst : MDiffAt (T% Vconst) 0 :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v')
  have hF : prop21Witness.tensorF 0 u v w =
      prop21Witness.metric 0 (prop21Witness.cov Yφ 0 u) w -
        prop21Witness.metric 0 (prop21Witness.cov Vconst 0 u) (prop21Witness.φ 0 w) := by
    have hV0 : Vconst 0 = v := ContinuousLinearEquiv.symm_apply_apply _ v
    have hc := prop21Witness.covDerivPhi_apply hVconst u; rw [hV0] at hc
    rw [prop21Witness.tensorF_apply_eq, hc, map_sub, sub_apply, prop21Witness.metric_φ_apply]
  rw [hYφ_fderiv.fderiv, (hgφ_fderiv w').fderiv, (hgφ_fderiv' (tc 0 u)).fderiv,
    (prop21_fderiv_metric_zero w' (tc 0 u)).fderiv] at h1
  rw [(prop21_fderiv_metric_zero v' (tc 0 (prop21Witness.φ 0 w))).fderiv,
    (prop21_fderiv_metric_zero (tc 0 (prop21Witness.φ 0 w)) (tc 0 u)).fderiv,
    (prop21_fderiv_metric_zero (tc 0 u) v').fderiv] at h2
  have hY0 : Yφ 0 = prop21Witness.φ 0 v :=
    congrArg (prop21Witness.φ 0) (ContinuousLinearEquiv.symm_apply_apply (tc 0) v)
  rw [hY0] at h1
  simp only [Vconst, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    coordCLM, PiLp.proj_apply, prop21Witness_metric_apply, prop21Witness_φ_apply,
    ContinuousLinearEquiv.apply_symm_apply, PiLp.add_apply, PiLp.smul_apply, basisVec_apply,
    PiLp.zero_apply, PiLp.single_apply, Fin.reduceEq, ite_true, ite_false] at hF h1 h2
  norm_num at hF h1 h2; linarith

private lemma prop21_associatedNijenhuis_zero
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0) :
    associatedNijenhuis03 prop21Witness 0 u v w =
      (4 * (tc 0 u 0 * tc 0 v 0 - tc 0 u 1 * tc 0 v 1) - 2 * tc 0 u 2 * tc 0 v 2) * tc 0 w 0 +
        4 * (tc 0 u 0 * tc 0 v 1 + tc 0 u 1 * tc 0 v 0) * tc 0 w 1 +
        (4 * (tc 0 u 0 * tc 0 v 0 - tc 0 u 1 * tc 0 v 1) +
          tc 0 u 2 * tc 0 v 0 + tc 0 v 2 * tc 0 u 0) * tc 0 w 2 := by
  simp only [associatedNijenhuis03_apply, prop21_tensorF_zero, prop21Witness_φ_apply,
    prop21Witness_η_apply, prop21Witness_ξ_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, PiLp.zero_apply, Fin.reduceEq, ite_true, ite_false]
  ring

/-- On `prop21Witness`, `tenParamConnection` is an almost contact connection iff
`t₁ + t₂ - t₉ = 0` and `t₃ + t₄ - t₁₀ = 0` (exact `↔` for Proposition 2.1(i)). -/
theorem isAlmostContactConnection_tenParamConnection_iff_prop21Witness
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    IsAlmostContactConnection prop21Witness
        (tenParamConnection prop21Witness t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) ↔
      t₁ + t₂ - t₉ = 0 ∧ t₃ + t₄ - t₁₀ = 0 := by
  refine isAlmostContactConnection_tenParamConnection_iff_of_leeFormOmega_ne_zero
    prop21Witness t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ ⟨0, fun h ↦ ?_⟩
  have h1 := congrArg (fun α ↦ α (basisT 0 1)) h
  simp only [AlmostContactBMetricStructure.leeFormOmega_apply, prop21_tensorF_zero,
    prop21Witness_ξ_apply, tc_basisT, basisVec_apply, LinearMap.zero_apply,
    PiLp.single_apply, Fin.reduceEq, ite_true, ite_false] at h1
  norm_num at h1

/-- On `prop21Witness`, `tenParamConnection` is natural iff
`t₁ + t₂ = t₃ + t₄ = t₅ + t₆ = t₇ + t₈ = t₉ = t₁₀ = 0` (exact `↔` for Proposition 2.1(ii)). -/
theorem isNaturalConnection_tenParamConnection_iff_prop21Witness
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    IsNaturalConnection prop21Witness
        (tenParamConnection prop21Witness t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) ↔
      t₁ + t₂ = 0 ∧ t₃ + t₄ = 0 ∧ t₅ + t₆ = 0 ∧ t₇ + t₈ = 0 ∧ t₉ = 0 ∧ t₁₀ = 0 := by
  refine isNaturalConnection_tenParamConnection_iff_of_nondegenerate
    prop21Witness t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ ⟨0, fun h ↦ ?_⟩ ?_
  · have h1 := congrArg (fun α ↦ α (basisT 0 1)) h
    simp only [AlmostContactBMetricStructure.leeFormOmega_apply, prop21_tensorF_zero,
      prop21Witness_ξ_apply, tc_basisT, basisVec_apply, LinearMap.zero_apply,
      PiLp.single_apply, Fin.reduceEq, ite_true, ite_false] at h1
    norm_num at h1
  · intro c₁ c₂ c₃ c₄ h
    have hη0 : prop21Witness.η 0 (basisT 0 0) = 0 := by simp [tc_basisT, basisVec_apply]
    have hη1 : prop21Witness.η 0 (basisT 0 1) = 0 := by simp [tc_basisT, basisVec_apply]
    have eq1 := h 0 (basisT 0 0) (basisT 0 0) (basisT 0 0) hη0 hη0
    have eq2 := h 0 (basisT 0 1) (basisT 0 0) (basisT 0 0) hη0 hη0
    have eq3 := h 0 (basisT 0 2) (basisT 0 0) (basisT 0 0) hη0 hη0
    have eq4 := h 0 (basisT 0 2) (basisT 0 0) (basisT 0 1) hη0 hη1
    simp only [prop21_associatedNijenhuis_zero, prop21Witness_φ_apply, prop21Witness_η_apply,
      prop21Witness_ξ_apply, tc_basisT, basisVec_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply, PiLp.single_apply, Fin.reduceEq, ite_true, ite_false]
      at eq1 eq2 eq3 eq4
    norm_num at eq1 eq2 eq3 eq4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end WitnessProp21

/-! ### 5. Witness 3: Torsion Nondegeneracy and Yano Connection Non-Vacuity -/

section WitnessTorsion

private def torsionPhiCLM (p : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p :=
  (-(coordT p 1)).smulRight (basisT p 0) + (coordT p 0).smulRight (basisT p 1) +
    (-(coordT p 3)).smulRight (basisT p 2) + (coordT p 2).smulRight (basisT p 3)

private lemma torsionPhiCLM_apply (p : EuclideanSpace ℝ (Fin 5))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    tc p (torsionPhiCLM p u) =
      (-tc p u 1) • basisVec 0 + tc p u 0 • basisVec 1 +
        (-tc p u 3) • basisVec 2 + tc p u 2 • basisVec 3 := by
  simp [torsionPhiCLM, coordT_apply, basisT, add_apply, ContinuousLinearMap.smulRight_apply]

private def torsionMetricAt (p : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p →L[ℝ] ℝ :=
  (Real.exp (2 * p 4 + 2 * p 2) * Real.cos (2 * p 4 + 2 * p 3)) •
      ((coordT p 0).smulRight (coordT p 0) - (coordT p 1).smulRight (coordT p 1)) -
    (Real.exp (2 * p 4 + 2 * p 2) * Real.sin (2 * p 4 + 2 * p 3)) •
      ((coordT p 0).smulRight (coordT p 1) + (coordT p 1).smulRight (coordT p 0)) +
    (Real.exp (2 * p 4 + 2 * p 0) * Real.cos (2 * p 4)) •
      ((coordT p 2).smulRight (coordT p 2) - (coordT p 3).smulRight (coordT p 3)) -
    (Real.exp (2 * p 4 + 2 * p 0) * Real.sin (2 * p 4)) •
      ((coordT p 2).smulRight (coordT p 3) + (coordT p 3).smulRight (coordT p 2)) +
    (coordT p 4).smulRight (coordT p 4)

private lemma torsionMetricAt_apply (p : EuclideanSpace ℝ (Fin 5))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    torsionMetricAt p u v =
      Real.exp (2 * p 4 + 2 * p 2) * Real.cos (2 * p 4 + 2 * p 3) *
        (tc p u 0 * tc p v 0 - tc p u 1 * tc p v 1) -
      Real.exp (2 * p 4 + 2 * p 2) * Real.sin (2 * p 4 + 2 * p 3) *
        (tc p u 0 * tc p v 1 + tc p u 1 * tc p v 0) +
      Real.exp (2 * p 4 + 2 * p 0) * Real.cos (2 * p 4) *
        (tc p u 2 * tc p v 2 - tc p u 3 * tc p v 3) -
      Real.exp (2 * p 4 + 2 * p 0) * Real.sin (2 * p 4) *
        (tc p u 2 * tc p v 3 + tc p u 3 * tc p v 2) +
      tc p u 4 * tc p v 4 := by
  simp [torsionMetricAt, coordT_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

private def torsionPointwise (p : EuclideanSpace ℝ (Fin 5)) :
    TauCeti.AlmostContactStructure (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) where
  φ := (torsionPhiCLM p).toLinearMap
  ξ := basisT p 4
  η := (coordT p 4).toLinearMap
  η_ξ := by simp [coordT_apply, basisT, basisVec_apply]
  φ_apply_φ u := by
    apply (tc p).injective
    change tc p (torsionPhiCLM p (torsionPhiCLM p u)) = tc p (-u + coordT p 4 u • basisT p 4)
    ext i; fin_cases i <;>
      simp [torsionPhiCLM_apply, coordT_apply, tc_basisT, basisVec_apply]

/-- Witness 3 (`torsionWitness` on `ℝ⁵`): lies in `𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆` (`N = dη = 0`)
with 4-component linearly independent torsion blocks and nontrivial Yano deformation. -/
def torsionWitness :
    AlmostContactBMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) where
  toAlmostContact := torsionPointwise
  metric :=
    { toContMDiffSection :=
        ⟨torsionMetricAt, contMDiff_bilin_modelSpace torsionMetricAt fun {X Y} hX hY ↦ by
          have h0 := contDiff_coord_id (d := 5) 0; have h2 := contDiff_coord_id (d := 5) 2
          have h3 := contDiff_coord_id (d := 5) 3; have h4 := contDiff_coord_id (d := 5) 4
          have ha := (((contDiff_const (c := (2 : ℝ))).mul h4).add
            ((contDiff_const (c := (2 : ℝ))).mul h2)).exp
          have hb := ((contDiff_const (c := (2 : ℝ))).mul h4).add
            ((contDiff_const (c := (2 : ℝ))).mul h3)
          have hc := (((contDiff_const (c := (2 : ℝ))).mul h4).add
            ((contDiff_const (c := (2 : ℝ))).mul h0)).exp
          have hd := (contDiff_const (c := (2 : ℝ))).mul h4
          have hq0 := ((contDiff_coordT hX 0).mul (contDiff_coordT hY 0)).sub
            ((contDiff_coordT hX 1).mul (contDiff_coordT hY 1))
          have hr0 := ((contDiff_coordT hX 0).mul (contDiff_coordT hY 1)).add
            ((contDiff_coordT hX 1).mul (contDiff_coordT hY 0))
          have hq1 := ((contDiff_coordT hX 2).mul (contDiff_coordT hY 2)).sub
            ((contDiff_coordT hX 3).mul (contDiff_coordT hY 3))
          have hr1 := ((contDiff_coordT hX 2).mul (contDiff_coordT hY 3)).add
            ((contDiff_coordT hX 3).mul (contDiff_coordT hY 2))
          rw [show (fun p ↦ torsionMetricAt p (X p) (Y p)) = _ from
            funext fun p ↦ torsionMetricAt_apply p (X p) (Y p)]
          exact (((((ha.mul hb.cos).mul hq0).sub ((ha.mul hb.sin).mul hr0)).add
            ((hc.mul hd.cos).mul hq1)).sub ((hc.mul hd.sin).mul hr1)).add
            ((contDiff_coordT hX 4).mul (contDiff_coordT hY 4))⟩
      symm p := ⟨fun u v ↦ by
        change torsionMetricAt p u v = torsionMetricAt p v u
        rw [torsionMetricAt_apply, torsionMetricAt_apply]; ring⟩
      nondegenerate p := by
        have hker : ∀ u, (∀ v, torsionMetricAt p u v = 0) → u = 0 := by
          intro u hu
          have e0 := hu (basisT p 0); have e1 := hu (basisT p 1); have e2 := hu (basisT p 2)
          have e3 := hu (basisT p 3); have e4 := hu (basisT p 4)
          simp only [torsionMetricAt_apply, tc_basisT, basisVec_apply, Fin.reduceEq,
            ite_true, ite_false] at e0 e1 e2 e3 e4
          set u' := tc p u
          have ha := Real.exp_ne_zero (2 * p 4 + 2 * p 2)
          have hc := Real.exp_ne_zero (2 * p 4 + 2 * p 0)
          have hb := Real.sin_sq_add_cos_sq (2 * p 4 + 2 * p 3)
          have hd := Real.sin_sq_add_cos_sq (2 * p 4)
          have p01 : Real.cos (2 * p 4 + 2 * p 3) * u' 0 -
              Real.sin (2 * p 4 + 2 * p 3) * u' 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination e0)).resolve_left ha
          have p10 : Real.sin (2 * p 4 + 2 * p 3) * u' 0 +
              Real.cos (2 * p 4 + 2 * p 3) * u' 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e1)).resolve_left ha
          have hu0 : u' 0 = 0 := by
            linear_combination Real.cos (2 * p 4 + 2 * p 3) * p01 +
              Real.sin (2 * p 4 + 2 * p 3) * p10 - u' 0 * hb
          have hu1 : u' 1 = 0 := by
            linear_combination -Real.sin (2 * p 4 + 2 * p 3) * p01 +
              Real.cos (2 * p 4 + 2 * p 3) * p10 - u' 1 * hb
          have q23 : Real.cos (2 * p 4) * u' 2 - Real.sin (2 * p 4) * u' 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination e2)).resolve_left hc
          have q32 : Real.sin (2 * p 4) * u' 2 + Real.cos (2 * p 4) * u' 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination -e3)).resolve_left hc
          have hu2 : u' 2 = 0 := by
            linear_combination Real.cos (2 * p 4) * q23 + Real.sin (2 * p 4) * q32 - u' 2 * hd
          have hu3 : u' 3 = 0 := by
            linear_combination -Real.sin (2 * p 4) * q23 + Real.cos (2 * p 4) * q32 - u' 3 * hd
          have hu4 : u' 4 = 0 := by linarith
          apply (tc p).injective; ext i; fin_cases i <;> simp [u', hu0, hu1, hu2, hu3, hu4]
        refine ⟨fun u hu ↦ hker u fun v ↦ hu v, fun v hv ↦ hker v fun u ↦ ?_⟩
        rw [show torsionMetricAt p v u = torsionMetricAt p u v from by
          simp only [torsionMetricAt_apply]; ring]
        exact hv u }
  contMDiff_ξ := contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  contMDiff_φ := contMDiff_endo_modelSpace
    (fun p ↦ (torsionPointwise p).φ.toContinuousLinearMap) fun {X} hX ↦ by
      change ContDiff ℝ ∞ (fun p ↦ tc p (torsionPhiCLM p (X p)))
      rw [show (fun p ↦ tc p (torsionPhiCLM p (X p))) = _ from
        funext fun p ↦ torsionPhiCLM_apply p (X p)]
      exact ((((contDiff_coordT hX 1).neg.smul contDiff_const).add
        ((contDiff_coordT hX 0).smul contDiff_const)).add
        ((contDiff_coordT hX 3).neg.smul contDiff_const)).add
        ((contDiff_coordT hX 2).smul contDiff_const)
  metric_φ_φ p u v := by
    change torsionMetricAt p (torsionPhiCLM p u) (torsionPhiCLM p v) =
      -torsionMetricAt p u v + coordT p 4 u * coordT p 4 v
    simp only [torsionMetricAt_apply, torsionPhiCLM_apply, coordT_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, basisVec_apply, Fin.reduceEq, ite_true, ite_false]
    ring

@[simp]
theorem torsionWitness_halfDim : torsionWitness.halfDim = 2 := by
  rw [AlmostContactBMetricStructure.halfDim_def, finrank_euclideanSpace]; norm_num

@[simp]
theorem torsionWitness_metric_apply (p : EuclideanSpace ℝ (Fin 5))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    torsionWitness.metric p u v =
      Real.exp (2 * p 4 + 2 * p 2) * Real.cos (2 * p 4 + 2 * p 3) *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 0 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 0 -
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 1 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 1) -
      Real.exp (2 * p 4 + 2 * p 2) * Real.sin (2 * p 4 + 2 * p 3) *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 0 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 1 +
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 1 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 0) +
      Real.exp (2 * p 4 + 2 * p 0) * Real.cos (2 * p 4) *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 2 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 2 -
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 3 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 3) -
      Real.exp (2 * p 4 + 2 * p 0) * Real.sin (2 * p 4) *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 2 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 3 +
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 3 *
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 2) +
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 4 *
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p v 4 :=
  torsionMetricAt_apply p u v

@[simp]
theorem torsionWitness_φ_apply (p : EuclideanSpace ℝ (Fin 5))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p (torsionWitness.φ p u) =
      (-tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 1) • EuclideanSpace.single 0 1 +
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 0 • EuclideanSpace.single 1 1 +
        (-tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 3) • EuclideanSpace.single 2 1 +
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 2 • EuclideanSpace.single 3 1 :=
  torsionPhiCLM_apply p u

@[simp]
theorem torsionWitness_ξ_apply (p : EuclideanSpace ℝ (Fin 5)) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p (torsionWitness.ξ p) =
      EuclideanSpace.single 4 1 := by rfl

@[simp]
theorem torsionWitness_η_apply (p : EuclideanSpace ℝ (Fin 5))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    torsionWitness.η p u = tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p u 4 := by rfl

/-- `torsionWitness` is normal (`N = 0`) and has closed `η` (`dη = 0`), hence belongs to
`𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₆`. -/
theorem isNormal_and_isClosedEta_torsionWitness :
    IsNormal torsionWitness ∧ IsClosedEta torsionWitness := by
  constructor
  · rw [isNormal_iff]; intro x u v
    let u' := tc x u; let v' := tc x v
    let X : Π y : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y :=
      fun y ↦ (tc y).symm u'
    let Y : Π y : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y :=
      fun y ↦ (tc y).symm v'
    have hX : MDiffAt (T% X) x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const u')
    have hY : MDiffAt (T% Y) x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v')
    have hN := nijenhuisTensor_eq_mlieBracket torsionWitness hX hY
    have hφX : (fun y ↦ torsionWitness.φ y (X y)) =
        fun y ↦ (tc y).symm (tc x (torsionWitness.φ x u)) := funext fun y ↦ by
      apply (tc y).injective; simp [X, u', torsionWitness_φ_apply]
    have hφY : (fun y ↦ torsionWitness.φ y (Y y)) =
        fun y ↦ (tc y).symm (tc x (torsionWitness.φ x v)) := funext fun y ↦ by
      apply (tc y).injective; simp [Y, v', torsionWitness_φ_apply]
    have hηX : (fun y ↦ torsionWitness.η y (X y)) = fun _ ↦ u' 4 := funext fun y ↦ by simp [X]
    have hηY : (fun y ↦ torsionWitness.η y (Y y)) = fun _ ↦ v' 4 := funext fun y ↦ by simp [Y]
    rw [hφX, hφY, hηX, hηY, mvfderiv_const, mvfderiv_const, mlieBracket_const_tc,
      mlieBracket_const_tc, mlieBracket_const_tc, mlieBracket_const_tc] at hN
    simpa [X, Y, u', v'] using hN
  · rw [isClosedEta_iff_metric_cov_ξ]; intro x u v
    have hξ : torsionWitness.ξ = fun y : EuclideanSpace ℝ (Fin 5) ↦ (tc y).symm (basisVec 4) := rfl
    have hc (z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x) :
        (fun y : EuclideanSpace ℝ (Fin 5) ↦
          torsionWitness.metric y ((tc y).symm (basisVec 4)) ((tc y).symm (tc x z))) =
        fun _ ↦ tc x z 4 := funext fun y ↦ by simp [torsionWitness_metric_apply, basisVec_apply]
    have hc' (z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x) :
        (fun y : EuclideanSpace ℝ (Fin 5) ↦
          torsionWitness.metric y ((tc y).symm (tc x z)) ((tc y).symm (basisVec 4))) =
        fun _ ↦ tc x z 4 := funext fun y ↦ by simp [torsionWitness_metric_apply, basisVec_apply]
    have h1 := two_metric_cov_const_modelSpace torsionWitness x (basisVec 4) u v
    have h2 := two_metric_cov_const_modelSpace torsionWitness x (basisVec 4) v u
    rw [hc v, hc' u, fderiv_const_apply, fderiv_const_apply] at h1
    rw [hc u, hc' v, fderiv_const_apply, fderiv_const_apply] at h2
    have hsym : (fun y : EuclideanSpace ℝ (Fin 5) ↦
        torsionWitness.metric y ((tc y).symm (tc x v)) ((tc y).symm (tc x u))) =
      fun y ↦ torsionWitness.metric y ((tc y).symm (tc x u)) ((tc y).symm (tc x v)) :=
      funext fun y ↦ torsionWitness.metric.apply_comm y _ _
    rw [← hξ] at h1 h2; rw [hsym] at h1
    simp only [zero_apply, sub_zero] at h1 h2; linarith

private lemma torsion_fderiv_metric_zero (a b : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦
        torsionWitness.metric y ((tc y).symm a) ((tc y).symm b))
      ((2 * (a 2 * b 2 - a 3 * b 3)) • coordCLM 0 +
        (2 * (a 0 * b 0 - a 1 * b 1)) • coordCLM 2 -
        (2 * (a 0 * b 1 + a 1 * b 0)) • coordCLM 3 +
        (2 * ((a 0 * b 0 - a 1 * b 1) - (a 0 * b 1 + a 1 * b 0) +
          (a 2 * b 2 - a 3 * b 3) - (a 2 * b 3 + a 3 * b 2))) • coordCLM 4) 0 := by
  have h0 := (coordCLM (d := 5) 0).hasFDerivAt (x := 0)
  have h2 := (coordCLM (d := 5) 2).hasFDerivAt (x := 0)
  have h3 := (coordCLM (d := 5) 3).hasFDerivAt (x := 0)
  have h4 := (coordCLM (d := 5) 4).hasFDerivAt (x := 0)
  have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.exp (2 * y 4 + 2 * y 2))
      ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 2) 0 := by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 2 * y 4 + 2 * y 2)
        ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 2) 0 :=
      ((h4.const_mul (2 : ℝ)).add (h2.const_mul (2 : ℝ))).congr_fderiv (by ext v; simp)
    simpa [one_smul, PiLp.zero_apply] using h.exp
  have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 2 * y 4 + 2 * y 3)
      ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 3) 0 :=
    ((h4.const_mul (2 : ℝ)).add (h3.const_mul (2 : ℝ))).congr_fderiv (by ext v; simp)
  have hcosb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.cos (2 * y 4 + 2 * y 3))
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) 0 := by simpa [PiLp.zero_apply] using hb.cos
  have hsinb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.sin (2 * y 4 + 2 * y 3))
      ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 3) 0 := by
    simpa [PiLp.zero_apply, one_smul] using hb.sin
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.exp (2 * y 4 + 2 * y 0))
      ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 0) 0 := by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 2 * y 4 + 2 * y 0)
        ((2 : ℝ) • coordCLM 4 + (2 : ℝ) • coordCLM 0) 0 :=
      ((h4.const_mul (2 : ℝ)).add (h0.const_mul (2 : ℝ))).congr_fderiv (by ext v; simp)
    simpa [one_smul, PiLp.zero_apply] using h.exp
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 2 * y 4) ((2 : ℝ) • coordCLM 4) 0 :=
    (h4.const_mul (2 : ℝ)).congr_fderiv (by ext v; simp)
  have hcosd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.cos (2 * y 4))
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) 0 := by simpa [PiLp.zero_apply] using hd.cos
  have hsind : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.sin (2 * y 4))
      ((2 : ℝ) • coordCLM 4) 0 := by simpa [PiLp.zero_apply, one_smul] using hd.sin
  have t1 := ((ha.mul hcosb).mul_const (a 0 * b 0 - a 1 * b 1)).sub
    ((ha.mul hsinb).mul_const (a 0 * b 1 + a 1 * b 0))
  have t2 := ((hc.mul hcosd).mul_const (a 2 * b 2 - a 3 * b 3)).sub
    ((hc.mul hsind).mul_const (a 2 * b 3 + a 3 * b 2))
  refine (((t1.add t2).add
    (hasFDerivAt_const (a 4 * b 4) (0 : EuclideanSpace ℝ (Fin 5)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, torsionWitness_metric_apply]; ring
  · ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply, PiLp.zero_apply,
      mul_zero, add_zero, zero_add, zero_mul, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_mul]
    ring

private def torsionDz (z a b : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  2 * (a 2 * b 2 - a 3 * b 3) * z 0 + 2 * (a 0 * b 0 - a 1 * b 1) * z 2 -
    2 * (a 0 * b 1 + a 1 * b 0) * z 3 +
    2 * ((a 0 * b 0 - a 1 * b 1) - (a 0 * b 1 + a 1 * b 0) +
      (a 2 * b 2 - a 3 * b 3) - (a 2 * b 3 + a 3 * b 2)) * z 4

private lemma torsion_tensorF_zero (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 0) :
    torsionWitness.tensorF 0 u v w =
      (1 / 2 : ℝ) * (torsionDz (tc 0 u) (tc 0 (torsionWitness.φ 0 v)) (tc 0 w) +
        torsionDz (tc 0 (torsionWitness.φ 0 v)) (tc 0 w) (tc 0 u) -
        torsionDz (tc 0 w) (tc 0 u) (tc 0 (torsionWitness.φ 0 v)) -
        (torsionDz (tc 0 u) (tc 0 v) (tc 0 (torsionWitness.φ 0 w)) +
          torsionDz (tc 0 v) (tc 0 (torsionWitness.φ 0 w)) (tc 0 u) -
          torsionDz (tc 0 (torsionWitness.φ 0 w)) (tc 0 u) (tc 0 v))) := by
  let V : Π y : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) y :=
    fun y ↦ (tc y).symm (tc 0 v)
  have hV : MDiffAt (T% V) 0 :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const (tc 0 v))
  have hφV : (fun y ↦ torsionWitness.φ y (V y)) =
      fun y ↦ (tc y).symm (tc 0 (torsionWitness.φ 0 v)) := funext fun y ↦ by
    apply (tc y).injective; simp [V, torsionWitness_φ_apply]
  have hF : torsionWitness.tensorF 0 u v w =
      torsionWitness.metric 0 (torsionWitness.cov (fun y ↦ torsionWitness.φ y (V y)) 0 u) w -
        torsionWitness.metric 0 (torsionWitness.cov V 0 u) (torsionWitness.φ 0 w) := by
    have hV0 : V 0 = v := ContinuousLinearEquiv.symm_apply_apply _ v
    have hc := torsionWitness.covDerivPhi_apply hV u; rw [hV0] at hc
    rw [torsionWitness.tensorF_apply_eq, hc, map_sub, sub_apply, torsionWitness.metric_φ_apply]
  have h1 := two_metric_cov_const_modelSpace torsionWitness 0 (tc 0 (torsionWitness.φ 0 v)) u w
  have h2 := two_metric_cov_const_modelSpace torsionWitness 0 (tc 0 v) u (torsionWitness.φ 0 w)
  rw [(torsion_fderiv_metric_zero _ _).fderiv, (torsion_fderiv_metric_zero _ _).fderiv,
    (torsion_fderiv_metric_zero _ _).fderiv] at h1 h2
  rw [hφV] at hF
  simp only [torsionDz, sub_apply, add_apply, smul_apply, smul_eq_mul, coordCLM, PiLp.proj_apply]
    at h1 h2 ⊢
  linarith

/-- Linear independence of the four torsion tensor components on `torsionWitness`. -/
theorem torsionIndep_torsionWitness (a₁ a₂ a₃ a₄ : ℝ)
    (h : ∀ (x : EuclideanSpace ℝ (Fin 5))
        (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x),
      a₁ * (torsionWitness.tensorF x v u w - torsionWitness.tensorF x u v w +
        torsionWitness.tensorF x (torsionWitness.φ x v) (torsionWitness.φ x u) w -
        torsionWitness.tensorF x (torsionWitness.φ x u) (torsionWitness.φ x v) w) +
      a₂ * (torsionWitness.tensorF x u (torsionWitness.φ x v) w -
        torsionWitness.tensorF x v (torsionWitness.φ x u) w) +
      a₃ * (torsionWitness.tensorF x u w (torsionWitness.ξ x) * torsionWitness.η x v -
        torsionWitness.tensorF x v w (torsionWitness.ξ x) * torsionWitness.η x u) +
      a₄ * (torsionWitness.tensorF x u (torsionWitness.φ x w) (torsionWitness.ξ x) *
          torsionWitness.η x v -
        torsionWitness.tensorF x v (torsionWitness.φ x w) (torsionWitness.ξ x) *
          torsionWitness.η x u) = 0) :
    a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by
  have eq1 := h 0 (basisT 0 0) (basisT 0 2) (basisT 0 2)
  have eq2 := h 0 (basisT 0 0) (basisT 0 2) (basisT 0 3)
  have eq3 := h 0 (basisT 0 0) (basisT 0 4) (basisT 0 0)
  have eq4 := h 0 (basisT 0 0) (basisT 0 4) (basisT 0 1)
  simp only [torsion_tensorF_zero, torsionDz, torsionWitness_φ_apply, torsionWitness_η_apply,
    torsionWitness_ξ_apply, tc_basisT, basisVec_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, Fin.reduceEq, ite_true, ite_false] at eq1 eq2 eq3 eq4
  norm_num at eq1 eq2 eq3 eq4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- On `torsionWitness`, `fourParamConnection` is torsion-free iff
`s₁ = 0`, `s₂ = 1 / 4`, `s₃ = -3 / 4`, and `s₄ = 0`. -/
theorem isTorsionFree_fourParamConnection_iff_torsionWitness (s₁ s₂ s₃ s₄ : ℝ) :
    (fourParamConnection torsionWitness s₁ s₂ s₃ s₄).IsTorsionFree ↔
      s₁ = 0 ∧ s₂ = 1 / 4 ∧ s₃ = -3 / 4 ∧ s₄ = 0 :=
  isTorsionFree_fourParamConnection_iff_of_nondegenerate torsionWitness
    isNormal_and_isClosedEta_torsionWitness torsionIndep_torsionWitness s₁ s₂ s₃ s₄

/-- `yanoConnection torsionWitness` is an almost `φ`-connection. -/
theorem isAlmostPhiConnection_yanoConnection_torsionWitness :
    IsAlmostPhiConnection torsionWitness (yanoConnection torsionWitness) :=
  isAlmostPhiConnection_yanoConnection torsionWitness isNormal_and_isClosedEta_torsionWitness

/-- `yanoConnection torsionWitness` is torsion-free. -/
theorem isTorsionFree_yanoConnection_torsionWitness :
    (yanoConnection torsionWitness).IsTorsionFree :=
  isTorsionFree_yanoConnection torsionWitness isNormal_and_isClosedEta_torsionWitness

/-- `yanoConnection torsionWitness` is genuinely distinct from the Levi-Civita connection
(`yanoDeformation torsionWitness 0 e₀ e₄ e₀ = -1 ≠ 0`). -/
theorem yanoDeformation_torsionWitness_ne_zero : yanoDeformation torsionWitness ≠ 0 := by
  intro h
  have h0 := congrArg (fun Q ↦ Q 0 (basisT 0 0) (basisT 0 4) (basisT 0 0)) h
  simp only [yanoDeformation_apply, torsion_tensorF_zero, torsionDz, torsionWitness_φ_apply,
    torsionWitness_η_apply, torsionWitness_ξ_apply, tc_basisT, basisVec_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.reduceEq, ite_true, ite_false] at h0
  norm_num at h0

end WitnessTorsion

end Papers.arxiv_1104_5342
