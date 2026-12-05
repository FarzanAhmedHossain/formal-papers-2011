module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5342.NaturalConnections
public import Papers.arxiv_1104_5342.YanoConnection

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature of Almost `φ`-Connections on `𝓕₄ ⊕ 𝓕₅`- and `𝓕₄⁰ ⊕ 𝓕₅⁰`-Manifolds

Formalization of Section 3 of Marta Teofilova's paper (`arXiv:1104.5342v1`):
- the GMG classes `𝓕₄ ⊕ 𝓕₅`, `𝓕₄⁰`, `𝓕₅⁰`, `𝓕₄⁰ ⊕ 𝓕₅⁰`, the Lee-form identities `θ = θ(ξ) η`
  and `θ^* = θ^*(ξ) η`, and Eq. (3.3),
- Proposition 3.1 (Eq. (3.4)) giving the explicit `2`-parameter form of the `4`-parameter
  almost `φ`-connections on `𝓕₄ ⊕ 𝓕₅`-manifolds, together with the Yano-type and canonical
  specializations,
- the covariant derivative `∇Q` of a deformation tensor and the curvature transformation formula
  Eq. (3.7) for `∇' = ∇ + Q`,
- the five curvature-like basis tensors `π₁, …, π₅` (Eq. (3.6)),
- Proposition 3.2 (Eq. (3.5)), showing that every connection in the family Eq. (3.4) on an
  `𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold has `φ`-Kähler-type curvature tensor coinciding with that of the canonical
  connection (Manev, 2001).

## Main declarations

In `Papers.«arxiv-1104.5342»`:
- `IsF4PlusF5`, `isF4PlusF5_of_tensorF_eq`, `isF4PlusF5_iff_tensorF`,
  `IsF4PlusF5.isNormal_and_isClosedEta`, `IsF4PlusF5.leeFormTheta_eq`,
  `IsF4PlusF5.leeFormThetaStar_eq`, `IsF4PlusF5.cov_ξ_eq`, `IsF4PlusF5.covDerivPhi_eq`.
- `thetaForm`, `thetaStarForm`, `IsClosedTheta`, `IsClosedThetaStar`, `IsF4Zero`, `IsF5Zero`,
  `IsF4ZeroPlusF5Zero`, `IsF4ZeroPlusF5Zero.mvfderiv_leeFormTheta_ξ`,
  `IsF4ZeroPlusF5Zero.mvfderiv_leeFormThetaStar_ξ`.
- `fourParamDeformation_eq_of_isF4PlusF5`, `fourParamConnection_apply_of_isF4PlusF5`,
  `fourParamConnection_zero_eq_canonicalConnection`, `yanoConnection_apply_of_isF4PlusF5`,
  `canonicalConnection_apply_of_isF4PlusF5`.
- `covDerivDeformation`, `covDerivDeformation_apply`, `loweredCurvature_connectionOfDeformation`.
- `piTensor1`–`piTensor5`, `isCurvatureLike_piTensor1`–`isCurvatureLike_piTensor5`.
- `loweredCurvature_fourParamConnection_eq_of_isF4ZeroPlusF5Zero`,
  `loweredCurvature_fourParamConnection_eq_canonicalConnection`,
  `loweredCurvature_canonicalConnection_eq_of_isF4ZeroPlusF5Zero`,
  `isPhiKahlerType_loweredCurvature_canonicalConnection_of_isF4ZeroPlusF5Zero`,
  `isPhiKahlerType_loweredCurvature_fourParamConnection_of_isF4ZeroPlusF5Zero`.

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 3 (`main.tex:450–565`),
  Eqs. (3.1)–(3.3), Proposition 3.1 (Eq. (3.4)), Eqs. (3.6)–(3.7), Proposition 3.2 (Eq. (3.5)),
  and the canonical-connection remark.
-/

public section

open TauCeti TauCeti.Manifold Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

section F4PlusF5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- The GMG class `𝓕₄ ⊕ 𝓕₅` (`IsInGMGClassSet {3, 4}`). -/
def IsF4PlusF5 : Prop := S.IsInGMGClassSet {3, 4}

theorem isF4PlusF5_def : IsF4PlusF5 S ↔ S.IsInGMGClassSet {3, 4} := Iff.rfl

@[simp, grind =]
theorem isF4PlusF5_iff : IsF4PlusF5 S ↔ S.IsInGMGClassSet {3, 4} := Iff.rfl

private def gtBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  -(S.metric x).toBilinForm + (S.η x).smulRight (S.η x)

private lemma gtBilin_apply (x : M) (u v : TangentSpace I x) :
    gtBilin S x u v = S.metric x (S.φ x u) (S.φ x v) := by
  change -(S.metric x u v) + S.η x u * S.η x v = _
  rw [S.metric_φ_φ']

private def gφBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (S.metric x).toBilinForm.compRight (S.φ x)

private lemma gφBilin_apply (x : M) (u v : TangentSpace I x) :
    gφBilin S x u v = S.metric x u (S.φ x v) := by rfl

private lemma metricTrace_gtBilin (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (gtBilin S x) =
      -(2 * (S.halfDim : ℝ)) := by
  have _ : Nonempty M := ⟨x⟩
  have hdim : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
    S.finrank_eq_two_mul_halfDim_add_one
  have htrη : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.η x).smulRight (S.η x)) = 1 := (S.isBMetric x).metricTrace_etaMulEta
  rw [gtBilin, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_neg,
    LinearMap.BilinForm.metricTrace_self, htrη, hdim]
  push_cast
  ring

private lemma metricTrace_gφBilin (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (gφBilin S x) = 0 := by
  rw [gφBilin, LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero]

private lemma leeFormTheta_and_leeFormThetaStar_of_tensorF_eq {c₁ c₂ : M → ℝ}
    (hF : ∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v w =
        c₁ x * (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
          S.metric x (S.φ x u) (S.φ x w) * S.η x v) +
        c₂ x * (S.metric x u (S.φ x v) * S.η x w +
          S.metric x u (S.φ x w) * S.η x v))
    (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = -2 * (S.halfDim : ℝ) * c₁ x * S.η x z ∧
      S.leeFormThetaStar x z = -2 * (S.halfDim : ℝ) * c₂ x * S.η x z := by
  have hmh (u v : TangentSpace I x) :
      S.metric x (S.horizProj x u) (S.φ x v) = S.metric x u (S.φ x v) := by
    rw [S.horizProj_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      S.metric_ξ_apply, S.η_φ, mul_zero, sub_zero]
  have hθ_bilin :
      LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
        (S.horizProj x) (S.horizProj x) =
      (c₁ x * S.η x z) • gtBilin S x + (c₂ x * S.η x z) • gφBilin S x := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.mk₂_apply, LinearMap.BilinForm.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hF, S.φ_horizProj, S.φ_horizProj, S.η_horizProj, hmh, gtBilin_apply, gφBilin_apply]
    ring
  have hθs_bilin :
      LinearMap.BilinForm.compRight (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x) =
      (-(c₁ x * S.η x z)) • gφBilin S x + (c₂ x * S.η x z) • gtBilin S x := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply, LinearMap.mk₂_apply,
      LinearMap.BilinForm.add_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [hF, S.η_φ, S.φ_apply_φ, S.φ_ξ, map_add, map_neg, map_smul, map_zero, smul_eq_mul,
      S.metric_apply_ξ, gtBilin_apply, gφBilin_apply, S.metric_φ_φ', S.metric_φ_apply]
    ring
  refine ⟨?_, ?_⟩
  · rw [S.leeFormTheta_def, hθ_bilin, LinearMap.BilinForm.metricTrace_add,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
      metricTrace_gtBilin, metricTrace_gφBilin]
    ring
  · rw [S.leeFormThetaStar_def, hθs_bilin, LinearMap.BilinForm.metricTrace_add,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
      metricTrace_gφBilin, metricTrace_gtBilin]
    ring

/-- If `F(u, v, w) = c₁(x)(g(φ u, φ v) η(w) + g(φ u, φ w) η(v)) +
c₂(x)(g(u, φ v) η(w) + g(u, φ w) η(v))` on a manifold with `halfDim ≥ 1`, then
`S ∈ 𝓕₄ ⊕ 𝓕₅`, `θ(ξ) = -2n c₁`, and `θ^*(ξ) = -2n c₂`. -/
theorem isF4PlusF5_of_tensorF_eq (hn : 1 ≤ S.halfDim) {c₁ c₂ : M → ℝ}
    (hF : ∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v w =
        c₁ x * (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
          S.metric x (S.φ x u) (S.φ x w) * S.η x v) +
        c₂ x * (S.metric x u (S.φ x v) * S.η x w +
          S.metric x u (S.φ x w) * S.η x v)) :
    IsF4PlusF5 S ∧
      (∀ x : M, S.leeFormTheta x (S.ξ x) = -2 * (S.halfDim : ℝ) * c₁ x) ∧
      (∀ x : M, S.leeFormThetaStar x (S.ξ x) = -2 * (S.halfDim : ℝ) * c₂ x) := by
  have htr : ∀ x z, S.leeFormTheta x z = -2 * (S.halfDim : ℝ) * c₁ x * S.η x z ∧
      S.leeFormThetaStar x z = -2 * (S.halfDim : ℝ) * c₂ x * S.η x z :=
    fun x z ↦ leeFormTheta_and_leeFormThetaStar_of_tensorF_eq S hF x z
  have hθξ : ∀ x : M, S.leeFormTheta x (S.ξ x) = -2 * (S.halfDim : ℝ) * c₁ x := fun x ↦ by
    simpa [S.η_ξ] using (htr x (S.ξ x)).1
  have hθsξ : ∀ x : M, S.leeFormThetaStar x (S.ξ x) = -2 * (S.halfDim : ℝ) * c₂ x := fun x ↦ by
    simpa [S.η_ξ] using (htr x (S.ξ x)).2
  refine ⟨?_, hθξ, hθsξ⟩
  rw [isF4PlusF5_iff, S.isInGMGClassSet_iff]
  intro k hk x u v w
  have hfh : ∀ a b c : TangentSpace I x,
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) = 0 := fun a b c ↦ by
    rw [hF, S.η_horizProj, S.η_horizProj]
    ring
  have hθφ : ∀ z : TangentSpace I x, S.leeFormTheta x (S.φ x z) = 0 := fun z ↦ by
    rw [(htr x (S.φ x z)).1, S.η_φ, mul_zero]
  have h0 : S.gmgComponent 0 x u v w = 0 := by
    rw [S.gmgComponent_zero, hθφ, hθφ, hθφ, hθφ]
    ring
  have h2 : S.gmgComponent 2 x u v w = 0 := by
    rw [S.gmgComponent_two, hfh, hfh, hfh, hfh, hfh]
    ring
  have h1 : S.gmgComponent 1 x u v w = 0 := by
    rw [S.gmgComponent_one, hfh, h0, h2]
    ring
  have hB : ∀ a b : TangentSpace I x,
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) =
        c₁ x * S.metric x (S.φ x a) (S.φ x b) + c₂ x * S.metric x a (S.φ x b) := fun a b ↦ by
    have hmh : S.metric x (S.horizProj x a) (S.φ x b) = S.metric x a (S.φ x b) := by
      rw [S.horizProj_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        S.metric_ξ_apply, S.η_φ, mul_zero, sub_zero]
    rw [hF, S.φ_horizProj, S.φ_horizProj, S.η_ξ, S.η_horizProj, hmh]
    ring
  have hBsymm : ∀ a b : TangentSpace I x,
      S.tensorF x (S.horizProj x b) (S.horizProj x a) (S.ξ x) =
        S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) := fun a b ↦ by
    rw [hB, hB, S.metric.apply_comm x (S.φ x b) (S.φ x a),
      S.metric.apply_comm x b (S.φ x a), S.metric_φ_apply x a b]
  have hBanti : ∀ a b : TangentSpace I x,
      S.tensorF x (S.horizProj x (S.φ x a)) (S.horizProj x (S.φ x b)) (S.ξ x) =
        -S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) := fun a b ↦ by
    rw [hB, hB, S.metric_φ_φ' x (S.φ x a) (S.φ x b), S.metric_φ_φ' x a (S.φ x b)]
    simp only [S.η_φ, mul_zero, add_zero]
    ring
  have hξ : ∀ a b : TangentSpace I x, S.tensorF x (S.ξ x) a b = 0 := fun a b ↦ by
    simp [hF, S.φ_ξ, S.metric_ξ_apply]
  have hω : S.leeFormOmega x = 0 := LinearMap.ext fun a ↦ by
    rw [S.leeFormOmega_apply, hξ, LinearMap.zero_apply]
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact absurd (by decide : (3 : Fin 11) ∈ ({3, 4} : Finset (Fin 11))) hk
  · exact absurd (by decide : (4 : Fin 11) ∈ ({3, 4} : Finset (Fin 11))) hk
  · change S.gmgComponent 5 x u v w = 0
    rw [S.gmgComponent_five, hBsymm u v, hBsymm u w, hBanti u v, hBanti v u, hBanti u w,
      hBanti w u, hBsymm u v, hBsymm u w, hB u v, hB u w, S.gmgComponent_three,
      S.gmgComponent_four, hθξ x, hθsξ x]
    field_simp [hn0]
    ring
  · change S.gmgComponent 6 x u v w = 0
    rw [S.gmgComponent_six, hBsymm u v, hBsymm u w, hBanti u v, hBanti v u, hBanti u w,
      hBanti w u, hBsymm u v, hBsymm u w]
    ring
  · change S.gmgComponent 7 x u v w = 0
    rw [S.gmgComponent_seven, hBsymm u v, hBsymm u w, hBanti u v, hBanti v u, hBanti u w,
      hBanti w u, hBsymm u v, hBsymm u w]
    ring
  · change S.gmgComponent 8 x u v w = 0
    rw [S.gmgComponent_eight, hBsymm u v, hBsymm u w, hBanti u v, hBanti v u, hBanti u w,
      hBanti w u, hBsymm u v, hBsymm u w]
    ring
  · change S.gmgComponent 9 x u v w = 0
    rw [S.gmgComponent_nine, hξ, mul_zero]
  · change S.gmgComponent 10 x u v w = 0
    simp [S.gmgComponent_ten, hω]

/-- Characterization of `𝓕₄ ⊕ 𝓕₅` (Eqs. (3.1) and (3.2)) on manifolds of dimension
`2n + 1 ≥ 3` (`halfDim ≥ 1`). -/
theorem isF4PlusF5_iff_tensorF (hn : 1 ≤ S.halfDim) :
    IsF4PlusF5 S ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.tensorF x u v w =
          -(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
              (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
                S.metric x (S.φ x u) (S.φ x w) * S.η x v) -
            (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
              (S.metric x u (S.φ x v) * S.η x w +
                S.metric x u (S.φ x w) * S.η x v) := by
  constructor
  · intro h45 x u v w
    have hsum := h45.tensorF_eq_sum x u v w
    rw [Finset.sum_pair (by decide), S.gmgComponent_three, S.gmgComponent_four] at hsum
    linarith
  · intro hF
    refine (isF4PlusF5_of_tensorF_eq S hn
      (c₁ := fun x ↦ -(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))))
      (c₂ := fun x ↦ -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))))
      fun x u v w ↦ ?_).1
    rw [hF x u v w]
    ring

/-- Every `𝓕₄ ⊕ 𝓕₅`-manifold is normal (`N = 0`) and has closed contact form `η` (`dη = 0`). -/
theorem IsF4PlusF5.isNormal_and_isClosedEta {S : AlmostContactBMetricStructure I M}
    (h45 : IsF4PlusF5 S) : IsNormal S ∧ IsClosedEta S :=
  (isNormal_and_isClosedEta_iff_isInGMGClassSet S).2
    (AlmostContactBMetricStructure.IsInGMGClassSet.mono (by decide) h45)

private lemma tensorF_eq_of_isF4PlusF5 {S : AlmostContactBMetricStructure I M}
    (h45 : IsF4PlusF5 S) (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w =
      -(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
            S.metric x (S.φ x u) (S.φ x w) * S.η x v) +
        -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          (S.metric x u (S.φ x v) * S.η x w +
            S.metric x u (S.φ x w) * S.η x v) := by
  have hsum := h45.tensorF_eq_sum x u v w
  rw [Finset.sum_pair (by decide), S.gmgComponent_three, S.gmgComponent_four] at hsum
  exact hsum

private lemma ker_eta_eq_bot_of_halfDim_eq_zero (S : AlmostContactBMetricStructure I M)
    (hn0 : S.halfDim = 0) (x : M) :
    (∀ a : TangentSpace I x, S.horizProj x a = 0) ∧
      (∀ a : TangentSpace I x, S.φ x a = 0) := by
  have _ : Nonempty M := ⟨x⟩
  have hdim : Module.finrank ℝ (TangentSpace I x) = 1 := by
    have hd : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
      S.finrank_eq_two_mul_halfDim_add_one
    omega
  have hker0 : Module.finrank ℝ (LinearMap.ker (S.η x)) = 0 := by
    have h := (S.toAlmostContact x).finrank_ker_η
    change Module.finrank ℝ (LinearMap.ker (S.η x)) =
      Module.finrank ℝ (TangentSpace I x) - 1 at h
    omega
  have hbot : LinearMap.ker (S.η x) = ⊥ := Submodule.finrank_eq_zero.mp hker0
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · have hmem : S.horizProj x a ∈ LinearMap.ker (S.η x) :=
      LinearMap.mem_ker.mpr (S.η_horizProj x a)
    rw [hbot] at hmem
    simpa using hmem
  · have hmem : S.φ x a ∈ LinearMap.ker (S.η x) := LinearMap.mem_ker.mpr (S.η_φ x a)
    rw [hbot] at hmem
    simpa using hmem

/-- On any `𝓕₄ ⊕ 𝓕₅`-manifold, `θ = θ(ξ) η`. -/
theorem IsF4PlusF5.leeFormTheta_eq {S : AlmostContactBMetricStructure I M}
    (h45 : IsF4PlusF5 S) (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = S.leeFormTheta x (S.ξ x) * S.η x z := by
  by_cases hn0 : S.halfDim = 0
  · have hh := (ker_eta_eq_bot_of_halfDim_eq_zero S hn0 x).1
    have h0 : ∀ a : TangentSpace I x, S.leeFormTheta x a = 0 := fun a ↦ by
      rw [S.leeFormTheta_def]
      have hb : LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v a)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
          (S.horizProj x) (S.horizProj x) = 0 := by
        ext u v
        simp [hh]
      rw [hb, LinearMap.BilinForm.metricTrace_zero]
    rw [h0 z, h0 (S.ξ x), zero_mul]
  · have htr := (leeFormTheta_and_leeFormThetaStar_of_tensorF_eq S
      (tensorF_eq_of_isF4PlusF5 h45) x z).1
    have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
    rw [htr]
    field_simp [h2n]

/-- On any `𝓕₄ ⊕ 𝓕₅`-manifold, `θ^* = θ^*(ξ) η`. -/
theorem IsF4PlusF5.leeFormThetaStar_eq {S : AlmostContactBMetricStructure I M}
    (h45 : IsF4PlusF5 S) (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = S.leeFormThetaStar x (S.ξ x) * S.η x z := by
  by_cases hn0 : S.halfDim = 0
  · have hφ := (ker_eta_eq_bot_of_halfDim_eq_zero S hn0 x).2
    have h0 : ∀ a : TangentSpace I x, S.leeFormThetaStar x a = 0 := fun a ↦ by
      rw [S.leeFormThetaStar_def]
      have hb : LinearMap.BilinForm.compRight (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v a)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x) = 0 := by
        ext u v
        simp [hφ]
      rw [hb, LinearMap.BilinForm.metricTrace_zero]
    rw [h0 z, h0 (S.ξ x), zero_mul]
  · have htr := (leeFormTheta_and_leeFormThetaStar_of_tensorF_eq S
      (tensorF_eq_of_isF4PlusF5 h45) x z).2
    have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
    rw [htr]
    field_simp [h2n]

/-- On any `𝓕₄ ⊕ 𝓕₅`-manifold, `∇_u ξ = (θ(ξ) / (2n)) φ u - (θ^*(ξ) / (2n)) φ² u`. -/
theorem IsF4PlusF5.cov_ξ_eq {S : AlmostContactBMetricStructure I M}
    (h45 : IsF4PlusF5 S) (x : M) (u : TangentSpace I x) :
    S.cov S.ξ x u =
      (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) • S.φ x u -
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) • S.φ x (S.φ x u) := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  change S.metric x (S.cov S.ξ x u -
    ((S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) • S.φ x u -
      (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) • S.φ x (S.φ x u))) w = 0
  have h1 := S.tensorF_φ_left_ξ x u w
  rw [tensorF_eq_of_isF4PlusF5 h45] at h1
  simp only [S.φ_ξ, S.η_ξ, S.η_φ, mul_one, mul_zero, map_zero, add_zero] at h1
  rw [S.metric_φ_φ' x u (S.φ x w), S.η_φ, mul_zero, add_zero,
    ← S.metric_φ_apply x u w, ← S.metric_φ_apply x u (S.φ x w),
    ← S.metric_φ_apply x (S.φ x u) w] at h1
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  rw [← h1]
  ring

/-- On any `𝓕₄ ⊕ 𝓕₅`-manifold, explicit formula for `(∇_u φ) v`. -/
theorem IsF4PlusF5.covDerivPhi_eq {S : AlmostContactBMetricStructure I M}
    (h45 : IsF4PlusF5 S) (x : M) (u v : TangentSpace I x) :
    S.covDerivPhi x u v =
      -(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x (S.φ x u) (S.φ x v) • S.ξ x + S.η x v • S.φ x (S.φ x u)) -
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x u (S.φ x v) • S.ξ x + S.η x v • S.φ x u) := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  change S.metric x (S.covDerivPhi x u v -
    (-(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
        (S.metric x (S.φ x u) (S.φ x v) • S.ξ x + S.η x v • S.φ x (S.φ x u)) -
      (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
        (S.metric x u (S.φ x v) • S.ξ x + S.η x v • S.φ x u))) w = 0
  have hF := tensorF_eq_of_isF4PlusF5 h45 x u v w
  rw [S.tensorF_apply_eq] at hF
  simp only [map_sub, sub_apply, map_smul, smul_apply, map_add, add_apply, smul_eq_mul,
    S.metric_ξ_apply, S.metric_φ_apply x (S.φ x u) w, S.metric_φ_apply x u w]
  rw [hF]
  ring

/-- The horizontal Lee `1`-form `θ` viewed as a `1`-form (`RoughForm I M ℝ 1`). -/
def thetaForm (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (leeFormThetaCLM S x)

theorem thetaForm_def (x : M) :
    thetaForm S x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (leeFormThetaCLM S x) := by
  rfl

/-- The associated Lee `1`-form `θ^*` viewed as a `1`-form (`RoughForm I M ℝ 1`). -/
def thetaStarForm (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (leeFormThetaStarCLM S x)

theorem thetaStarForm_def (x : M) :
    thetaStarForm S x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0
        (leeFormThetaStarCLM S x) := by
  rfl

/-- Closedness of the horizontal Lee `1`-form `θ` (`dθ = 0`). -/
def IsClosedTheta : Prop := ∀ x : M, TauCeti.mextDeriv (thetaForm S) x = 0

theorem isClosedTheta_def : IsClosedTheta S ↔ ∀ x : M, TauCeti.mextDeriv (thetaForm S) x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isClosedTheta_iff : IsClosedTheta S ↔ ∀ x : M, TauCeti.mextDeriv (thetaForm S) x = 0 :=
  Iff.rfl

/-- Closedness of the associated Lee `1`-form `θ^*` (`dθ^* = 0`). -/
def IsClosedThetaStar : Prop := ∀ x : M, TauCeti.mextDeriv (thetaStarForm S) x = 0

theorem isClosedThetaStar_def :
    IsClosedThetaStar S ↔ ∀ x : M, TauCeti.mextDeriv (thetaStarForm S) x = 0 := Iff.rfl

@[simp, grind =]
theorem isClosedThetaStar_iff :
    IsClosedThetaStar S ↔ ∀ x : M, TauCeti.mextDeriv (thetaStarForm S) x = 0 := Iff.rfl

/-- The subclass `𝓕₄⁰` of `𝓕₄`-manifolds with closed Lee `1`-form `θ`. -/
def IsF4Zero : Prop := S.IsF4 ∧ IsClosedTheta S

theorem isF4Zero_def : IsF4Zero S ↔ S.IsF4 ∧ IsClosedTheta S := Iff.rfl

@[simp, grind =]
theorem isF4Zero_iff : IsF4Zero S ↔ S.IsF4 ∧ IsClosedTheta S := Iff.rfl

/-- The subclass `𝓕₅⁰` of `𝓕₅`-manifolds with closed associated Lee `1`-form `θ^*`. -/
def IsF5Zero : Prop := S.IsF5 ∧ IsClosedThetaStar S

theorem isF5Zero_def : IsF5Zero S ↔ S.IsF5 ∧ IsClosedThetaStar S := Iff.rfl

@[simp, grind =]
theorem isF5Zero_iff : IsF5Zero S ↔ S.IsF5 ∧ IsClosedThetaStar S := Iff.rfl

/-- The direct-sum class `𝓕₄⁰ ⊕ 𝓕₅⁰`: `S ∈ 𝓕₄ ⊕ 𝓕₅` with `dθ = 0` and `dθ^* = 0`. -/
def IsF4ZeroPlusF5Zero : Prop := IsF4PlusF5 S ∧ IsClosedTheta S ∧ IsClosedThetaStar S

theorem isF4ZeroPlusF5Zero_def :
    IsF4ZeroPlusF5Zero S ↔ IsF4PlusF5 S ∧ IsClosedTheta S ∧ IsClosedThetaStar S := Iff.rfl

@[simp, grind =]
theorem isF4ZeroPlusF5Zero_iff :
    IsF4ZeroPlusF5Zero S ↔ IsF4PlusF5 S ∧ IsClosedTheta S ∧ IsClosedThetaStar S := Iff.rfl

private lemma mvfderiv_closed_proportional_eta
    (hcη : IsClosedEta S)
    {α : ∀ y : M, TangentSpace I y →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (hprop : ∀ (y : M) (z : TangentSpace I y), α y z = α y (S.ξ y) * S.η y z)
    (hclosed : ∀ x : M, TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (α y)) x = 0)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ α y (S.ξ y)) x u =
      mvfderiv I (fun y ↦ α y (S.ξ y)) x (S.ξ x) * S.η x u := by
  let f : M → ℝ := fun y ↦ α y (S.ξ y)
  have hf_diff : MDiffAt f x := mdifferentiableAt_covector_apply hα (S.mdifferentiableAt_ξ x)
  have hα_at : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x := (hα x).mdifferentiableAt (by simp)
  have h0 : TauCeti.mextDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace I y) ℝ (0 : Fin 1) (α y)) x ![u, S.ξ x] = 0 := by
    rw [hclosed x]; simp
  rw [S.cov.mextDeriv_ofSubsingleton_of_torsion_eq_zero
    (congrFun S.isLeviCivitaConnection.torsion x) hα_at u (S.ξ x)] at h0
  have hhom : ∀ a b : TangentSpace I x,
      S.cov.hom (CovariantDerivative.trivial ℝ) α x a b =
        mvfderiv I f x a * S.η x b + f x * S.metric x (S.cov S.ξ x a) b := by
    intro a b
    let Y := extend E b
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E b
    have hYb : Y x = b := extend_apply_self ..
    have hmul : (fun y ↦ α y (Y y)) = fun y ↦ f y * S.η y (Y y) := funext fun y ↦ hprop y (Y y)
    have hη_eq := S.covDerivEta_eq hY a
    rw [← hYb, S.cov.hom_apply (CovariantDerivative.trivial ℝ) hα_at hY a]
    simp only [CovariantDerivative.trivial_apply, hmul]
    rw [mvfderiv_fun_mul hf_diff (S.mdifferentiableAt_η_apply hY), add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, hprop x (S.cov Y x a), hYb]
    rw [hYb] at hη_eq
    rw [eq_add_of_sub_eq hη_eq]
    ring
  have hcη' := (isClosedEta_iff_metric_cov_ξ S).1 hcη x u (S.ξ x)
  rw [hhom u (S.ξ x), hhom (S.ξ x) u, S.η_ξ, mul_one, hcη'] at h0
  linarith

/-- Eq. (3.3) for `θ`: on an `𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold,
`u(θ(ξ)) = ξ(θ(ξ)) η(u)`. -/
theorem IsF4ZeroPlusF5Zero.mvfderiv_leeFormTheta_ξ [T2Space M]
    {S : AlmostContactBMetricStructure I M} (h : IsF4ZeroPlusF5Zero S)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.leeFormTheta y (S.ξ y)) x u =
      mvfderiv I (fun y ↦ S.leeFormTheta y (S.ξ y)) x (S.ξ x) * S.η x u := by
  simpa only [leeFormThetaCLM_apply] using mvfderiv_closed_proportional_eta S
    h.1.isNormal_and_isClosedEta.2 (contMDiff_leeFormThetaCLM S)
    (fun y z ↦ by simpa only [leeFormThetaCLM_apply] using h.1.leeFormTheta_eq y z) h.2.1 x u

/-- Eq. (3.3) for `θ^*`: on an `𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold,
`u(θ^*(ξ)) = ξ(θ^*(ξ)) η(u)`. -/
theorem IsF4ZeroPlusF5Zero.mvfderiv_leeFormThetaStar_ξ [T2Space M]
    {S : AlmostContactBMetricStructure I M} (h : IsF4ZeroPlusF5Zero S)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x u =
      mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) * S.η x u := by
  simpa only [leeFormThetaStarCLM_apply] using mvfderiv_closed_proportional_eta S
    h.1.isNormal_and_isClosedEta.2 (contMDiff_leeFormThetaStarCLM S)
    (fun y z ↦ by simpa only [leeFormThetaStarCLM_apply] using h.1.leeFormThetaStar_eq y z)
    h.2.2 x u

end F4PlusF5

section Prop31

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- Explicit `(0, 3)`-deformation tensor of `fourParamConnection S s₁ s₂ s₃ s₄` on an
`𝓕₄ ⊕ 𝓕₅`-manifold (Eq. (3.4)). -/
theorem fourParamDeformation_eq_of_isF4PlusF5 (h45 : IsF4PlusF5 S) (hn : 1 ≤ S.halfDim)
    (s₁ s₂ s₃ s₄ : ℝ) (x : M) (u v w : TangentSpace I x) :
    fourParamDeformation S s₁ s₂ s₃ s₄ x u v w =
      (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          (S.metric x u (S.φ x v) * S.η x w - S.metric x (S.φ x u) w * S.η x v) +
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          (S.metric x u v * S.η x w - S.metric x u w * S.η x v) +
        (((s₁ + s₄) * S.leeFormTheta x (S.ξ x) +
            (s₃ - s₂) * S.leeFormThetaStar x (S.ξ x)) / (2 * (S.halfDim : ℝ))) *
          (S.metric x v w - S.η x v * S.η x w) * S.η x u +
        (((s₃ - s₂) * S.leeFormTheta x (S.ξ x) -
            (s₁ + s₄) * S.leeFormThetaStar x (S.ξ x)) / (2 * (S.halfDim : ℝ))) *
          S.metric x (S.φ x v) w * S.η x u := by
  have hF := (isF4PlusF5_iff_tensorF S hn).1 h45 x
  rw [fourParamDeformation_apply]
  simp only [hF, S.η_φ, S.η_ξ, S.φ_ξ, map_zero, mul_zero, add_zero, mul_one, S.φ_apply_φ,
    map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
    S.metric_apply_ξ, S.metric_ξ_apply, S.metric_φ_φ', S.metric_φ_apply]
  rw [S.metric.apply_comm x v u, S.metric.apply_comm x v (S.φ x u), S.metric_φ_apply x u v]
  ring

private lemma deformationEndo_fourParamDeformation_of_isF4PlusF5 (h45 : IsF4PlusF5 S)
    (hn : 1 ≤ S.halfDim) (s₁ s₂ s₃ s₄ : ℝ) (x : M) (y u : TangentSpace I x) :
    deformationEndo S (fourParamDeformation S s₁ s₂ s₃ s₄) x y u =
      (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
        (S.metric x u (S.φ x y) • S.ξ x - S.η x y • S.φ x u) +
      (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
        (S.metric x u y • S.ξ x - S.η x y • u) +
      (((s₁ + s₄) * S.leeFormTheta x (S.ξ x) +
          (s₃ - s₂) * S.leeFormThetaStar x (S.ξ x)) / (2 * (S.halfDim : ℝ))) •
        (S.η x u • y - (S.η x u * S.η x y) • S.ξ x) +
      (((s₃ - s₂) * S.leeFormTheta x (S.ξ x) -
          (s₁ + s₄) * S.leeFormThetaStar x (S.ξ x)) / (2 * (S.halfDim : ℝ))) •
        (S.η x u • S.φ x y) := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  change S.metric x (deformationEndo S (fourParamDeformation S s₁ s₂ s₃ s₄) x y u - _) w = 0
  rw [map_sub, sub_apply, metric_deformationEndo,
    fourParamDeformation_eq_of_isF4PlusF5 S h45 hn s₁ s₂ s₃ s₄ x u y w]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.metric_φ_apply]
  ring

/-- **Proposition 3.1** (Eq. (3.4)): on an `𝓕₄ ⊕ 𝓕₅`-manifold, the `4`-parameter family
of almost `φ`-connections reduces to the `2`-parameter family parameterized by `λ = s₁ + s₄`
and `μ = s₃ - s₂`. -/
theorem fourParamConnection_apply_of_isF4PlusF5 (h45 : IsF4PlusF5 S) (hn : 1 ≤ S.halfDim)
    (s₁ s₂ s₃ s₄ : ℝ) (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    fourParamConnection S s₁ s₂ s₃ s₄ Y x u =
      S.cov Y x u +
        (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x u (S.φ x (Y x)) • S.ξ x - S.η x (Y x) • S.φ x u) +
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x u (Y x) • S.ξ x - S.η x (Y x) • u) +
        (((s₁ + s₄) * S.leeFormTheta x (S.ξ x) +
            (s₃ - s₂) * S.leeFormThetaStar x (S.ξ x)) / (2 * (S.halfDim : ℝ))) •
          (S.η x u • Y x - (S.η x u * S.η x (Y x)) • S.ξ x) +
        (((s₃ - s₂) * S.leeFormTheta x (S.ξ x) -
            (s₁ + s₄) * S.leeFormThetaStar x (S.ξ x)) / (2 * (S.halfDim : ℝ))) •
          (S.η x u • S.φ x (Y x)) := by
  rw [fourParamConnection_apply,
    deformationEndo_fourParamDeformation_of_isF4PlusF5 S h45 hn s₁ s₂ s₃ s₄ x (Y x) u]
  abel

/-- The `4`-parameter connection at `(0, 0, 0, 0)` coincides unconditionally with the canonical
connection `canonicalConnection S`. -/
theorem fourParamConnection_zero_eq_canonicalConnection :
    fourParamConnection S 0 0 0 0 = canonicalConnection S := by
  have heq : fourParamDeformation S 0 0 0 0 = canonicalDeformation S := by
    ext x u v w
    simp [fourParamDeformation_apply, canonicalDeformation_apply]
  rw [fourParamConnection_def, canonicalConnection_eq_connectionOfDeformation, heq]

/-- Explicit formula for the Yano-type connection `yanoConnection S` on an `𝓕₄ ⊕ 𝓕₅`-manifold
(`λ = 0`, `μ = -1` in Eq. (3.4)). -/
theorem yanoConnection_apply_of_isF4PlusF5 (h45 : IsF4PlusF5 S) (hn : 1 ≤ S.halfDim)
    (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    yanoConnection S Y x u =
      S.cov Y x u +
        (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x u (S.φ x (Y x)) • S.ξ x - S.η x (Y x) • S.φ x u) +
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x u (Y x) • S.ξ x - S.η x (Y x) • u) -
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.η x u • Y x - (S.η x u * S.η x (Y x)) • S.ξ x) -
        (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.η x u • S.φ x (Y x)) := by
  rw [yanoConnection_def, fourParamConnection_apply_of_isF4PlusF5 S h45 hn]
  have h1 : (0 : ℝ) + 0 = 0 := by norm_num
  have h2 : (-3 / 4 : ℝ) - 1 / 4 = -1 := by norm_num
  rw [h1, h2]
  simp only [zero_mul, zero_add, neg_one_mul, neg_div, sub_zero, neg_smul]
  abel

/-- Explicit formula for the canonical connection `canonicalConnection S` on an `𝓕₄ ⊕ 𝓕₅`-manifold
(`λ = 0`, `μ = 0` in Eq. (3.4)). -/
theorem canonicalConnection_apply_of_isF4PlusF5 (h45 : IsF4PlusF5 S) (hn : 1 ≤ S.halfDim)
    (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    canonicalConnection S Y x u =
      S.cov Y x u +
        (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x u (S.φ x (Y x)) • S.ξ x - S.η x (Y x) • S.φ x u) +
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x u (Y x) • S.ξ x - S.η x (Y x) • u) := by
  rw [← fourParamConnection_zero_eq_canonicalConnection,
    fourParamConnection_apply_of_isF4PlusF5 S h45 hn]
  simp only [add_zero, sub_zero, zero_mul, zero_div, zero_smul]

end Prop31

section CurvatureDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- Covariant derivative `(∇_u Q)(v, w, z)` of a `(0, 3)`-deformation tensor `Q` with respect
to the Levi-Civita connection `S.cov`. -/
def covDerivDeformation
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] ℝ :=
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  S.cov.hom (S.cov.hom (S.cov.hom (CovariantDerivative.trivial ℝ))) Q x

/-- Evaluation of `covDerivDeformation S Q` on vector fields `V, W, Z` differentiable at `x`:
`(∇_u Q)(V, W, Z) = u(Q(V, W, Z)) - Q(∇_u V, W, Z) - Q(V, ∇_u W, Z) - Q(V, W, ∇_u Z)`. -/
theorem covDerivDeformation_apply
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {x : M}
    (hQ : let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      MDiffAt
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ]
            TangentSpace I z →L[ℝ] ℝ) y (Q y)) x)
    {V W Z : Π y : M, TangentSpace I y}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    covDerivDeformation S Q x u (V x) (W x) (Z x) =
      mvfderiv I (fun y ↦ Q y (V y) (W y) (Z y)) x u -
        Q x (S.cov V x u) (W x) (Z x) -
        Q x (V x) (S.cov W x u) (Z x) -
        Q x (V x) (W x) (S.cov Z x u) := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hQV : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (Q y (V y))) x :=
    hQ.clm_bundle_apply hV
  have hQVW : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (Q y (V y) (W y))) x :=
    hQV.clm_bundle_apply hW
  let cov1 := S.cov.hom (CovariantDerivative.trivial ℝ)
  let cov2 := S.cov.hom cov1
  let cov3 := S.cov.hom cov2
  change cov3 Q x u (V x) (W x) (Z x) = _
  rw [S.cov.hom_apply cov2 hQ hV u]
  simp only [sub_apply]
  rw [S.cov.hom_apply cov1 hQV hW u]
  simp only [sub_apply]
  rw [S.cov.hom_apply (CovariantDerivative.trivial ℝ) hQVW hZ u]
  simp only [CovariantDerivative.trivial_apply]
  ring

omit [FiniteDimensional ℝ E] in
private lemma mdifferentiableAt_trilinear
    {Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hQ : let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ]
            TangentSpace I z →L[ℝ] ℝ) y (Q y)))
    (x : M) :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ]
          TangentSpace I z →L[ℝ] ℝ) y (Q y)) x := by
  intro _ _ _ _ _ _
  exact (hQ x).mdifferentiableAt (by simp)

/-- Eq. (3.7): lowered curvature tensor of a deformed connection `∇' = ∇ + Q`. -/
theorem loweredCurvature_connectionOfDeformation [T2Space M]
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative (connectionOfDeformation S Q) ∞]
    (hQ : let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ]
            TangentSpace I z →L[ℝ] ℝ) y (Q y)))
    (x : M) (u v w z : TangentSpace I x) :
    loweredCurvature S (connectionOfDeformation S Q) x u v w z =
      loweredCurvature S S.cov x u v w z +
        covDerivDeformation S Q x u v w z - covDerivDeformation S Q x v u w z +
        Q x u (deformationEndo S Q x w v) z - Q x v (deformationEndo S Q x w u) z := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  let A := deformationEndo S Q
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (A y)) :=
    contMDiff_deformationEndo S Q hQ
  have _ : _root_.CovariantDerivative.ContMDiffCovariantDerivative (S.cov.addOneForm A) ∞ :=
    contMDiffCovariantDerivative_addOneForm S.cov A hA
  have hAU : CMDiff ∞ (T% fun y ↦ A y (W y) (U y)) :=
    (hA.clm_bundle_apply hW).clm_bundle_apply hU
  have hAV : CMDiff ∞ (T% fun y ↦ A y (W y) (V y)) :=
    (hA.clm_bundle_apply hW).clm_bundle_apply hV
  have hU' : MDiffAt (T% U) x := hU.mdifferentiable (by simp) x
  have hV' : MDiffAt (T% V) x := hV.mdifferentiable (by simp) x
  have hW' : MDiffAt (T% W) x := hW.mdifferentiable (by simp) x
  have hZ' : MDiffAt (T% Z) x := hZ.mdifferentiable (by simp) x
  have hAU' : MDiffAt (T% fun y ↦ A y (W y) (U y)) x := hAU.mdifferentiable (by simp) x
  have hAV' : MDiffAt (T% fun y ↦ A y (W y) (V y)) x := hAV.mdifferentiable (by simp) x
  have hQ_at := mdifferentiableAt_trilinear (I := I) hQ x
  have hmU := S.isMetricCompatible.mvfderiv_eq hAU' hZ' (V x)
  have hmV := S.isMetricCompatible.mvfderiv_eq hAV' hZ' (U x)
  have heqU : (fun y ↦ S.metric y (A y (W y) (U y)) (Z y)) =
      fun y ↦ Q y (U y) (W y) (Z y) := funext fun y ↦ metric_deformationEndo S Q y (W y) (U y) (Z y)
  have heqV : (fun y ↦ S.metric y (A y (W y) (V y)) (Z y)) =
      fun y ↦ Q y (V y) (W y) (Z y) := funext fun y ↦ metric_deformationEndo S Q y (W y) (V y) (Z y)
  rw [heqU] at hmU
  rw [heqV] at hmV
  have hcongr : (connectionOfDeformation S Q).curvatureTensor x =
      (S.cov.addOneForm A).curvatureTensor x :=
    CovariantDerivative.curvatureTensor_congr (cov := connectionOfDeformation S Q)
      (cov' := S.cov.addOneForm A)
      (fun σ _ y ↦ by
        ext a
        rw [connectionOfDeformation_apply, CovariantDerivative.addOneForm_apply, add_apply]) x
  have hcurv := curvatureTensor_addOneForm_apply S A hU hV hW x hAU' hAV'
  simp only [loweredCurvature_apply, hcongr]
  rw [hcurv]
  dsimp only [A] at hmU hmV ⊢
  simp only [map_add, map_sub, add_apply, sub_apply, metric_deformationEndo] at hmU hmV ⊢
  rw [covDerivDeformation_apply S Q hQ_at hV' hW' hZ' (U x),
    covDerivDeformation_apply S Q hQ_at hU' hW' hZ' (V x),
    eq_sub_of_add_eq hmV.symm, eq_sub_of_add_eq hmU.symm]
  ring

end CurvatureDeformation

section PiTensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

private def mkBilinWedge {x : M}
    (B₁ B₂ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun v :=
        { toFun w :=
            { toFun z := B₁ v w * B₂ u z - B₁ u w * B₂ v z
              map_add' _ _ := by simp only [map_add]; ring
              map_smul' _ _ := by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' _ _ := by
            ext z; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]; ring
          map_smul' _ _ := by
            ext z; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
              map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' _ _ := by
        ext w z
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_apply]
        ring
      map_smul' _ _ := by
        ext w z
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' _ _ := by
    ext v w z
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_apply]
    ring
  map_smul' _ _ := by
    ext v w z
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mkBilinWedge_apply {x : M}
    (B₁ B₂ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (u v w z : TangentSpace I x) :
    mkBilinWedge (I := I) B₁ B₂ u v w z = B₁ v w * B₂ u z - B₁ u w * B₂ v z := rfl

/-- The curvature-like `(0, 4)`-tensor `π₁(x, y, z, u) = g(y, z)g(x, u) - g(x, z)g(y, u)`. -/
def piTensor1 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ :=
  mkBilinWedge (I := I) (S.metric x) (S.metric x)

theorem piTensor1_def (x : M) (u v w z : TangentSpace I x) :
    piTensor1 S x u v w z = S.metric x v w * S.metric x u z - S.metric x u w * S.metric x v z := by
  simp only [piTensor1, mkBilinWedge_apply]

@[simp, grind =]
theorem piTensor1_apply (x : M) (u v w z : TangentSpace I x) :
    piTensor1 S x u v w z = S.metric x v w * S.metric x u z - S.metric x u w * S.metric x v z :=
  piTensor1_def S x u v w z

/-- The curvature-like `(0, 4)`-tensor
`π₂(x, y, z, u) = g(y, φ z)g(x, φ u) - g(x, φ z)g(y, φ u)`. -/
def piTensor2 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ :=
  mkBilinWedge (I := I) ((S.metric x).comp (S.φCLM x)) ((S.metric x).comp (S.φCLM x))

theorem piTensor2_def (x : M) (u v w z : TangentSpace I x) :
    piTensor2 S x u v w z =
      S.metric x v (S.φ x w) * S.metric x u (S.φ x z) -
        S.metric x u (S.φ x w) * S.metric x v (S.φ x z) := by
  simp only [piTensor2, mkBilinWedge_apply, ContinuousLinearMap.comp_apply, S.φCLM_apply,
    S.metric_φ_apply]

@[simp, grind =]
theorem piTensor2_apply (x : M) (u v w z : TangentSpace I x) :
    piTensor2 S x u v w z =
      S.metric x v (S.φ x w) * S.metric x u (S.φ x z) -
        S.metric x u (S.φ x w) * S.metric x v (S.φ x z) := piTensor2_def S x u v w z

/-- The curvature-like `(0, 4)`-tensor
`π₃(x, y, z, u) = -g(y, z)g(x, φ u) + g(x, z)g(y, φ u) - g(x, u)g(y, φ z) + g(y, u)g(x, φ z)`. -/
def piTensor3 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ :=
  -mkBilinWedge (I := I) (S.metric x) ((S.metric x).comp (S.φCLM x)) -
    mkBilinWedge (I := I) ((S.metric x).comp (S.φCLM x)) (S.metric x)

theorem piTensor3_def (x : M) (u v w z : TangentSpace I x) :
    piTensor3 S x u v w z =
      -S.metric x v w * S.metric x u (S.φ x z) + S.metric x u w * S.metric x v (S.φ x z) -
        S.metric x u z * S.metric x v (S.φ x w) + S.metric x v z * S.metric x u (S.φ x w) := by
  simp only [piTensor3, LinearMap.sub_apply, LinearMap.neg_apply, mkBilinWedge_apply,
    ContinuousLinearMap.comp_apply, S.φCLM_apply, S.metric_φ_apply]
  ring

@[simp, grind =]
theorem piTensor3_apply (x : M) (u v w z : TangentSpace I x) :
    piTensor3 S x u v w z =
      -S.metric x v w * S.metric x u (S.φ x z) + S.metric x u w * S.metric x v (S.φ x z) -
        S.metric x u z * S.metric x v (S.φ x w) + S.metric x v z * S.metric x u (S.φ x w) :=
  piTensor3_def S x u v w z

/-- The curvature-like `(0, 4)`-tensor
`π₄(x, y, z, u) = g(y, z)η(x)η(u) - g(x, z)η(y)η(u) + g(x, u)η(y)η(z) - g(y, u)η(x)η(z)`. -/
def piTensor4 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ :=
  mkBilinWedge (I := I) (S.metric x) (S.etaTensor x) +
    mkBilinWedge (I := I) (S.etaTensor x) (S.metric x)

theorem piTensor4_def (x : M) (u v w z : TangentSpace I x) :
    piTensor4 S x u v w z =
      S.metric x v w * S.η x u * S.η x z - S.metric x u w * S.η x v * S.η x z +
        S.metric x u z * S.η x v * S.η x w - S.metric x v z * S.η x u * S.η x w := by
  simp only [piTensor4, LinearMap.add_apply, mkBilinWedge_apply, S.etaTensor_apply]
  ring

@[simp, grind =]
theorem piTensor4_apply (x : M) (u v w z : TangentSpace I x) :
    piTensor4 S x u v w z =
      S.metric x v w * S.η x u * S.η x z - S.metric x u w * S.η x v * S.η x z +
        S.metric x u z * S.η x v * S.η x w - S.metric x v z * S.η x u * S.η x w :=
  piTensor4_def S x u v w z

/-- The curvature-like `(0, 4)`-tensor
`π₅(x, y, z, u) = g(y, φ z)η(x)η(u) - g(x, φ z)η(y)η(u) + g(x, φ u)η(y)η(z) - g(y, φ u)η(x)η(z)`. -/
def piTensor5 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ :=
  mkBilinWedge (I := I) ((S.metric x).comp (S.φCLM x)) (S.etaTensor x) +
    mkBilinWedge (I := I) (S.etaTensor x) ((S.metric x).comp (S.φCLM x))

theorem piTensor5_def (x : M) (u v w z : TangentSpace I x) :
    piTensor5 S x u v w z =
      S.metric x v (S.φ x w) * S.η x u * S.η x z - S.metric x u (S.φ x w) * S.η x v * S.η x z +
        S.metric x u (S.φ x z) * S.η x v * S.η x w -
        S.metric x v (S.φ x z) * S.η x u * S.η x w := by
  simp only [piTensor5, LinearMap.add_apply, mkBilinWedge_apply, ContinuousLinearMap.comp_apply,
    S.φCLM_apply, S.metric_φ_apply, S.etaTensor_apply]
  ring

@[simp, grind =]
theorem piTensor5_apply (x : M) (u v w z : TangentSpace I x) :
    piTensor5 S x u v w z =
      S.metric x v (S.φ x w) * S.η x u * S.η x z - S.metric x u (S.φ x w) * S.η x v * S.η x z +
        S.metric x u (S.φ x z) * S.η x v * S.η x w - S.metric x v (S.φ x z) * S.η x u * S.η x w :=
  piTensor5_def S x u v w z

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma isCurvatureLike_mkBilinWedge_self
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : ∀ x u v, B x u v = B x v u) :
    IsCurvatureLike (I := I) (fun x ↦ mkBilinWedge (I := I) (B x) (B x)) := by
  rw [isCurvatureLike_iff]
  refine ⟨fun x u v w z ↦ ?_, fun x u v w z ↦ ?_, fun x u v w z ↦ ?_⟩ <;>
    simp only [mkBilinWedge_apply]
  · ring
  · ring
  · rw [hB x v w, hB x w u, hB x u v]; ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma isCurvatureLike_mkBilinWedge_symm
    (B₁ B₂ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB₁ : ∀ x u v, B₁ x u v = B₁ x v u) (hB₂ : ∀ x u v, B₂ x u v = B₂ x v u) :
    IsCurvatureLike (I := I) (fun x ↦
      mkBilinWedge (I := I) (B₁ x) (B₂ x) + mkBilinWedge (I := I) (B₂ x) (B₁ x)) := by
  rw [isCurvatureLike_iff]
  refine ⟨fun x u v w z ↦ ?_, fun x u v w z ↦ ?_, fun x u v w z ↦ ?_⟩ <;>
    simp only [LinearMap.add_apply, mkBilinWedge_apply]
  · ring
  · ring
  · rw [hB₁ x v w, hB₁ x w u, hB₁ x u v, hB₂ x v w, hB₂ x w u, hB₂ x u v]; ring

private lemma metric_comp_φ_symm (x : M) (u v : TangentSpace I x) :
    ((S.metric x).comp (S.φCLM x)) u v = ((S.metric x).comp (S.φCLM x)) v u := by
  simp only [ContinuousLinearMap.comp_apply, S.φCLM_apply, S.metric_φ_apply]
  rw [S.metric.apply_comm, S.metric_φ_apply]

/-- `piTensor1 S` is a curvature-like `(0, 4)`-tensor. -/
theorem isCurvatureLike_piTensor1 : IsCurvatureLike (I := I) (piTensor1 S) :=
  isCurvatureLike_mkBilinWedge_self S.metric S.metric.apply_comm

/-- `piTensor2 S` is a curvature-like `(0, 4)`-tensor. -/
theorem isCurvatureLike_piTensor2 : IsCurvatureLike (I := I) (piTensor2 S) :=
  isCurvatureLike_mkBilinWedge_self (fun x ↦ (S.metric x).comp (S.φCLM x))
    (metric_comp_φ_symm S)

/-- `piTensor3 S` is a curvature-like `(0, 4)`-tensor. -/
theorem isCurvatureLike_piTensor3 : IsCurvatureLike (I := I) (piTensor3 S) := by
  have h := IsCurvatureLike.smul (fun _ : M ↦ (-1 : ℝ))
    (isCurvatureLike_mkBilinWedge_symm S.metric (fun x ↦ (S.metric x).comp (S.φCLM x))
      S.metric.apply_comm (metric_comp_φ_symm S))
  convert h using 1
  ext x u v w z
  simp only [piTensor3_apply, LinearMap.smul_apply, LinearMap.add_apply,
    mkBilinWedge_apply, ContinuousLinearMap.comp_apply, S.φCLM_apply, S.metric_φ_apply,
    smul_eq_mul]
  ring

/-- `piTensor4 S` is a curvature-like `(0, 4)`-tensor. -/
theorem isCurvatureLike_piTensor4 : IsCurvatureLike (I := I) (piTensor4 S) :=
  isCurvatureLike_mkBilinWedge_symm S.metric S.etaTensor S.metric.apply_comm
    (fun x u v ↦ by simp only [S.etaTensor_apply, mul_comm])

/-- `piTensor5 S` is a curvature-like `(0, 4)`-tensor. -/
theorem isCurvatureLike_piTensor5 : IsCurvatureLike (I := I) (piTensor5 S) :=
  isCurvatureLike_mkBilinWedge_symm (fun x ↦ (S.metric x).comp (S.φCLM x)) S.etaTensor
    (metric_comp_φ_symm S) (fun x u v ↦ by simp only [S.etaTensor_apply, mul_comm])

end PiTensors

section Prop32

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

private lemma mvfderiv_metric_φ_right {A B : Π y : M, TangentSpace I y} {x : M}
    (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.metric y (A y) (S.φ y (B y))) x u =
      S.tensorF x u (B x) (A x) +
        S.metric x (S.cov A x u) (S.φ x (B x)) +
        S.metric x (A x) (S.φ x (S.cov B x u)) := by
  have hm := S.isMetricCompatible.mvfderiv_eq hA (S.mdifferentiableAt_φ_apply hB) u
  have hc : S.cov (fun y ↦ S.φ y (B y)) x u =
      S.covDerivPhi x u (B x) + S.φ x (S.cov B x u) :=
    eq_add_of_sub_eq (S.covDerivPhi_apply hB u).symm
  rw [hm, hc, map_add, S.metric.apply_comm x (A x) (S.covDerivPhi x u (B x)),
    ← S.tensorF_apply_eq]
  ring

private lemma covDeriv_fourParamDeformation_of_isF4ZeroPlusF5Zero [T2Space M]
    (h45 : IsF4ZeroPlusF5Zero S) (hn : 1 ≤ S.halfDim) (s₁ s₂ s₃ s₄ : ℝ)
    (x : M) (u v w z : TangentSpace I x) :
    let Q := fourParamDeformation S s₁ s₂ s₃ s₄
    let a := S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))
    let b := S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))
    let c := (s₁ + s₄) * a + (s₃ - s₂) * b
    let d := (s₃ - s₂) * a - (s₁ + s₄) * b
    let da := mvfderiv I (fun y ↦ S.leeFormTheta y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ))
    let db := mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ))
    let dc := (s₁ + s₄) * da + (s₃ - s₂) * db
    let dd := (s₃ - s₂) * da - (s₁ + s₄) * db
    let gξ (t : TangentSpace I x) := S.metric x (S.cov S.ξ x u) t
    covDerivDeformation S Q x u v w z =
      (da * S.η x u) * (S.metric x v (S.φ x w) * S.η x z - S.metric x v (S.φ x z) * S.η x w) +
      a * (S.tensorF x u w v * S.η x z + S.metric x v (S.φ x w) * gξ z -
        S.tensorF x u z v * S.η x w - S.metric x v (S.φ x z) * gξ w) +
      (db * S.η x u) * (S.metric x v w * S.η x z - S.metric x v z * S.η x w) +
      b * (S.metric x v w * gξ z - S.metric x v z * gξ w) +
      (dc * S.η x u) * ((S.metric x w z - S.η x w * S.η x z) * S.η x v) +
      c * ((S.metric x w z - S.η x w * S.η x z) * gξ v -
        (gξ w * S.η x z + S.η x w * gξ z) * S.η x v) +
      (dd * S.η x u) * (S.metric x w (S.φ x z) * S.η x v) +
      d * (S.tensorF x u z w * S.η x v + S.metric x w (S.φ x z) * gξ v) := by
  intro Q a b c d da db dc dd gξ
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hV' : MDiffAt (T% V) x := hV.mdifferentiable (by simp) x
  have hW' : MDiffAt (T% W) x := hW.mdifferentiable (by simp) x
  have hZ' : MDiffAt (T% Z) x := hZ.mdifferentiable (by simp) x
  have hQ_at := mdifferentiableAt_trilinear (I := I)
    (contMDiff_fourParamDeformation S s₁ s₂ s₃ s₄) x
  let af : M → ℝ := fun y ↦ (2 * (S.halfDim : ℝ))⁻¹ * S.leeFormTheta y (S.ξ y)
  let bf : M → ℝ := fun y ↦ (2 * (S.halfDim : ℝ))⁻¹ * S.leeFormThetaStar y (S.ξ y)
  let cf : M → ℝ := fun y ↦ (s₁ + s₄) * af y + (s₃ - s₂) * bf y
  let df : M → ℝ := fun y ↦ (s₃ - s₂) * af y - (s₁ + s₄) * bf y
  have hθd := mdifferentiableAt_leeFormTheta_apply S (S.mdifferentiableAt_ξ x)
  have hθsd := mdifferentiableAt_leeFormThetaStar_apply S (S.mdifferentiableAt_ξ x)
  have haf : MDiffAt af x := hθd.const_smul _
  have hbf : MDiffAt bf x := hθsd.const_smul _
  have hcf : MDiffAt cf x := (haf.const_smul _).add (hbf.const_smul _)
  have hdf : MDiffAt df x := (haf.const_smul _).sub (hbf.const_smul _)
  have hmaf : mvfderiv I af x u = da * S.η x u := by
    change mvfderiv I (fun y ↦ (2 * (S.halfDim : ℝ))⁻¹ • S.leeFormTheta y (S.ξ y)) x u = _
    rw [mvfderiv_const_smul hθd _, smul_apply, smul_eq_mul, h45.mvfderiv_leeFormTheta_ξ x u]
    dsimp only [da]; ring
  have hmbf : mvfderiv I bf x u = db * S.η x u := by
    change mvfderiv I (fun y ↦ (2 * (S.halfDim : ℝ))⁻¹ • S.leeFormThetaStar y (S.ξ y)) x u = _
    rw [mvfderiv_const_smul hθsd _, smul_apply, smul_eq_mul,
      h45.mvfderiv_leeFormThetaStar_ξ x u]
    dsimp only [db]; ring
  have hmcf : mvfderiv I cf x u = dc * S.η x u := by
    have hc₁ : MDiffAt (fun y ↦ (s₁ + s₄) • af y) x := haf.const_smul _
    have hc₂ : MDiffAt (fun y ↦ (s₃ - s₂) • bf y) x := hbf.const_smul _
    change mvfderiv I (fun y ↦ (s₁ + s₄) • af y + (s₃ - s₂) • bf y) x u = _
    rw [mvfderiv_fun_add hc₁ hc₂, add_apply, mvfderiv_const_smul haf _,
      mvfderiv_const_smul hbf _, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hmaf, hmbf]
    dsimp only [dc]; ring
  have hmdf : mvfderiv I df x u = dd * S.η x u := by
    have hd₁ : MDiffAt (fun y ↦ (s₃ - s₂) • af y) x := haf.const_smul _
    have hd₂ : MDiffAt (fun y ↦ (s₁ + s₄) • bf y) x := hbf.const_smul _
    change mvfderiv I (fun y ↦ (s₃ - s₂) • af y - (s₁ + s₄) • bf y) x u = _
    rw [mvfderiv_fun_sub hd₁ hd₂, sub_apply, mvfderiv_const_smul haf _,
      mvfderiv_const_smul hbf _, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hmaf, hmbf]
    dsimp only [dd]; ring
  let f₁ : M → ℝ := fun y ↦
    S.metric y (V y) (S.φ y (W y)) * S.η y (Z y) - S.metric y (V y) (S.φ y (Z y)) * S.η y (W y)
  let f₂ : M → ℝ := fun y ↦
    S.metric y (V y) (W y) * S.η y (Z y) - S.metric y (V y) (Z y) * S.η y (W y)
  let f₃ : M → ℝ := fun y ↦ (S.metric y (W y) (Z y) - S.η y (W y) * S.η y (Z y)) * S.η y (V y)
  let f₄ : M → ℝ := fun y ↦ S.metric y (W y) (S.φ y (Z y)) * S.η y (V y)
  have hmVW := S.metric.mdifferentiableAt_apply hV' hW'
  have hmVZ := S.metric.mdifferentiableAt_apply hV' hZ'
  have hmWZ := S.metric.mdifferentiableAt_apply hW' hZ'
  have hmVφW := S.metric.mdifferentiableAt_apply hV' (S.mdifferentiableAt_φ_apply hW')
  have hmVφZ := S.metric.mdifferentiableAt_apply hV' (S.mdifferentiableAt_φ_apply hZ')
  have hmWφZ := S.metric.mdifferentiableAt_apply hW' (S.mdifferentiableAt_φ_apply hZ')
  have hηV := S.mdifferentiableAt_η_apply hV'
  have hηW := S.mdifferentiableAt_η_apply hW'
  have hηZ := S.mdifferentiableAt_η_apply hZ'
  have hf₁a : MDiffAt (fun y ↦ S.metric y (V y) (S.φ y (W y)) * S.η y (Z y)) x :=
    hmVφW.mul hηZ
  have hf₁b : MDiffAt (fun y ↦ S.metric y (V y) (S.φ y (Z y)) * S.η y (W y)) x :=
    hmVφZ.mul hηW
  have hf₂a : MDiffAt (fun y ↦ S.metric y (V y) (W y) * S.η y (Z y)) x := hmVW.mul hηZ
  have hf₂b : MDiffAt (fun y ↦ S.metric y (V y) (Z y) * S.η y (W y)) x := hmVZ.mul hηW
  have hf₃b : MDiffAt (fun y ↦ S.η y (W y) * S.η y (Z y)) x := hηW.mul hηZ
  have hf₃a : MDiffAt (fun y ↦ S.metric y (W y) (Z y) - S.η y (W y) * S.η y (Z y)) x :=
    hmWZ.sub hf₃b
  have hf₁ : MDiffAt f₁ x := hf₁a.sub hf₁b
  have hf₂ : MDiffAt f₂ x := hf₂a.sub hf₂b
  have hf₃ : MDiffAt f₃ x := hf₃a.mul hηV
  have hf₄ : MDiffAt f₄ x := hmWφZ.mul hηV
  let t₁ : M → ℝ := fun y ↦ af y * f₁ y
  let t₂ : M → ℝ := fun y ↦ bf y * f₂ y
  let t₃ : M → ℝ := fun y ↦ cf y * f₃ y
  let t₄ : M → ℝ := fun y ↦ df y * f₄ y
  have ht₁ : MDiffAt t₁ x := haf.mul hf₁
  have ht₂ : MDiffAt t₂ x := hbf.mul hf₂
  have ht₃ : MDiffAt t₃ x := hcf.mul hf₃
  have ht₄ : MDiffAt t₄ x := hdf.mul hf₄
  have ht₁₂ : MDiffAt (fun y ↦ t₁ y + t₂ y) x := ht₁.add ht₂
  have ht₁₂₃ : MDiffAt (fun y ↦ (t₁ y + t₂ y) + t₃ y) x := ht₁₂.add ht₃
  have hQfun : (fun y ↦ Q y (V y) (W y) (Z y)) =
      fun y ↦ ((t₁ y + t₂ y) + t₃ y) + t₄ y := by
    ext y
    rw [fourParamDeformation_eq_of_isF4PlusF5 S h45.1 hn s₁ s₂ s₃ s₄]
    simp only [t₁, t₂, t₃, t₄, af, bf, cf, df, f₁, f₂, f₃, f₄, div_eq_inv_mul,
      S.metric_φ_apply y (V y) (Z y), S.metric_φ_apply y (W y) (Z y)]
    ring
  rw [covDerivDeformation_apply S Q hQ_at hV' hW' hZ' u, hQfun,
    mvfderiv_fun_add ht₁₂₃ ht₄, mvfderiv_fun_add ht₁₂ ht₃, mvfderiv_fun_add ht₁ ht₂]
  simp only [add_apply]
  dsimp only [t₁, t₂, t₃, t₄]
  rw [mvfderiv_fun_mul haf hf₁, mvfderiv_fun_mul hbf hf₂,
    mvfderiv_fun_mul hcf hf₃, mvfderiv_fun_mul hdf hf₄]
  simp only [add_apply, smul_apply, smul_eq_mul, hmaf, hmbf, hmcf, hmdf]
  have hmη {A : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) :
      mvfderiv I (fun y ↦ S.η y (A y)) x u = gξ (A x) + S.η x (S.cov A x u) :=
    eq_add_of_sub_eq (S.covDerivEta_eq hA u)
  have hmf₁ : mvfderiv I f₁ x u =
      (S.tensorF x u (W x) (V x) + S.metric x (S.cov V x u) (S.φ x (W x)) +
        S.metric x (V x) (S.φ x (S.cov W x u))) * S.η x (Z x) +
      S.metric x (V x) (S.φ x (W x)) * (gξ (Z x) + S.η x (S.cov Z x u)) -
      ((S.tensorF x u (Z x) (V x) + S.metric x (S.cov V x u) (S.φ x (Z x)) +
        S.metric x (V x) (S.φ x (S.cov Z x u))) * S.η x (W x) +
      S.metric x (V x) (S.φ x (Z x)) * (gξ (W x) + S.η x (S.cov W x u))) := by
    dsimp only [f₁]
    rw [mvfderiv_fun_sub hf₁a hf₁b, sub_apply,
      mvfderiv_fun_mul hmVφW hηZ, mvfderiv_fun_mul hmVφZ hηW,
      add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
      mvfderiv_metric_φ_right S hV' hW' u, mvfderiv_metric_φ_right S hV' hZ' u,
      hmη hZ', hmη hW']
    ring
  have hmf₂ : mvfderiv I f₂ x u =
      (S.metric x (S.cov V x u) (W x) + S.metric x (V x) (S.cov W x u)) * S.η x (Z x) +
      S.metric x (V x) (W x) * (gξ (Z x) + S.η x (S.cov Z x u)) -
      ((S.metric x (S.cov V x u) (Z x) + S.metric x (V x) (S.cov Z x u)) * S.η x (W x) +
      S.metric x (V x) (Z x) * (gξ (W x) + S.η x (S.cov W x u))) := by
    dsimp only [f₂]
    rw [mvfderiv_fun_sub hf₂a hf₂b, sub_apply,
      mvfderiv_fun_mul hmVW hηZ, mvfderiv_fun_mul hmVZ hηW,
      add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
      S.isMetricCompatible.mvfderiv_eq hV' hW' u, S.isMetricCompatible.mvfderiv_eq hV' hZ' u,
      hmη hZ', hmη hW']
    ring
  have hmf₃ : mvfderiv I f₃ x u =
      ((S.metric x (S.cov W x u) (Z x) + S.metric x (W x) (S.cov Z x u)) -
        ((gξ (W x) + S.η x (S.cov W x u)) * S.η x (Z x) +
          S.η x (W x) * (gξ (Z x) + S.η x (S.cov Z x u)))) * S.η x (V x) +
      (S.metric x (W x) (Z x) - S.η x (W x) * S.η x (Z x)) *
        (gξ (V x) + S.η x (S.cov V x u)) := by
    dsimp only [f₃]
    rw [mvfderiv_fun_mul hf₃a hηV, add_apply, smul_apply, smul_apply, smul_eq_mul,
      mvfderiv_fun_sub hmWZ hf₃b, sub_apply, S.isMetricCompatible.mvfderiv_eq hW' hZ' u,
      mvfderiv_fun_mul hηW hηZ, add_apply, smul_apply, smul_apply, smul_eq_mul,
      hmη hV', hmη hW', hmη hZ']
    ring
  have hmf₄ : mvfderiv I f₄ x u =
      (S.tensorF x u (Z x) (W x) + S.metric x (S.cov W x u) (S.φ x (Z x)) +
        S.metric x (W x) (S.φ x (S.cov Z x u))) * S.η x (V x) +
      S.metric x (W x) (S.φ x (Z x)) * (gξ (V x) + S.η x (S.cov V x u)) := by
    dsimp only [f₄]
    rw [mvfderiv_fun_mul hmWφZ hηV, add_apply, smul_apply, smul_apply, smul_eq_mul,
      mvfderiv_metric_φ_right S hW' hZ' u, hmη hV']
    ring
  rw [hmf₁, hmf₂, hmf₃, hmf₄]
  dsimp only [Q]
  rw [fourParamDeformation_eq_of_isF4PlusF5 S h45.1 hn s₁ s₂ s₃ s₄ x (S.cov V x u) (W x) (Z x),
    fourParamDeformation_eq_of_isF4PlusF5 S h45.1 hn s₁ s₂ s₃ s₄ x (V x) (S.cov W x u) (Z x),
    fourParamDeformation_eq_of_isF4PlusF5 S h45.1 hn s₁ s₂ s₃ s₄ x (V x) (W x) (S.cov Z x u)]
  simp only [S.metric_φ_apply x (S.cov V x u) (Z x), S.metric_φ_apply x (V x) (S.cov Z x u),
    S.metric_φ_apply x (S.cov W x u) (Z x), S.metric_φ_apply x (W x) (S.cov Z x u)]
  dsimp only [af, bf, cf, df, f₁, f₂, f₃, f₄, a, b, c, d]
  simp only [div_eq_inv_mul, S.metric_φ_apply x (V x) (Z x), S.metric_φ_apply x (W x) (Z x)]
  ring

private lemma metric_φ_comm (x : M) (a b : TangentSpace I x) :
    S.metric x b (S.φ x a) = S.metric x a (S.φ x b) := by
  rw [S.metric.apply_comm, S.metric_φ_apply]

private lemma quadTerm_fourParamDeformation_of_isF4PlusF5 (h45 : IsF4PlusF5 S) (hn : 1 ≤ S.halfDim)
    (s₁ s₂ s₃ s₄ : ℝ) (x : M) (u v w z : TangentSpace I x) :
    let Q := fourParamDeformation S s₁ s₂ s₃ s₄
    let a := S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))
    let b := S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))
    let c := (s₁ + s₄) * a + (s₃ - s₂) * b
    let d := (s₃ - s₂) * a - (s₁ + s₄) * b
    Q x u (deformationEndo S Q x w v) z =
      a * (a * (S.η x w * (S.metric x u v - S.η x u * S.η x v) * S.η x z -
            S.metric x u (S.φ x z) * S.metric x v (S.φ x w)) +
          b * (-S.η x w * S.metric x u (S.φ x v) * S.η x z -
            S.metric x u (S.φ x z) * (S.metric x v w - S.η x v * S.η x w)) +
          c * S.η x v * S.metric x u (S.φ x w) * S.η x z -
          d * S.η x v * (S.metric x u w - S.η x u * S.η x w) * S.η x z) +
      b * (a * ((S.metric x v (S.φ x w) * S.η x u - S.η x w * S.metric x u (S.φ x v)) * S.η x z -
            S.metric x u z * S.metric x v (S.φ x w)) +
          b * ((S.metric x v w * S.η x u - S.η x w * S.metric x u v) * S.η x z -
            S.metric x u z * (S.metric x v w - S.η x v * S.η x w)) +
          c * S.η x v * (S.metric x u w - S.η x u * S.η x w) * S.η x z +
          d * S.η x v * S.metric x u (S.φ x w) * S.η x z) +
      c * S.η x u * (-a * S.η x w * S.metric x v (S.φ x z) -
          b * S.η x w * (S.metric x v z - S.η x v * S.η x z) +
          c * S.η x v * (S.metric x w z - S.η x w * S.η x z) +
          d * S.η x v * S.metric x w (S.φ x z)) +
      d * S.η x u * (a * S.η x w * (S.metric x v z - S.η x v * S.η x z) -
          b * S.η x w * S.metric x v (S.φ x z) +
          c * S.η x v * S.metric x w (S.φ x z) -
          d * S.η x v * (S.metric x w z - S.η x w * S.η x z)) := by
  intro Q a b c d
  dsimp only [Q]
  rw [fourParamDeformation_eq_of_isF4PlusF5 S h45 hn s₁ s₂ s₃ s₄,
    deformationEndo_fourParamDeformation_of_isF4PlusF5 S h45 hn s₁ s₂ s₃ s₄]
  simp only [map_add, map_sub, map_neg, map_smul, add_apply, sub_apply, neg_apply,
    smul_apply, smul_eq_mul, S.η_φ, S.η_ξ, S.φ_ξ, S.φ_apply_φ, map_zero, zero_apply,
    S.metric_apply_ξ, S.metric_ξ_apply, S.metric_φ_apply]
  dsimp only [a, b, c, d]
  ring

private lemma loweredCurvature_congr [T2Space M]
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov' ∞]
    (h : cov = cov') (x : M) (u v w z : TangentSpace I x) :
    loweredCurvature S cov x u v w z = loweredCurvature S cov' x u v w z := by
  simp only [loweredCurvature_apply]
  rw [CovariantDerivative.curvatureTensor_congr (cov := cov) (cov' := cov')
    (fun _ _ _ ↦ by rw [h]) x]

/-- **Proposition 3.2** (Eq. (3.5)): on an `𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold of dimension `2n + 1 ≥ 3`,
every connection in the `2`-parameter family Eq. (3.4) has lowered curvature tensor independent
of `s₁, s₂, s₃, s₄`. -/
theorem loweredCurvature_fourParamConnection_eq_of_isF4ZeroPlusF5Zero
    (h45 : IsF4ZeroPlusF5Zero S) (hn : 1 ≤ S.halfDim) [T2Space M]
    (s₁ s₂ s₃ s₄ : ℝ) (x : M) (u v w z : TangentSpace I x) :
    loweredCurvature S (fourParamConnection S s₁ s₂ s₃ s₄) x u v w z =
      loweredCurvature S S.cov x u v w z +
        (mvfderiv I (fun y ↦ S.leeFormTheta y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          piTensor5 S x u v w z +
        (mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          piTensor4 S x u v w z +
        (S.leeFormTheta x (S.ξ x) ^ 2 / (4 * (S.halfDim : ℝ) ^ 2)) *
          (piTensor2 S x u v w z - piTensor4 S x u v w z) +
        (S.leeFormThetaStar x (S.ξ x) ^ 2 / (4 * (S.halfDim : ℝ) ^ 2)) *
          piTensor1 S x u v w z -
        (S.leeFormTheta x (S.ξ x) * S.leeFormThetaStar x (S.ξ x) /
          (4 * (S.halfDim : ℝ) ^ 2)) *
          (piTensor3 S x u v w z - piTensor5 S x u v w z) := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by positivity
  have _ : _root_.CovariantDerivative.ContMDiffCovariantDerivative
      (connectionOfDeformation S (fourParamDeformation S s₁ s₂ s₃ s₄)) ∞ :=
    contMDiffCovariantDerivative_connectionOfDeformation S _
      (contMDiff_fourParamDeformation S s₁ s₂ s₃ s₄)
  rw [loweredCurvature_congr S (fourParamConnection_def S s₁ s₂ s₃ s₄) x u v w z,
    loweredCurvature_connectionOfDeformation S (fourParamDeformation S s₁ s₂ s₃ s₄)
      (contMDiff_fourParamDeformation S s₁ s₂ s₃ s₄) x u v w z,
    covDeriv_fourParamDeformation_of_isF4ZeroPlusF5Zero S h45 hn s₁ s₂ s₃ s₄ x u v w z,
    covDeriv_fourParamDeformation_of_isF4ZeroPlusF5Zero S h45 hn s₁ s₂ s₃ s₄ x v u w z,
    quadTerm_fourParamDeformation_of_isF4PlusF5 S h45.1 hn s₁ s₂ s₃ s₄ x u v w z,
    quadTerm_fourParamDeformation_of_isF4PlusF5 S h45.1 hn s₁ s₂ s₃ s₄ x v u w z]
  simp only [tensorF_eq_of_isF4PlusF5 h45.1, h45.1.cov_ξ_eq, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, S.metric_φ_φ', S.metric_φ_apply,
    piTensor1_apply, piTensor2_apply, piTensor3_apply, piTensor4_apply, piTensor5_apply]
  simp only [S.metric.apply_comm x v u, metric_φ_comm S x u v]
  field_simp [hn0]
  ring

/-- On an `𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold, every `4`-parameter almost `φ`-connection has the exact same
lowered curvature tensor as the canonical connection. -/
theorem loweredCurvature_fourParamConnection_eq_canonicalConnection
    (h45 : IsF4ZeroPlusF5Zero S) (hn : 1 ≤ S.halfDim) [T2Space M] (s₁ s₂ s₃ s₄ : ℝ) :
    loweredCurvature S (fourParamConnection S s₁ s₂ s₃ s₄) =
      loweredCurvature S (canonicalConnection S) := by
  ext x u v w z
  rw [← loweredCurvature_congr S (fourParamConnection_zero_eq_canonicalConnection S) x u v w z,
    loweredCurvature_fourParamConnection_eq_of_isF4ZeroPlusF5Zero S h45 hn s₁ s₂ s₃ s₄,
    loweredCurvature_fourParamConnection_eq_of_isF4ZeroPlusF5Zero S h45 hn 0 0 0 0]

/-- Manev's curvature formula (Manev, 2001; `main.tex:561–564`): explicit lowered curvature
tensor Eq. (3.5) of the canonical connection `canonicalConnection S` (`λ = μ = 0`) on an
`𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold. -/
theorem loweredCurvature_canonicalConnection_eq_of_isF4ZeroPlusF5Zero
    (h45 : IsF4ZeroPlusF5Zero S) (hn : 1 ≤ S.halfDim) [T2Space M]
    (x : M) (u v w z : TangentSpace I x) :
    loweredCurvature S (canonicalConnection S) x u v w z =
      loweredCurvature S S.cov x u v w z +
        (mvfderiv I (fun y ↦ S.leeFormTheta y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          piTensor5 S x u v w z +
        (mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          piTensor4 S x u v w z +
        (S.leeFormTheta x (S.ξ x) ^ 2 / (4 * (S.halfDim : ℝ) ^ 2)) *
          (piTensor2 S x u v w z - piTensor4 S x u v w z) +
        (S.leeFormThetaStar x (S.ξ x) ^ 2 / (4 * (S.halfDim : ℝ) ^ 2)) *
          piTensor1 S x u v w z -
        (S.leeFormTheta x (S.ξ x) * S.leeFormThetaStar x (S.ξ x) /
          (4 * (S.halfDim : ℝ) ^ 2)) *
          (piTensor3 S x u v w z - piTensor5 S x u v w z) := by
  rw [← loweredCurvature_congr S (fourParamConnection_zero_eq_canonicalConnection S) x u v w z]
  exact loweredCurvature_fourParamConnection_eq_of_isF4ZeroPlusF5Zero S h45 hn 0 0 0 0 x u v w z

private lemma IsNaturalConnection.curvatureTensor_φ [T2Space M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnat : IsNaturalConnection S cov) (x : M) (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v (S.φ x w) = S.φ x (cov.curvatureTensor x u v w) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hphi : ∀ {Y : Π y : M, TangentSpace I y} {x : M},
      MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
        cov (fun y ↦ S.φ y (Y y)) x u = S.φ x (cov Y x u) := fun {Y x} hY u ↦
    (isAlmostPhiConnection_iff S cov).1 ((isNaturalConnection_iff S cov).1 hnat).1 hY u
  have h1 : (fun y ↦ cov (fun z ↦ S.φ z (W z)) y (Y y)) =
      fun y ↦ S.φ y (cov W y (Y y)) :=
    funext fun y ↦ hphi (hW.mdifferentiable (by simp) y) (Y y)
  have h2 : (fun y ↦ cov (fun z ↦ S.φ z (W z)) y (X y)) =
      fun y ↦ S.φ y (cov W y (X y)) :=
    funext fun y ↦ hphi (hW.mdifferentiable (by simp) y) (X y)
  have hcY := (_root_.CovariantDerivative.contMDiff_apply cov hY hW).mdifferentiable (by simp) x
  have hcX := (_root_.CovariantDerivative.contMDiff_apply cov hX hW).mdifferentiable (by simp) x
  rw [cov.curvatureTensor_apply x hX hY (S.contMDiff_φ_apply hW),
    cov.curvatureTensor_apply x hX hY hW, CovariantDerivative.curvatureOperator_apply,
    CovariantDerivative.curvatureOperator_apply, h1, h2, hphi hcY (X x), hphi hcX (Y x),
    hphi (hW.mdifferentiable (by simp) x) (mlieBracket I X Y x)]
  simp only [map_sub]

private lemma IsNaturalConnection.curvatureTensor_ξ [T2Space M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnat : IsNaturalConnection S cov) (x : M) (u v : TangentSpace I x) :
    cov.curvatureTensor x u v (S.ξ x) = 0 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hξ := ((isAlmostContactConnection_iff S cov).1 hnat.isAlmostContactConnection).2.1
  have h1 : (fun y ↦ cov S.ξ y (Y y)) = 0 := funext fun y ↦ hξ y (Y y)
  have h2 : (fun y ↦ cov S.ξ y (X y)) = 0 := funext fun y ↦ hξ y (X y)
  have hcontξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [cov.curvatureTensor_apply x hX hY hcontξ,
    CovariantDerivative.curvatureOperator_apply, h1, h2, cov.zero, Pi.zero_apply,
    zero_apply, hξ x (mlieBracket I X Y x)]
  simp

private lemma IsNaturalConnection.loweredCurvature_φ_φ [T2Space M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnat : IsNaturalConnection S cov) (x : M) (u v w z : TangentSpace I x) :
    loweredCurvature S cov x u v (S.φ x w) (S.φ x z) = -loweredCurvature S cov x u v w z := by
  have hcompat := ((isNaturalConnection_iff S cov).1 hnat).2.2
  have hη : S.η x (cov.curvatureTensor x u v w) = 0 := by
    rw [← S.metric_ξ_apply, S.metric.apply_comm,
      hcompat.apply_curvatureTensor_eq_neg x u v w (S.ξ x),
      hnat.curvatureTensor_ξ S x u v, map_zero, neg_zero]
  rw [loweredCurvature_apply, loweredCurvature_apply, hnat.curvatureTensor_φ S x u v w,
    S.metric_φ_φ', hη, zero_mul, add_zero]

/-- On an `𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold of dimension `2n + 1 ≥ 3`, the lowered curvature tensor of the
canonical connection is of `φ`-Kähler-type. -/
theorem isPhiKahlerType_loweredCurvature_canonicalConnection_of_isF4ZeroPlusF5Zero
    (h45 : IsF4ZeroPlusF5Zero S) (hn : 1 ≤ S.halfDim) [T2Space M] :
    IsPhiKahlerType S (loweredCurvature S (canonicalConnection S)) := by
  let c₅ (x : M) : ℝ :=
    mvfderiv I (fun y ↦ S.leeFormTheta y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ))
  let c₄ (x : M) : ℝ :=
    mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ))
  let c₂₄ (x : M) : ℝ := S.leeFormTheta x (S.ξ x) ^ 2 / (4 * (S.halfDim : ℝ) ^ 2)
  let c₁ (x : M) : ℝ := S.leeFormThetaStar x (S.ξ x) ^ 2 / (4 * (S.halfDim : ℝ) ^ 2)
  let c₃₅ (x : M) : ℝ :=
    S.leeFormTheta x (S.ξ x) * S.leeFormThetaStar x (S.ξ x) / (4 * (S.halfDim : ℝ) ^ 2)
  let d₂₄ := piTensor2 S - piTensor4 S
  let d₃₅ := piTensor3 S - piTensor5 S
  let L_rhs (x : M) :=
    loweredCurvature S S.cov x + c₅ x • piTensor5 S x + c₄ x • piTensor4 S x +
      c₂₄ x • d₂₄ x + c₁ x • piTensor1 S x - c₃₅ x • d₃₅ x
  have hcurv_rhs : IsCurvatureLike (I := I) L_rhs := by
    dsimp only [L_rhs, d₂₄, d₃₅]
    exact (((((isCurvatureLike_loweredCurvature S).add
      (IsCurvatureLike.smul c₅ (isCurvatureLike_piTensor5 S))).add
      (IsCurvatureLike.smul c₄ (isCurvatureLike_piTensor4 S))).add
      (IsCurvatureLike.smul c₂₄
        ((isCurvatureLike_piTensor2 S).sub (isCurvatureLike_piTensor4 S)))).add
      (IsCurvatureLike.smul c₁ (isCurvatureLike_piTensor1 S))).sub
      (IsCurvatureLike.smul c₃₅
        ((isCurvatureLike_piTensor3 S).sub (isCurvatureLike_piTensor5 S)))
  have heq : loweredCurvature S (canonicalConnection S) = L_rhs := by
    ext x u v w z
    simpa only [L_rhs, d₂₄, d₃₅, Pi.sub_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, c₅, c₄, c₂₄, c₁, c₃₅] using
      loweredCurvature_canonicalConnection_eq_of_isF4ZeroPlusF5Zero S h45 hn x u v w z
  rw [isPhiKahlerType_iff]
  refine ⟨heq ▸ hcurv_rhs, fun x u v w z ↦ ?_⟩
  exact (isNaturalConnection_canonicalConnection S).loweredCurvature_φ_φ S x u v w z

/-- **Proposition 3.2** (`φ`-Kähler-type property): on an `𝓕₄⁰ ⊕ 𝓕₅⁰`-manifold of dimension
`2n + 1 ≥ 3`, every connection in the `2`-parameter family Eq. (3.4) has curvature tensor of
`φ`-Kähler-type. -/
theorem isPhiKahlerType_loweredCurvature_fourParamConnection_of_isF4ZeroPlusF5Zero
    (h45 : IsF4ZeroPlusF5Zero S) (hn : 1 ≤ S.halfDim) [T2Space M] (s₁ s₂ s₃ s₄ : ℝ) :
    IsPhiKahlerType S (loweredCurvature S (fourParamConnection S s₁ s₂ s₃ s₄)) := by
  rw [loweredCurvature_fourParamConnection_eq_canonicalConnection S h45 hn s₁ s₂ s₃ s₄]
  exact isPhiKahlerType_loweredCurvature_canonicalConnection_of_isF4ZeroPlusF5Zero S h45 hn

end Prop32

end Papers.arxiv_1104_5342
