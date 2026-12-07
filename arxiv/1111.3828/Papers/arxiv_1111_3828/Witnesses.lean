module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sima Verbitsky, "Curves on Oeljeklaus-Toma
   Manifolds", arXiv:1111.3828, https://arxiv.org/abs/1111.3828. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1111_3828.FoliationAndCurves

/-!
# Concrete Signature-(1, 1) Oeljeklaus--Toma Manifold Witness

Joint non-vacuity verification for all hypotheses and main theorems of Sima Verbitsky, "Curves on
Oeljeklaus-Toma Manifolds" (`arXiv:1111.3828`), instantiated on the concrete cubic number field
$K = \mathbb{Q}[X]/(X^3 - X^2 + 1)$ of discriminant $-23$ and signature $(s, t) = (1, 1)$
(`NumberField.Cubic23Field`) together with the cyclic admissible unit subgroup
$U = \langle \theta^2 - \theta \rangle \le \mathcal{O}_{K, +}^\times$
(`Cubic23AdmissibleSubgroup`).

This confirms that the resulting Oeljeklaus--Toma manifold `Cubic23OTManifold` is a nontrivial
compact Hausdorff complex manifold carrying the exact closed semipositive $(1, 1)$-form `otForm`
of constant kernel dimension $2$, with injective holomorphic $\mathbb{C}$-parametrized leaves
covering every leaf of `otZeroFoliation`, and admitting no nonconstant holomorphic maps from
compact connected Riemann surfaces and no compact complex curves.

## Main declarations

- `Papers.arxiv_1111_3828.Cubic23AdmissibleSubgroup`
- `Papers.arxiv_1111_3828.Cubic23OTManifold`
- `Papers.arxiv_1111_3828.cubic23_nrRealPlaces_pos`
- `Papers.arxiv_1111_3828.cubic23_nrComplexPlaces_pos`
- `Papers.arxiv_1111_3828.cubic23_isAdmissibleSubgroup`
- `Papers.arxiv_1111_3828.cubic23_canonical_ne_conjugate`
- `Papers.arxiv_1111_3828.cubic23_oeljeklausTomaManifold_witness_for_choice`
- `Papers.arxiv_1111_3828.cubic23_oeljeklausTomaManifold_witness`
- `Papers.arxiv_1111_3828.cubic23_eq_const_of_holomorphic_compact_riemann_surface`
-/

public section

open scoped Manifold ContDiff NumberField Topology
open TauCeti

namespace Papers.arxiv_1111_3828

/-- The cyclic admissible unit subgroup `⟨θ ^ 2 - θ⟩ ≤ (𝓞 Cubic23Field)ˣ`. -/
noncomputable abbrev Cubic23AdmissibleSubgroup : Subgroup (𝓞 NumberField.Cubic23Field)ˣ :=
  Subgroup.zpowers NumberField.cubic23FundamentalUnit

/-- `NumberField.Cubic23Field` has strictly positive number of real places (`r₁ = 1`). -/
theorem cubic23_nrRealPlaces_pos :
    0 < NumberField.InfinitePlace.nrRealPlaces NumberField.Cubic23Field := by
  rw [NumberField.nrRealPlaces_cubic23Field]
  exact one_pos

/-- `NumberField.Cubic23Field` has strictly positive number of complex places (`r₂ = 1`). -/
theorem cubic23_nrComplexPlaces_pos :
    0 < NumberField.InfinitePlace.nrComplexPlaces NumberField.Cubic23Field := by
  rw [NumberField.nrComplexPlaces_cubic23Field]
  exact one_pos

/-- `Cubic23AdmissibleSubgroup` is an admissible unit subgroup of `NumberField.Cubic23Field`. -/
theorem cubic23_isAdmissibleSubgroup :
    NumberField.IsAdmissibleSubgroup NumberField.Cubic23Field Cubic23AdmissibleSubgroup :=
  NumberField.isAdmissibleSubgroup_zpowers_cubic23FundamentalUnit

/-- Scoped `Fact` witnessing `0 < nrRealPlaces Cubic23Field`. -/
scoped instance instFactCubic23RealPlacesPos :
    Fact (0 < NumberField.InfinitePlace.nrRealPlaces NumberField.Cubic23Field) :=
  ⟨cubic23_nrRealPlaces_pos⟩

/-- Scoped `Fact` witnessing admissibility of `Cubic23AdmissibleSubgroup`. -/
scoped instance instFactCubic23Admissible :
    Fact (NumberField.IsAdmissibleSubgroup NumberField.Cubic23Field Cubic23AdmissibleSubgroup) :=
  ⟨cubic23_isAdmissibleSubgroup⟩

/-- The concrete signature-`(1, 1)` Oeljeklaus--Toma surface associated to
`NumberField.Cubic23Field`, `Cubic23AdmissibleSubgroup`, and the canonical complex embedding
choice. -/
abbrev Cubic23OTManifold : Type :=
  OeljeklausTomaManifold NumberField.Cubic23Field Cubic23AdmissibleSubgroup
    (ComplexEmbeddingChoice.canonical NumberField.Cubic23Field)

/-- The canonical and conjugate choices of complex embeddings on `NumberField.Cubic23Field` are
distinct (witnessing the `2^t = 2` distinct choices of embeddings). -/
theorem cubic23_canonical_ne_conjugate :
    ComplexEmbeddingChoice.canonical NumberField.Cubic23Field ≠
      (ComplexEmbeddingChoice.canonical NumberField.Cubic23Field).conjugate := by
  intro h
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp cubic23_nrComplexPlaces_pos
  have hnotReal : ¬ NumberField.ComplexEmbedding.IsReal w.1.embedding :=
    NumberField.InfinitePlace.isComplex_iff.mp w.2
  rw [NumberField.ComplexEmbedding.isReal_iff] at hnotReal
  have heq := congrArg (fun σ : ComplexEmbeddingChoice NumberField.Cubic23Field ↦ σ.embed w) h
  exact hnotReal heq.symm

/-- Joint non-vacuity witness on `OeljeklausTomaManifold NumberField.Cubic23Field
Cubic23AdmissibleSubgroup σ` for every complex embedding choice `σ`: the manifold is nontrivial
and compact, its exact semipositive `(1, 1)`-form `otForm` has constant real kernel dimension `2`,
its leaves are exactly the ranges of the injective holomorphic immersions `otLeafImmersion`, and it
contains no compact complex curves. -/
theorem cubic23_oeljeklausTomaManifold_witness_for_choice
    (σ : ComplexEmbeddingChoice NumberField.Cubic23Field) :
    Nontrivial (OeljeklausTomaManifold NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ) ∧
      CompactSpace (OeljeklausTomaManifold NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ) ∧
      (otForm NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ).IsSemipositive
        (OTAmbientSpace NumberField.Cubic23Field) ∧
      mextDerivₗ 𝓘(ℝ, OTAmbientSpace NumberField.Cubic23Field) 1
          (otHalfDC NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ) =
        otForm NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ ∧
      (∀ y : OeljeklausTomaManifold NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ,
        Module.finrank ℝ
          (LinearMap.ker
            ((otForm NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ).bilinFormAt y)) = 2) ∧
      (∀ z : OTUniversalCover NumberField.Cubic23Field,
        Function.Injective (otLeafImmersion (U := Cubic23AdmissibleSubgroup) (σ := σ) z) ∧
          (otZeroFoliation NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ).leaf
            (quotientProj (U := Cubic23AdmissibleSubgroup) (σ := σ) z) =
            Set.range (otLeafImmersion (U := Cubic23AdmissibleSubgroup) (σ := σ) z)) ∧
      (∀ C : Set (OeljeklausTomaManifold NumberField.Cubic23Field Cubic23AdmissibleSubgroup σ),
        Complex.IsComplexCurveSubmanifold 𝓘(ℂ, OTAmbientSpace NumberField.Cubic23Field) C →
        IsCompact C → False) := by
  refine ⟨inferInstance, inferInstance, isSemipositive_otForm, mextDerivₗ_otHalfDC, ?_, ?_, ?_⟩
  · intro y
    have h := finrank_ker_otForm (K := NumberField.Cubic23Field)
      (U := Cubic23AdmissibleSubgroup) (σ := σ) y
    simpa only [NumberField.nrComplexPlaces_cubic23Field] using h
  · intro z
    exact ⟨injective_otLeafImmersion (U := Cubic23AdmissibleSubgroup) (σ := σ) z,
      leaf_otZeroFoliation_eq_range (U := Cubic23AdmissibleSubgroup) (σ := σ) z⟩
  · intro C hC hcpt
    exact not_isCompact_isComplexCurveSubmanifold_oeljeklausTomaManifold hC hcpt

/-- Joint non-vacuity witness on `Cubic23OTManifold`: the manifold is nontrivial and compact,
its exact semipositive `(1, 1)`-form `otForm` has constant real kernel dimension `2`, its leaves
are exactly the ranges of the injective holomorphic immersions `otLeafImmersion`, and it contains
no compact complex curves. -/
theorem cubic23_oeljeklausTomaManifold_witness :
    Nontrivial Cubic23OTManifold ∧
      CompactSpace Cubic23OTManifold ∧
      (otForm NumberField.Cubic23Field Cubic23AdmissibleSubgroup
          (ComplexEmbeddingChoice.canonical NumberField.Cubic23Field)).IsSemipositive
        (OTAmbientSpace NumberField.Cubic23Field) ∧
      mextDerivₗ 𝓘(ℝ, OTAmbientSpace NumberField.Cubic23Field) 1
          (otHalfDC NumberField.Cubic23Field Cubic23AdmissibleSubgroup
            (ComplexEmbeddingChoice.canonical NumberField.Cubic23Field)) =
        otForm NumberField.Cubic23Field Cubic23AdmissibleSubgroup
          (ComplexEmbeddingChoice.canonical NumberField.Cubic23Field) ∧
      (∀ y : Cubic23OTManifold,
        Module.finrank ℝ
          (LinearMap.ker
            ((otForm NumberField.Cubic23Field Cubic23AdmissibleSubgroup
              (ComplexEmbeddingChoice.canonical NumberField.Cubic23Field)).bilinFormAt y)) =
            2) ∧
      (∀ z : OTUniversalCover NumberField.Cubic23Field,
        Function.Injective
          (otLeafImmersion (U := Cubic23AdmissibleSubgroup)
            (σ := ComplexEmbeddingChoice.canonical NumberField.Cubic23Field) z) ∧
          (otZeroFoliation NumberField.Cubic23Field Cubic23AdmissibleSubgroup
            (ComplexEmbeddingChoice.canonical NumberField.Cubic23Field)).leaf
            (quotientProj (U := Cubic23AdmissibleSubgroup)
              (σ := ComplexEmbeddingChoice.canonical NumberField.Cubic23Field) z) =
            Set.range
              (otLeafImmersion (U := Cubic23AdmissibleSubgroup)
                (σ := ComplexEmbeddingChoice.canonical NumberField.Cubic23Field) z)) ∧
      (∀ C : Set Cubic23OTManifold,
        Complex.IsComplexCurveSubmanifold 𝓘(ℂ, OTAmbientSpace NumberField.Cubic23Field) C →
        IsCompact C → False) :=
  cubic23_oeljeklausTomaManifold_witness_for_choice
    (ComplexEmbeddingChoice.canonical NumberField.Cubic23Field)

/-- Every holomorphic map from a compact connected Hausdorff Riemann surface into the concrete
Oeljeklaus--Toma surface `Cubic23OTManifold` is constant. -/
theorem cubic23_eq_const_of_holomorphic_compact_riemann_surface
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {f : C → Cubic23OTManifold}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, OTAmbientSpace NumberField.Cubic23Field) ∞ f) :
    ∃ y₀ : Cubic23OTManifold, ∀ x : C, f x = y₀ :=
  eq_const_of_holomorphic_compact_riemann_surface hf

end Papers.arxiv_1111_3828
