module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sima Verbitsky, "Curves on Oeljeklaus-Toma
   Manifolds", arXiv:1111.3828, https://arxiv.org/abs/1111.3828. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.SemipositiveFoliation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_1111_3828.Form
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Zero Foliation and Non-Existence of Compact Complex Curves

Formalization of Sections 2.2 and 3 (`main.tex:265-316`) of Sima Verbitsky, "Curves on
Oeljeklaus-Toma Manifolds" (`arXiv:1111.3828`).

On the universal cover $\widetilde{M} = \mathbb{H}^s \times \mathbb{C}^t$, the characteristic zero
foliation of $\widetilde{\omega}$ (`tildeZeroFoliation K`) has tangent distribution
$\ker \widetilde{\omega}_z = \{0\} \times \mathbb{C}^t$, so the leaf through $z$ is the affine
subspace $\{z_1, \dots, z_s\} \times \mathbb{C}^t$ (`leaf_tildeZeroFoliation`). Any nontrivial
element $\gamma = (u, a) \in U \ltimes \mathcal{O}_K$ maps a leaf $L$ to a disjoint translate
$\gamma \cdot L$ (`disjoint_tildeLeafMap_smul`): matching real-place imaginary parts forces
$\sigma_w(u) = 1$, hence $u = 1$, and then matching real-place coordinates forces $\sigma_w(a) = 0$,
hence $a = 0$.

Consequently, composing the affine inclusion $\mathbb{C}^t \to \widetilde{M}$ with the covering
projection $\widetilde{M} \to M$ produces an injective holomorphic integral immersion
`otLeafImmersion z : (ComplexPlace K → ℂ) → OeljeklausTomaManifold K U σ` whose image contains the
leaf through `quotientProj z` (proved by covering path lifting). Using Stokes vanishing for the
exact semipositive $(1, 1)$-form `otForm K U σ` and the maximum-modulus principle on compact
Riemann surfaces, every holomorphic map from a compact connected Hausdorff Riemann surface into
`OeljeklausTomaManifold K U σ` is constant, and `OeljeklausTomaManifold K U σ` contains no compact
complex curves (`not_isCompact_isComplexCurveSubmanifold_oeljeklausTomaManifold`).

## Main declarations

- **Universal cover foliation and affine leaves**:
  `Papers.arxiv_1111_3828.tildeZeroFoliation`,
  `Papers.arxiv_1111_3828.tildeLeafMap`,
  `Papers.arxiv_1111_3828.isIntegralManifold_tildeLeafMap`,
  `Papers.arxiv_1111_3828.leaf_tildeZeroFoliation`,
  `Papers.arxiv_1111_3828.disjoint_tildeLeafMap_smul`.
- **Quotient foliation and injective holomorphic leaf immersions**:
  `Papers.arxiv_1111_3828.otZeroFoliation`,
  `Papers.arxiv_1111_3828.otLeafImmersion`,
  `Papers.arxiv_1111_3828.injective_otLeafImmersion`,
  `Papers.arxiv_1111_3828.contMDiff_otLeafImmersion`,
  `Papers.arxiv_1111_3828.isIntegralManifold_otLeafImmersion`,
  `Papers.arxiv_1111_3828.leaf_otZeroFoliation_subset_range`,
  `Papers.arxiv_1111_3828.leaf_otZeroFoliation_eq_range`.
- **Stokes vanishing and main non-existence theorems**:
  `Papers.arxiv_1111_3828.mpullback_otForm_eq_zero_of_holomorphic`,
  `Papers.arxiv_1111_3828.range_subset_leaf_of_holomorphic`,
  `Papers.arxiv_1111_3828.eq_const_of_holomorphic_compact_riemann_surface`,
  `Papers.arxiv_1111_3828.not_isCompact_isComplexCurveSubmanifold_oeljeklausTomaManifold`.
-/

public section

open scoped Manifold ContDiff NumberField Topology TauCeti.ComplexManifold
open TauCeti

namespace Papers.arxiv_1111_3828

private lemma one_le_infty_withTop : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp

private noncomputable local instance instFiniteDimensionalRealOTAmbientSpace
    {K : Type*} [Field K] [NumberField K] :
    FiniteDimensional ℝ (OTAmbientSpace K) :=
  .trans ℝ ℂ (OTAmbientSpace K)

private noncomputable local instance instIsManifoldRealOTUniversalCoverTopPlusOne
    {K : Type*} [Field K] [NumberField K] :
    IsManifold 𝓘(ℝ, OTAmbientSpace K) ((∞ : ℕ∞ω) + 1) (OTUniversalCover K) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, OTAmbientSpace K) ((∞ : ℕ∞ω) + 1)
    (otUniversalCoverOpens K))

/-- The real smooth action of `OTActionGroup K U σ` on `OTUniversalCover K` is `C^(∞ + 1)`. -/
noncomputable instance instContMDiffConstSMulRealOTActionGroupTopPlusOne
    {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    ContMDiffConstSMul 𝓘(ℝ, OTAmbientSpace K) ((∞ : ℕ∞ω) + 1)
      (OTActionGroup K U σ) (OTUniversalCover K) where
  contMDiff_const_smul g := by
    have h : ContMDiff 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K) ∞
        (g • · : OTUniversalCover K → OTUniversalCover K) :=
      contMDiff_const_smul g
    simpa using h

/-- `OeljeklausTomaManifold K U σ` is a `C^(∞ + 1)` real manifold. -/
noncomputable instance instIsManifoldRealOeljeklausTomaManifoldTopPlusOne
    {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    IsManifold 𝓘(ℝ, OTAmbientSpace K) ((∞ : ℕ∞ω) + 1) (OeljeklausTomaManifold K U σ) :=
  TauCeti.instIsManifoldQuotient (I := 𝓘(ℝ, OTAmbientSpace K)) (n := (∞ : ℕ∞ω) + 1)
    (G := OTActionGroup K U σ) (M := OTUniversalCover K)

section TildeFoliation

/-- The characteristic zero foliation (`TauCeti.Foliation`, Definition 2.4, `main.tex:273`) of
`otTildeForm K` on `OTUniversalCover K` (Definition 2.8, `main.tex:284`, repaired with closedness
and constant kernel rank per `README.md#formalization-notes`, and Theorem 2.6,
`main.tex:277-278`). -/
noncomputable def tildeZeroFoliation (K : Type*) [Field K] [NumberField K] :
    TauCeti.Foliation 𝓘(ℝ, OTAmbientSpace K) ∞ (OTUniversalCover K)
      (2 * NumberField.InfinitePlace.nrComplexPlaces K) :=
  (otTildeForm K).zeroFoliation isClosed_otTildeForm finrank_ker_otTildeForm one_le_infty_withTop

/-- Affine `ℂ^t` leaf parametrization `w ↦ (z.1.1, w)` on `OTUniversalCover K`. -/
@[expose] def tildeLeafMap {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K)
    (w : ComplexPlace K → ℂ) : OTUniversalCover K :=
  OTUniversalCover.mk (z.1.1, w) z.2

/-- Coordinates of `tildeLeafMap z w`. -/
@[simp]
theorem coe_tildeLeafMap {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K)
    (w : ComplexPlace K → ℂ) :
    (tildeLeafMap z w).1 = (z.1.1, w) :=
  rfl

/-- `tildeLeafMap z` is injective. -/
theorem injective_tildeLeafMap {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K) :
    Function.Injective (tildeLeafMap z) := fun _ _ h ↦
  congrArg (fun p : OTUniversalCover K ↦ p.1.2) h

/-- `tildeLeafMap z` is holomorphic (`C^∞` over `ℂ`). -/
theorem contMDiff_tildeLeafMap {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K) :
    ContMDiff 𝓘(ℂ, ComplexPlace K → ℂ) 𝓘(ℂ, OTAmbientSpace K) ∞ (tildeLeafMap z) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (otUniversalCoverOpens K)]
  exact (contDiff_const.prodMk contDiff_id).contMDiff

/-- `tildeLeafMap z` is smooth over `ℝ`. -/
theorem contMDiff_real_tildeLeafMap {K : Type*} [Field K] [NumberField K]
    (z : OTUniversalCover K) :
    ContMDiff 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K) ∞ (tildeLeafMap z) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_tildeLeafMap z).restrictScalars ℝ

private lemma mfderiv_tildeLeafMap_apply {K : Type*} [Field K] [NumberField K]
    (z : OTUniversalCover K) (w : ComplexPlace K → ℂ)
    (u : TangentSpace 𝓘(ℝ, ComplexPlace K → ℂ) w) :
    (mfderiv 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K) (tildeLeafMap z) w u :
        OTAmbientSpace K) = (0, (u : ComplexPlace K → ℂ)) := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, OTAmbientSpace K))
    (U := otUniversalCoverOpens K) (f := tildeLeafMap z) (x := w) u
  have hcomp :
      (Subtype.val : OTUniversalCover K → OTAmbientSpace K) ∘ tildeLeafMap z =
        fun y : ComplexPlace K → ℂ ↦ (z.1.1, y) :=
    rfl
  have hfd : HasFDerivAt (fun y : ComplexPlace K → ℂ ↦ (z.1.1, y))
      (ContinuousLinearMap.inr ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ)) w :=
    (hasFDerivAt_const z.1.1 w).prodMk (hasFDerivAt_id w)
  have hm :
      mfderiv 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K)
          ((Subtype.val : OTUniversalCover K → OTAmbientSpace K) ∘ tildeLeafMap z) w u =
        ((0, (u : ComplexPlace K → ℂ)) : OTAmbientSpace K) := by
    rw [hcomp, mfderiv_eq_fderiv, hfd.fderiv]
    rfl
  exact h1.symm.trans hm

/-- `tildeLeafMap z` is an integral manifold of `(tildeZeroFoliation K).distribution`. -/
theorem isIntegralManifold_tildeLeafMap {K : Type*} [Field K] [NumberField K]
    (z : OTUniversalCover K) :
    TauCeti.IsIntegralManifold 𝓘(ℝ, ComplexPlace K → ℂ) ∞ (tildeZeroFoliation K).distribution
      (tildeLeafMap z) := by
  rw [TauCeti.isIntegralManifold_iff]
  refine ⟨⟨0⟩, ?_, fun w ↦ ?_⟩
  · refine (contMDiff_real_tildeLeafMap z).isImmersion_of_injective_mfderiv (by simp)
      fun w u₁ u₂ h ↦ ?_
    have hval := congrArg (fun x : TangentSpace 𝓘(ℝ, OTAmbientSpace K) (tildeLeafMap z w) ↦
      ((x : OTAmbientSpace K).2)) h
    rw [mfderiv_tildeLeafMap_apply z w u₁, mfderiv_tildeLeafMap_apply z w u₂] at hval
    exact hval
  · rw [Submodule.ext_iff]
    intro v
    rw [tildeZeroFoliation, SmoothTwoForm.zeroFoliation_distribution,
      mem_ker_otTildeForm_iff (tildeLeafMap z w) v, LinearMap.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.fst (mfderiv_tildeLeafMap_apply z w u)
    · intro hv
      refine ⟨(v : OTAmbientSpace K).2, ?_⟩
      change (mfderiv 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K) (tildeLeafMap z) w
        (v : OTAmbientSpace K).2 : OTAmbientSpace K) = (v : OTAmbientSpace K)
      rw [mfderiv_tildeLeafMap_apply z w (v : OTAmbientSpace K).2]
      exact Prod.ext hv.symm rfl

/-- Every leaf of `tildeZeroFoliation K` equals the affine slice `Set.range (tildeLeafMap z)`. -/
theorem leaf_tildeZeroFoliation {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K) :
    (tildeZeroFoliation K).leaf z = Set.range (tildeLeafMap z) := by
  let F := tildeZeroFoliation K
  have hF_dist : ∀ x : OTUniversalCover K,
      F.distribution x = LinearMap.ker ((otTildeForm K).bilinFormAt x) := fun x ↦ by
    dsimp [F]
    rw [tildeZeroFoliation, SmoothTwoForm.zeroFoliation_distribution]
  refine Set.Subset.antisymm ?_ ?_
  · have hr : Equivalence fun a b : OTUniversalCover K ↦ b.1.1 = a.1.1 :=
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₂.trans h₁⟩
    have hsame : F.SameLeaf ≤ fun a b : OTUniversalCover K ↦ b.1.1 = a.1.1 := by
      refine F.sameLeaf_le hr fun a b hab ↦ ?_
      obtain ⟨γ, hγ, htan, rfl, rfl⟩ := F.joinedByTangentCurve_iff.mp hab
      have hval_γ :
          ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) 1 (Subtype.val ∘ γ) (Set.Icc 0 1) :=
        (TauCeti.ContMDiffOn.subtypeVal_comp_iff (otUniversalCoverOpens K) γ (Set.Icc 0 1)).mpr hγ
      have hdiff : DifferentiableOn ℝ (Subtype.val ∘ γ) (Set.Icc 0 1) :=
        (contMDiffOn_iff_contDiffOn.mp hval_γ).differentiableOn one_ne_zero
      let fstCLM : OTAmbientSpace K →L[ℝ] (RealPlace K → ℂ) :=
        ContinuousLinearMap.fst ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ)
      refine constant_of_derivWithin_zero
        (fstCLM.differentiable.comp_differentiableOn hdiff)
        (fun u hu ↦ ?_) 1 (Set.right_mem_Icc.mpr zero_le_one)
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hu
      rw [(fstCLM.hasFDerivAt.comp_hasDerivWithinAt u
        ((hdiff u hu').hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu')]
      have hmem := htan u hu'
      rw [hF_dist] at hmem
      have hmem' := (mem_ker_otTildeForm_iff (γ u)
        (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) γ (Set.Icc 0 1) u)).mp hmem
      have hvel : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K)
          (Subtype.val ∘ γ) (Set.Icc 0 1) u =
          mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
            (Subtype.val : OTUniversalCover K → OTAmbientSpace K) (γ u)
            (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) γ (Set.Icc 0 1) u) :=
        TauCeti.Manifold.curveVelocityWithin_map
          (contMDiff_subtype_val.mdifferentiableAt (n := 1) (by simp))
          (uniqueDiffOn_Icc zero_lt_one u hu')
          ((hγ.mdifferentiableOn one_ne_zero) u hu')
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
        TauCeti.Manifold.curveVelocityWithin_eq_derivWithin] at hvel
      exact (congrArg Prod.fst (hvel : derivWithin (Subtype.val ∘ γ) (Set.Icc 0 1) u = _)).trans
        hmem'
    intro y hy
    exact ⟨y.1.2, OTUniversalCover.ext (Prod.ext (hsame z y (F.mem_leaf.mp hy)).symm rfl)⟩
  · have hhor : TauCeti.IsHorizontalMap 𝓘(ℝ, ComplexPlace K → ℂ)
        F.distribution (tildeLeafMap z) :=
      TauCeti.isHorizontalMap_iff_range_mfderiv_le.mpr
        fun w ↦ ((isIntegralManifold_tildeLeafMap z).range_mfderiv w).le
    have hsub := F.range_subset_leaf_of_isHorizontalMap hhor
      ((contMDiff_real_tildeLeafMap z).of_le (by simp)) z.1.2
    have hzz : tildeLeafMap z z.1.2 = z := OTUniversalCover.ext (Prod.ext rfl rfl)
    rwa [hzz] at hsub

/-- Non-trivial translates of any affine leaf `Set.range (tildeLeafMap z)` under
`OTActionGroup K U σ` are disjoint from `Set.range (tildeLeafMap z)` (Section 2.2,
`main.tex:299-308`). -/
theorem disjoint_tildeLeafMap_smul {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (z : OTUniversalCover K) {g : OTActionGroup K U σ} (hg : g ≠ 1) :
    Disjoint (Set.range (tildeLeafMap z))
      (Set.range (fun w ↦ g • tildeLeafMap z w)) := by
  rw [Set.disjoint_left]
  rintro y ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  have hreal : ∀ r : RealPlace K,
      realEmbedℂ r ((g.val.unit : (𝓞 K)ˣ) : K) * z.1.1 r + realEmbedℂ r (g.val.add : K) =
        z.1.1 r := by
    intro r
    have hcoord := congrArg (fun p : OTUniversalCover K ↦ p.1.1 r) (hw₂.trans hw₁.symm)
    simpa only [coe_smul, ambientSMul_apply, coe_tildeLeafMap] using hcoord
  obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp
    (‹Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)›.out)
  have him : realEmbed r₀ ((g.val.unit : (𝓞 K)ˣ) : K) * (z.1.1 r₀).im = (z.1.1 r₀).im := by
    have h := congrArg Complex.im (hreal r₀)
    simpa only [realEmbedℂ_apply, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
      zero_mul, Complex.ofReal_re] using h
  have hu_real : realEmbed r₀ ((g.val.unit : (𝓞 K)ˣ) : K) = 1 :=
    mul_right_cancel₀ (z.im_pos r₀).ne' (him.trans (one_mul _).symm)
  have hu_K : ((g.val.unit : (𝓞 K)ˣ) : K) = 1 :=
    (realEmbed r₀).injective (hu_real.trans (map_one (realEmbed r₀)).symm)
  have hunit : g.val.unit = 1 :=
    Subtype.ext
      (NumberField.Units.coe_injective (K := K) (hu_K.trans NumberField.Units.coe_one.symm))
  have ha_ℂ : realEmbedℂ r₀ (g.val.add : K) = 0 := by
    have h0 := hreal r₀
    rw [hu_K, map_one, one_mul] at h0
    exact add_eq_right.mp (by simpa only [add_comm] using h0)
  have ha_real : realEmbed r₀ (g.val.add : K) = 0 := by
    have h := congrArg Complex.re ha_ℂ
    simpa only [realEmbedℂ_apply, Complex.ofReal_re, Complex.zero_re] using h
  have ha_K : (g.val.add : K) = 0 :=
    (realEmbed r₀).injective (ha_real.trans (map_zero (realEmbed r₀)).symm)
  have hadd : g.val.add = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K
    (ha_K.trans (map_zero (algebraMap (𝓞 K) K)).symm)
  exact hg (OTActionGroup.ext (OTGroup.ext hunit hadd))

end TildeFoliation

section QuotientFoliationAndCurves

/-- The characteristic zero foliation (`TauCeti.Foliation`, Definition 2.4, `main.tex:273`) of
`otForm K U σ` on `OeljeklausTomaManifold K U σ` (Definition 2.8, `main.tex:284`, repaired with
closedness and constant kernel rank per `README.md#formalization-notes`, and Theorem 2.6,
`main.tex:277-278`). -/
noncomputable def otZeroFoliation (K : Type*) [Field K] [NumberField K] (U : Subgroup (𝓞 K)ˣ)
    (σ : ComplexEmbeddingChoice K)
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    TauCeti.Foliation 𝓘(ℝ, OTAmbientSpace K) ∞ (OeljeklausTomaManifold K U σ)
      (2 * NumberField.InfinitePlace.nrComplexPlaces K) :=
  (otForm K U σ).zeroFoliation isClosed_otForm finrank_ker_otForm one_le_infty_withTop

private lemma otZeroFoliation_distribution {K : Type*} [Field K] [NumberField K]
    (U : Subgroup (𝓞 K)ˣ) (σ : ComplexEmbeddingChoice K)
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] (y : OeljeklausTomaManifold K U σ) :
    (otZeroFoliation K U σ).distribution y = LinearMap.ker ((otForm K U σ).bilinFormAt y) := by
  rw [otZeroFoliation, SmoothTwoForm.zeroFoliation_distribution]

/-- Holomorphic leaf map `ℂ^t → OeljeklausTomaManifold K U σ` through `quotientProj z`
(Definition 2.5, `main.tex:275`; Section 2.2, `main.tex:293, 310`). -/
@[expose] noncomputable def otLeafImmersion {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (z : OTUniversalCover K) (w : ComplexPlace K → ℂ) : OeljeklausTomaManifold K U σ :=
  quotientProj (tildeLeafMap z w)

/-- Every leaf immersion `otLeafImmersion z` is injective, because non-trivial
`OTActionGroup K U σ` translates of `Set.range (tildeLeafMap z)` are pairwise disjoint
(`main.tex:308-310`). -/
theorem injective_otLeafImmersion {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] (z : OTUniversalCover K) :
    Function.Injective (otLeafImmersion (U := U) (σ := σ) z) := by
  intro w₁ w₂ h
  obtain ⟨g, hg⟩ :=
    (quotientProj_eq_iff (U := U) (σ := σ) (tildeLeafMap z w₁) (tildeLeafMap z w₂)).mp h
  by_cases hg1 : g = 1
  · subst hg1
    rw [one_smul] at hg
    exact injective_tildeLeafMap z hg
  · exfalso
    have hdisj := disjoint_tildeLeafMap_smul (U := U) (σ := σ) z hg1
    exact (Set.disjoint_left.mp hdisj) ⟨w₂, rfl⟩ ⟨w₁, hg⟩

/-- `otLeafImmersion z` is holomorphic (`C^∞` over `ℂ`). -/
theorem contMDiff_otLeafImmersion {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] (z : OTUniversalCover K) :
    ContMDiff 𝓘(ℂ, ComplexPlace K → ℂ) 𝓘(ℂ, OTAmbientSpace K) ∞
      (otLeafImmersion (U := U) (σ := σ) z) :=
  (contMDiff_quotientProj (K := K) (U := U) (σ := σ)).comp (contMDiff_tildeLeafMap z)

/-- `otLeafImmersion z` is smooth over `ℝ`. -/
theorem contMDiff_real_otLeafImmersion {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] (z : OTUniversalCover K) :
    ContMDiff 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K) ∞
      (otLeafImmersion (U := U) (σ := σ) z) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_otLeafImmersion (U := U) (σ := σ) z).restrictScalars ℝ

/-- `otLeafImmersion z` is an integral manifold of `(otZeroFoliation K U σ).distribution`
(Definition 2.5, `main.tex:275`). -/
theorem isIntegralManifold_otLeafImmersion {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] (z : OTUniversalCover K) :
    TauCeti.IsIntegralManifold 𝓘(ℝ, ComplexPlace K → ℂ) ∞
      (otZeroFoliation K U σ).distribution (otLeafImmersion (U := U) (σ := σ) z) := by
  rw [TauCeti.isIntegralManifold_iff]
  have hlocR := isLocalDiffeomorph_real_quotientProj (K := K) (U := U) (σ := σ)
  have hqR : MDifferentiable 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
      (quotientProj (K := K) (U := U) (σ := σ)) :=
    hlocR.contMDiff.mdifferentiable (by simp)
  have hleafR : MDifferentiable 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K)
      (tildeLeafMap z) :=
    (contMDiff_real_tildeLeafMap z).mdifferentiable (by simp)
  have hmf : ∀ w : ComplexPlace K → ℂ,
      mfderiv 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K)
          (otLeafImmersion (U := U) (σ := σ) z) w =
        (mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
            (quotientProj (K := K) (U := U) (σ := σ)) (tildeLeafMap z w)).comp
          (mfderiv 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K) (tildeLeafMap z) w) :=
    fun w ↦ mfderiv_comp w (hqR _) (hleafR w)
  have hinj_deriv : ∀ w : ComplexPlace K → ℂ,
      Function.Injective
        (mfderiv 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K)
          (otLeafImmersion (U := U) (σ := σ) z) w) := by
    intro w
    rw [hmf w]
    have hinj_q := (hlocR.isInvertible_mfderiv (by simp) (tildeLeafMap z w)).injective
    have hinj_t :=
      ((isIntegralManifold_tildeLeafMap z).isImmersion.mfderiv_injective (by simp) w)
    exact hinj_q.comp hinj_t
  refine ⟨⟨0⟩, (contMDiff_real_otLeafImmersion (U := U) (σ := σ) z).isImmersion_of_injective_mfderiv
      (by simp) hinj_deriv, fun w ↦ ?_⟩
  rw [otZeroFoliation_distribution]
  have hrange_tilde := (isIntegralManifold_tildeLeafMap z).range_mfderiv w
  rw [tildeZeroFoliation, SmoothTwoForm.zeroFoliation_distribution] at hrange_tilde
  ext u
  rw [LinearMap.mem_range]
  change (∃ x, (mfderiv 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K)
      (otLeafImmersion (U := U) (σ := σ) z) w) x = u) ↔
    u ∈ LinearMap.ker
      ((otForm K U σ).bilinFormAt (quotientProj (U := U) (σ := σ) (tildeLeafMap z w)))
  simp only [hmf w]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : mfderiv 𝓘(ℝ, ComplexPlace K → ℂ) 𝓘(ℝ, OTAmbientSpace K) (tildeLeafMap z) w x ∈
        LinearMap.ker ((otTildeForm K).bilinFormAt (tildeLeafMap z w)) := by
      rw [← hrange_tilde]
      exact ⟨x, rfl⟩
    exact (mfderiv_quotientProj_mem_ker_otForm_iff (U := U) (σ := σ) (tildeLeafMap z w) _).mpr hx
  · intro hu
    obtain ⟨v₀, rfl⟩ := (hlocR.isInvertible_mfderiv (by simp) (tildeLeafMap z w)).surjective u
    have hv₀ : v₀ ∈ LinearMap.ker ((otTildeForm K).bilinFormAt (tildeLeafMap z w)) :=
      (mfderiv_quotientProj_mem_ker_otForm_iff (U := U) (σ := σ) (tildeLeafMap z w) v₀).mp hu
    rw [← hrange_tilde] at hv₀
    obtain ⟨x, rfl⟩ := hv₀
    exact ⟨x, rfl⟩

/-- If a smooth path `Γ : ℝ → OTUniversalCover K` satisfies `q ∘ Γ = γ` on `Icc 0 1` where
`γ` is tangent to `otZeroFoliation K U σ`, then `Γ` is differentiable within `Icc 0 1` and its
real-place components are constant. -/
private lemma liftPath_realPlace_const {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)]
    {γ : ℝ → OeljeklausTomaManifold K U σ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) 1 γ (Set.Icc 0 1))
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) γ (Set.Icc 0 1) t ∈
        (otZeroFoliation K U σ).distribution (γ t))
    {Γ : ℝ → OTUniversalCover K} (hΓ_cont : ContinuousOn Γ (Set.Icc 0 1))
    (hΓ_lifts : ∀ t ∈ Set.Icc (0 : ℝ) 1, quotientProj (U := U) (σ := σ) (Γ t) = γ t) :
    (Γ 1).1.1 = (Γ 0).1.1 := by
  let q := quotientProj (K := K) (U := U) (σ := σ)
  have hlocR := isLocalDiffeomorph_real_quotientProj (K := K) (U := U) (σ := σ)
  have hΓ_md : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) 1 Γ (Set.Icc 0 1) := by
    intro t ht
    let hlocAt := hlocR (Γ t)
    let inv := hlocAt.localInverse
    have hinv_src : γ t ∈ inv.source := by
      rw [← hΓ_lifts t ht]
      exact hlocAt.localInverse_mem_source
    have hpre : Γ ⁻¹' inv.target ∈ 𝓝[Set.Icc 0 1] t :=
      (hΓ_cont t ht).preimage_mem_nhdsWithin (inv.open_target.mem_nhds
        hlocAt.localInverse_mem_target)
    have hγ_pre : γ ⁻¹' inv.source ∈ 𝓝[Set.Icc 0 1] t :=
      (hγ.continuousOn t ht).preimage_mem_nhdsWithin (inv.open_source.mem_nhds hinv_src)
    have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Icc 0 1] t := self_mem_nhdsWithin
    have hev : (inv ∘ γ) =ᶠ[𝓝[Set.Icc 0 1] t] Γ := by
      filter_upwards [hpre, hγ_pre, hIcc_nhds] with u hu_tgt hu_src hu_Icc
      change inv (γ u) = Γ u
      rw [← hΓ_lifts u hu_Icc]
      exact hlocAt.localInverse_left_inv hu_tgt
    have hinv_md : ContMDiffWithinAt 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K) 1 inv
        inv.source (γ t) :=
      (hlocAt.contMDiffOn_localInverse.of_le one_le_infty_withTop) (γ t) hinv_src
    have hcomp_s : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) 1 (inv ∘ γ)
        (Set.Icc 0 1 ∩ γ ⁻¹' inv.source) t :=
      hinv_md.comp t ((hγ t ht).mono Set.inter_subset_left) Set.inter_subset_right
    have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) 1 (inv ∘ γ)
        (Set.Icc 0 1) t :=
      hcomp_s.mono_of_mem_nhdsWithin (Filter.inter_mem hIcc_nhds hγ_pre)
    exact hcomp.congr_of_eventuallyEq hev.symm (hev.self_of_nhdsWithin ht).symm
  have hval_Γ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) 1 (Subtype.val ∘ Γ) (Set.Icc 0 1) :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff (otUniversalCoverOpens K) Γ (Set.Icc 0 1)).mpr hΓ_md
  have hdiff : DifferentiableOn ℝ (Subtype.val ∘ Γ) (Set.Icc 0 1) :=
    (contMDiffOn_iff_contDiffOn.mp hval_Γ).differentiableOn one_ne_zero
  let fstCLM : OTAmbientSpace K →L[ℝ] (RealPlace K → ℂ) :=
    ContinuousLinearMap.fst ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ)
  refine constant_of_derivWithin_zero
    (fstCLM.differentiable.comp_differentiableOn hdiff)
    (fun u hu ↦ ?_) 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hu' : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hu
  rw [(fstCLM.hasFDerivAt.comp_hasDerivWithinAt u
    ((hdiff u hu').hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu')]
  have hqR : MDifferentiableAt 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K) q (Γ u) :=
    hlocR.contMDiff.mdifferentiableAt (by simp)
  have hΓ_u : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) Γ (Set.Icc 0 1) u :=
    (hΓ_md.mdifferentiableOn one_ne_zero) u hu'
  have hvel_map := TauCeti.Manifold.curveVelocityWithin_map hqR
    (uniqueDiffOn_Icc zero_lt_one u hu') hΓ_u
  have hcomp_eq : (q ∘ Γ) =ᶠ[𝓝[Set.Icc 0 1] u] γ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hΓ_lifts t ht
  have hmf_eq :
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) (q ∘ Γ) (Set.Icc 0 1) u =
        (tangentSpaceCast 𝓘(ℝ, OTAmbientSpace K) (γ u) (q (Γ u)) :
            TangentSpace 𝓘(ℝ, OTAmbientSpace K) (γ u) →L[ℝ]
              TangentSpace 𝓘(ℝ, OTAmbientSpace K) (q (Γ u))) ∘L
          mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, OTAmbientSpace K) γ (Set.Icc 0 1) u :=
    Filter.EventuallyEq.mfderivWithin_eq_of_mem hcomp_eq hu'
  have hvel_qΓ :
      TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) (q ∘ Γ) (Set.Icc 0 1) u =
        tangentSpaceCast 𝓘(ℝ, OTAmbientSpace K) (γ u) (q (Γ u))
          (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) γ (Set.Icc 0 1) u) := by
    rw [TauCeti.Manifold.curveVelocityWithin_apply, TauCeti.Manifold.curveVelocityWithin_apply,
      hmf_eq]
    rfl
  have hqΓ : q (Γ u) = γ u := hΓ_lifts u hu'
  have hmem := htan u hu'
  rw [otZeroFoliation_distribution] at hmem
  have hker_q :
      mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K) q (Γ u)
          (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) Γ (Set.Icc 0 1) u) ∈
        LinearMap.ker ((otForm K U σ).bilinFormAt (q (Γ u))) := by
    rw [← hvel_map, hvel_qΓ]
    generalize q (Γ u) = y at hqΓ ⊢
    subst hqΓ
    simpa [tangentSpaceCast] using hmem
  have hker_tilde := (mfderiv_quotientProj_mem_ker_otForm_iff (U := U) (σ := σ) (Γ u)
    (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) Γ (Set.Icc 0 1) u)).mp hker_q
  have hfst0 := (mem_ker_otTildeForm_iff (Γ u)
    (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) Γ (Set.Icc 0 1) u)).mp hker_tilde
  have hvel_val : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K)
      (Subtype.val ∘ Γ) (Set.Icc 0 1) u =
      mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
        (Subtype.val : OTUniversalCover K → OTAmbientSpace K) (Γ u)
        (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, OTAmbientSpace K) Γ (Set.Icc 0 1) u) :=
    TauCeti.Manifold.curveVelocityWithin_map
      (contMDiff_subtype_val.mdifferentiableAt (n := 1) (by simp))
      (uniqueDiffOn_Icc zero_lt_one u hu') hΓ_u
  rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.curveVelocityWithin_eq_derivWithin] at hvel_val
  exact (congrArg Prod.fst (hvel_val : derivWithin (Subtype.val ∘ Γ) (Set.Icc 0 1) u = _)).trans
    hfst0

/-- Every leaf `(otZeroFoliation K U σ).leaf (quotientProj z)` is contained in the image of
`otLeafImmersion (U := U) (σ := σ) z` (`main.tex:310`). -/
theorem leaf_otZeroFoliation_subset_range {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] (z : OTUniversalCover K) :
    (otZeroFoliation K U σ).leaf (quotientProj (U := U) (σ := σ) z) ⊆
      Set.range (otLeafImmersion (U := U) (σ := σ) z) := by
  let F := otZeroFoliation K U σ
  let q := quotientProj (K := K) (U := U) (σ := σ)
  have hcov : IsCoveringMap q :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := OTActionGroup K U σ) (E := OTUniversalCover K)).isCoveringMap
  let R : OeljeklausTomaManifold K U σ → OeljeklausTomaManifold K U σ → Prop :=
    fun y₁ y₂ ↦ ∀ z₁ : OTUniversalCover K, q z₁ = y₁ →
      ∃ z₂ : OTUniversalCover K, q z₂ = y₂ ∧ z₂.1.1 = z₁.1.1
  have hr : Equivalence R := by
    refine ⟨fun y z₁ hz₁ ↦ ⟨z₁, hz₁, rfl⟩, ?_, ?_⟩
    · intro y₁ y₂ h z₂ hz₂
      obtain ⟨z₁, hz₁⟩ := quotientProj_surjective (K := K) (U := U) (σ := σ) y₁
      obtain ⟨z₂', hz₂', heq⟩ := h z₁ hz₁
      obtain ⟨g, hg⟩ :=
        (quotientProj_eq_iff (U := U) (σ := σ) z₂' z₂).mp (hz₂'.trans hz₂.symm)
      refine ⟨g • z₁, ?_, ?_⟩
      · rw [← hz₁]
        exact quotientProj_smul (U := U) (σ := σ) g z₁
      · have h1 := congrArg (fun p : OTUniversalCover K ↦ p.1.1) hg
        simp only [← h1, coe_smul, ambientSMul_apply, heq]
    · intro y₁ y₂ y₃ h₁₂ h₂₃ z₁ hz₁
      obtain ⟨z₂, hz₂, heq₁₂⟩ := h₁₂ z₁ hz₁
      obtain ⟨z₃, hz₃, heq₂₃⟩ := h₂₃ z₂ hz₂
      exact ⟨z₃, hz₃, heq₂₃.trans heq₁₂⟩
  have hsame : F.SameLeaf ≤ R := by
    refine F.sameLeaf_le hr fun y₁ y₂ hab z₁ hz₁ ↦ ?_
    obtain ⟨γ, hγ, htan, hγ0, hγ1⟩ := F.joinedByTangentCurve_iff.mp hab
    let γI : C(unitInterval, OeljeklausTomaManifold K U σ) :=
      ⟨fun t ↦ γ t.1, hγ.continuousOn.comp_continuous continuous_subtype_val (fun t ↦ t.2)⟩
    have h0 : γI 0 = q z₁ := hγ0.trans hz₁.symm
    let ΓI := hcov.liftPath γI z₁ h0
    let Γ : ℝ → OTUniversalCover K := fun t ↦ ΓI (Set.projIcc 0 1 zero_le_one t)
    have hΓ_cont : ContinuousOn Γ (Set.Icc 0 1) :=
      (ΓI.continuous.comp continuous_projIcc).continuousOn
    have hΓ_lifts : ∀ t ∈ Set.Icc (0 : ℝ) 1, q (Γ t) = γ t := by
      intro t ht
      have hl := congrFun (hcov.liftPath_lifts γI z₁ h0) (Set.projIcc 0 1 zero_le_one t)
      simpa only [Function.comp_apply, Γ, γI, ContinuousMap.coe_mk,
        Set.projIcc_of_mem zero_le_one ht] using hl
    have hconst := liftPath_realPlace_const hγ htan hΓ_cont hΓ_lifts
    have hΓ0 : Γ 0 = z₁ := by
      change ΓI (Set.projIcc 0 1 zero_le_one 0) = z₁
      rw [Set.projIcc_left]
      exact hcov.liftPath_zero γI z₁ h0
    refine ⟨Γ 1, ?_, ?_⟩
    · exact (hΓ_lifts 1 (Set.right_mem_Icc.mpr zero_le_one)).trans hγ1
    · rw [hconst, hΓ0]
  intro y hy
  obtain ⟨z₂, hz₂, heq⟩ := hsame (q z) y (F.mem_leaf.mp hy) z rfl
  refine ⟨z₂.1.2, ?_⟩
  have hsub : tildeLeafMap z z₂.1.2 = z₂ := OTUniversalCover.ext (Prod.ext heq.symm rfl)
  rw [otLeafImmersion, hsub]
  exact hz₂

/-- Exact identification of every leaf of `otZeroFoliation K U σ` as the image of
`otLeafImmersion` (Theorem 2.6, `main.tex:277-278`; Section 2.2, `main.tex:310`). -/
theorem leaf_otZeroFoliation_eq_range {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] (z : OTUniversalCover K) :
    (otZeroFoliation K U σ).leaf (quotientProj (U := U) (σ := σ) z) =
      Set.range (otLeafImmersion (U := U) (σ := σ) z) := by
  refine Set.Subset.antisymm (leaf_otZeroFoliation_subset_range (U := U) (σ := σ) z) ?_
  have hhor : TauCeti.IsHorizontalMap 𝓘(ℝ, ComplexPlace K → ℂ)
      (otZeroFoliation K U σ).distribution (otLeafImmersion (U := U) (σ := σ) z) :=
    TauCeti.isHorizontalMap_iff_range_mfderiv_le.mpr
      fun w ↦ ((isIntegralManifold_otLeafImmersion (U := U) (σ := σ) z).range_mfderiv w).le
  have hsub := (otZeroFoliation K U σ).range_subset_leaf_of_isHorizontalMap hhor
    ((contMDiff_real_otLeafImmersion (U := U) (σ := σ) z).of_le (by simp)) z.1.2
  have hzz :
      otLeafImmersion (U := U) (σ := σ) z z.1.2 = quotientProj (U := U) (σ := σ) z :=
    congrArg (quotientProj (U := U) (σ := σ)) (OTUniversalCover.ext (Prod.ext rfl rfl))
  rwa [hzz] at hsub

/-- Stokes vanishing on `OeljeklausTomaManifold K U σ`: pulling back `otForm K U σ` along any
holomorphic map from a compact Hausdorff Riemann surface `C` yields `0` (`main.tex:267`). -/
theorem mpullback_otForm_eq_zero_of_holomorphic {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)]
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [T2Space C] [CompactSpace C]
    {f : C → OeljeklausTomaManifold K U σ}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, OTAmbientSpace K) ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, OTAmbientSpace K) ∞ f) :
    SmoothForm.mpullback f hfR (otForm K U σ) = 0 :=
  SmoothTwoForm.mpullback_eq_zero_of_isSemipositive_of_exact isSemipositive_otForm
    mextDerivₗ_otHalfDC hf hfR

/-- Leaf containment on `OeljeklausTomaManifold K U σ`: the image of any holomorphic map from a
compact connected Hausdorff Riemann surface `C` lies inside a single leaf of
`otZeroFoliation K U σ` (Theorem 2.7, `main.tex:280, 310`). -/
theorem range_subset_leaf_of_holomorphic {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)]
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {f : C → OeljeklausTomaManifold K U σ}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, OTAmbientSpace K) ∞ f) (x₀ : C) :
    Set.range f ⊆ (otZeroFoliation K U σ).leaf (f x₀) :=
  SmoothTwoForm.range_subset_leaf_of_exact isSemipositive_otForm isClosed_otForm
    finrank_ker_otForm one_le_infty_withTop mextDerivₗ_otHalfDC hf x₀

/-- Any holomorphic map from a compact connected Hausdorff Riemann surface into an
Oeljeklaus--Toma manifold `OeljeklausTomaManifold K U σ` is constant
(Theorem 2.9, `main.tex:316`). -/
theorem eq_const_of_holomorphic_compact_riemann_surface {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)]
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {f : C → OeljeklausTomaManifold K U σ}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, OTAmbientSpace K) ∞ f) :
    ∃ y₀ : OeljeklausTomaManifold K U σ, ∀ x : C, f x = y₀ := by
  refine SmoothTwoForm.eq_const_of_leaf_holomorphic_normedSpace
    (F := ComplexPlace K → ℂ) isSemipositive_otForm
    isClosed_otForm finrank_ker_otForm one_le_infty_withTop mextDerivₗ_otHalfDC (fun y ↦ ?_) hf
  obtain ⟨z, rfl⟩ := quotientProj_surjective (K := K) (U := U) (σ := σ) y
  exact ⟨otLeafImmersion (U := U) (σ := σ) z, injective_otLeafImmersion (U := U) (σ := σ) z,
    contMDiff_otLeafImmersion (U := U) (σ := σ) z,
    isIntegralManifold_otLeafImmersion (U := U) (σ := σ) z,
    leaf_otZeroFoliation_subset_range (U := U) (σ := σ) z⟩

/-- Every Oeljeklaus--Toma manifold `OeljeklausTomaManifold K U σ` contains no compact complex
curves (`1`-dimensional compact complex analytic submanifolds) (Theorem 2.9, `main.tex:316`). -/
theorem not_isCompact_isComplexCurveSubmanifold_oeljeklausTomaManifold
    {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)]
    {C : Set (OeljeklausTomaManifold K U σ)}
    (hC : Complex.IsComplexCurveSubmanifold 𝓘(ℂ, OTAmbientSpace K) C) (hcpt : IsCompact C) :
    False := by
  refine SmoothTwoForm.not_isCompact_isComplexCurveSubmanifold isSemipositive_otForm
    isClosed_otForm finrank_ker_otForm one_le_infty_withTop mextDerivₗ_otHalfDC
    (ComplexPlace K → ℂ) (fun y ↦ ?_) hC hcpt
  obtain ⟨z, rfl⟩ := quotientProj_surjective (K := K) (U := U) (σ := σ) y
  exact ⟨otLeafImmersion (U := U) (σ := σ) z, injective_otLeafImmersion (U := U) (σ := σ) z,
    contMDiff_otLeafImmersion (U := U) (σ := σ) z,
    isIntegralManifold_otLeafImmersion (U := U) (σ := σ) z,
    leaf_otZeroFoliation_subset_range (U := U) (σ := σ) z⟩

end QuotientFoliationAndCurves

end Papers.arxiv_1111_3828
