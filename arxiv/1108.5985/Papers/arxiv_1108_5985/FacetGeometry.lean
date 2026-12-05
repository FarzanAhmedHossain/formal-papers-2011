module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Z. Emiris, Vissarion Fisikopoulos,
   Christos Konaxis, Luis Peñaranda, "An Oracle-based, Output-sensitive Algorithm for
   Projections of Resultant Polytopes", arXiv:1108.5985, https://arxiv.org/abs/1108.5985.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_1108_5985.PolytopeGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope Dimensions, Facets, and Irredundant H-Representations

Develops the facet and supporting-hyperplane geometry needed for Algorithm 1 (`AlgComputeP`) and
Lemmas 3–6 of `arXiv:1108.5985` (`main.tex:930–1102`):

* `polytopeDim P`: affine dimension `finrank ℝ (affineSpan ℝ P).direction`.
* `OrientedHyperplane E`: an oriented hyperplane `H = {x | ⟪H.normal, x⟫ = H.offset}` with
  nonzero outer normal `H.normal ≠ 0`, closed halfspace `H.halfspace`, and positive-parallelism
  relation `SameNormalDir`.
* `IsSupportingHyperplane`, `IsFacet`, `SupportsFacet`, and `IsLegal` (`main.tex:952–954`).
* Finiteness of faces and facets (`numVertices`, `numFacets`), equal-dimension facet promotion
  (`supportsFacet_of_subset_of_dim_eq`), uniqueness of the unit intrinsic outer normal of a facet,
  and the irredundant facet H-representation theorem (`exists_facet_separating`,
  `polytope_eq_inter_facets`).
-/

public section

namespace Papers.arxiv_1108_5985

open Cslib.Polyhedra Set Finset
open scoped RealInnerProductSpace

section DimAndHyperplanes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The affine dimension `dim(P) = finrank ℝ (affineSpan ℝ P).direction` of a set `P ⊂ E`. -/
noncomputable def polytopeDim (P : Set E) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

omit [FiniteDimensional ℝ E] in
/-- Characterization of `polytopeDim` via `Module.finrank`. -/
theorem polytopeDim_eq_finrank (P : Set E) :
    polytopeDim P = Module.finrank ℝ (affineSpan ℝ P).direction := by
  rfl

omit [FiniteDimensional ℝ E] in
/-- Equal affine spans imply equal polytope dimensions. -/
theorem polytopeDim_eq_of_affineSpan_eq {P Q : Set E} (h : affineSpan ℝ P = affineSpan ℝ Q) :
    polytopeDim P = polytopeDim Q := by
  rw [polytopeDim_eq_finrank, polytopeDim_eq_finrank, h]

/-- Monotonicity of affine dimension under inclusion. -/
theorem polytopeDim_mono {P Q : Set E} (hPQ : P ⊆ Q) : polytopeDim P ≤ polytopeDim Q :=
  Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hPQ))

/-- A proper nonempty face of a polytope has strictly smaller affine dimension. -/
theorem polytopeDim_lt_of_ssubset {P F : Set E} (hP : IsPolytope P)
    (hPF : IsPolytopeFace P F) (hFne : F.Nonempty) (hss : F ⊂ P) :
    polytopeDim F < polytopeDim P := by
  have hle : affineSpan ℝ F ≤ affineSpan ℝ P := affineSpan_mono ℝ hPF.subset
  have hlt_aff : affineSpan ℝ F < affineSpan ℝ P := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hPne : P.Nonempty := hFne.mono hPF.subset
    have hmem : vertexCentroid P ∈ affineSpan ℝ F := by
      rw [heq]
      exact subset_affineSpan ℝ P (vertexCentroid_mem hP hPne)
    exact vertexCentroid_notMem_affineSpan_of_ssubset hP hPF hFne hss hmem
  have hne_aff : (affineSpan ℝ F : Set E).Nonempty := hFne.mono (subset_affineSpan ℝ F)
  exact Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hlt_aff hne_aff)

/-- If `Q ⊆ K` with `Q` nonempty and `dim(Q) = dim(K)`, then `Q` and `K` have the same affine
span. -/
theorem affineSpan_eq_of_subset_of_polytopeDim_eq {Q K : Set E} (hQK : Q ⊆ K)
    (hQne : Q.Nonempty) (hdim : polytopeDim Q = polytopeDim K) :
    affineSpan ℝ Q = affineSpan ℝ K := by
  have hdir_le : (affineSpan ℝ Q).direction ≤ (affineSpan ℝ K).direction :=
    AffineSubspace.direction_le (affineSpan_mono ℝ hQK)
  have hdir_eq : (affineSpan ℝ Q).direction = (affineSpan ℝ K).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le hdim
  obtain ⟨q, hq⟩ := hQne
  have hqQ : q ∈ affineSpan ℝ Q := subset_affineSpan ℝ Q hq
  have hqK : q ∈ affineSpan ℝ K := subset_affineSpan ℝ K (hQK hq)
  ext x
  refine ⟨fun hx ↦ affineSpan_mono ℝ hQK hx, fun hx ↦ ?_⟩
  have hv : x -ᵥ q ∈ (affineSpan ℝ Q).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hx hqK
  simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hqQ

/-- A nonempty set of affine dimension `0` is a singleton, equal to its affine span. -/
theorem eq_affineSpan_of_polytopeDim_eq_zero {Q : Set E} (hQne : Q.Nonempty)
    (hdim : polytopeDim Q = 0) : (affineSpan ℝ Q : Set E) = Q := by
  have hdir : (affineSpan ℝ Q).direction = ⊥ :=
    Submodule.finrank_eq_zero.1 hdim
  obtain ⟨q, hq⟩ := hQne
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_affineSpan ℝ Q)
  have hv : x -ᵥ q ∈ (affineSpan ℝ Q).direction :=
    AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ Q hq)
  rw [hdir, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
  rwa [hv]

/-- An oriented hyperplane `H = {x ∈ E | ⟪H.normal, x⟫ = H.offset}` with nonzero outer normal
vector `H.normal ≠ 0`. -/
@[ext] structure OrientedHyperplane (E : Type*) [Zero E] where
  /-- Outer normal vector of the hyperplane. -/
  normal : E
  /-- Right-hand side offset `c` of `{x | ⟪normal, x⟫ = c}`. -/
  offset : ℝ
  /-- Nondegeneracy condition `normal ≠ 0`. -/
  normal_ne_zero : normal ≠ 0

/-- The affine hyperplane `{x ∈ E | ⟪H.normal, x⟫ = H.offset}` determined by `H`. -/
def OrientedHyperplane.plane (H : OrientedHyperplane E) : Set E :=
  {x | ⟪H.normal, x⟫ = H.offset}

/-- The closed supporting halfspace `{x ∈ E | ⟪H.normal, x⟫ ≤ H.offset}` determined by `H`. -/
def OrientedHyperplane.halfspace (H : OrientedHyperplane E) : Set E :=
  {x | ⟪H.normal, x⟫ ≤ H.offset}

/-- Two oriented hyperplanes have the **same outer normal direction** (positively parallel outer
normals: `H₂.normal = c • H₁.normal` with `c > 0`, matching `main.tex:978–1003`). -/
def OrientedHyperplane.SameNormalDir (H₁ H₂ : OrientedHyperplane E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ H₂.normal = c • H₁.normal

/-- Two oriented hyperplanes are **parallel** (unoriented: `H₂.normal = c • H₁.normal` for some
`c ≠ 0`). -/
def OrientedHyperplane.IsParallel (H₁ H₂ : OrientedHyperplane E) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ H₂.normal = c • H₁.normal

omit [FiniteDimensional ℝ E] in
/-- Membership characterization for `OrientedHyperplane.plane`. -/
theorem OrientedHyperplane.mem_plane_iff {H : OrientedHyperplane E} {x : E} :
    x ∈ H.plane ↔ ⟪H.normal, x⟫ = H.offset := by
  rfl

omit [FiniteDimensional ℝ E] in
/-- Membership characterization for `OrientedHyperplane.halfspace`. -/
theorem OrientedHyperplane.mem_halfspace_iff {H : OrientedHyperplane E} {x : E} :
    x ∈ H.halfspace ↔ ⟪H.normal, x⟫ ≤ H.offset := by
  rfl

omit [FiniteDimensional ℝ E] in
/-- Reflexivity of `SameNormalDir`. -/
theorem OrientedHyperplane.SameNormalDir.refl (H : OrientedHyperplane E) :
    H.SameNormalDir H := by
  exact ⟨1, one_pos, by simp⟩

omit [FiniteDimensional ℝ E] in
/-- Unpacking `SameNormalDir` into a positive scaling factor. -/
theorem OrientedHyperplane.SameNormalDir.exists_pos_smul {H₁ H₂ : OrientedHyperplane E}
    (h : H₁.SameNormalDir H₂) : ∃ c : ℝ, 0 < c ∧ H₂.normal = c • H₁.normal := by
  exact h

omit [FiniteDimensional ℝ E] in
/-- Constructor for `IsParallel` from a nonzero scalar multiple. -/
theorem OrientedHyperplane.isParallel_of_smul {H₁ H₂ : OrientedHyperplane E} {c : ℝ}
    (hc : c ≠ 0) (hnorm : H₂.normal = c • H₁.normal) : H₁.IsParallel H₂ := by
  exact ⟨c, hc, hnorm⟩

/-- `H` is a **supporting hyperplane** of `P` (with outer normal `H.normal`) if `P ⊆ H.halfspace`
and `P ∩ H.plane` is nonempty (`main.tex:952–958, 1046–1049`). -/
def IsSupportingHyperplane (P : Set E) (H : OrientedHyperplane E) : Prop :=
  P ⊆ H.halfspace ∧ (P ∩ H.plane).Nonempty

omit [FiniteDimensional ℝ E] in
/-- Constructor for `IsSupportingHyperplane`. -/
theorem isSupportingHyperplane_mk {P : Set E} {H : OrientedHyperplane E}
    (hsub : P ⊆ H.halfspace) (hne : (P ∩ H.plane).Nonempty) : IsSupportingHyperplane P H := by
  exact ⟨hsub, hne⟩

omit [FiniteDimensional ℝ E] in
/-- Halfspace inclusion from `IsSupportingHyperplane`. -/
theorem IsSupportingHyperplane.subset_halfspace {P : Set E} {H : OrientedHyperplane E}
    (h : IsSupportingHyperplane P H) : P ⊆ H.halfspace := by
  exact h.1

omit [FiniteDimensional ℝ E] in
/-- Nonemptiness of the contact face from `IsSupportingHyperplane`. -/
theorem IsSupportingHyperplane.inter_plane_nonempty {P : Set E} {H : OrientedHyperplane E}
    (h : IsSupportingHyperplane P H) : (P ∩ H.plane).Nonempty := by
  exact h.2

/-- `F` is a **facet** of `P` if `F` is a nonempty face of `P` with `dim(F) + 1 = dim(P)`. -/
def IsFacet (P F : Set E) : Prop :=
  IsPolytopeFace P F ∧ F.Nonempty ∧ polytopeDim F + 1 = polytopeDim P

omit [FiniteDimensional ℝ E] in
/-- A facet is a face of the polytope. -/
theorem IsFacet.isPolytopeFace {P F : Set E} (h : IsFacet P F) : IsPolytopeFace P F := by
  exact h.1

omit [FiniteDimensional ℝ E] in
/-- A facet is nonempty. -/
theorem IsFacet.nonempty {P F : Set E} (h : IsFacet P F) : F.Nonempty := by
  exact h.2.1

omit [FiniteDimensional ℝ E] in
/-- A facet has affine dimension one less than the polytope. -/
theorem IsFacet.polytopeDim_add_one {P F : Set E} (h : IsFacet P F) :
    polytopeDim F + 1 = polytopeDim P := by
  exact h.2.2

omit [FiniteDimensional ℝ E] in
/-- Construct `IsFacet` from its defining properties. -/
theorem isFacet_mk {P F : Set E} (hface : IsPolytopeFace P F) (hne : F.Nonempty)
    (hdim : polytopeDim F + 1 = polytopeDim P) : IsFacet P F := by
  exact ⟨hface, hne, hdim⟩

/-- `H` **supports a facet** of `P` if `H` is a supporting hyperplane of `P` and `P ∩ H.plane`
is a facet of `P`. -/
def SupportsFacet (P : Set E) (H : OrientedHyperplane E) : Prop :=
  IsSupportingHyperplane P H ∧ IsFacet P (P ∩ H.plane)

omit [FiniteDimensional ℝ E] in
/-- Constructor for `SupportsFacet`. -/
theorem supportsFacet_mk {P : Set E} {H : OrientedHyperplane E}
    (hsup : IsSupportingHyperplane P H) (hfac : IsFacet P (P ∩ H.plane)) :
    SupportsFacet P H := by
  exact ⟨hsup, hfac⟩

omit [FiniteDimensional ℝ E] in
/-- Every facet-supporting hyperplane is a supporting hyperplane. -/
theorem SupportsFacet.isSupportingHyperplane {P : Set E} {H : OrientedHyperplane E}
    (h : SupportsFacet P H) : IsSupportingHyperplane P H := by
  exact h.1

omit [FiniteDimensional ℝ E] in
/-- The contact face of a facet-supporting hyperplane is a facet. -/
theorem SupportsFacet.isFacet {P : Set E} {H : OrientedHyperplane E}
    (h : SupportsFacet P H) : IsFacet P (P ∩ H.plane) := by
  exact h.2

/-- A hyperplane `H` is **legal** for `K` if it supports a facet of `K` (`main.tex:952–954`). -/
def IsLegal (K : Set E) (H : OrientedHyperplane E) : Prop :=
  SupportsFacet K H

omit [FiniteDimensional ℝ E] in
/-- Extract `SupportsFacet` from `IsLegal`. -/
theorem IsLegal.supportsFacet {K : Set E} {H : OrientedHyperplane E} (h : IsLegal K H) :
    SupportsFacet K H := by
  exact h

omit [FiniteDimensional ℝ E] in
/-- Construct `IsLegal` from `SupportsFacet`. -/
theorem isLegal_of_supportsFacet {K : Set E} {H : OrientedHyperplane E} (h : SupportsFacet K H) :
    IsLegal K H := by
  exact h

omit [FiniteDimensional ℝ E] in
/-- For a supporting hyperplane `H` of `P`, the intersection `P ∩ H.plane` equals the exposed
face `exposedFace P H.normal`. -/
theorem IsSupportingHyperplane.inter_plane_eq_exposedFace {P : Set E}
    {H : OrientedHyperplane E} (hH : IsSupportingHyperplane P H) :
    P ∩ H.plane = exposedFace P H.normal := by
  obtain ⟨hsub, ⟨p₀, hp₀P, hp₀H⟩⟩ := hH
  ext x
  rw [mem_inter_iff, mem_exposedFace_iff]
  simp only [OrientedHyperplane.plane, mem_ofPred_eq]
  refine ⟨fun ⟨hxP, hxH⟩ ↦ ⟨hxP, fun y hy ↦ by
    have hy' : ⟪H.normal, y⟫ ≤ H.offset := hsub hy
    linarith⟩,
    fun ⟨hxP, hxmax⟩ ↦ ⟨hxP, le_antisymm (hsub hxP) ?_⟩⟩
  have hp₀' : ⟪H.normal, p₀⟫ = H.offset := hp₀H
  linarith [hxmax p₀ hp₀P]

omit [FiniteDimensional ℝ E] in
/-- For a supporting hyperplane `H` of `P`, its offset equals `supportVal P H.normal`. -/
theorem IsSupportingHyperplane.offset_eq_supportVal {P : Set E}
    {H : OrientedHyperplane E} (hH : IsSupportingHyperplane P H) :
    H.offset = supportVal P H.normal := by
  obtain ⟨p₀, hp₀P, hp₀H⟩ := hH.2
  have hp₀exp : p₀ ∈ exposedFace P H.normal := by
    rw [← hH.inter_plane_eq_exposedFace]
    exact ⟨hp₀P, hp₀H⟩
  rw [supportVal_eq_of_mem_exposedFace hp₀exp]
  exact hp₀H.symm

omit [FiniteDimensional ℝ E] in
/-- Supporting hyperplanes with the same outer normal direction cut out the same exposed face. -/
theorem IsSupportingHyperplane.inter_plane_eq_of_sameNormalDir {P : Set E}
    {H₁ H₂ : OrientedHyperplane E} (h₁ : IsSupportingHyperplane P H₁)
    (h₂ : IsSupportingHyperplane P H₂) (hpar : H₁.SameNormalDir H₂) :
    P ∩ H₁.plane = P ∩ H₂.plane := by
  rcases hpar with ⟨c, hc, hnorm⟩
  rw [h₁.inter_plane_eq_exposedFace, h₂.inter_plane_eq_exposedFace, hnorm, exposedFace_smul hc]

omit [FiniteDimensional ℝ E] in
/-- Supporting hyperplanes of `P` with equal normals are identical. -/
theorem IsSupportingHyperplane.eq_of_normal_eq {P : Set E}
    {H₁ H₂ : OrientedHyperplane E} (h₁ : IsSupportingHyperplane P H₁)
    (h₂ : IsSupportingHyperplane P H₂) (hnorm : H₁.normal = H₂.normal) : H₁ = H₂ := by
  ext
  · exact hnorm
  · rw [h₁.offset_eq_supportVal, h₂.offset_eq_supportVal, hnorm]

/-- Every compact convex polytope has only finitely many faces. -/
theorem finite_faces_of_isPolytope {P : Set E} (hP : IsPolytope P) :
    {F : Set E | IsPolytopeFace P F}.Finite := by
  classical
  set V : Finset E := hP.finite_extremePoints.toFinset
  let φ : Set E → Finset E := fun F ↦ V.filter (· ∈ F)
  have hmaps : MapsTo φ {F : Set E | IsPolytopeFace P F} (V.powerset : Set (Finset E)) :=
    fun _ _ ↦ Finset.mem_powerset.2 (Finset.filter_subset _ _)
  refine (V.powerset.finite_toSet).of_injOn hmaps fun F₁ hF₁ F₂ hF₂ heq ↦ ?_
  have hset : P.extremePoints ℝ ∩ F₁ = P.extremePoints ℝ ∩ F₂ := by
    ext x
    have hx := Finset.ext_iff.1 heq x
    simp only [φ, Finset.mem_filter, V, hP.finite_extremePoints.mem_toFinset] at hx
    exact hx
  rw [hF₁.eq_convexHull_extremePoints_inter hP, hF₂.eq_convexHull_extremePoints_inter hP, hset]

/-- Every compact convex polytope has only finitely many facets. -/
theorem finite_facets_of_isPolytope {P : Set E} (hP : IsPolytope P) :
    {F : Set E | IsFacet P F}.Finite :=
  (finite_faces_of_isPolytope hP).subset fun _ hF ↦ hF.1

/-- Number of vertices `|P|` of a polytope `P` (`main.tex:1069`). -/
noncomputable def numVertices (P : Set E) : ℕ :=
  (P.extremePoints ℝ).ncard

/-- Any finite subset of extreme points of `P` has cardinality at most `numVertices P`. -/
theorem card_le_numVertices {P : Set E} (hP : IsPolytope P) {V : Finset E}
    (hsub : (V : Set E) ⊆ P.extremePoints ℝ) : V.card ≤ numVertices P := by
  classical
  unfold numVertices
  rw [Set.ncard_eq_toFinset_card _ hP.finite_extremePoints]
  exact Finset.card_le_card fun x hx ↦ hP.finite_extremePoints.mem_toFinset.2 (hsub hx)

/-- A proper finite subset of extreme points of `P` has cardinality strictly less than
`numVertices P`. -/
theorem card_lt_numVertices {P : Set E} (hP : IsPolytope P) {V : Finset E}
    (hsub : (V : Set E) ⊆ P.extremePoints ℝ) {v : E} (hv : v ∈ P.extremePoints ℝ)
    (hvnot : v ∉ V) : V.card < numVertices P := by
  classical
  unfold numVertices
  rw [Set.ncard_eq_toFinset_card _ hP.finite_extremePoints]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx ↦
    hP.finite_extremePoints.mem_toFinset.2 (hsub hx), fun heq ↦ hvnot ?_⟩)
  rw [heq]
  exact hP.finite_extremePoints.mem_toFinset.2 hv

/-- Number of facets `|P^H|` of a polytope `P` (`main.tex:1069`). -/
noncomputable def numFacets (P : Set E) : ℕ :=
  {F : Set E | IsFacet P F}.ncard

/-- **Equal-dimension facet promotion**: if `Q ⊆ K` with `K` a polytope and `dim(Q) = dim(K)`,
and `H` supports a facet of `Q` while also supporting `K`, then `H` supports a facet of `K`
(i.e. `H` is legal for `K`). -/
theorem supportsFacet_of_subset_of_dim_eq {Q K : Set E} (hK : IsPolytope K)
    (hQK : Q ⊆ K) (hdim : polytopeDim Q = polytopeDim K) {H : OrientedHyperplane E}
    (hHQ : SupportsFacet Q H) (hHK : IsSupportingHyperplane K H) :
    SupportsFacet K H := by
  refine ⟨hHK, ?_, hHK.2, ?_⟩
  · rw [hHK.inter_plane_eq_exposedFace]
    exact isPolytopeFace_exposedFace hK.convex H.normal
  · have hfaceK : IsPolytopeFace K (K ∩ H.plane) := by
      rw [hHK.inter_plane_eq_exposedFace]
      exact isPolytopeFace_exposedFace hK.convex H.normal
    have hssQ : Q ∩ H.plane ⊂ Q := by
      refine ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun heq ↦ ?_⟩
      have hdim_eq : polytopeDim (Q ∩ H.plane) = polytopeDim Q := congrArg polytopeDim heq
      have := hHQ.2.2.2
      omega
    have hssK : K ∩ H.plane ⊂ K := by
      refine ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun heq ↦ ?_⟩
      have hQsub : Q ⊆ H.plane := fun x hx ↦ (heq ▸ hQK hx).2
      exact hssQ.ne (Subset.antisymm inter_subset_left (subset_inter Subset.rfl hQsub))
    have hlt := polytopeDim_lt_of_ssubset hK hfaceK hHK.2 hssK
    have hge : polytopeDim (Q ∩ H.plane) ≤ polytopeDim (K ∩ H.plane) :=
      polytopeDim_mono (inter_subset_inter_left H.plane hQK)
    have hQdim := hHQ.2.2.2
    omega

end DimAndHyperplanes

section IntrinsicNormalsAndHRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An oriented hyperplane `H` is an **intrinsic unit facet hyperplane** of `P` if `H` supports a
facet of `P`, its outer normal lies in `(affineSpan ℝ P).direction`, and `‖H.normal‖ = 1`. -/
def IsUnitFacetHyperplane (P : Set E) (H : OrientedHyperplane E) : Prop :=
  SupportsFacet P H ∧ H.normal ∈ (affineSpan ℝ P).direction ∧ ‖H.normal‖ = 1

omit [FiniteDimensional ℝ E] in
/-- Constructor for `IsUnitFacetHyperplane`. -/
theorem isUnitFacetHyperplane_mk {P : Set E} {H : OrientedHyperplane E}
    (hs : SupportsFacet P H) (hmem : H.normal ∈ (affineSpan ℝ P).direction)
    (hnorm : ‖H.normal‖ = 1) : IsUnitFacetHyperplane P H := by
  exact ⟨hs, hmem, hnorm⟩

omit [FiniteDimensional ℝ E] in
/-- Every unit intrinsic facet hyperplane supports a facet. -/
theorem IsUnitFacetHyperplane.supportsFacet {P : Set E} {H : OrientedHyperplane E}
    (h : IsUnitFacetHyperplane P H) : SupportsFacet P H := by
  exact h.1

omit [FiniteDimensional ℝ E] in
/-- The normal of a unit intrinsic facet hyperplane lies in the direction of `affineSpan ℝ P`. -/
theorem IsUnitFacetHyperplane.normal_mem_direction {P : Set E} {H : OrientedHyperplane E}
    (h : IsUnitFacetHyperplane P H) : H.normal ∈ (affineSpan ℝ P).direction := by
  exact h.2.1

omit [FiniteDimensional ℝ E] in
/-- The normal of a unit intrinsic facet hyperplane has unit norm. -/
theorem IsUnitFacetHyperplane.norm_eq_one {P : Set E} {H : OrientedHyperplane E}
    (h : IsUnitFacetHyperplane P H) : ‖H.normal‖ = 1 := by
  exact h.2.2

/-- Every facet `F` of a polytope `P` has at most one unit intrinsic outer normal hyperplane:
if `H₁, H₂` are unit facet hyperplanes cutting out the same facet `F`, then `H₁ = H₂`. -/
theorem eq_of_isUnitFacetHyperplane_same_face {P : Set E} (hP : IsPolytope P)
    {H₁ H₂ : OrientedHyperplane E} (h₁ : IsUnitFacetHyperplane P H₁)
    (h₂ : IsUnitFacetHyperplane P H₂) (hface : P ∩ H₁.plane = P ∩ H₂.plane) :
    H₁ = H₂ := by
  set F := P ∩ H₁.plane
  set W := (affineSpan ℝ P).direction
  set U := (affineSpan ℝ F).direction
  have hUleW : U ≤ W := AffineSubspace.direction_le (affineSpan_mono ℝ inter_subset_left)
  have hFne : F.Nonempty := h₁.1.2.2.1
  have hdim_sum : Module.finrank ℝ U + 1 = Module.finrank ℝ W := h₁.1.2.2.2
  have hperp_dim : Module.finrank ℝ (Uᗮ ⊓ W : Submodule ℝ E) = 1 :=
    Submodule.finrank_add_inf_finrank_orthogonal' hUleW hdim_sum
  have hmem_perp : ∀ {H : OrientedHyperplane E}, IsUnitFacetHyperplane P H → P ∩ H.plane = F →
      H.normal ∈ (Uᗮ ⊓ W : Submodule ℝ E) := fun {H} hH hHF ↦ by
    refine ⟨?_, hH.2.1⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal']
    intro v hv
    have hv' : v ∈ vectorSpan ℝ F := by
      rwa [← direction_affineSpan]
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hv'
    rintro _ ⟨x, hxF, y, hyF, rfl⟩
    rw [← hHF] at hxF hyF
    change ⟪H.normal, x - y⟫ = 0
    rw [inner_sub_right]
    have hxH : ⟪H.normal, x⟫ = H.offset := hxF.2
    have hyH : ⟪H.normal, y⟫ = H.offset := hyF.2
    linarith
  have hm₁ : H₁.normal ∈ (Uᗮ ⊓ W : Submodule ℝ E) := hmem_perp h₁ rfl
  have hm₂ : H₂.normal ∈ (Uᗮ ⊓ W : Submodule ℝ E) := hmem_perp h₂ hface.symm
  obtain ⟨e, _, he_span⟩ := finrank_eq_one_iff'.1 hperp_dim
  obtain ⟨c₁, hc₁⟩ := he_span ⟨H₁.normal, hm₁⟩
  obtain ⟨c₂, hc₂⟩ := he_span ⟨H₂.normal, hm₂⟩
  have hc₁_eq : H₁.normal = c₁ • (e : E) := (congrArg Subtype.val hc₁).symm
  have hc₂_eq : H₂.normal = c₂ • (e : E) := (congrArg Subtype.val hc₂).symm
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ h₁.1.1.2.elim fun _ _ ↦ by
    have : H₁.normal = 0 := by rw [hc₁_eq, h, zero_smul]
    exact H₁.normal_ne_zero this
  have hnorm_rel : H₂.normal = (c₂ / c₁) • H₁.normal := by
    rw [hc₁_eq, hc₂_eq, smul_smul, div_mul_cancel₀ _ hc₁_ne]
  have habs : |c₂ / c₁| = 1 := by
    have h2 : ‖H₂.normal‖ = |c₂ / c₁| * ‖H₁.normal‖ := by
      rw [hnorm_rel, norm_smul, Real.norm_eq_abs]
    rw [h₁.2.2, h₂.2.2, mul_one] at h2
    exact h2.symm
  have hFss : F ⊂ P := by
    refine ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun heq ↦ ?_⟩
    have h1 : polytopeDim F = polytopeDim P := congrArg polytopeDim heq
    have h2 : polytopeDim F + 1 = polytopeDim P := h₁.1.2.2.2
    omega
  set b := vertexCentroid P
  have hbP : b ∈ P := vertexCentroid_mem hP (hFne.mono inter_subset_left)
  have hbnotF : b ∉ F := vertexCentroid_notMem_of_ssubset hP h₁.1.2.1 hFss
  obtain ⟨p, hpF⟩ := hFne
  have hpP : p ∈ P := hpF.1
  have hp1 : ⟪H₁.normal, p⟫ = H₁.offset := hpF.2
  have hp2 : ⟪H₂.normal, p⟫ = H₂.offset := (hface ▸ hpF).2
  have hb1 : ⟪H₁.normal, b⟫ < H₁.offset :=
    (h₁.1.1.1 hbP).lt_of_ne fun heq ↦ hbnotF ⟨hbP, heq⟩
  have hb2 : ⟪H₂.normal, b⟫ < H₂.offset :=
    (h₂.1.1.1 hbP).lt_of_ne fun heq ↦ hbnotF (hface.symm ▸ ⟨hbP, heq⟩)
  have hpos1 : 0 < ⟪H₁.normal, p - b⟫ := by rw [inner_sub_right]; linarith
  have hpos2 : 0 < ⟪H₂.normal, p - b⟫ := by rw [inner_sub_right]; linarith
  rw [hnorm_rel, inner_smul_left, RCLike.conj_to_real] at hpos2
  have hratio_pos : 0 < c₂ / c₁ := pos_of_mul_pos_left hpos2 hpos1.le
  have hratio_one : c₂ / c₁ = 1 := by rw [← abs_of_pos hratio_pos, habs]
  have hnorm_eq : H₁.normal = H₂.normal := by rw [hnorm_rel, hratio_one, one_smul]
  exact h₁.1.1.eq_of_normal_eq h₂.1.1 hnorm_eq

/-- Convert an affine functional `ℓ : E →ᵃ[ℝ] ℝ` non-constant on `P` into a unit intrinsic
`OrientedHyperplane E` agreeing with `ℓ ≤ 0` and `ℓ = 0` on `affineSpan ℝ P`. -/
private lemma exists_unit_hyperplane_of_affineMap {P : Set E} (hPne : P.Nonempty)
    (ℓ : E →ᵃ[ℝ] ℝ) (hnc : ∃ x ∈ P, ∃ y ∈ P, ℓ x ≠ ℓ y) :
    ∃ H : OrientedHyperplane E, H.normal ∈ (affineSpan ℝ P).direction ∧ ‖H.normal‖ = 1 ∧
      ∀ x ∈ affineSpan ℝ P, (x ∈ H.halfspace ↔ ℓ x ≤ 0) ∧ (x ∈ H.plane ↔ ℓ x = 0) := by
  set W := (affineSpan ℝ P).direction
  let wFull : E := (InnerProductSpace.toDual ℝ E).symm ℓ.linear.toContinuousLinearMap
  have hwFull : ∀ v : E, ⟪wFull, v⟫ = ℓ.linear v := fun v ↦
    InnerProductSpace.toDual_symm_apply
  set w : E := W.starProjection wFull
  have hwW : w ∈ W := by
    dsimp only [w]
    rw [Submodule.starProjection_apply]
    exact (W.orthogonalProjectionOnto wFull).2
  have hw_eq : ∀ v ∈ W, ⟪w, v⟫ = ℓ.linear v := fun v hv ↦ by
    have horth : wFull - w ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal wFull
    have h0 : ⟪wFull - w, v⟫ = 0 := (Submodule.mem_orthogonal' W _).1 horth v hv
    rw [inner_sub_left] at h0
    linarith [hwFull v]
  have hw_ne : w ≠ 0 := by
    intro hw0
    rcases hnc with ⟨x, hxP, y, hyP, hxy⟩
    have hvW : x - y ∈ W := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ P hxP) (subset_affineSpan ℝ P hyP)
    have h0 : ℓ.linear (x - y) = 0 := by
      rw [← hw_eq (x - y) hvW, hw0, inner_zero_left]
    have hdiff : ℓ x - ℓ y = ℓ.linear (x - y) := by
      rw [← vsub_eq_sub, ← ℓ.linear_apply_vsub, vsub_eq_sub]
    exact hxy (sub_eq_zero.1 (hdiff.trans h0))
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  obtain ⟨p₀, hp₀P⟩ := hPne
  set u : E := (‖w‖⁻¹) • w
  have huW : u ∈ W := W.smul_mem _ hwW
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwnorm.le), inv_mul_cancel₀ hwnorm.ne']
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  set c : ℝ := ⟪u, p₀⟫ - ‖w‖⁻¹ * ℓ p₀
  refine ⟨⟨u, c, hu_ne⟩, huW, hu_norm, fun x hxaff ↦ ?_⟩
  have hvW : x - p₀ ∈ W :=
    AffineSubspace.vsub_mem_direction hxaff (subset_affineSpan ℝ P hp₀P)
  have hrel : ⟪u, x⟫ - c = ‖w‖⁻¹ * ℓ x := by
    have h1 : ⟪u, x⟫ - ⟪u, p₀⟫ = ‖w‖⁻¹ * (ℓ x - ℓ p₀) := by
      rw [← inner_sub_right, inner_smul_left, RCLike.conj_to_real, hw_eq (x - p₀) hvW,
        ← vsub_eq_sub, ℓ.linear_apply_vsub, vsub_eq_sub]
    dsimp only [c]
    linarith
  have hinv_pos : 0 < ‖w‖⁻¹ := inv_pos.2 hwnorm
  simp only [OrientedHyperplane.halfspace, OrientedHyperplane.plane, mem_ofPred_eq]
  constructor
  · rw [← sub_nonpos, hrel]
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hinv_pos,
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos hinv_pos.le h⟩
  · rw [← sub_eq_zero, hrel, mul_eq_zero]
    simp [hinv_pos.ne']

/-- **Irredundant H-representation Theorem**: for any nonempty polytope `Q ⊂ E`, there exists a
finite set `L` of unit intrinsic facet hyperplanes cutting out `Q` inside `affineSpan ℝ Q`:
`Q = {x ∈ affineSpan ℝ Q | ∀ H ∈ L, x ∈ H.halfspace}` and every `H ∈ L` satisfies
`IsUnitFacetHyperplane Q H`. -/
theorem exists_finset_unitFacetHyperplanes {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    ∃ L : Finset (OrientedHyperplane E),
      (∀ H ∈ L, IsUnitFacetHyperplane Q H) ∧
      Q = {x ∈ affineSpan ℝ Q | ∀ H ∈ L, x ∈ H.halfspace} := by
  classical
  obtain ⟨_, Lset, hLfin, hQeq⟩ := isPolytope_iff_isHPolytope.1 hQ
  have hex : ∃ n : ℕ, ∃ L : Finset (E →ᵃ[ℝ] ℝ), L.card = n ∧
      Q = {x ∈ affineSpan ℝ Q | ∀ ℓ ∈ L, ℓ x ≤ 0} := by
    refine ⟨hLfin.toFinset.card, hLfin.toFinset, rfl, ?_⟩
    ext x
    simp only [mem_ofPred_eq, hLfin.mem_toFinset]
    refine ⟨fun hx ↦ ⟨subset_affineSpan ℝ Q hx, fun ℓ hℓ ↦ (hQeq ▸ hx) ℓ hℓ⟩,
      fun ⟨_, hle⟩ ↦ hQeq ▸ hle⟩
  set nmin := Nat.find hex
  obtain ⟨L, hLcard, hQL⟩ := Nat.find_spec hex
  have hmemQL : ∀ x, x ∈ Q ↔ x ∈ affineSpan ℝ Q ∧ ∀ m ∈ L, m x ≤ 0 := fun x ↦ by
    conv_lhs => rw [hQL]
    rfl
  have hmin : ∀ ℓ ∈ L, ∃ z ∈ affineSpan ℝ Q, 0 < ℓ z ∧ ∀ m ∈ L.erase ℓ, m z ≤ 0 := by
    intro ℓ hℓ
    by_contra hnone
    push Not at hnone
    have hQerase : Q = {x ∈ affineSpan ℝ Q | ∀ m ∈ L.erase ℓ, m x ≤ 0} := by
      ext x
      rw [hmemQL x]
      constructor
      · rintro ⟨hxaff, hle⟩
        exact ⟨hxaff, fun m hm ↦ hle m (Finset.mem_of_mem_erase hm)⟩
      · rintro ⟨hxaff, hle⟩
        refine ⟨hxaff, fun m hm ↦ ?_⟩
        by_cases hmℓ : m = ℓ
        · subst hmℓ
          by_contra hgt
          obtain ⟨m', hm', hm'gt⟩ := hnone x hxaff (not_le.1 hgt)
          linarith [hle m' hm']
        · exact hle m (Finset.mem_erase.2 ⟨hmℓ, hm⟩)
    have hlt : (L.erase ℓ).card < nmin := by
      rw [Finset.card_erase_of_mem hℓ]
      have hpos : 0 < L.card := Finset.card_pos.2 ⟨ℓ, hℓ⟩
      omega
    exact Nat.find_min hex hlt ⟨L.erase ℓ, rfl, hQerase⟩
  set b := vertexCentroid Q
  have hbQ : b ∈ Q := vertexCentroid_mem hQ hQne
  have hball_lt : ∀ ℓ ∈ L, ℓ b < 0 := fun ℓ hℓ ↦ by
    have hle : ℓ b ≤ 0 := (hmemQL b).1 hbQ |>.2 ℓ hℓ
    refine hle.lt_of_ne fun hb0 ↦ ?_
    have hall0 : ∀ x ∈ Q, ℓ x = 0 := fun x hx ↦ by
      by_contra hne0
      have hxlt : ℓ x < 0 := ((hmemQL x).1 hx).2 ℓ hℓ |>.lt_of_ne hne0
      have hblt := hQ.apply_vertexCentroid_lt hQne (fun w hw ↦ ((hmemQL w).1 hw).2 ℓ hℓ) hx hxlt
      linarith
    obtain ⟨z, hzaff, hzpos, _⟩ := hmin ℓ hℓ
    have haff0 : ∀ y ∈ affineSpan ℝ Q, ℓ y = 0 := by
      intro y hy
      have hker : Q ⊆ (AffineSubspace.mk' b (LinearMap.ker ℓ.linear) : Set E) := fun x hx ↦ by
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, ℓ.linear_apply_vsub,
          vsub_eq_sub, hall0 x hx, hb0, sub_self]
      have hyker : y ∈ AffineSubspace.mk' b (LinearMap.ker ℓ.linear) :=
        affineSpan_le.2 hker hy
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, ℓ.linear_apply_vsub, vsub_eq_sub,
        hb0, sub_zero] at hyker
      exact hyker
    linarith [haff0 z hzaff]
  have hfacet_of_mem : ∀ ℓ ∈ L,
      ∃ H : OrientedHyperplane E, IsUnitFacetHyperplane Q H ∧
        ∀ x ∈ affineSpan ℝ Q, (x ∈ H.halfspace ↔ ℓ x ≤ 0) ∧ (x ∈ H.plane ↔ ℓ x = 0) := by
    intro ℓ hℓ
    obtain ⟨z, hzaff, hzpos, hzrest⟩ := hmin ℓ hℓ
    have hblt : ℓ b < 0 := hball_lt ℓ hℓ
    have hden : 0 < ℓ z - ℓ b := by linarith
    set t : ℝ := (-ℓ b) / (ℓ z - ℓ b)
    have ht0 : 0 < t := div_pos (neg_pos.2 hblt) hden
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
    set p : E := AffineMap.lineMap b z t
    have hpaff : p ∈ affineSpan ℝ Q :=
      AffineMap.lineMap_mem t (subset_affineSpan ℝ Q hbQ) hzaff
    have hline_eval : ∀ (m : E →ᵃ[ℝ] ℝ) (s : ℝ),
        m (AffineMap.lineMap b z s) = (1 - s) * m b + s * m z := fun m s ↦ by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      ring
    have hpℓ : ℓ p = 0 := by
      rw [hline_eval ℓ t]
      dsimp only [t]
      field_simp [hden.ne']
      ring
    have hprest : ∀ m ∈ L.erase ℓ, m p < 0 := fun m hm ↦ by
      rw [hline_eval m t]
      have hmb : m b < 0 := hball_lt m (Finset.mem_of_mem_erase hm)
      have hmz : m z ≤ 0 := hzrest m hm
      nlinarith
    have hpQ : p ∈ Q := (hmemQL p).2 ⟨hpaff, fun m hm ↦ by
      by_cases hmℓ : m = ℓ
      · subst hmℓ; exact hpℓ.le
      · exact (hprest m (Finset.mem_erase.2 ⟨hmℓ, hm⟩)).le⟩
    have hnc : ∃ x ∈ Q, ∃ y ∈ Q, ℓ x ≠ ℓ y := ⟨b, hbQ, p, hpQ, by linarith⟩
    obtain ⟨H, hHW, hHnorm, hHeq⟩ := exists_unit_hyperplane_of_affineMap hQne ℓ hnc
    refine ⟨H, ?_, hHeq⟩
    have hsup : IsSupportingHyperplane Q H := by
      refine ⟨fun x hx ↦ (hHeq x (subset_affineSpan ℝ Q hx)).1.2 (((hmemQL x).1 hx).2 ℓ hℓ),
        ⟨p, hpQ, (hHeq p hpaff).2.2 hpℓ⟩⟩
    have hface : IsPolytopeFace Q (Q ∩ H.plane) := by
      rw [hsup.inter_plane_eq_exposedFace]
      exact isPolytopeFace_exposedFace hQ.convex H.normal
    have hFne : (Q ∩ H.plane).Nonempty := hsup.2
    have hss : Q ∩ H.plane ⊂ Q := by
      refine ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun heq ↦ ?_⟩
      have hbH : b ∈ H.plane := (heq ▸ hbQ).2
      have := (hHeq b (subset_affineSpan ℝ Q hbQ)).2.1 hbH
      linarith
    have hlt := polytopeDim_lt_of_ssubset hQ hface hFne hss
    have hker_le : ((affineSpan ℝ Q).direction ⊓ LinearMap.ker ℓ.linear : Submodule ℝ E) ≤
        (affineSpan ℝ (Q ∩ H.plane)).direction := by
      intro v ⟨hvW, hvker⟩
      have hv0 : ℓ.linear v = 0 := LinearMap.mem_ker.1 hvker
      let eps_fun : (E →ᵃ[ℝ] ℝ) → ℝ := fun m ↦ (-m p) / (|m.linear v| + 1)
      let ε : ℝ := if hs : (L.erase ℓ).Nonempty then
        min 1 ((L.erase ℓ).inf' hs eps_fun) else 1
      have hεpos : 0 < ε := by
        dsimp only [ε]
        split_ifs with hs
        · exact lt_min one_pos ((Finset.lt_inf'_iff hs).2 fun m hm ↦
            div_pos (neg_pos.2 (hprest m hm)) (by positivity))
        · exact one_pos
      have hpv_aff : p + ε • v ∈ affineSpan ℝ Q := by
        have := AffineSubspace.vadd_mem_of_mem_direction
          ((affineSpan ℝ Q).direction.smul_mem ε hvW) hpaff
        simpa only [vadd_eq_add, add_comm] using this
      have hpv_eval : ∀ m : E →ᵃ[ℝ] ℝ, m (p + ε • v) = m p + ε * m.linear v := fun m ↦ by
        have h1 := m.map_vadd p (ε • v)
        simpa only [vadd_eq_add, map_smul, smul_eq_mul, add_comm] using h1
      have hpv_ℓ : ℓ (p + ε • v) = 0 := by
        rw [hpv_eval, hpℓ, hv0, mul_zero, add_zero]
      have hpv_Q : p + ε • v ∈ Q := (hmemQL (p + ε • v)).2 ⟨hpv_aff, fun m hm ↦ by
        by_cases hmℓ : m = ℓ
        · subst hmℓ; exact hpv_ℓ.le
        · have hmer : m ∈ L.erase ℓ := Finset.mem_erase.2 ⟨hmℓ, hm⟩
          have hs : (L.erase ℓ).Nonempty := ⟨m, hmer⟩
          have hεle : ε ≤ eps_fun m := by
            dsimp only [ε]
            rw [dite_eq_left hs]
            exact (min_le_right 1 _).trans (Finset.inf'_le eps_fun hmer)
          have hprod : ε * (|m.linear v| + 1) ≤ -m p :=
            (mul_le_mul_of_nonneg_right hεle (by positivity)).trans_eq
              (div_mul_cancel₀ _ (by positivity))
          rw [hpv_eval]
          nlinarith [le_abs_self (m.linear v)]⟩
      have hpv_F : p + ε • v ∈ Q ∩ H.plane := ⟨hpv_Q, (hHeq _ hpv_aff).2.2 hpv_ℓ⟩
      have hεv_mem : ε • v ∈ (affineSpan ℝ (Q ∩ H.plane)).direction := by
        have h := AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ hpv_F) (subset_affineSpan ℝ _ ⟨hpQ, (hHeq p hpaff).2.2 hpℓ⟩)
        simpa only [vsub_eq_sub, add_sub_cancel_left] using h
      simpa only [inv_smul_smul₀ hεpos.ne'] using
        (affineSpan ℝ (Q ∩ H.plane)).direction.smul_mem ε⁻¹ hεv_mem
    have hcodim : polytopeDim Q ≤
        Module.finrank ℝ ((affineSpan ℝ Q).direction ⊓ LinearMap.ker ℓ.linear : Submodule ℝ E) +
          1 := by
      let φ : (affineSpan ℝ Q).direction →ₗ[ℝ] ℝ :=
        ℓ.linear.comp (affineSpan ℝ Q).direction.subtype
      have hrank := LinearMap.finrank_range_add_finrank_ker φ
      have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
        calc Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ ℝ :=
              Submodule.finrank_le _
          _ = 1 := Module.finrank_self ℝ
      have hker_eq : Module.finrank ℝ (LinearMap.ker φ) =
          Module.finrank ℝ ((affineSpan ℝ Q).direction ⊓ LinearMap.ker ℓ.linear :
            Submodule ℝ E) := by
        let e : LinearMap.ker φ ≃ₗ[ℝ]
            ((affineSpan ℝ Q).direction ⊓ LinearMap.ker ℓ.linear : Submodule ℝ E) :=
          { toFun := fun x ↦ ⟨x.1.1, x.1.2, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 y.2.2)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact e.finrank_eq
      change Module.finrank ℝ (affineSpan ℝ Q).direction ≤ _
      omega
    have hge : Module.finrank ℝ
        ((affineSpan ℝ Q).direction ⊓ LinearMap.ker ℓ.linear : Submodule ℝ E) ≤
        polytopeDim (Q ∩ H.plane) := Submodule.finrank_mono hker_le
    refine ⟨⟨hsup, hface, hFne, by omega⟩, hHW, hHnorm⟩
  choose Hf hHf_unit hHf_eq using fun ℓ : L ↦ hfacet_of_mem ℓ.1 ℓ.2
  refine ⟨Finset.univ.image Hf, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_image.1 hH with ⟨ℓ, _, rfl⟩
    exact hHf_unit ℓ
  · ext x
    rw [hmemQL x]
    simp only [mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨fun ⟨hxaff, hle⟩ ↦ ⟨hxaff, fun ℓ ↦ (hHf_eq ℓ x hxaff).1.2 (hle ℓ.1 ℓ.2)⟩,
      fun ⟨hxaff, hle⟩ ↦ ⟨hxaff, fun m hm ↦ (hHf_eq ⟨m, hm⟩ x hxaff).1.1 (hle ⟨m, hm⟩)⟩⟩

/-- **Exact Facet H-Representation**: any nonempty polytope `Q ⊂ E` equals the intersection of
all its unit intrinsic facet-supporting halfspaces inside `affineSpan ℝ Q`. -/
theorem polytope_eq_inter_unitFacetHyperplanes {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) :
    Q = {x ∈ affineSpan ℝ Q | ∀ H : OrientedHyperplane E,
      IsUnitFacetHyperplane Q H → x ∈ H.halfspace} := by
  obtain ⟨L, hLunit, hQL⟩ := exists_finset_unitFacetHyperplanes hQ hQne
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hx
    exact ⟨subset_affineSpan ℝ Q hx, fun H hH ↦ hH.1.1.1 hx⟩
  · rintro ⟨hxaff, hle⟩
    rw [hQL]
    exact ⟨hxaff, fun H hHL ↦ hle H (hLunit H hHL)⟩

/-- **Separation by a facet hyperplane**: for any nonempty polytope `Q ⊂ E` and any
`y ∈ affineSpan ℝ Q \ Q`, there exists a unit intrinsic facet hyperplane `H` of `Q` strictly
separating `y` from `Q` (`H.offset < ⟪H.normal, y⟫`). -/
theorem exists_unitFacetHyperplane_separating {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    {y : E} (hyaff : y ∈ affineSpan ℝ Q) (hyQ : y ∉ Q) :
    ∃ H : OrientedHyperplane E, IsUnitFacetHyperplane Q H ∧ H.offset < ⟪H.normal, y⟫ := by
  by_contra hnone
  push Not at hnone
  apply hyQ
  rw [polytope_eq_inter_unitFacetHyperplanes hQ hQne]
  exact ⟨hyaff, fun H hH ↦ hnone H hH⟩

/-- Every polytope `P` has only finitely many unit intrinsic facet hyperplanes. -/
theorem finite_unitFacetHyperplanes_of_isPolytope {P : Set E} (hP : IsPolytope P) :
    {H : OrientedHyperplane E | IsUnitFacetHyperplane P H}.Finite := by
  refine (finite_facets_of_isPolytope hP).of_injOn (f := fun H : OrientedHyperplane E ↦ P ∩ H.plane)
    (fun H hH ↦ hH.1.2) fun H₁ h₁ H₂ h₂ heq ↦
      eq_of_isUnitFacetHyperplane_same_face hP h₁ h₂ heq

/-- Every facet of a polytope `P` is supported by a unique unit intrinsic facet hyperplane. -/
theorem existsUnique_unitFacetHyperplane_of_isFacet {P F : Set E} (hP : IsPolytope P)
    (hPF : IsFacet P F) :
    ∃! H : OrientedHyperplane E, IsUnitFacetHyperplane P H ∧ P ∩ H.plane = F := by
  have hPne : P.Nonempty := hPF.2.1.mono hPF.1.subset
  have hFexp : IsExposed ℝ P F := hPF.1.isExposed hP
  obtain ⟨ℓ, hFℓ⟩ := hFexp hPF.2.1
  have hFne : F.Nonempty := hPF.2.1
  obtain ⟨p, hpF⟩ := hFne
  let aℓ : E →ᵃ[ℝ] ℝ := ℓ.toLinearMap.toAffineMap - AffineMap.const ℝ E (ℓ p)
  have haℓ : ∀ x : E, aℓ x = ℓ x - ℓ p := fun _ ↦ rfl
  have hnc : ∃ x ∈ P, ∃ y ∈ P, aℓ x ≠ aℓ y := by
    have hss : F ⊂ P := ssubset_iff_subset_ne.2 ⟨hPF.1.subset, fun heq ↦ by
      have := congrArg polytopeDim heq; have := hPF.2.2; omega⟩
    have hbP : vertexCentroid P ∈ P := vertexCentroid_mem hP hPne
    have hbnotF : vertexCentroid P ∉ F := vertexCentroid_notMem_of_ssubset hP hPF.1 hss
    refine ⟨vertexCentroid P, hbP, p, hPF.1.subset hpF, fun heq ↦ hbnotF ?_⟩
    rw [hFℓ]
    refine ⟨hbP, fun y hy ↦ ?_⟩
    have hbp : ℓ (vertexCentroid P) = ℓ p := by
      rw [haℓ, haℓ] at heq
      linarith
    have hpmax := (hFℓ ▸ hpF).2 y hy
    linarith
  obtain ⟨H, hHW, hHnorm, hHeq⟩ := exists_unit_hyperplane_of_affineMap hPne aℓ hnc
  have hHsup : IsSupportingHyperplane P H := by
    refine ⟨fun x hx ↦ (hHeq x (subset_affineSpan ℝ P hx)).1.2 ?_,
      ⟨p, hPF.1.subset hpF, (hHeq p (subset_affineSpan ℝ P (hPF.1.subset hpF))).2.2 ?_⟩⟩
    · rw [haℓ, sub_nonpos]
      exact (hFℓ ▸ hpF).2 x hx
    · rw [haℓ, sub_self]
  have hHF : P ∩ H.plane = F := by
    ext x
    constructor
    · rintro ⟨hxP, hxH⟩
      have ha0 := (hHeq x (subset_affineSpan ℝ P hxP)).2.1 hxH
      rw [haℓ, sub_eq_zero] at ha0
      rw [hFℓ]
      exact ⟨hxP, fun y hy ↦ ha0.symm ▸ (hFℓ ▸ hpF).2 y hy⟩
    · intro hxF
      have hxP := hPF.1.subset hxF
      refine ⟨hxP, (hHeq x (subset_affineSpan ℝ P hxP)).2.2 ?_⟩
      rw [haℓ, sub_eq_zero]
      exact le_antisymm ((hFℓ ▸ hpF).2 x hxP) ((hFℓ ▸ hxF).2 p (hPF.1.subset hpF))
  have hHunit : IsUnitFacetHyperplane P H := ⟨⟨hHsup, hHF ▸ hPF⟩, hHW, hHnorm⟩
  exact ⟨H, ⟨hHunit, hHF⟩, fun H' ⟨hH'unit, hH'F⟩ ↦
    eq_of_isUnitFacetHyperplane_same_face hP hH'unit hHunit (hH'F.trans hHF.symm)⟩

/-- The finite set of all unit intrinsic facet hyperplanes of a polytope `P` (the exact canonical
H-representation `P^H`, `main.tex:918, 1011`). -/
noncomputable def facetHyperplanes (P : Set E) : Finset (OrientedHyperplane E) :=
  let _ := Classical.dec {H : OrientedHyperplane E | IsUnitFacetHyperplane P H}.Finite
  if h : {H : OrientedHyperplane E | IsUnitFacetHyperplane P H}.Finite then h.toFinset else ∅

/-- Membership characterization for `facetHyperplanes P`. -/
theorem mem_facetHyperplanes_iff {P : Set E} (hP : IsPolytope P) {H : OrientedHyperplane E} :
    H ∈ facetHyperplanes P ↔ IsUnitFacetHyperplane P H := by
  classical
  unfold facetHyperplanes
  rw [dite_eq_left (finite_unitFacetHyperplanes_of_isPolytope hP), Set.Finite.mem_toFinset]
  rfl

/-- The cardinality of `facetHyperplanes P` equals `numFacets P` (`|P^H|`). -/
theorem card_facetHyperplanes_eq_numFacets {P : Set E} (hP : IsPolytope P) :
    (facetHyperplanes P).card = numFacets P := by
  classical
  unfold numFacets
  rw [Set.ncard_eq_toFinset_card _ (finite_facets_of_isPolytope hP)]
  refine Finset.card_bij (fun H _ ↦ P ∩ H.plane) ?_ ?_ ?_
  · intro H hH
    rw [mem_facetHyperplanes_iff hP] at hH
    exact (finite_facets_of_isPolytope hP).mem_toFinset.2 hH.1.2
  · intro H₁ h₁ H₂ h₂ heq
    rw [mem_facetHyperplanes_iff hP] at h₁ h₂
    exact eq_of_isUnitFacetHyperplane_same_face hP h₁ h₂ heq
  · intro F hF
    rw [(finite_facets_of_isPolytope hP).mem_toFinset] at hF
    obtain ⟨H, ⟨hHunit, hHF⟩, _⟩ := existsUnique_unitFacetHyperplane_of_isFacet hP hF
    exact ⟨H, (mem_facetHyperplanes_iff hP).2 hHunit, hHF⟩

end IntrinsicNormalsAndHRep

end Papers.arxiv_1108_5985
