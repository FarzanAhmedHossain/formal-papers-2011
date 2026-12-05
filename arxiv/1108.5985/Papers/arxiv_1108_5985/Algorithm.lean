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
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_1108_5985.FacetGeometry
public import Papers.arxiv_1108_5985.PolytopeGeometry
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm 1 (`AlgComputeP`), Lemmas 3–6, and Volume Approximations

Formalizes the core algorithmic correctness and output-sensitivity results of Section 3 of
`arXiv:1108.5985`:

* **Lemma 3 (`Linit`, `main.tex:930–945`)**: the initialization algorithm iteratively expands a
  polytope `Q ⊆ K` using normals orthogonal to `Aff(Q)` and terminates with `dim(Q) = dim(K)`
  (and preserves affine independence / simplices when starting from a single vertex,
  `main.tex:926–927`).
* **Lemma 4 (`Noparallel`, `main.tex:990–1003`)**: if an outer normal `w` was previously queried
  and its returned vertex `v = vtx w` inserted into `Q'`, any later facet-supporting hyperplane
  `H'` of `Q'` with the same outer normal direction is legal for `K`.
* **Lemma 5 (`Lwcriterion`, `main.tex:1045–1062`)**: for a supporting hyperplane `H` of `Q` with
  outer normal `w` and `v = vtx w`, `v ∉ H` if and only if `H` is not a supporting hyperplane of
  `K` (equivalently, for equal-dimension facet hyperplanes, `H` is illegal).
* **Algorithm 1 (`AlgComputeP`, `main.tex:1005–1041`)** and **Lemma 6 (`Loneperhplane`,
  `main.tex:1071–1102`)**: every execution from a full-dimensional initial polytope `Q₀ ⊆ K`
  terminates with exact V- and H-representations `Q = K`, `Q^H = K^H` and makes at most
  `|K| + |K^H|` (`numVertices K + numFacets K`) calls to the vertex oracle `VTX`.
* **End-to-end instantiation (`computeProjectedPolytope_end_to_end`)** with the symbolic
  perturbation oracle from Lemma 2 (`lexMaxVertex`) on any projected Minkowski summand `K = π(P)`.
* **Inner/outer volume approximation guarantee (`main.tex:1172–1184`)**: `Q ⊆ K ⊆ Q_o` implies
  `vol(Q) / vol(Q_o) ≤ vol(Q) / vol(K) ≤ 1`.
-/

public section

namespace Papers.arxiv_1108_5985

open Cslib.Polyhedra Set Finset MeasureTheory
open scoped RealInnerProductSpace

section Initialization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One expansion step of the initialization algorithm (`main.tex:923–928`): given current vertex
set `V`, find a nonzero normal `w ⊥ dir(Aff(V))` such that `v ∈ {vtx w, vtx (-w)}` lies outside
`Aff(V)`, and form `V'` with `(V' : Set E) = insert v (V : Set E)`. -/
def InitExpandStep (vtx : E → E) (V V' : Finset E) : Prop :=
  ∃ w : E, w ∈ (affineSpan ℝ (V : Set E)).directionᗮ ∧ w ≠ 0 ∧
    ∃ v : E, (v = vtx w ∨ v = vtx (-w)) ∧ v ∉ affineSpan ℝ (V : Set E) ∧
      (V' : Set E) = insert v (V : Set E)

/-- Termination predicate of the initialization algorithm: for every nonzero normal
`w ⊥ dir(Aff(V))`, both `vtx w` and `vtx (-w)` lie in `Aff(V)`. -/
def InitTerminal (vtx : E → E) (V : Finset E) : Prop :=
  ∀ w : E, w ∈ (affineSpan ℝ (V : Set E)).directionᗮ → w ≠ 0 →
    vtx w ∈ affineSpan ℝ (V : Set E) ∧ vtx (-w) ∈ affineSpan ℝ (V : Set E)

/-- Inserting a point `v ∉ Aff(V)` into a nonempty set `V` strictly increases the affine
dimension by `1`. -/
theorem polytopeDim_insert_eq_succ {V V' : Finset E} (hVne : V.Nonempty) {v : E}
    (hv : v ∉ affineSpan ℝ (V : Set E)) (hV' : (V' : Set E) = insert v (V : Set E)) :
    polytopeDim (convexHull ℝ (V' : Set E)) = polytopeDim (convexHull ℝ (V : Set E)) + 1 := by
  rw [polytopeDim_eq_finrank, polytopeDim_eq_finrank, affineSpan_convexHull,
    affineSpan_convexHull, hV']
  obtain ⟨p₀, hp₀⟩ := hVne
  have hp₀_aff : p₀ ∈ affineSpan ℝ (V : Set E) := subset_affineSpan ℝ _ hp₀
  have hspan_eq : affineSpan ℝ (insert v (V : Set E)) =
      affineSpan ℝ (insert v (affineSpan ℝ (V : Set E) : Set E)) := by
    refine le_antisymm ?_ ?_
    · exact affineSpan_mono ℝ (Set.insert_subset_insert (subset_affineSpan ℝ _))
    · rw [affineSpan_le]
      exact Set.insert_subset (subset_affineSpan ℝ _ (Set.mem_insert v _))
        (affineSpan_mono ℝ (Set.subset_insert v _))
  rw [hspan_eq, AffineSubspace.direction_affineSpan_insert hp₀_aff]
  set W := (affineSpan ℝ (V : Set E)).direction
  have hnotmem : v -ᵥ p₀ ∉ W := by
    intro hmem
    apply hv
    simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem hp₀_aff
  have hne0 : v -ᵥ p₀ ≠ 0 := fun h ↦ hnotmem (h ▸ W.zero_mem)
  have hinf : (Submodule.span ℝ {v -ᵥ p₀} ⊓ W : Submodule ℝ E) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxspan, hxW⟩
    rcases Submodule.mem_span_singleton.1 hxspan with ⟨c, rfl⟩
    rw [Submodule.mem_bot]
    by_cases hc : c = 0
    · rw [hc, zero_smul]
    · exfalso
      apply hnotmem
      simpa only [inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hxW
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {v -ᵥ p₀}) W
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne0] at hsum
  omega

omit [FiniteDimensional ℝ E] in
/-- Each initialization expansion step preserves affine independence (hence keeps `Q` a simplex
when starting from a single vertex, `main.tex:926–927`). -/
theorem InitExpandStep.affineIndependent {vtx : E → E} {V V' : Finset E}
    (hstep : InitExpandStep vtx V V') (hind : AffineIndependent ℝ ((↑) : V → E)) :
    AffineIndependent ℝ ((↑) : V' → E) := by
  classical
  rcases hstep with ⟨_, _, _, v, _, hvnot, hV'⟩
  have hvV' : v ∈ V' := by
    rw [← Finset.mem_coe, hV']
    exact Set.mem_insert v _
  let v' : V' := ⟨v, hvV'⟩
  rw [affineIndependent_iff]
  intro s w hwsum hwsub i hi
  have hmemV : ∀ x : V', x ≠ v' → x.1 ∈ V := fun x hne ↦ by
    have hx : x.1 ∈ (V' : Set E) := x.2
    rw [hV', Set.mem_insert_iff] at hx
    exact hx.resolve_left fun h ↦ hne (Subtype.ext h)
  have hwv : v' ∈ s → w v' = 0 := by
    intro hv'_mem
    by_contra hne0
    have hsum_er : ∑ x ∈ s.erase v', (-w x / w v') = 1 := by
      have hsplit := Finset.add_sum_erase s w hv'_mem
      have hsum' : ∑ x ∈ s.erase v', w x = -w v' := by linarith
      simp only [div_eq_mul_inv, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum',
        neg_neg, mul_inv_cancel₀ hne0]
    have hcomb_eq :
        (s.erase v').affineCombination ℝ ((↑) : V' → E) (fun x ↦ -w x / w v') = v := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_er]
      have hsplit := Finset.add_sum_erase s (fun x : V' ↦ w x • x.1) hv'_mem
      rw [hwsub] at hsplit
      have hsum_vec : ∑ x ∈ s.erase v', w x • x.1 = -(w v' • v) :=
        eq_neg_of_add_eq_zero_right hsplit
      calc ∑ x ∈ s.erase v', (-w x / w v') • x.1
          = (-w v')⁻¹ • ∑ x ∈ s.erase v', w x • x.1 := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [smul_smul]
            congr 1
            field_simp [hne0]
        _ = (-w v')⁻¹ • (-(w v' • v)) := by rw [hsum_vec]
        _ = v := by
            rw [smul_neg, ← neg_smul, ← neg_inv, neg_neg, smul_smul, inv_mul_cancel₀ hne0, one_smul]
    apply hvnot
    rw [← hcomb_eq]
    have hmem_attach : (s.erase v').attach.affineCombination ℝ
        (fun x : {x : V' // x ∈ s.erase v'} ↦ x.1.1) (fun x ↦ -w x.1 / w v') =
        (s.erase v').affineCombination ℝ ((↑) : V' → E) (fun x ↦ -w x / w v') := by
      have hsum_att : ∑ x ∈ (s.erase v').attach, (-w x.1 / w v') = 1 := by
        rw [Finset.sum_attach (s.erase v') (fun x ↦ -w x / w v')]
        exact hsum_er
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_att,
        Finset.affineCombination_eq_linear_combination _ _ _ hsum_er]
      exact Finset.sum_attach (s.erase v') (fun x : V' ↦ (-w x / w v') • x.1)
    rw [← hmem_attach]
    have hsum_att : ∑ x ∈ (s.erase v').attach, (-w x.1 / w v') = 1 := by
      rw [Finset.sum_attach (s.erase v') (fun x ↦ -w x / w v')]
      exact hsum_er
    have hmem_span : (s.erase v').attach.affineCombination ℝ
        (fun x : {x : V' // x ∈ s.erase v'} ↦ x.1.1) (fun x ↦ -w x.1 / w v') ∈
        affineSpan ℝ (Set.range (fun x : {x : V' // x ∈ s.erase v'} ↦ x.1.1)) :=
      affineCombination_mem_affineSpan hsum_att _
    have hsub_span : affineSpan ℝ (Set.range (fun x : {x : V' // x ∈ s.erase v'} ↦ x.1.1)) ≤
        affineSpan ℝ (V : Set E) := by
      refine affineSpan_mono ℝ ?_
      rintro _ ⟨x, rfl⟩
      exact hmemV x.1 (Finset.ne_of_mem_erase x.2)
    exact hsub_span hmem_span
  by_cases hiv : i = v'
  · subst hiv; exact hwv hi
  · have hVsubV' : ∀ y : V, y.1 ∈ V' := fun y ↦ by
      rw [← Finset.mem_coe, hV']
      exact Set.mem_insert_of_mem v y.2
    let emb : V → V' := fun y ↦ ⟨y.1, hVsubV' y⟩
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h ↦
      Subtype.ext (congrArg (fun z : V' ↦ z.1) h)
    let t : Finset V := Finset.univ.filter (fun y : V ↦ emb y ∈ s.erase v')
    let wV : V → ℝ := fun y ↦ w (emb y)
    have himg : t.image emb = s.erase v' := by
      ext x
      simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        refine ⟨⟨x.1, hmemV x (Finset.ne_of_mem_erase hx)⟩, ?_, Subtype.ext rfl⟩
        simpa only [emb] using hx
    have hsum_er : ∑ x ∈ s.erase v', w x = 0 := by
      by_cases hv'_mem : v' ∈ s
      · have hsplit := Finset.add_sum_erase s w hv'_mem
        rw [hwv hv'_mem, zero_add] at hsplit
        exact hsplit.trans hwsum
      · rw [Finset.erase_eq_of_notMem hv'_mem]
        exact hwsum
    have ht_sum : ∑ y ∈ t, wV y = 0 := by
      rw [← Finset.sum_image (f := w) (fun _ _ _ _ h ↦ hemb_inj h), himg]
      exact hsum_er
    have hlin_er : ∑ x ∈ s.erase v', w x • x.1 = 0 := by
      by_cases hv'_mem : v' ∈ s
      · have hsplit := Finset.add_sum_erase s (fun x : V' ↦ w x • x.1) hv'_mem
        rw [hwv hv'_mem, zero_smul, zero_add] at hsplit
        exact hsplit.trans hwsub
      · rw [Finset.erase_eq_of_notMem hv'_mem]
        exact hwsub
    have ht_lin : ∑ y ∈ t, wV y • y.1 = 0 := by
      have hconv : ∑ y ∈ t, wV y • y.1 = ∑ x ∈ t.image emb, w x • x.1 :=
        (Finset.sum_image (f := fun x : V' ↦ w x • x.1) (fun _ _ _ _ h ↦ hemb_inj h)).symm
      rw [hconv, himg]
      exact hlin_er
    have hi_t : (⟨i.1, hmemV i hiv⟩ : V) ∈ t := by
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      exact Finset.mem_erase.2 ⟨hiv, hi⟩
    exact affineIndependent_iff.1 hind t wV ht_sum ht_lin ⟨i.1, hmemV i hiv⟩ hi_t

/-- **Core step of Lemma 3 (`Linit`)**: when `InitTerminal vtx V` holds for a nonempty `V ⊆ K`,
the polytope `Q = convexHull ℝ V` has the same affine span and affine dimension as `K`. -/
theorem affineSpan_eq_of_initTerminal {K : Set E} {vtx : E → E} (horacle : IsVertexOracle K vtx)
    {V : Finset E} (hVne : V.Nonempty) (hVK : (V : Set E) ⊆ K) (hterm : InitTerminal vtx V) :
    affineSpan ℝ (convexHull ℝ (V : Set E)) = affineSpan ℝ K ∧
    polytopeDim (convexHull ℝ (V : Set E)) = polytopeDim K := by
  obtain ⟨p₀, hp₀V⟩ := hVne
  have hp₀aff : p₀ ∈ affineSpan ℝ (V : Set E) := subset_affineSpan ℝ _ hp₀V
  set W := (affineSpan ℝ (V : Set E)).direction
  have hKsub : K ⊆ (affineSpan ℝ (V : Set E) : Set E) := by
    intro x hxK
    have hperp : x -ᵥ p₀ ∈ Wᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      by_cases hw0 : w = 0
      · rw [hw0, inner_zero_left]
      · obtain ⟨hpos_mem, hneg_mem⟩ := hterm w hw hw0
        have hpos_dir : vtx w -ᵥ p₀ ∈ W := AffineSubspace.vsub_mem_direction hpos_mem hp₀aff
        have hneg_dir : vtx (-w) -ᵥ p₀ ∈ W := AffineSubspace.vsub_mem_direction hneg_mem hp₀aff
        have hpos_zero : ⟪w, vtx w -ᵥ p₀⟫ = 0 := (Submodule.mem_orthogonal' W w).1 hw _ hpos_dir
        have hneg_zero : ⟪w, vtx (-w) -ᵥ p₀⟫ = 0 := (Submodule.mem_orthogonal' W w).1 hw _ hneg_dir
        rw [vsub_eq_sub, inner_sub_right] at hpos_zero hneg_zero
        have hle1 : ⟪w, x⟫ ≤ ⟪w, vtx w⟫ := horacle.le w hxK
        have hle2 : ⟪-w, x⟫ ≤ ⟪-w, vtx (-w)⟫ := horacle.le (-w) hxK
        rw [inner_neg_left, inner_neg_left] at hle2
        rw [vsub_eq_sub, inner_sub_right]
        linarith
    rw [Submodule.orthogonal_orthogonal] at hperp
    have hmem : x ∈ affineSpan ℝ (V : Set E) := by
      simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hperp hp₀aff
    exact hmem
  have haff_eq : affineSpan ℝ (convexHull ℝ (V : Set E)) = affineSpan ℝ K := by
    rw [affineSpan_convexHull]
    exact le_antisymm (affineSpan_mono ℝ hVK) (affineSpan_le.2 hKsub)
  exact ⟨haff_eq, polytopeDim_eq_of_affineSpan_eq haff_eq⟩

/-- Full-dimensional single-normal property (`main.tex:936–944`): if `dim(K) = dim(E)` and
`V` is nonempty, then *every* nonzero normal `w ⊥ dir(Aff(V))` yields a vertex `vtx w` or
`vtx (-w)` strictly outside `Aff(V)`. -/
theorem exists_outside_of_dim_lt_finrank {K : Set E} {vtx : E → E} (horacle : IsVertexOracle K vtx)
    (hKfull : polytopeDim K = Module.finrank ℝ E) {V : Finset E} (hVne : V.Nonempty)
    {w : E} (hw : w ∈ (affineSpan ℝ (V : Set E)).directionᗮ) (hw0 : w ≠ 0) :
    vtx w ∉ affineSpan ℝ (V : Set E) ∨ vtx (-w) ∉ affineSpan ℝ (V : Set E) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hpos_mem, hneg_mem⟩ := hboth
  obtain ⟨p₀, hp₀V⟩ := hVne
  have hp₀aff : p₀ ∈ affineSpan ℝ (V : Set E) := subset_affineSpan ℝ _ hp₀V
  set W := (affineSpan ℝ (V : Set E)).direction
  have hpos_zero : ⟪w, vtx w -ᵥ p₀⟫ = 0 :=
    (Submodule.mem_orthogonal' W w).1 hw _ (AffineSubspace.vsub_mem_direction hpos_mem hp₀aff)
  have hneg_zero : ⟪w, vtx (-w) -ᵥ p₀⟫ = 0 :=
    (Submodule.mem_orthogonal' W w).1 hw _ (AffineSubspace.vsub_mem_direction hneg_mem hp₀aff)
  rw [vsub_eq_sub, inner_sub_right] at hpos_zero hneg_zero
  have hKsub : K ⊆ (AffineSubspace.mk' p₀ (Submodule.span ℝ {w})ᗮ : Set E) := by
    intro x hxK
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.1 hu with ⟨c, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real, vsub_eq_sub, inner_sub_right]
    have h1 := horacle.le w hxK
    have h2 := horacle.le (-w) hxK
    rw [inner_neg_left, inner_neg_left] at h2
    have hwx : ⟪w, x⟫ = ⟪w, p₀⟫ := by linarith
    rw [hwx, sub_self, mul_zero]
  have hdir_le : (affineSpan ℝ K).direction ≤ (Submodule.span ℝ {w})ᗮ := by
    have haff_le : affineSpan ℝ K ≤ AffineSubspace.mk' p₀ (Submodule.span ℝ {w})ᗮ :=
      affineSpan_le.2 hKsub
    have h := AffineSubspace.direction_le haff_le
    simpa only [AffineSubspace.direction_mk'] using h
  have hdim_le : polytopeDim K ≤ Module.finrank ℝ (Submodule.span ℝ {w})ᗮ := by
    rw [polytopeDim_eq_finrank]
    exact Submodule.finrank_mono hdir_le
  have horth_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {w})
  rw [finrank_span_singleton hw0] at horth_sum
  omega

/-- **Lemma 3 (`Linit`, `main.tex:930–945`)**: starting from any nonempty finite subset
`V₀ ⊆ K.extremePoints ℝ` (such as `{vtx w₀}` for any direction `w₀`), iteratively expanding via
`InitExpandStep` terminates in `polytopeDim K - polytopeDim (convexHull ℝ V₀)` steps with a
finite vertex set `V ⊆ K.extremePoints ℝ` whose convex hull `Q = convexHull ℝ V` satisfies
`Q ⊆ K`, `polytopeDim Q = polytopeDim K`, and `affineSpan ℝ Q = affineSpan ℝ K`. Moreover, if
`V₀` is affinely independent (e.g. a single vertex `{vtx w₀}`), then `V` is affinely independent
(so `Q` is a simplex, `main.tex:926–927`). -/
theorem lemma_Linit {K : Set E} (hK : IsPolytope K) {vtx : E → E} (horacle : IsVertexOracle K vtx)
    (V₀ : Finset E) (hV₀ne : V₀.Nonempty) (hV₀sub : (V₀ : Set E) ⊆ K.extremePoints ℝ) :
    ∃ V : Finset E, V₀ ⊆ V ∧ (V : Set E) ⊆ K.extremePoints ℝ ∧
      convexHull ℝ (V : Set E) ⊆ K ∧
      polytopeDim (convexHull ℝ (V : Set E)) = polytopeDim K ∧
      affineSpan ℝ (convexHull ℝ (V : Set E)) = affineSpan ℝ K ∧
      (AffineIndependent ℝ ((↑) : V₀ → E) → AffineIndependent ℝ ((↑) : V → E)) := by
  classical
  have haux : ∀ k : ℕ, ∀ V : Finset E, V.Nonempty → (V : Set E) ⊆ K.extremePoints ℝ →
      polytopeDim K - polytopeDim (convexHull ℝ (V : Set E)) ≤ k →
      ∃ V' : Finset E, V ⊆ V' ∧ (V' : Set E) ⊆ K.extremePoints ℝ ∧
        convexHull ℝ (V' : Set E) ⊆ K ∧
        polytopeDim (convexHull ℝ (V' : Set E)) = polytopeDim K ∧
        affineSpan ℝ (convexHull ℝ (V' : Set E)) = affineSpan ℝ K ∧
        (AffineIndependent ℝ ((↑) : V → E) → AffineIndependent ℝ ((↑) : V' → E)) := by
    intro k
    induction k with
    | zero =>
      intro V hVne hVsub hgap
      have hVK : (V : Set E) ⊆ K := hVsub.trans extremePoints_subset
      have hQsub : convexHull ℝ (V : Set E) ⊆ K := convexHull_min hVK hK.convex
      have hle : polytopeDim (convexHull ℝ (V : Set E)) ≤ polytopeDim K := polytopeDim_mono hQsub
      have hdim : polytopeDim (convexHull ℝ (V : Set E)) = polytopeDim K := by omega
      have hQne : (convexHull ℝ (V : Set E)).Nonempty :=
        convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 hVne)
      exact ⟨V, Finset.Subset.rfl, hVsub, hQsub, hdim,
        affineSpan_eq_of_subset_of_polytopeDim_eq hQsub hQne hdim, id⟩
    | succ k ih =>
      intro V hVne hVsub hgap
      by_cases hterm : InitTerminal vtx V
      · have hVK : (V : Set E) ⊆ K := hVsub.trans extremePoints_subset
        have hQsub : convexHull ℝ (V : Set E) ⊆ K := convexHull_min hVK hK.convex
        have ⟨haff, hdim⟩ := affineSpan_eq_of_initTerminal horacle hVne hVK hterm
        exact ⟨V, Finset.Subset.rfl, hVsub, hQsub, hdim, haff, id⟩
      · unfold InitTerminal at hterm
        push Not at hterm
        obtain ⟨w, hw, hw0, hnot⟩ := hterm
        have hv_exists : ∃ v : E, (v = vtx w ∨ v = vtx (-w)) ∧ v ∉ affineSpan ℝ (V : Set E) := by
          by_cases h1 : vtx w ∉ affineSpan ℝ (V : Set E)
          · exact ⟨vtx w, Or.inl rfl, h1⟩
          · exact ⟨vtx (-w), Or.inr rfl, hnot (of_not_not h1)⟩
        obtain ⟨v, hv_or, hvnot⟩ := hv_exists
        have hV'_coe : ((insert v V : Finset E) : Set E) = insert v (V : Set E) :=
          Finset.coe_insert v V
        have hstep : InitExpandStep vtx V (insert v V) := ⟨w, hw, hw0, v, hv_or, hvnot, hV'_coe⟩
        have hvext : v ∈ K.extremePoints ℝ := by
          rcases hv_or with rfl | rfl
          · exact horacle.mem_extremePoints w
          · exact horacle.mem_extremePoints (-w)
        have hsub' : ((insert v V : Finset E) : Set E) ⊆ K.extremePoints ℝ := by
          rw [Finset.coe_insert]
          exact Set.insert_subset hvext hVsub
        have hdim_succ := polytopeDim_insert_eq_succ hVne hvnot hV'_coe
        have hgap' : polytopeDim K - polytopeDim (convexHull ℝ ((insert v V : Finset E) : Set E)) ≤
            k := by
          omega
        obtain ⟨V', hVV', hV'sub, hQ'sub, hdim', haff', hind'⟩ :=
          ih (insert v V) (Finset.insert_nonempty v V) hsub' hgap'
        exact ⟨V', (Finset.subset_insert v V).trans hVV', hV'sub, hQ'sub, hdim', haff',
          fun hind ↦ hind' (hstep.affineIndependent hind)⟩
  exact haux (polytopeDim K - polytopeDim (convexHull ℝ (V₀ : Set E))) V₀ hV₀ne hV₀sub le_rfl

end Initialization

section CoreLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 4 (`Noparallel`, `main.tex:990–1003`)**: let `H'` support a facet of `Q' ⊆ K` (with
`dim(Q') = dim(K)`), and suppose an earlier hyperplane `H` had outer normal `w = H.normal` whose
oracle output `v = vtx w` already belongs to `Q'`. If `H'` and `H` have the same outer normal
direction (`H.SameNormalDir H'`), then `H'` is legal for `K`. -/
theorem lemma_Noparallel {K Q' : Set E} (hK : IsPolytope K) (hQ'K : Q' ⊆ K)
    (hdim : polytopeDim Q' = polytopeDim K) {vtx : E → E} (horacle : IsVertexOracle K vtx)
    {H H' : OrientedHyperplane E} (hvQ' : vtx H.normal ∈ Q')
    (hH'Q' : SupportsFacet Q' H') (hpar : H.SameNormalDir H') :
    IsLegal K H' := by
  rcases hpar.exists_pos_smul with ⟨c, hcpos, hnorm⟩
  have hH'K : IsSupportingHyperplane K H' := by
    refine isSupportingHyperplane_mk (fun x hxK ↦ ?_)
      (hH'Q'.isSupportingHyperplane.inter_plane_nonempty.mono
        (inter_subset_inter_left H'.plane hQ'K))
    rw [OrientedHyperplane.mem_halfspace_iff]
    have hvle : ⟪H'.normal, vtx H.normal⟫ ≤ H'.offset :=
      OrientedHyperplane.mem_halfspace_iff.1 (hH'Q'.isSupportingHyperplane.subset_halfspace hvQ')
    have hmax : ⟪H.normal, x⟫ ≤ ⟪H.normal, vtx H.normal⟫ := horacle.le H.normal hxK
    rw [hnorm, inner_smul_left, RCLike.conj_to_real] at hvle ⊢
    nlinarith
  exact isLegal_of_supportsFacet (supportsFacet_of_subset_of_dim_eq hK hQ'K hdim hH'Q' hH'K)

omit [FiniteDimensional ℝ E] in
/-- **Lemma 5 (`Lwcriterion`, `main.tex:1045–1062`)**: let `Q ⊆ K`, let `H` be a supporting
hyperplane of `Q` with outer normal `w = H.normal`, and let `v = vtx w`. Then `v ∉ H` if and
only if `H` is not a supporting hyperplane of `K`. -/
theorem lemma_Lwcriterion {K Q : Set E} (hQK : Q ⊆ K) {vtx : E → E}
    (horacle : IsVertexOracle K vtx) {H : OrientedHyperplane E}
    (hHQ : IsSupportingHyperplane Q H) :
    vtx H.normal ∉ H.plane ↔ ¬ IsSupportingHyperplane K H := by
  obtain ⟨q, hqQ, hqH⟩ := hHQ.inter_plane_nonempty
  have hqH' : ⟪H.normal, q⟫ = H.offset := OrientedHyperplane.mem_plane_iff.1 hqH
  have hge : H.offset ≤ ⟪H.normal, vtx H.normal⟫ := by
    linarith [horacle.le H.normal (hQK hqQ)]
  constructor
  · intro hvnot hHK
    have hle : ⟪H.normal, vtx H.normal⟫ ≤ H.offset :=
      OrientedHyperplane.mem_halfspace_iff.1 (hHK.subset_halfspace (horacle.mem H.normal))
    exact hvnot (OrientedHyperplane.mem_plane_iff.2 (le_antisymm hle hge))
  · intro hnot hvin
    apply hnot
    refine isSupportingHyperplane_mk (fun x hxK ↦ ?_)
      ⟨vtx H.normal, horacle.mem H.normal, hvin⟩
    rw [OrientedHyperplane.mem_halfspace_iff]
    have hvin' : ⟪H.normal, vtx H.normal⟫ = H.offset := OrientedHyperplane.mem_plane_iff.1 hvin
    linarith [horacle.le H.normal hxK]

/-- Equal-dimension facet corollary of Lemma 5: when `dim(Q) = dim(K)` and `H` supports a facet
of `Q`, `vtx H.normal ∉ H.plane` if and only if `H` is illegal for `K`. -/
theorem lemma_Lwcriterion_legal {K Q : Set E} (hK : IsPolytope K) (hQK : Q ⊆ K)
    (hdim : polytopeDim Q = polytopeDim K) {vtx : E → E} (horacle : IsVertexOracle K vtx)
    {H : OrientedHyperplane E} (hHQ : SupportsFacet Q H) :
    vtx H.normal ∉ H.plane ↔ ¬ IsLegal K H := by
  rw [lemma_Lwcriterion hQK horacle hHQ.isSupportingHyperplane]
  exact not_congr
    ⟨fun h ↦ isLegal_of_supportsFacet (supportsFacet_of_subset_of_dim_eq hK hQK hdim hHQ h),
     fun h ↦ h.supportsFacet.isSupportingHyperplane⟩

omit [FiniteDimensional ℝ E] in
/-- For a supporting hyperplane `H` of `Q ⊆ K` and `v = vtx H.normal`, the Algorithm 1 branch
condition `v ∉ H ∩ Q` (`main.tex:1023`) is equivalent to `v ∉ Q`. -/
theorem oracle_mem_inter_plane_iff {K Q : Set E} (hQK : Q ⊆ K) {vtx : E → E}
    (horacle : IsVertexOracle K vtx) {H : OrientedHyperplane E}
    (hHQ : IsSupportingHyperplane Q H) :
    vtx H.normal ∈ Q ∩ H.plane ↔ vtx H.normal ∈ Q := by
  refine ⟨fun h ↦ h.1, fun hvQ ↦ ⟨hvQ, ?_⟩⟩
  obtain ⟨q, hqQ, hqH⟩ := hHQ.inter_plane_nonempty
  have hqH' : ⟪H.normal, q⟫ = H.offset := OrientedHyperplane.mem_plane_iff.1 hqH
  have hle : ⟪H.normal, vtx H.normal⟫ ≤ H.offset :=
    OrientedHyperplane.mem_halfspace_iff.1 (hHQ.subset_halfspace hvQ)
  have hge : H.offset ≤ ⟪H.normal, vtx H.normal⟫ := by
    linarith [horacle.le H.normal (hQK hqQ)]
  exact OrientedHyperplane.mem_plane_iff.2 (le_antisymm hle hge)

omit [FiniteDimensional ℝ E] in
/-- For a polytope `Q = convexHull ℝ V` with `V ⊆ K.extremePoints ℝ` and a supporting hyperplane
`H` of `Q`, the branch condition `vtx H.normal ∈ V` equals `vtx H.normal ∈ Q ∩ H.plane`
(`main.tex:1023`). -/
theorem oracle_mem_verts_iff_mem_inter_plane {K : Set E} (hK : IsPolytope K) {vtx : E → E}
    (horacle : IsVertexOracle K vtx) {V : Finset E} (hVsub : (V : Set E) ⊆ K.extremePoints ℝ)
    {H : OrientedHyperplane E} (hHQ : IsSupportingHyperplane (convexHull ℝ (V : Set E)) H) :
    vtx H.normal ∈ V ↔ vtx H.normal ∈ convexHull ℝ (V : Set E) ∩ H.plane := by
  have hQsub : convexHull ℝ (V : Set E) ⊆ K :=
    convexHull_min (hVsub.trans extremePoints_subset) hK.convex
  rw [oracle_mem_inter_plane_iff hQsub horacle hHQ]
  refine ⟨fun hv ↦ subset_convexHull ℝ (V : Set E) hv, fun hvQ ↦ ?_⟩
  have hvextQ : vtx H.normal ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ :=
    ⟨hvQ, fun x₁ hx₁ x₂ hx₂ hopen ↦
      (horacle.mem_extremePoints H.normal).2 (hQsub hx₁) (hQsub hx₂) hopen⟩
  exact Finset.mem_coe.1 (extremePoints_convexHull_subset hvextQ)

end CoreLemmas

section AlgorithmComputeP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- State of Algorithm 1 (`AlgComputeP`, `main.tex:1005–1041`): current vertex set `verts`
(defining inner approximation `Q = convexHull ℝ verts`), unchecked facet-supporting hyperplanes
`pending` (`ℋ_illegal`), set `usedNormals` (`W`) of already-queried outer normals, and total
number `oracleCalls` of executions of `VTX(·)`. -/
@[ext] structure AlgState (E : Type*) [Zero E] where
  /-- Current V-representation `Q` (vertices of the inner approximation). -/
  verts : Finset E
  /-- Queue `ℋ_illegal` of unchecked facet-supporting hyperplanes of `Q`. -/
  pending : Finset (OrientedHyperplane E)
  /-- Set `W` of already-queried outer normal vectors (`main.tex:979–982`). -/
  usedNormals : Finset E
  /-- Exact cumulative count of `VTX(·)` calls performed so far. -/
  oracleCalls : ℕ

/-- Current inner approximation polytope `Q = convexHull ℝ s.verts`. -/
def AlgState.polytope (s : AlgState E) : Set E :=
  convexHull ℝ (s.verts : Set E)

/-- Initial state of Algorithm 1 from a full-dimensional vertex set `V₀` (`main.tex:1016–1017`). -/
noncomputable def AlgState.init (V₀ : Finset E) : AlgState E :=
  { verts := V₀
    pending := facetHyperplanes (convexHull ℝ (V₀ : Set E))
    usedNormals := ∅
    oracleCalls := 0 }

/-- One iteration of Algorithm 1 (`AlgComputeP`, `main.tex:1019–1037`) processing a chosen
hyperplane `H ∈ s.pending` (with `W`-deduplication from `main.tex:978–987`):

* If `H.normal ∈ s.usedNormals`, skip calling `VTX` (Lemma 4 guarantees `H` is legal) and drop
  `H` from `pending`.
* Otherwise, record `H.normal` in `usedNormals`, increment `oracleCalls`, and query
  `v = vtx H.normal`. If `v ∉ s.verts` (equivalently `v ∉ H ∩ Q`), insert `v` into `verts` and
  update `pending` by removing obsolete facets and inserting newly created facets of
  `conv(Q ∪ {v})`; otherwise drop `H` from `pending` (confirming `H` legal). -/
noncomputable def AlgState.step (vtx : E → E) (s : AlgState E) (H : OrientedHyperplane E) :
    AlgState E :=
  let _ := Classical.decEq E
  let _ := Classical.decEq (OrientedHyperplane E)
  if H.normal ∈ s.usedNormals then
    { s with pending := s.pending.erase H }
  else
    if vtx H.normal ∈ s.verts then
      { verts := s.verts
        pending := s.pending.erase H
        usedNormals := insert H.normal s.usedNormals
        oracleCalls := s.oracleCalls + 1 }
    else
      let verts' := insert (vtx H.normal) s.verts
      let Q := convexHull ℝ (s.verts : Set E)
      let Q' := convexHull ℝ (verts' : Set E)
      let QH := facetHyperplanes Q
      let QH' := facetHyperplanes Q'
      { verts := verts'
        pending := (s.pending.erase H ∩ QH') ∪ (QH' \ QH)
        usedNormals := insert H.normal s.usedNormals
        oracleCalls := s.oracleCalls + 1 }

/-- Subset of queried normals `W` that belong to a true facet of `K`. -/
private def legalNormals (K : Set E) (W : Finset E) : Set E :=
  {u ∈ (W : Set E) | ∃ H ∈ facetHyperplanes K, H.normal = u}

omit [FiniteDimensional ℝ E] in
private lemma legalNormals_finite (K : Set E) (W : Finset E) :
    (legalNormals K W).Finite :=
  W.finite_toSet.subset (fun _ h ↦ h.1)

omit [FiniteDimensional ℝ E] in
private lemma legalNormals_empty (K : Set E) : legalNormals K ∅ = ∅ := by
  ext u
  simp [legalNormals]

omit [FiniteDimensional ℝ E] in
private lemma ncard_legalNormals_mono (K : Set E) {W₁ W₂ : Finset E} (h : W₁ ⊆ W₂) :
    (legalNormals K W₁).ncard ≤ (legalNormals K W₂).ncard :=
  Set.ncard_le_ncard (fun _ hu ↦ ⟨h hu.1, hu.2⟩) (legalNormals_finite K W₂)

omit [FiniteDimensional ℝ E] in
private lemma ncard_legalNormals_insert_of_mem [DecidableEq E] {K : Set E} {W : Finset E}
    {H : OrientedHyperplane E} (hHK : H ∈ facetHyperplanes K) (hnot : H.normal ∉ W) :
    (legalNormals K (insert H.normal W)).ncard = (legalNormals K W).ncard + 1 := by
  have heq : legalNormals K (insert H.normal W) = insert H.normal (legalNormals K W) := by
    ext u
    simp only [legalNormals, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
      Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | huW, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨huW, h⟩
    · rintro (rfl | ⟨huW, h⟩)
      · exact ⟨Or.inl rfl, H, hHK, rfl⟩
      · exact ⟨Or.inr huW, h⟩
  have hnot' : H.normal ∉ legalNormals K W := fun h ↦ hnot h.1
  rw [heq, Set.ncard_insert_of_notMem hnot' (legalNormals_finite K W)]

private lemma ncard_legalNormals_le_numFacets {K : Set E} (hK : IsPolytope K) (W : Finset E) :
    (legalNormals K W).ncard ≤ numFacets K := by
  rw [← card_facetHyperplanes_eq_numFacets hK]
  let Fset : Set (OrientedHyperplane E) := (facetHyperplanes K : Set (OrientedHyperplane E))
  have hsub : legalNormals K W ⊆ (fun H : OrientedHyperplane E ↦ H.normal) '' Fset := by
    rintro u ⟨_, H, hHK, rfl⟩
    exact ⟨H, hHK, rfl⟩
  calc (legalNormals K W).ncard
      ≤ ((fun H : OrientedHyperplane E ↦ H.normal) '' Fset).ncard :=
        Set.ncard_le_ncard hsub ((facetHyperplanes K).finite_toSet.image _)
    _ ≤ Fset.ncard := Set.ncard_image_le (facetHyperplanes K).finite_toSet
    _ = (facetHyperplanes K).card := Set.ncard_coe_finset (facetHyperplanes K)

/-- Loop invariant of Algorithm 1 (`AlgComputeP`) relative to target polytope `K`, vertex oracle
`vtx`, and initial vertex count `v₀Card`. -/
def AlgInv (K : Set E) (vtx : E → E) (v₀Card : ℕ) (s : AlgState E) : Prop :=
  s.verts.Nonempty ∧
  (s.verts : Set E) ⊆ K.extremePoints ℝ ∧
  polytopeDim s.polytope = polytopeDim K ∧
  s.pending ⊆ facetHyperplanes s.polytope ∧
  (∀ H ∈ facetHyperplanes s.polytope, H ∉ s.pending → IsLegal K H) ∧
  (∀ u ∈ s.usedNormals, vtx u ∈ s.polytope) ∧
  s.oracleCalls + v₀Card ≤ s.verts.card + (legalNormals K s.usedNormals).ncard

omit [FiniteDimensional ℝ E] in
/-- The initial state from any full-dimensional vertex subset `V₀ ⊆ K.extremePoints ℝ` satisfies
`AlgInv`. -/
theorem algInv_init {K : Set E} {vtx : E → E} {V₀ : Finset E}
    (hV₀ne : V₀.Nonempty) (hV₀sub : (V₀ : Set E) ⊆ K.extremePoints ℝ)
    (hdim : polytopeDim (convexHull ℝ (V₀ : Set E)) = polytopeDim K) :
    AlgInv K vtx V₀.card (AlgState.init V₀) := by
  refine ⟨hV₀ne, hV₀sub, hdim, Finset.Subset.rfl, ?_, ?_, ?_⟩
  · intro H hH hnot
    exact absurd hH hnot
  · intro u hu
    exact absurd hu (Finset.notMem_empty u)
  · simp [AlgState.init, legalNormals_empty]

/-- Every iteration of Algorithm 1 preserves `AlgInv`. -/
theorem algInv_step {K : Set E} (hK : IsPolytope K) {vtx : E → E} (horacle : IsVertexOracle K vtx)
    {v₀Card : ℕ} {s : AlgState E} (hinv : AlgInv K vtx v₀Card s)
    {H : OrientedHyperplane E} (hHpend : H ∈ s.pending) :
    AlgInv K vtx v₀Card (s.step vtx H) := by
  classical
  rcases hinv with ⟨hne, hsub, hdim, hpend_sub, hlegal, hused, hcount⟩
  have hQ : IsPolytope s.polytope := isPolytope_convexHull s.verts.finite_toSet
  have hQK : s.polytope ⊆ K := convexHull_min (hsub.trans extremePoints_subset) hK.convex
  have hQne : s.polytope.Nonempty := convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 hne)
  have haff_eq : affineSpan ℝ s.polytope = affineSpan ℝ K :=
    affineSpan_eq_of_subset_of_polytopeDim_eq hQK hQne hdim
  have hHQ : H ∈ facetHyperplanes s.polytope := hpend_sub hHpend
  have hHunitQ : IsUnitFacetHyperplane s.polytope H := (mem_facetHyperplanes_iff hQ).1 hHQ
  by_cases hu : H.normal ∈ s.usedNormals
  · have hstep_eq : s.step vtx H = { s with pending := s.pending.erase H } := by
      unfold AlgState.step
      simp only [ite_eq_left hu]
    rw [hstep_eq]
    refine ⟨hne, hsub, hdim, (Finset.erase_subset H s.pending).trans hpend_sub, ?_, hused, hcount⟩
    intro H' hH' hnot
    by_cases hEq : H' = H
    · rcases hEq with rfl
      have hvQ : vtx H'.normal ∈ s.polytope := hused H'.normal hu
      exact lemma_Noparallel hK hQK hdim horacle hvQ hHunitQ.supportsFacet
        (OrientedHyperplane.SameNormalDir.refl H')
    · exact hlegal H' hH' fun hmem ↦ hnot (Finset.mem_erase.2 ⟨hEq, hmem⟩)
  · have hvext : vtx H.normal ∈ K.extremePoints ℝ := horacle.mem_extremePoints H.normal
    by_cases hvV : vtx H.normal ∈ s.verts
    · have hstep_eq : s.step vtx H =
          { verts := s.verts
            pending := s.pending.erase H
            usedNormals := insert H.normal s.usedNormals
            oracleCalls := s.oracleCalls + 1 } := by
        unfold AlgState.step
        simp only [ite_eq_right hu, ite_eq_left hvV]
      rw [hstep_eq]
      have hvQ : vtx H.normal ∈ s.polytope := subset_convexHull ℝ (s.verts : Set E) hvV
      have hHlegal : IsLegal K H :=
        lemma_Noparallel hK hQK hdim horacle hvQ hHunitQ.supportsFacet
          (OrientedHyperplane.SameNormalDir.refl H)
      have hHK : H ∈ facetHyperplanes K := by
        rw [mem_facetHyperplanes_iff hK]
        exact isUnitFacetHyperplane_mk hHlegal.supportsFacet
          (haff_eq ▸ hHunitQ.normal_mem_direction) hHunitQ.norm_eq_one
      refine ⟨hne, hsub, hdim, (Finset.erase_subset H s.pending).trans hpend_sub, ?_, ?_, ?_⟩
      · intro H' hH' hnot
        by_cases hEq : H' = H
        · rcases hEq with rfl; exact hHlegal
        · exact hlegal H' hH' fun hmem ↦ hnot (Finset.mem_erase.2 ⟨hEq, hmem⟩)
      · intro u hu'
        rcases Finset.mem_insert.1 hu' with rfl | huold
        · exact hvQ
        · exact hused u huold
      · have hcard_filt := ncard_legalNormals_insert_of_mem hHK hu
        dsimp only at hcard_filt ⊢
        omega
    · have hstep_eq : s.step vtx H =
          { verts := insert (vtx H.normal) s.verts
            pending := (s.pending.erase H ∩
                facetHyperplanes (convexHull ℝ ((insert (vtx H.normal) s.verts : Finset E) :
                  Set E))) ∪
              (facetHyperplanes (convexHull ℝ ((insert (vtx H.normal) s.verts : Finset E) :
                  Set E)) \
                facetHyperplanes s.polytope)
            usedNormals := insert H.normal s.usedNormals
            oracleCalls := s.oracleCalls + 1 } := by
        unfold AlgState.step
        simp only [ite_eq_right hu, ite_eq_right hvV]
        rfl
      rw [hstep_eq]
      set verts' := insert (vtx H.normal) s.verts
      set Q' := convexHull ℝ (verts' : Set E)
      have hQ' : IsPolytope Q' := isPolytope_convexHull verts'.finite_toSet
      have hsub' : (verts' : Set E) ⊆ K.extremePoints ℝ := by
        rw [Finset.coe_insert]
        exact Set.insert_subset hvext hsub
      have hQQ' : s.polytope ⊆ Q' :=
        convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert _ s.verts))
      have hQ'K : Q' ⊆ K := convexHull_min (hsub'.trans extremePoints_subset) hK.convex
      have hdim' : polytopeDim Q' = polytopeDim K :=
        le_antisymm (polytopeDim_mono hQ'K) (hdim ▸ polytopeDim_mono hQQ')
      have hvQ' : vtx H.normal ∈ Q' :=
        subset_convexHull ℝ (verts' : Set E) (Finset.mem_insert_self _ _)
      refine ⟨Finset.insert_nonempty _ s.verts, hsub', hdim', ?_, ?_, ?_, ?_⟩
      · intro H' hH'
        rcases Finset.mem_union.1 hH' with h1 | h2
        · exact (Finset.mem_inter.1 h1).2
        · exact (Finset.mem_sdiff.1 h2).1
      · intro H' hH'Q' hnot
        have hH'Q : H' ∈ facetHyperplanes s.polytope := by
          by_contra hnotQ
          exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hH'Q', hnotQ⟩))
        by_cases hEq : H' = H
        · rcases hEq with rfl
          have hHunitQ' : IsUnitFacetHyperplane Q' H' := (mem_facetHyperplanes_iff hQ').1 hH'Q'
          exact lemma_Noparallel hK hQ'K hdim' horacle hvQ' hHunitQ'.supportsFacet
            (OrientedHyperplane.SameNormalDir.refl H')
        · apply hlegal H' hH'Q
          intro hH'p
          exact hnot (Finset.mem_union_left _
            (Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨hEq, hH'p⟩, hH'Q'⟩))
      · intro u hu'
        rcases Finset.mem_insert.1 hu' with rfl | huold
        · exact hvQ'
        · exact hQQ' (hused u huold)
      · have hmono := ncard_legalNormals_mono K (Finset.subset_insert H.normal s.usedNormals)
        have hcardV : verts'.card = s.verts.card + 1 := Finset.card_insert_of_notMem hvV
        dsimp only
        omega

/-- Every state satisfying `AlgInv` obeys the oracle-call bound of **Lemma 6 (`Loneperhplane`,
`main.tex:1071–1102`)**: `s.oracleCalls ≤ (numVertices K - v₀Card) + numFacets K ≤ |K| + |K^H|`. -/
theorem algInv_oracleCalls_le {K : Set E} (hK : IsPolytope K) {vtx : E → E} {v₀Card : ℕ}
    {s : AlgState E} (hinv : AlgInv K vtx v₀Card s) :
    s.oracleCalls + v₀Card ≤ numVertices K + numFacets K ∧
    s.oracleCalls ≤ numVertices K + numFacets K := by
  rcases hinv with ⟨_, hsub, _, _, _, _, hcount⟩
  have hVle : s.verts.card ≤ numVertices K := card_le_numVertices hK hsub
  have hFle : (legalNormals K s.usedNormals).ncard ≤ numFacets K :=
    ncard_legalNormals_le_numFacets hK s.usedNormals
  exact ⟨by omega, by omega⟩

/-- **Correctness at termination**: when `s.pending = ∅` under `AlgInv`, the computed polytope
equals `K` (`Q = K`) and its facet H-representation equals `K^H`. -/
theorem algInv_correct_of_pending_empty {K : Set E} (hK : IsPolytope K) {vtx : E → E}
    {v₀Card : ℕ} {s : AlgState E} (hinv : AlgInv K vtx v₀Card s) (hempty : s.pending = ∅) :
    s.polytope = K ∧ facetHyperplanes s.polytope = facetHyperplanes K := by
  rcases hinv with ⟨hne, hsub, hdim, _, hlegal, _, _⟩
  have hQ : IsPolytope s.polytope := isPolytope_convexHull s.verts.finite_toSet
  have hQK : s.polytope ⊆ K := convexHull_min (hsub.trans extremePoints_subset) hK.convex
  have hQne : s.polytope.Nonempty := convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 hne)
  have haff : affineSpan ℝ s.polytope = affineSpan ℝ K :=
    affineSpan_eq_of_subset_of_polytopeDim_eq hQK hQne hdim
  have hKQ : K ⊆ s.polytope := by
    intro x hxK
    rw [polytope_eq_inter_unitFacetHyperplanes hQ hQne]
    refine ⟨haff ▸ subset_affineSpan ℝ K hxK, fun H hHunit ↦ ?_⟩
    have hHQ : H ∈ facetHyperplanes s.polytope := (mem_facetHyperplanes_iff hQ).2 hHunit
    have hnot : H ∉ s.pending := by rw [hempty]; exact Finset.notMem_empty H
    exact (hlegal H hHQ hnot).supportsFacet.isSupportingHyperplane.subset_halfspace hxK
  have heq : s.polytope = K := Subset.antisymm hQK hKQ
  exact ⟨heq, by rw [heq]⟩

/-- Strict decrease of the lexicographic termination measure `(numVertices K - s.verts.card,
s.pending.card)` on every step of Algorithm 1. -/
private theorem algStep_measure_lt {K : Set E} (hK : IsPolytope K) {vtx : E → E}
    (horacle : IsVertexOracle K vtx) {v₀Card : ℕ} {s : AlgState E}
    (hinv : AlgInv K vtx v₀Card s) {H : OrientedHyperplane E} (hHpend : H ∈ s.pending) :
    Prod.Lex (· < ·) (· < ·)
      (numVertices K - (s.step vtx H).verts.card, (s.step vtx H).pending.card)
      (numVertices K - s.verts.card, s.pending.card) := by
  classical
  by_cases hu : H.normal ∈ s.usedNormals
  · have hstep_eq : s.step vtx H = { s with pending := s.pending.erase H } := by
      unfold AlgState.step; simp only [ite_eq_left hu]
    rw [hstep_eq]
    exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem hHpend)
  · by_cases hvV : vtx H.normal ∈ s.verts
    · have hstep_eq : s.step vtx H =
          { verts := s.verts
            pending := s.pending.erase H
            usedNormals := insert H.normal s.usedNormals
            oracleCalls := s.oracleCalls + 1 } := by
        unfold AlgState.step; simp only [ite_eq_right hu, ite_eq_left hvV]
      rw [hstep_eq]
      exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem hHpend)
    · have hverts_eq : (s.step vtx H).verts = insert (vtx H.normal) s.verts := by
        unfold AlgState.step; simp only [ite_eq_right hu, ite_eq_right hvV]
      rw [hverts_eq, Finset.card_insert_of_notMem hvV]
      have hVlt : s.verts.card < numVertices K :=
        card_lt_numVertices hK hinv.2.1 (horacle.mem_extremePoints H.normal) hvV
      exact Prod.Lex.left _ _ (by omega)

/-- Multi-step execution of Algorithm 1 (`AlgComputeP`) under an arbitrary hyperplane selection
rule: reflexive-transitive closure of `AlgState.step`. -/
inductive AlgReach (vtx : E → E) : AlgState E → AlgState E → Prop
  | refl (s : AlgState E) : AlgReach vtx s s
  | step {s s' : AlgState E} {H : OrientedHyperplane E}
      (hH : H ∈ s.pending) (hreach : AlgReach vtx (s.step vtx H) s') :
      AlgReach vtx s s'

/-- **Termination, Exactness, and Lemma 6 (`Loneperhplane`, `main.tex:1005–1041, 1071–1102`)**:
starting from any full-dimensional initial vertex subset `V₀ ⊆ K.extremePoints ℝ` (such as that
produced by Lemma 3), Algorithm 1 terminates at a state `sFinal` reachable from `AlgState.init V₀`
such that:

1. `sFinal.pending = ∅`,
2. `sFinal.polytope = K` (exact V-representation),
3. `facetHyperplanes sFinal.polytope = facetHyperplanes K` (exact H-representation),
4. `sFinal.oracleCalls ≤ numVertices K + numFacets K` (`≤ |K| + |K^H|`, Lemma 6). -/
theorem algorithm1_correct_and_lemma_Loneperhplane {K : Set E} (hK : IsPolytope K)
    {vtx : E → E} (horacle : IsVertexOracle K vtx)
    (V₀ : Finset E) (hV₀ne : V₀.Nonempty) (hV₀sub : (V₀ : Set E) ⊆ K.extremePoints ℝ)
    (hdim : polytopeDim (convexHull ℝ (V₀ : Set E)) = polytopeDim K) :
    ∃ sFinal : AlgState E,
      AlgReach vtx (AlgState.init V₀) sFinal ∧
      sFinal.pending = ∅ ∧
      sFinal.polytope = K ∧
      facetHyperplanes sFinal.polytope = facetHyperplanes K ∧
      sFinal.oracleCalls ≤ numVertices K + numFacets K := by
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  have hrun : ∀ p : ℕ × ℕ, ∀ s : AlgState E,
      AlgInv K vtx V₀.card s →
      (numVertices K - s.verts.card, s.pending.card) = p →
      ∃ sFinal : AlgState E,
        AlgReach vtx s sFinal ∧
        sFinal.pending = ∅ ∧
        sFinal.polytope = K ∧
        facetHyperplanes sFinal.polytope = facetHyperplanes K ∧
        sFinal.oracleCalls ≤ numVertices K + numFacets K := by
    intro p
    induction p using hwf.induction with
    | h p ih =>
      intro s hinv hp
      rcases s.pending.eq_empty_or_nonempty with hempty | ⟨H, hH⟩
      · obtain ⟨heqK, heqH⟩ := algInv_correct_of_pending_empty hK hinv hempty
        exact ⟨s, AlgReach.refl s, hempty, heqK, heqH, (algInv_oracleCalls_le hK hinv).2⟩
      · have hlt := hp ▸ algStep_measure_lt hK horacle hinv hH
        have hinv' := algInv_step hK horacle hinv hH
        obtain ⟨sFinal, hreach, hempty, heqK, heqH, hcalls⟩ := ih _ hlt (s.step vtx H) hinv' rfl
        exact ⟨sFinal, AlgReach.step hH hreach, hempty, heqK, heqH, hcalls⟩
  exact hrun _ (AlgState.init V₀) (algInv_init hV₀ne hV₀sub hdim) rfl

/-- **Any** reachable terminal state of Algorithm 1 (regardless of hyperplane selection order)
computes `K` exactly and makes at most `|K| + |K^H|` oracle calls (`Lemma 6`,
`main.tex:1071–1102`). -/
theorem lemma_Loneperhplane {K : Set E} (hK : IsPolytope K) {vtx : E → E}
    (horacle : IsVertexOracle K vtx) {V₀ : Finset E} (hV₀ne : V₀.Nonempty)
    (hV₀sub : (V₀ : Set E) ⊆ K.extremePoints ℝ)
    (hdim : polytopeDim (convexHull ℝ (V₀ : Set E)) = polytopeDim K)
    {s : AlgState E} (hreach : AlgReach vtx (AlgState.init V₀) s) :
    s.oracleCalls ≤ numVertices K + numFacets K ∧
    (s.pending = ∅ → s.polytope = K ∧ facetHyperplanes s.polytope = facetHyperplanes K) := by
  have hinv_reach : ∀ {s₁ s₂ : AlgState E}, AlgReach vtx s₁ s₂ →
      AlgInv K vtx V₀.card s₁ → AlgInv K vtx V₀.card s₂ := by
    intro s₁ s₂ hr
    induction hr with
    | refl _ => exact id
    | step hH _ ih => exact fun h ↦ ih (algInv_step hK horacle h hH)
  have hinv := hinv_reach hreach (algInv_init hV₀ne hV₀sub hdim)
  exact ⟨(algInv_oracleCalls_le hK hinv).2, algInv_correct_of_pending_empty hK hinv⟩

omit [FiniteDimensional ℝ E] in
/-- **End-to-end Pipeline Theorem**: for any nonempty polytope `P ⊂ E` (e.g. `N(ℛ)`) and
continuous linear projection `π : E →L[ℝ] F` onto an `m`-dimensional Euclidean space with
orthonormal basis `b`, initializing via Lemma 3 and running Algorithm 1 with the symbolic
perturbation oracle `lexMaxVertex b (π '' P)` (realized via Minkowski summand lifting in
Lemma 2) computes the exact V- and H-representations of `π(P)` in at most
`numVertices (π '' P) + numFacets (π '' P)` oracle calls. -/
theorem computeProjectedPolytope_end_to_end {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) (π : E →L[ℝ] F) (w₀ : F) :
    let K := π '' P
    let vtx := lexMaxVertex b K
    ∃ (V₀ : Finset F) (sFinal : AlgState F),
      V₀.Nonempty ∧
      (V₀ : Set F) ⊆ K.extremePoints ℝ ∧
      polytopeDim (convexHull ℝ (V₀ : Set F)) = polytopeDim K ∧
      AlgReach vtx (AlgState.init V₀) sFinal ∧
      sFinal.pending = ∅ ∧
      sFinal.polytope = K ∧
      facetHyperplanes sFinal.polytope = facetHyperplanes K ∧
      sFinal.oracleCalls ≤ numVertices K + numFacets K := by
  intro K vtx
  have hK : IsPolytope K := isPolytope_image_clm hP π
  have hKne : K.Nonempty := hPne.image π
  have horacle : IsVertexOracle K vtx := isVertexOracle_lexMaxVertex b hK hKne
  have hinit_sub : (({vtx w₀} : Finset F) : Set F) ⊆ K.extremePoints ℝ := by
    simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using horacle.mem_extremePoints w₀
  obtain ⟨V₀, hsub_init, hV₀sub, _, hdim, _, _⟩ :=
    lemma_Linit hK horacle {vtx w₀} (Finset.singleton_nonempty _) hinit_sub
  have hV₀ne : V₀.Nonempty := ⟨vtx w₀, hsub_init (Finset.mem_singleton_self _)⟩
  obtain ⟨sFinal, hreach, hemp, heqK, heqH, hcalls⟩ :=
    algorithm1_correct_and_lemma_Loneperhplane hK horacle V₀ hV₀ne hV₀sub hdim
  exact ⟨V₀, sFinal, hV₀ne, hV₀sub, hdim, hreach, hemp, heqK, heqH, hcalls⟩

end AlgorithmComputeP

section VolumeApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Outer approximation polytope `Q_o = ⋂_{w ∈ W} {x | ⟪w, x⟫ ≤ ⟪w, vtx w⟫}` obtained by
shifting each supporting hyperplane of `Q` to pass through the oracle output `vtx w`
(`main.tex:1172–1178`). -/
def outerApprox (vtx : E → E) (W : Finset E) : Set E :=
  {x | ∀ w ∈ W, ⟪w, x⟫ ≤ ⟪w, vtx w⟫}

omit [MeasurableSpace E] in
/-- Every target polytope `K` is contained in its outer approximation `Q_o` (`main.tex:1177`). -/
theorem subset_outerApprox {K : Set E} {vtx : E → E} (horacle : IsVertexOracle K vtx)
    (W : Finset E) : K ⊆ outerApprox vtx W :=
  fun _ hxK w _ ↦ horacle.le w hxK

/-- **Inner/outer volume approximation guarantee (`main.tex:1178–1184`)**: if `Q ⊆ K` and `Q_o`
is an outer approximation of `K` with finite measure and `vol(K) > 0`, then
`vol(Q) / vol(Q_o) ≤ vol(Q) / vol(K) ≤ 1`; hence stopping when `vol(Q) / vol(Q_o) ≥ τ`
guarantees `τ ≤ vol(Q) / vol(K) ≤ 1`. -/
theorem volume_approx_guarantee (μ : Measure E) {K Q : Set E} {vtx : E → E}
    (horacle : IsVertexOracle K vtx) (W : Finset E) (hQK : Q ⊆ K)
    (hfin : μ (outerApprox vtx W) ≠ ⊤) (hpos : 0 < μ.real K) {τ : ℝ}
    (hτ : τ ≤ μ.real Q / μ.real (outerApprox vtx W)) :
    τ ≤ μ.real Q / μ.real K ∧ μ.real Q / μ.real K ≤ 1 := by
  have hKQo : K ⊆ outerApprox vtx W := subset_outerApprox horacle W
  have hKfin : μ K ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hKQo)
  have hle : μ.real K ≤ μ.real (outerApprox vtx W) := measureReal_mono hKQo hfin
  have hQle : μ.real Q ≤ μ.real K := measureReal_mono hQK hKfin
  have hQnn : 0 ≤ μ.real Q := measureReal_nonneg
  have hQ_div : μ.real Q / μ.real (outerApprox vtx W) ≤ μ.real Q / μ.real K :=
    div_le_div_of_nonneg_left hQnn hpos hle
  exact ⟨hτ.trans hQ_div, (div_le_one hpos).2 hQle⟩

end VolumeApproximation

end Papers.arxiv_1108_5985
