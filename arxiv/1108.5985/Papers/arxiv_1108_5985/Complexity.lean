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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Papers.arxiv_1108_5985.Algorithm
public import Papers.arxiv_1108_5985.FacetGeometry
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Triangulation Bounds and Complexity Analysis (Theorem 1)

Formalizes the triangulation inequalities and output-sensitive complexity analysis of Section 3 of
`arXiv:1108.5985` (`main.tex:1115–1147`):

* `card_verts_le_mul_triangSize` and `card_cayley_le_mul_triangSize`: any point set `A` covered
  by the vertices of `s` simplices of dimension `d` satisfies `|A| ≤ (d + 1) * s`, specializing to
  `|𝒜| ≤ (2n + 1) * s_𝒜` (`main.tex:1133`).
* `numFacets_le_mul_triangSize`: any `m`-dimensional polytope `K` covered by `s_K` `m`-simplices
  satisfies `|K^H| ≤ (m + 1) * s_K` (`main.tex:1135`), proved geometrically via an algebraic
  moment-curve avoidance argument and irredundant facet hyperplanes.
* Cost models `bbCost`, `vtxCost`, and `algComputePCost` (`main.tex:1119–1131`), proving the
  oracle complexity `O(n^5 |𝒜| s_𝒜^2)` (`vtx_cost_isBigO`), **Theorem 1
  (`theorem_Ttotalcomplexity`, `main.tex:1139–1141`)** in exact, geometric end-to-end, and
  `Cslib.CostIsBigO` forms (`O(m^5 |Π| s_Π^2 + (|Π| + |Π^H|) n^5 |𝒜| s_𝒜^2)`), and the
  polylogarithmic regime **Theorem 1 (`Õ`, `theorem_Ttotalcomplexity_tildeO`,
  `main.tex:1142–1143`)** giving `Õ(|Π| s_Π^2)`.
-/

public section

namespace Papers.arxiv_1108_5985

open Cslib Cslib.Polyhedra Set Finset Asymptotics Polynomial
open scoped RealInnerProductSpace

section TriangulationBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If every point of a finite set `A` is a vertex of at least one `d`-simplex in `T`, then
`|A| ≤ (d + 1) * |T|`. -/
theorem card_verts_le_mul_triangSize {P : Type*} [AddCommGroup P] [Module ℝ P] {d : ℕ}
    (A : Finset P) (T : Finset (Affine.Simplex ℝ P d))
    (hcov : (A : Set P) ⊆ ⋃ σ ∈ T, Set.range σ.points) :
    A.card ≤ (d + 1) * T.card := by
  classical
  have hsub : A ⊆ T.biUnion (fun σ ↦ Finset.univ.image σ.points) := by
    intro x hx
    have hx' : x ∈ ⋃ σ ∈ T, Set.range σ.points := hcov (Finset.mem_coe.2 hx)
    simp only [Set.mem_iUnion, Set.mem_range] at hx'
    rcases hx' with ⟨σ, hσT, i, rfl⟩
    exact Finset.mem_biUnion.2 ⟨σ, hσT, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  calc A.card
      ≤ (T.biUnion (fun σ ↦ Finset.univ.image σ.points)).card := Finset.card_le_card hsub
    _ ≤ ∑ σ ∈ T, (Finset.univ.image σ.points).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ T, (d + 1) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        calc (Finset.univ.image σ.points).card
            ≤ (Finset.univ : Finset (Fin (d + 1))).card := Finset.card_image_le
          _ = d + 1 := Fintype.card_fin (d + 1)
    _ = (d + 1) * T.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Cayley point-set triangulation bound (`main.tex:1133`)**: for a triangulation `T` of size
`s_𝒜 = T.card` covering the Cayley point set `𝒜` in dimension `2n`, `|𝒜| ≤ (2n + 1) * s_𝒜`. -/
theorem card_cayley_le_mul_triangSize {P : Type*} [AddCommGroup P] [Module ℝ P] {n : ℕ}
    (A : Finset P) (T : Finset (Affine.Simplex ℝ P (2 * n)))
    (hcov : (A : Set P) ⊆ ⋃ σ ∈ T, Set.range σ.points) :
    A.card ≤ (2 * n + 1) * T.card :=
  card_verts_le_mul_triangSize A T hcov

/-- Any nonempty set `F` in a finite-dimensional real space contains a nonempty finite subset `V`
having the same affine span as `F`. -/
private lemma exists_finset_subset_affineSpan_eq {F : Set E} (hFne : F.Nonempty) :
    ∃ V : Finset E, V.Nonempty ∧ (V : Set E) ⊆ F ∧ affineSpan ℝ (V : Set E) = affineSpan ℝ F := by
  classical
  have haux : ∀ k : ℕ, ∀ V : Finset E, V.Nonempty → (V : Set E) ⊆ F →
      polytopeDim F - polytopeDim (V : Set E) ≤ k →
      ∃ V' : Finset E, V'.Nonempty ∧ (V' : Set E) ⊆ F ∧
        affineSpan ℝ (V' : Set E) = affineSpan ℝ F := by
    intro k
    induction k with
    | zero =>
      intro V hVne hVF hgap
      have hle : polytopeDim (V : Set E) ≤ polytopeDim F := polytopeDim_mono hVF
      have hdim : polytopeDim (V : Set E) = polytopeDim F := by omega
      exact ⟨V, hVne, hVF,
        affineSpan_eq_of_subset_of_polytopeDim_eq hVF (Finset.coe_nonempty.2 hVne) hdim⟩
    | succ k ih =>
      intro V hVne hVF hgap
      by_cases hsub : F ⊆ (affineSpan ℝ (V : Set E) : Set E)
      · exact ⟨V, hVne, hVF, le_antisymm (affineSpan_mono ℝ hVF) (affineSpan_le.2 hsub)⟩
      · rw [Set.not_subset] at hsub
        obtain ⟨v, hvF, hvnot⟩ := hsub
        have hV'sub : ((insert v V : Finset E) : Set E) ⊆ F := by
          rw [Finset.coe_insert]
          exact Set.insert_subset hvF hVF
        have hdim_succ : polytopeDim ((insert v V : Finset E) : Set E) =
            polytopeDim (V : Set E) + 1 := by
          have h := polytopeDim_insert_eq_succ hVne hvnot (Finset.coe_insert v V)
          rw [polytopeDim_eq_finrank, polytopeDim_eq_finrank] at h ⊢
          rwa [affineSpan_convexHull, affineSpan_convexHull] at h
        have hgap' : polytopeDim F - polytopeDim ((insert v V : Finset E) : Set E) ≤ k := by
          omega
        exact ih (insert v V) (Finset.insert_nonempty v V) hV'sub hgap'
  obtain ⟨p₀, hp₀F⟩ := hFne
  have hsub0 : (({p₀} : Finset E) : Set E) ⊆ F := by
    simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hp₀F
  exact haux (polytopeDim F - polytopeDim (({p₀} : Finset E) : Set E)) {p₀}
    (Finset.singleton_nonempty p₀) hsub0 le_rfl

/-- **Moment-curve avoidance lemma**: a nonempty convex set `F` cannot be covered by finitely many
affine subspaces none of which contains `affineSpan ℝ F`. -/
private lemma exists_mem_affineSpan_le_of_subset_biUnion_affineSubspace {ι : Type*}
    {F : Set E} (hFne : F.Nonempty) (hFconv : Convex ℝ F)
    (T : Finset ι) (A : ι → AffineSubspace ℝ E)
    (hcov : F ⊆ ⋃ i ∈ T, (A i : Set E)) :
    ∃ i ∈ T, affineSpan ℝ F ≤ A i := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨V, hVne, hVF, hVaff⟩ := exists_finset_subset_affineSpan_eq hFne
  let k : ℕ := V.card
  have hkpos : 0 < k := Finset.card_pos.2 hVne
  let e : Fin k ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let p : Fin k → E := fun j ↦ (e j).1
  have hpF : ∀ j : Fin k, p j ∈ F := fun j ↦ hVF (e j).2
  have hp_range : Set.range p = (V : Set E) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact (e j).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      simp only [p, Equiv.apply_symm_apply]
  have hpoly : ∀ i ∈ T, (A i : Set E).Nonempty →
      ∃ P : ℝ[X], P ≠ 0 ∧
        ∀ s : ℝ, 0 < s →
          (∑ j : Fin k, (s ^ j.val / ∑ r : Fin k, s ^ r.val) • p j) ∈ A i →
          P.eval s = 0 := by
    intro i hiT hAne
    obtain ⟨q, hqA⟩ := hAne
    have hnotAll : ¬ ∀ j : Fin k, p j ∈ A i := by
      intro hall
      apply hnone i hiT
      rw [← hVaff, ← hp_range, affineSpan_le]
      rintro _ ⟨j, rfl⟩
      exact hall j
    push Not at hnotAll
    obtain ⟨j₀, hj₀not⟩ := hnotAll
    set W := (A i).direction
    set d : E := p j₀ - q
    set u : E := d - W.starProjection d
    have hu_orth : u ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal d
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hdw : d ∈ W := by
        have hdeq : d = W.starProjection d := sub_eq_zero.1 hu0
        rw [hdeq, Submodule.starProjection_apply]
        exact (W.orthogonalProjectionOnto d).2
      have hmem : p j₀ ∈ A i := by
        have hv : p j₀ -ᵥ q ∈ W := by simpa only [vsub_eq_sub] using hdw
        simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hqA
      exact hj₀not hmem
    have hinner_A : ∀ x ∈ A i, ⟪u, x⟫ = ⟪u, q⟫ := fun x hx ↦ by
      have hxW : x - q ∈ W := by
        simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hqA
      have h0 : ⟪u, x - q⟫ = 0 := (Submodule.mem_orthogonal' W u).1 hu_orth _ hxW
      rw [inner_sub_right] at h0
      linarith
    have hinner_j₀ : ⟪u, p j₀⟫ ≠ ⟪u, q⟫ := by
      have hproj_mem : W.starProjection d ∈ W := by
        rw [Submodule.starProjection_apply]
        exact (W.orthogonalProjectionOnto d).2
      have hproj_zero : ⟪u, W.starProjection d⟫ = 0 :=
        (Submodule.mem_orthogonal' W u).1 hu_orth _ hproj_mem
      have hpos : 0 < ⟪u, d⟫ := by
        have hdecomp : d = u + W.starProjection d := by simp [u]
        rw [hdecomp, inner_add_right, hproj_zero, add_zero]
        exact real_inner_self_pos.2 hu_ne
      dsimp only [d] at hpos
      rw [inner_sub_right] at hpos
      linarith
    let P : ℝ[X] := ∑ j : Fin k, Polynomial.C (⟪u, p j⟫ - ⟪u, q⟫) * Polynomial.X ^ j.val
    refine ⟨P, ?_, fun s hs hγA ↦ ?_⟩
    · intro hP0
      have hcoeff : P.coeff j₀.val = ⟪u, p j₀⟫ - ⟪u, q⟫ := by
        dsimp only [P]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single j₀]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hval : j₀.val ≠ j.val := fun hv ↦ hne (Fin.ext hv.symm)
          simp [hval]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hP0, Polynomial.coeff_zero] at hcoeff
      exact hinner_j₀ (sub_eq_zero.1 hcoeff.symm)
    · have hDpos : 0 < ∑ r : Fin k, s ^ r.val := by
        refine Finset.sum_pos (fun r _ ↦ pow_pos hs r.val) ?_
        have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
        exact Finset.univ_nonempty
      have hγ_inner : ⟪u, ∑ j : Fin k, (s ^ j.val / ∑ r : Fin k, s ^ r.val) • p j⟫ = ⟪u, q⟫ :=
        hinner_A _ hγA
      rw [inner_sum] at hγ_inner
      have hsum_eq : ∑ j : Fin k, (s ^ j.val / ∑ r : Fin k, s ^ r.val) * ⟪u, p j⟫ = ⟪u, q⟫ := by
        simpa only [inner_smul_right] using hγ_inner
      have hsum_w : ∑ j : Fin k, s ^ j.val / ∑ r : Fin k, s ^ r.val = 1 := by
        rw [← Finset.sum_div, div_self hDpos.ne']
      have hzero : ∑ j : Fin k, (s ^ j.val / ∑ r : Fin k, s ^ r.val) *
          (⟪u, p j⟫ - ⟪u, q⟫) = 0 := by
        have : ∑ j : Fin k, (s ^ j.val / ∑ r : Fin k, s ^ r.val) * (⟪u, p j⟫ - ⟪u, q⟫) =
            (∑ j : Fin k, (s ^ j.val / ∑ r : Fin k, s ^ r.val) * ⟪u, p j⟫) -
            (∑ j : Fin k, s ^ j.val / ∑ r : Fin k, s ^ r.val) * ⟪u, q⟫ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [this, hsum_eq, hsum_w, one_mul, sub_self]
      have heval : P.eval s = ∑ j : Fin k, (⟪u, p j⟫ - ⟪u, q⟫) * s ^ j.val := by
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp [Polynomial.coe_evalRingHom]
      rw [heval]
      have hmul : (∑ r : Fin k, s ^ r.val) *
          (∑ j : Fin k, (s ^ j.val / ∑ r : Fin k, s ^ r.val) * (⟪u, p j⟫ - ⟪u, q⟫)) =
          ∑ j : Fin k, (⟪u, p j⟫ - ⟪u, q⟫) * s ^ j.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hDpos.ne']
      rw [← hmul, hzero, mul_zero]
  let Tne : Finset ι := T.filter (fun i ↦ (A i : Set E).Nonempty)
  let rootFinset : ι → Finset ℝ := fun i ↦
    if h : i ∈ T ∧ (A i : Set E).Nonempty then
      (Classical.choose (hpoly i h.1 h.2)).roots.toFinset
    else ∅
  let allRoots : Finset ℝ := Tne.biUnion rootFinset
  set s : ℝ := 1 + ∑ r ∈ allRoots, |r|
  have hs_pos : 0 < s := by
    have hnn : 0 ≤ ∑ r ∈ allRoots, |r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hs_notMem : s ∉ allRoots := by
    intro hmem
    have hle : |s| ≤ ∑ r ∈ allRoots, |r| :=
      Finset.single_le_sum (f := fun r ↦ |r|) (fun _ _ ↦ abs_nonneg _) hmem
    have habs : |s| = s := abs_of_pos hs_pos
    linarith
  have hDpos : 0 < ∑ r : Fin k, s ^ r.val := by
    refine Finset.sum_pos (fun r _ ↦ pow_pos hs_pos r.val) ?_
    have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
    exact Finset.univ_nonempty
  set γ : E := ∑ j : Fin k, (s ^ j.val / ∑ r : Fin k, s ^ r.val) • p j
  have hγF : γ ∈ F := by
    refine hFconv.sum_mem (fun j _ ↦ div_nonneg (pow_nonneg hs_pos.le j.val) hDpos.le) ?_
      (fun j _ ↦ hpF j)
    rw [← Finset.sum_div, div_self hDpos.ne']
  have hγcov := hcov hγF
  simp only [Set.mem_iUnion] at hγcov
  rcases hγcov with ⟨i, hiT, hγA⟩
  have hAne : (A i : Set E).Nonempty := ⟨γ, hγA⟩
  have hspec := Classical.choose_spec (hpoly i hiT hAne)
  have heval0 : (Classical.choose (hpoly i hiT hAne)).eval s = 0 := hspec.2 s hs_pos hγA
  have hs_root : s ∈ (Classical.choose (hpoly i hiT hAne)).roots :=
    (Polynomial.mem_roots hspec.1).2 heval0
  apply hs_notMem
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨hiT, hAne⟩, ?_⟩
  have hcond : i ∈ T ∧ (A i : Set E).Nonempty := ⟨hiT, hAne⟩
  simp only [rootFinset, dite_eq_left hcond, Multiset.mem_toFinset]
  exact hs_root

omit [FiniteDimensional ℝ E] in
/-- Intersection of a simplex with a supporting hyperplane is contained in the convex hull of
the simplex vertices lying on that hyperplane. -/
private lemma simplex_inter_plane_subset {m : ℕ} (σ : Affine.Simplex ℝ E m)
    {H : OrientedHyperplane E}
    (hsub : convexHull ℝ (Set.range σ.points) ⊆ H.halfspace) :
    let _ := Classical.decPred (fun i : Fin (m + 1) ↦ σ.points i ∈ H.plane)
    convexHull ℝ (Set.range σ.points) ∩ H.plane ⊆
      convexHull ℝ (σ.points '' ((Finset.univ.filter fun i : Fin (m + 1) ↦
        σ.points i ∈ H.plane : Finset (Fin (m + 1))) : Set (Fin (m + 1)))) := by
  classical
  dsimp only
  set I : Finset (Fin (m + 1)) := Finset.univ.filter fun i : Fin (m + 1) ↦ σ.points i ∈ H.plane
  rintro x ⟨hxS, hxH⟩
  rw [convexHull_range_eq_exists_affineCombination] at hxS
  rcases hxS with ⟨s, w, hw0, hw1, hcomb⟩
  rw [Finset.affineCombination_eq_linear_combination s σ.points w hw1] at hcomb
  have hpts_le : ∀ i ∈ s, ⟪H.normal, σ.points i⟫ ≤ H.offset := fun i _ ↦
    OrientedHyperplane.mem_halfspace_iff.1 (hsub (subset_convexHull ℝ _ ⟨i, rfl⟩))
  have hx_eq : ⟪H.normal, x⟫ = H.offset := OrientedHyperplane.mem_plane_iff.1 hxH
  have hsum_zero : ∑ i ∈ s, w i * (H.offset - ⟪H.normal, σ.points i⟫) = 0 := by
    have hcalc : ∑ i ∈ s, w i * (H.offset - ⟪H.normal, σ.points i⟫) =
        (∑ i ∈ s, w i) * H.offset - ⟪H.normal, ∑ i ∈ s, w i • σ.points i⟫ := by
      rw [Finset.sum_mul, inner_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right]
      ring
    rw [hcalc, hw1, one_mul, hcomb, hx_eq, sub_self]
  have hw_vanish : ∀ i ∈ s, i ∉ I → w i = 0 := by
    intro i his hiI
    have hnn : ∀ j ∈ s, 0 ≤ w j * (H.offset - ⟪H.normal, σ.points j⟫) := fun j hj ↦
      mul_nonneg (hw0 j hj) (sub_nonneg.2 (hpts_le j hj))
    have hterm0 : w i * (H.offset - ⟪H.normal, σ.points i⟫) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum_zero i his
    have hne : H.offset - ⟪H.normal, σ.points i⟫ ≠ 0 := by
      intro heq
      apply hiI
      refine Finset.mem_filter.2 ⟨Finset.mem_univ i, OrientedHyperplane.mem_plane_iff.2 ?_⟩
      linarith
    exact (mul_eq_zero.1 hterm0).resolve_right hne
  have hsum_inter_w : ∑ i ∈ s ∩ I, w i = 1 := by
    rw [← hw1]
    refine Finset.sum_subset Finset.inter_subset_left fun i his hnot ↦ ?_
    exact hw_vanish i his fun hiI ↦ hnot (Finset.mem_inter.2 ⟨his, hiI⟩)
  have hsum_inter_vec : ∑ i ∈ s ∩ I, w i • σ.points i = x := by
    rw [← hcomb]
    refine Finset.sum_subset Finset.inter_subset_left fun i his hnot ↦ ?_
    rw [hw_vanish i his fun hiI ↦ hnot (Finset.mem_inter.2 ⟨his, hiI⟩), zero_smul]
  rw [← hsum_inter_vec]
  refine (convex_convexHull ℝ _).sum_mem (fun i hi ↦ hw0 i (Finset.mem_inter.1 hi).1)
    hsum_inter_w fun i hi ↦ ?_
  exact subset_convexHull ℝ _ ⟨i, Finset.mem_coe.2 (Finset.mem_inter.1 hi).2, rfl⟩

/-- **Triangulation facet bound (`main.tex:1135`)**: for any `m`-dimensional polytope `K` covered
by `s_K = T.card` `m`-simplices contained in `K`, the number of facets satisfies
`|K^H| ≤ (m + 1) * s_K`. -/
theorem numFacets_le_mul_triangSize {K : Set E} (hK : IsPolytope K) {m : ℕ}
    (hdim : polytopeDim K = m) (T : Finset (Affine.Simplex ℝ E m))
    (hcov : K = ⋃ σ ∈ T, convexHull ℝ (Set.range σ.points)) :
    numFacets K ≤ (m + 1) * T.card := by
  classical
  rw [← card_facetHyperplanes_eq_numFacets hK]
  by_cases hm0 : m = 0
  · subst hm0
    have hempty : facetHyperplanes K = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun H hH ↦ ?_
      have hunit : IsUnitFacetHyperplane K H := (mem_facetHyperplanes_iff hK).1 hH
      have hfd := hunit.supportsFacet.isFacet.polytopeDim_add_one
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hex_pair : ∀ H ∈ facetHyperplanes K,
      ∃ p : Affine.Simplex ℝ E m × Fin (m + 1),
        p.1 ∈ T ∧
        affineSpan ℝ (K ∩ H.plane) =
          affineSpan ℝ (p.1.points '' ((Finset.univ.erase p.2 : Finset (Fin (m + 1))) :
            Set (Fin (m + 1)))) := by
    intro H hH
    have hunit : IsUnitFacetHyperplane K H := (mem_facetHyperplanes_iff hK).1 hH
    have hsup : IsSupportingHyperplane K H := hunit.supportsFacet.isSupportingHyperplane
    have hfac : IsFacet K (K ∩ H.plane) := hunit.supportsFacet.isFacet
    set F : Set E := K ∩ H.plane
    have hFne : F.Nonempty := hfac.nonempty
    have hFdim : polytopeDim F + 1 = m := by rw [← hdim]; exact hfac.polytopeDim_add_one
    have hFconv : Convex ℝ F := by
      refine hK.convex.inter ?_
      intro x hx y hy a b ha hb hab
      rw [OrientedHyperplane.mem_plane_iff] at hx hy ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy, ← add_mul, hab, one_mul]
    have hFcov : F ⊆ ⋃ σ ∈ T,
        (affineSpan ℝ (F ∩ convexHull ℝ (Set.range σ.points)) : Set E) := by
      intro x hxF
      have hxK : x ∈ K := hxF.1
      rw [hcov] at hxK
      simp only [Set.mem_iUnion] at hxK ⊢
      rcases hxK with ⟨σ, hσT, hxσ⟩
      exact ⟨σ, hσT, subset_affineSpan ℝ _ ⟨hxF, hxσ⟩⟩
    obtain ⟨σ, hσT, haff_le⟩ :=
      exists_mem_affineSpan_le_of_subset_biUnion_affineSubspace hFne hFconv T
        (fun σ ↦ affineSpan ℝ (F ∩ convexHull ℝ (Set.range σ.points))) hFcov
    have hSsubK : convexHull ℝ (Set.range σ.points) ⊆ K := by
      intro x hx
      rw [hcov]
      exact Set.mem_biUnion hσT hx
    have hSsubH : convexHull ℝ (Set.range σ.points) ⊆ H.halfspace :=
      hSsubK.trans hsup.subset_halfspace
    set I : Finset (Fin (m + 1)) := Finset.univ.filter fun i : Fin (m + 1) ↦ σ.points i ∈ H.plane
    have hFS_sub : F ∩ convexHull ℝ (Set.range σ.points) ⊆
        convexHull ℝ (σ.points '' (I : Set (Fin (m + 1)))) := by
      intro x ⟨hxF, hxS⟩
      exact simplex_inter_plane_subset σ hSsubH ⟨hxS, hxF.2⟩
    have haff_le_I : affineSpan ℝ F ≤ affineSpan ℝ (σ.points '' (I : Set (Fin (m + 1)))) := by
      refine haff_le.trans ?_
      have h := affineSpan_mono ℝ hFS_sub
      rwa [affineSpan_convexHull] at h
    have hIne : I.Nonempty := by
      by_contra hIemp
      rw [Finset.not_nonempty_iff_eq_empty] at hIemp
      have hbot : affineSpan ℝ (σ.points '' (I : Set (Fin (m + 1)))) = ⊥ := by
        simp [hIemp]
      rw [hbot, le_bot_iff] at haff_le_I
      obtain ⟨x, hxF⟩ := hFne
      have hxaff : x ∈ (affineSpan ℝ F : Set E) := subset_affineSpan ℝ F hxF
      rw [haff_le_I] at hxaff
      exact Set.notMem_empty x hxaff
    have hI_lt : I.card < m + 1 := by
      by_contra hge
      have hIcard : I.card = m + 1 :=
        le_antisymm ((Finset.card_le_univ I).trans_eq (Fintype.card_fin (m + 1))) (not_lt.1 hge)
      have hIuniv : I = Finset.univ :=
        Finset.eq_univ_of_card I (hIcard.trans (Fintype.card_fin (m + 1)).symm)
      have hSsubF : convexHull ℝ (Set.range σ.points) ⊆ F := by
        refine convexHull_min ?_ hFconv
        rintro _ ⟨i, rfl⟩
        have hiI : i ∈ I := hIuniv ▸ Finset.mem_univ i
        exact ⟨hSsubK (subset_convexHull ℝ _ ⟨i, rfl⟩), (Finset.mem_filter.1 hiI).2⟩
      have hSdim : polytopeDim (convexHull ℝ (Set.range σ.points)) = m := by
        rw [polytopeDim_eq_finrank, affineSpan_convexHull, direction_affineSpan]
        exact σ.independent.finrank_vectorSpan (Fintype.card_fin (m + 1))
      have hle : polytopeDim (convexHull ℝ (Set.range σ.points)) ≤ polytopeDim F :=
        polytopeDim_mono hSsubF
      omega
    have hIdim : polytopeDim (σ.points '' (I : Set (Fin (m + 1)))) = I.card - 1 := by
      rw [polytopeDim_eq_finrank, direction_affineSpan]
      have himg : (I.image σ.points : Set E) = σ.points '' (I : Set (Fin (m + 1))) :=
        Finset.coe_image
      rw [← himg]
      have hpos : 0 < I.card := Finset.card_pos.2 hIne
      have hcard_eq : I.card = (I.card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      exact σ.independent.finrank_vectorSpan_image_finset hcard_eq
    have hF_le_I : polytopeDim F ≤ polytopeDim (σ.points '' (I : Set (Fin (m + 1)))) := by
      rw [polytopeDim_eq_finrank, polytopeDim_eq_finrank]
      exact Submodule.finrank_mono (AffineSubspace.direction_le haff_le_I)
    have hIpos : 0 < I.card := Finset.card_pos.2 hIne
    rw [hIdim] at hF_le_I
    have hIcard : I.card = m := by omega
    have hcompl_card : Iᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hIcard]
      omega
    obtain ⟨j, hjcompl⟩ := Finset.card_eq_one.1 hcompl_card
    have hIeq : I = Finset.univ.erase j := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      have hiff : i ∈ Iᶜ ↔ i = j := by rw [hjcompl, Finset.mem_singleton]
      rw [Finset.mem_compl] at hiff
      tauto
    have hdir_le : (affineSpan ℝ F).direction ≤
        (affineSpan ℝ (σ.points '' ((Finset.univ.erase j : Finset (Fin (m + 1))) :
          Set (Fin (m + 1))))).direction :=
      AffineSubspace.direction_le (hIeq ▸ haff_le_I)
    have hdir_eq : (affineSpan ℝ F).direction =
        (affineSpan ℝ (σ.points '' ((Finset.univ.erase j : Finset (Fin (m + 1))) :
          Set (Fin (m + 1))))).direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (by
        rw [← polytopeDim_eq_finrank, ← polytopeDim_eq_finrank, ← hIeq, hIdim]; omega)
    have haff_eq : affineSpan ℝ F =
        affineSpan ℝ (σ.points '' ((Finset.univ.erase j : Finset (Fin (m + 1))) :
          Set (Fin (m + 1)))) := by
      obtain ⟨p₀, hp₀F⟩ := hFne
      have hp₀L : p₀ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hp₀F
      have hp₀R : p₀ ∈ affineSpan ℝ (σ.points '' ((Finset.univ.erase j : Finset _) : Set _)) :=
        (hIeq ▸ haff_le_I) hp₀L
      ext x
      refine ⟨fun hx ↦ (hIeq ▸ haff_le_I) hx, fun hx ↦ ?_⟩
      have hv : x -ᵥ p₀ ∈ (affineSpan ℝ F).direction := by
        rw [hdir_eq]
        exact AffineSubspace.vsub_mem_direction hx hp₀R
      simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp₀L
    exact ⟨(σ, j), hσT, haff_eq⟩
  let f : OrientedHyperplane E → Affine.Simplex ℝ E m × Fin (m + 1) := fun H ↦
    if h : H ∈ facetHyperplanes K then Classical.choose (hex_pair H h)
    else (Classical.choice (by
      by_cases hT : T.Nonempty
      · exact ⟨hT.choose⟩
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty] at hT
        have hKemp : K = ∅ := by simp [hcov, hT]
        have hbot : affineSpan ℝ K = ⊥ := by
          rw [hKemp]
          exact le_bot_iff.1 (affineSpan_le.2 (Set.empty_subset _))
        have : polytopeDim K = 0 := by
          rw [polytopeDim_eq_finrank, hbot, AffineSubspace.direction_bot, finrank_bot]
        omega), ⟨0, by omega⟩)
  have hf_mem : ∀ H ∈ facetHyperplanes K, f H ∈ T ×ˢ (Finset.univ : Finset (Fin (m + 1))) := by
    intro H hH
    simp only [f, dite_eq_left hH, Finset.mem_product, Finset.mem_univ, and_true]
    exact (Classical.choose_spec (hex_pair H hH)).1
  have hf_inj : ∀ H₁ ∈ facetHyperplanes K, ∀ H₂ ∈ facetHyperplanes K, f H₁ = f H₂ → H₁ = H₂ := by
    intro H₁ hH₁ H₂ hH₂ hfeq
    simp only [f, dite_eq_left hH₁, dite_eq_left hH₂] at hfeq
    have heq1 := (Classical.choose_spec (hex_pair H₁ hH₁)).2
    have heq2 := (Classical.choose_spec (hex_pair H₂ hH₂)).2
    have haff_eq : affineSpan ℝ (K ∩ H₁.plane) = affineSpan ℝ (K ∩ H₂.plane) := by
      rw [heq1, hfeq, ← heq2]
    have hplane_sub : ∀ H : OrientedHyperplane E,
        (affineSpan ℝ (K ∩ H.plane) : Set E) ⊆ H.plane := by
      intro H
      let Aplane : AffineSubspace ℝ E :=
        { carrier := H.plane
          smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
            rw [OrientedHyperplane.mem_plane_iff] at hp₁ hp₂ hp₃ ⊢
            simp only [vsub_eq_sub, vadd_eq_add, inner_add_right, inner_smul_right,
              inner_sub_right, hp₁, hp₂, hp₃]
            ring }
      have hle : affineSpan ℝ (K ∩ H.plane) ≤ Aplane := affineSpan_le.2 inter_subset_right
      exact hle
    have hface_eq : K ∩ H₁.plane = K ∩ H₂.plane := by
      refine Subset.antisymm ?_ ?_
      · intro x hx
        refine ⟨hx.1, hplane_sub H₂ ?_⟩
        rw [← haff_eq]
        exact subset_affineSpan ℝ _ hx
      · intro x hx
        refine ⟨hx.1, hplane_sub H₁ ?_⟩
        rw [haff_eq]
        exact subset_affineSpan ℝ _ hx
    exact eq_of_isUnitFacetHyperplane_same_face hK
      ((mem_facetHyperplanes_iff hK).1 hH₁) ((mem_facetHyperplanes_iff hK).1 hH₂) hface_eq
  calc (facetHyperplanes K).card
      ≤ (T ×ˢ (Finset.univ : Finset (Fin (m + 1)))).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ = T.card * (m + 1) := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = (m + 1) * T.card := mul_comm _ _

end TriangulationBounds

section ComplexityTheorem1

/-- Beneath-and-Beyond convex hull arithmetic cost model (`main.tex:1120, 1131`):
computing a convex hull of `numPts` points in dimension `d` with largest triangulation size `s`
takes `cBB * (d^5 * numPts * s^2)` operations (`[EFK11, EFP11]`). -/
def bbCost (cBB d numPts s : ℕ) : ℕ :=
  cBB * (d ^ 5 * numPts * s ^ 2)

/-- Cost of a single call to the vertex oracle `VTX(·)` (`main.tex:1119–1122`): a regular
triangulation convex hull in `O(n)` dimensions (`bbCost cBB n cardA sA`) plus `sA` cell Volume
determinants (`cVol * (sA * n^3)`). -/
def vtxCost (cBB cVol n cardA sA : ℕ) : ℕ :=
  bbCost cBB n cardA sA + cVol * (sA * n ^ 3)

/-- Total arithmetic cost of Algorithm 1 (`AlgComputeP`, `main.tex:1124–1131`) given `oracleCalls`
executions of `VTX(·)` and the Beneath-and-Beyond convex hull construction of `Π ⊂ ℝ^m`. -/
def algComputePCost (cBB cVol m numVerts sPi oracleCalls n cardA sA : ℕ) : ℕ :=
  bbCost cBB m numVerts sPi + oracleCalls * vtxCost cBB cVol n cardA sA

/-- Exact bound for `VTX(·)` (`main.tex:1119–1122`): whenever `1 ≤ n`, `1 ≤ cardA`, and `1 ≤ sA`,
`vtxCost cBB cVol n cardA sA ≤ (cBB + cVol) * (n^5 * cardA * sA^2)`. -/
theorem vtxCost_le (cBB cVol : ℕ) {n cardA sA : ℕ}
    (hn : 1 ≤ n) (hA : 1 ≤ cardA) (hsA : 1 ≤ sA) :
    vtxCost cBB cVol n cardA sA ≤ (cBB + cVol) * (n ^ 5 * cardA * sA ^ 2) := by
  unfold vtxCost bbCost
  have hvol : sA * n ^ 3 ≤ n ^ 5 * cardA * sA ^ 2 := by
    have h1 : n ^ 3 ≤ n ^ 5 := Nat.pow_le_pow_right hn (by omega)
    have h2 : sA ≤ sA ^ 2 := by nlinarith
    have h3 : n ^ 3 * sA ≤ n ^ 5 * sA ^ 2 := Nat.mul_le_mul h1 h2
    have h4 : n ^ 5 * sA ^ 2 ≤ n ^ 5 * cardA * sA ^ 2 := by
      have : n ^ 5 ≤ n ^ 5 * cardA := Nat.le_mul_of_pos_right _ hA
      exact Nat.mul_le_mul_right (sA ^ 2) this
    linarith [mul_comm sA (n ^ 3)]
  have hmul := Nat.mul_le_mul_left cVol hvol
  nlinarith

/-- Parameters of a valid `VTX(·)` complexity instance. -/
structure VtxComplexityInput where
  /-- Ambient support dimension `n ≥ 1`. -/
  n : ℕ
  /-- Size `|𝒜| ≥ 1` of the Cayley point set. -/
  cardA : ℕ
  /-- Maximum triangulation size `s_𝒜 ≥ 1`. -/
  sA : ℕ
  /-- Positivity of `n`. -/
  hn : 1 ≤ n
  /-- Positivity of `|𝒜|`. -/
  hA : 1 ≤ cardA
  /-- Positivity of `s_𝒜`. -/
  hsA : 1 ≤ sA

/-- **Oracle complexity (`main.tex:1122`)**: `VTX(·)` runs in `O(n^5 |𝒜| s_𝒜^2)`. -/
theorem vtx_cost_isBigO (cBB cVol : ℕ) :
    CostIsBigO Filter.atTop (fun N : ℕ ↦ (N : ℝ))
      (fun x : VtxComplexityInput ↦ x.n ^ 5 * x.cardA * x.sA ^ 2)
      (fun x : VtxComplexityInput ↦ vtxCost cBB cVol x.n x.cardA x.sA) := by
  refine CostIsBigO.of_le_add_mul 0 (cBB + cVol) fun x ↦ ?_
  rw [zero_add]
  exact vtxCost_le cBB cVol x.hn x.hA x.hsA

/-- Exact **Theorem 1** arithmetic bound (`main.tex:1139–1141`): whenever
`oracleCalls ≤ |Π| + |Π^H|` (as guaranteed by **Lemma 6**), the total cost of Algorithm 1 is
bounded by `(cBB + cVol) * (m^5 |Π| s_Π^2 + (|Π| + |Π^H|) n^5 |𝒜| s_𝒜^2)`. -/
theorem theorem_Ttotalcomplexity_exact (cBB cVol : ℕ)
    (m numVerts numFacets sPi oracleCalls n cardA sA : ℕ)
    (hcalls : oracleCalls ≤ numVerts + numFacets)
    (hn : 1 ≤ n) (hA : 1 ≤ cardA) (hsA : 1 ≤ sA) :
    algComputePCost cBB cVol m numVerts sPi oracleCalls n cardA sA ≤
      (cBB + cVol) *
        (m ^ 5 * numVerts * sPi ^ 2 +
          (numVerts + numFacets) * (n ^ 5 * cardA * sA ^ 2)) := by
  unfold algComputePCost
  have hvtx := vtxCost_le cBB cVol hn hA hsA
  have h1 : bbCost cBB m numVerts sPi ≤ (cBB + cVol) * (m ^ 5 * numVerts * sPi ^ 2) := by
    unfold bbCost
    exact Nat.mul_le_mul_right _ (Nat.le_add_right cBB cVol)
  have h2 : oracleCalls * vtxCost cBB cVol n cardA sA ≤
      (numVerts + numFacets) * ((cBB + cVol) * (n ^ 5 * cardA * sA ^ 2)) :=
    Nat.mul_le_mul hcalls hvtx
  calc bbCost cBB m numVerts sPi + oracleCalls * vtxCost cBB cVol n cardA sA
      ≤ (cBB + cVol) * (m ^ 5 * numVerts * sPi ^ 2) +
          (numVerts + numFacets) * ((cBB + cVol) * (n ^ 5 * cardA * sA ^ 2)) :=
        Nat.add_le_add h1 h2
    _ = (cBB + cVol) *
          (m ^ 5 * numVerts * sPi ^ 2 +
            (numVerts + numFacets) * (n ^ 5 * cardA * sA ^ 2)) := by ring

/-- Parameters of a valid Algorithm 1 (`AlgComputeP`) run satisfying the Lemma 6 oracle-call
bound `oracleCalls ≤ |Π| + |Π^H|`. -/
structure AlgComplexityInput where
  /-- Projection dimension `m`. -/
  m : ℕ
  /-- Number of output vertices `|Π|`. -/
  numVerts : ℕ
  /-- Number of output facets `|Π^H|`. -/
  numFacets : ℕ
  /-- Size `s_Π` of the triangulation of `Π` computed by Algorithm 1. -/
  sPi : ℕ
  /-- Number of `VTX(·)` calls performed by Algorithm 1. -/
  oracleCalls : ℕ
  /-- Ambient support dimension `n ≥ 1`. -/
  n : ℕ
  /-- Size `|𝒜| ≥ 1` of the Cayley point set. -/
  cardA : ℕ
  /-- Largest triangulation size `s_𝒜 ≥ 1` of `𝒜`. -/
  sA : ℕ
  /-- Lemma 6 oracle-call bound: `oracleCalls ≤ |Π| + |Π^H|`. -/
  hcalls : oracleCalls ≤ numVerts + numFacets
  /-- Positivity of `n`. -/
  hn : 1 ≤ n
  /-- Positivity of `|𝒜|`. -/
  hA : 1 ≤ cardA
  /-- Positivity of `s_𝒜`. -/
  hsA : 1 ≤ sA

/-- The dominant complexity expression `m^5 |Π| s_Π^2 + (|Π| + |Π^H|) n^5 |𝒜| s_𝒜^2` of
Theorem 1 (`main.tex:1141`). -/
def theorem1Size (x : AlgComplexityInput) : ℕ :=
  x.m ^ 5 * x.numVerts * x.sPi ^ 2 +
    (x.numVerts + x.numFacets) * (x.n ^ 5 * x.cardA * x.sA ^ 2)

/-- **Theorem 1 (`Ttotalcomplexity`, `main.tex:1139–1141`)**: the total time complexity of
Algorithm 1 (`AlgComputeP`) is `O(m^5 |Π| s_Π^2 + (|Π| + |Π^H|) n^5 |𝒜| s_𝒜^2)`. -/
theorem theorem_Ttotalcomplexity (cBB cVol : ℕ) :
    CostIsBigO Filter.atTop (fun N : ℕ ↦ (N : ℝ))
      theorem1Size
      (fun x : AlgComplexityInput ↦
        algComputePCost cBB cVol x.m x.numVerts x.sPi x.oracleCalls x.n x.cardA x.sA) := by
  refine CostIsBigO.of_le_add_mul 0 (cBB + cVol) fun x ↦ ?_
  rw [zero_add]
  exact theorem_Ttotalcomplexity_exact cBB cVol x.m x.numVerts x.numFacets x.sPi
    x.oracleCalls x.n x.cardA x.sA x.hcalls x.hn x.hA x.hsA

/-- **Geometric End-to-End Theorem 1**: combines **Lemma 6** (`lemma_Loneperhplane`), the
triangulation facet bound (`numFacets_le_mul_triangSize`), and the Cayley triangulation bound
(`card_cayley_le_mul_triangSize`) for an actual `m`-dimensional target polytope `K`, an actual
Algorithm 1 execution `AlgReach`, and actual triangulations `T_K` and `T_A`. -/
theorem theorem_Ttotalcomplexity_geometric {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup P] [Module ℝ P] (cBB cVol : ℕ)
    {K : Set E} (hK : IsPolytope K) {m : ℕ} (hdim : polytopeDim K = m)
    (T_K : Finset (Affine.Simplex ℝ E m))
    (hcovK : K = ⋃ σ ∈ T_K, convexHull ℝ (Set.range σ.points))
    {vtx : E → E} (horacle : IsVertexOracle K vtx)
    {V₀ : Finset E} (hV₀ne : V₀.Nonempty) (hV₀sub : (V₀ : Set E) ⊆ K.extremePoints ℝ)
    (hdim₀ : polytopeDim (convexHull ℝ (V₀ : Set E)) = polytopeDim K)
    {sFinal : AlgState E} (hreach : AlgReach vtx (AlgState.init V₀) sFinal)
    {n : ℕ} (hn : 1 ≤ n) (A : Finset P) (hAne : A.Nonempty)
    (T_A : Finset (Affine.Simplex ℝ P (2 * n))) (hTAne : T_A.Nonempty)
    (hcovA : (A : Set P) ⊆ ⋃ σ ∈ T_A, Set.range σ.points) :
    A.card ≤ (2 * n + 1) * T_A.card ∧
    numFacets K ≤ (m + 1) * T_K.card ∧
    algComputePCost cBB cVol m (numVertices K) T_K.card sFinal.oracleCalls
      n A.card T_A.card ≤
      (cBB + cVol) *
        (m ^ 5 * numVertices K * T_K.card ^ 2 +
          (numVertices K + numFacets K) * (n ^ 5 * A.card * T_A.card ^ 2)) := by
  have hA_bound := card_cayley_le_mul_triangSize A T_A hcovA
  have hF_bound := numFacets_le_mul_triangSize hK hdim T_K hcovK
  have hcalls : sFinal.oracleCalls ≤ numVertices K + numFacets K :=
    (lemma_Loneperhplane hK horacle hV₀ne hV₀sub hdim₀ hreach).1
  have hcost := theorem_Ttotalcomplexity_exact cBB cVol m (numVertices K) (numFacets K)
    T_K.card sFinal.oracleCalls n A.card T_A.card hcalls hn
    (Finset.card_pos.2 hAne) (Finset.card_pos.2 hTAne)
  exact ⟨hA_bound, hF_bound, hcost⟩

/-- Polylogarithmic large-output regime for the `Õ(|Π| s_Π^2)` specialization of Theorem 1
(`main.tex:1132–1143`): `|Π^H| ≤ (m + 1) s_Π` (proved in `numFacets_le_mul_triangSize`),
`n, m ≤ |𝒜|`, `s_Π` dominates `s_𝒜` (`s_𝒜 ≤ s_Π` and `s_𝒜^2 ≤ |Π| s_Π`), and
`|𝒜| ≤ B * (log(|Π| s_Π^2))^r` (quantifying `|Π| ≫ |𝒜|`). -/
structure PolylogOutputInput (B r : ℕ) extends AlgComplexityInput where
  /-- Triangulation facet bound `|Π^H| ≤ (m + 1) s_Π` (`main.tex:1135`). -/
  hfacets : numFacets ≤ (m + 1) * sPi
  /-- Ambient dimension bounded by `|𝒜|` (e.g., `2n + 1 ≤ |𝒜|` from essentiality). -/
  hn_le : n ≤ cardA
  /-- Projection dimension bounded by `|𝒜|`. -/
  hm_le : m ≤ cardA
  /-- Output triangulation dominates input triangulation (`main.tex:1134–1135`). -/
  hsA_le_sPi : sA ≤ sPi
  /-- Output size dominance `s_𝒜^2 ≤ |Π| s_Π` (`main.tex:1134–1135`). -/
  hsA_sq_le : sA ^ 2 ≤ numVerts * sPi
  /-- Nontrivial output scale `2 ≤ |Π| s_Π^2` so `log(|Π| s_Π^2) > 0`. -/
  hscale : 2 ≤ numVerts * sPi ^ 2
  /-- Polylogarithmic input size `|𝒜| ≤ B * (log(|Π| s_Π^2))^r` (`|Π| ≫ |𝒜|`). -/
  hpolylog : (cardA : ℝ) ≤ (B : ℝ) * (Real.log ((numVerts * sPi ^ 2 : ℕ) : ℝ)) ^ r

/-- **Theorem 1 (`Õ` regime, `main.tex:1142–1143`)**: when `|Π| ≫ |𝒜|` in the sense of
`PolylogOutputInput B r` (using `|Π^H| ≤ (m + 1) s_Π`), the total time complexity of Algorithm 1
is `Õ(|Π| s_Π^2)`, explicitly `O(|Π| s_Π^2 * (log(|Π| s_Π^2))^(7r))`. -/
theorem theorem_Ttotalcomplexity_tildeO (cBB cVol B r : ℕ) :
    CostIsBigO Filter.atTop
      (fun N : ℕ ↦ (N : ℝ) * (Real.log (N : ℝ)) ^ (7 * r))
      (fun x : PolylogOutputInput B r ↦ x.numVerts * x.sPi ^ 2)
      (fun x : PolylogOutputInput B r ↦
        algComputePCost cBB cVol x.m x.numVerts x.sPi x.oracleCalls x.n x.cardA x.sA) := by
  let C : ℝ := (4 * (cBB + cVol) * B ^ 7 : ℕ)
  let f : ℕ → ℝ := fun N ↦ C * ((N : ℝ) * (max 0 (Real.log (N : ℝ))) ^ (7 * r))
  have hCnn : 0 ≤ C := by positivity
  have hlog_mono : Monotone (fun N : ℕ ↦ max 0 (Real.log (N : ℝ))) := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp only [Nat.cast_zero, Real.log_zero, max_self]
      exact le_max_left 0 _
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one ha1
      have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      exact max_le_max_left 0 (Real.log_le_log ha_pos hab_r)
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp only [f]
    refine mul_le_mul_of_nonneg_left ?_ hCnn
    refine mul_le_mul (Nat.cast_le.2 hab) ?_ (by positivity) (by positivity)
    exact pow_le_pow_left₀ (le_max_left 0 _) (hlog_mono hab) (7 * r)
  have hf_nn : 0 ≤ f := fun N ↦ by dsimp only [f]; positivity
  have hf_bigO : f =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) * (Real.log (N : ℝ)) ^ (7 * r)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hmax : max 0 (Real.log (N : ℝ)) = Real.log (N : ℝ) := max_eq_right hlog_nn
    dsimp only [f]
    rw [hmax, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine ⟨f, hf_mono, hf_nn, hf_bigO, fun x ↦ ?_⟩
  have hexact := theorem_Ttotalcomplexity_exact cBB cVol x.m x.numVerts x.numFacets x.sPi
    x.oracleCalls x.n x.cardA x.sA x.hcalls x.hn x.hA x.hsA
  set N : ℕ := x.numVerts * x.sPi ^ 2
  have hcomb_nat :
      x.m ^ 5 * x.numVerts * x.sPi ^ 2 +
        (x.numVerts + x.numFacets) * (x.n ^ 5 * x.cardA * x.sA ^ 2) ≤
      4 * x.cardA ^ 7 * N := by
    have h1 : x.m ^ 5 * x.numVerts * x.sPi ^ 2 ≤ x.cardA ^ 7 * N := by
      have hm5 : x.m ^ 5 ≤ x.cardA ^ 5 := Nat.pow_le_pow_left x.hm_le 5
      have ha57 : x.cardA ^ 5 ≤ x.cardA ^ 7 := Nat.pow_le_pow_right x.hA (by omega)
      calc x.m ^ 5 * x.numVerts * x.sPi ^ 2
          = x.m ^ 5 * N := by dsimp only [N]; ring
        _ ≤ x.cardA ^ 7 * N := Nat.mul_le_mul_right N (hm5.trans ha57)
    have h2 : (x.numVerts + x.numFacets) * x.sA ^ 2 ≤ (x.m + 2) * N := by
      have hp1 : x.numVerts * x.sA ^ 2 ≤ N := by
        dsimp only [N]
        exact Nat.mul_le_mul_left x.numVerts (Nat.pow_le_pow_left x.hsA_le_sPi 2)
      have hp2 : x.numFacets * x.sA ^ 2 ≤ (x.m + 1) * N := by
        calc x.numFacets * x.sA ^ 2
            ≤ ((x.m + 1) * x.sPi) * (x.numVerts * x.sPi) :=
              Nat.mul_le_mul x.hfacets x.hsA_sq_le
          _ = (x.m + 1) * N := by dsimp only [N]; ring
      calc (x.numVerts + x.numFacets) * x.sA ^ 2
          = x.numVerts * x.sA ^ 2 + x.numFacets * x.sA ^ 2 := by ring
        _ ≤ N + (x.m + 1) * N := Nat.add_le_add hp1 hp2
        _ = (x.m + 2) * N := by ring
    have h3 : (x.m + 2) * (x.n ^ 5 * x.cardA) ≤ 3 * x.cardA ^ 7 := by
      have hm2 : x.m + 2 ≤ 3 * x.cardA := by have := x.hm_le; have := x.hA; omega
      have hn5 : x.n ^ 5 ≤ x.cardA ^ 5 := Nat.pow_le_pow_left x.hn_le 5
      calc (x.m + 2) * (x.n ^ 5 * x.cardA)
          ≤ (3 * x.cardA) * (x.cardA ^ 5 * x.cardA) :=
            Nat.mul_le_mul hm2 (Nat.mul_le_mul_right x.cardA hn5)
        _ = 3 * x.cardA ^ 7 := by ring
    have h4 : (x.numVerts + x.numFacets) * (x.n ^ 5 * x.cardA * x.sA ^ 2) ≤
        3 * x.cardA ^ 7 * N := by
      calc (x.numVerts + x.numFacets) * (x.n ^ 5 * x.cardA * x.sA ^ 2)
          = (x.n ^ 5 * x.cardA) * ((x.numVerts + x.numFacets) * x.sA ^ 2) := by ring
        _ ≤ (x.n ^ 5 * x.cardA) * ((x.m + 2) * N) := Nat.mul_le_mul_left _ h2
        _ = ((x.m + 2) * (x.n ^ 5 * x.cardA)) * N := by ring
        _ ≤ (3 * x.cardA ^ 7) * N := Nat.mul_le_mul_right N h3
    calc x.m ^ 5 * x.numVerts * x.sPi ^ 2 +
          (x.numVerts + x.numFacets) * (x.n ^ 5 * x.cardA * x.sA ^ 2)
        ≤ x.cardA ^ 7 * N + (3 * x.cardA ^ 7) * N := Nat.add_le_add h1 h4
      _ = 4 * x.cardA ^ 7 * N := by ring
  have hnat_bound :
      algComputePCost cBB cVol x.m x.numVerts x.sPi x.oracleCalls x.n x.cardA x.sA ≤
        4 * (cBB + cVol) * x.cardA ^ 7 * N := by
    calc algComputePCost cBB cVol x.m x.numVerts x.sPi x.oracleCalls x.n x.cardA x.sA
        ≤ (cBB + cVol) * (4 * x.cardA ^ 7 * N) :=
          hexact.trans (Nat.mul_le_mul_left (cBB + cVol) hcomb_nat)
      _ = 4 * (cBB + cVol) * x.cardA ^ 7 * N := by ring
  have hcast :
      (algComputePCost cBB cVol x.m x.numVerts x.sPi x.oracleCalls x.n x.cardA x.sA : ℝ) ≤
        (4 * (cBB + cVol) : ℕ) * (x.cardA : ℝ) ^ 7 * (N : ℝ) := by
    exact_mod_cast hnat_bound
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ N := by have := x.hscale; omega
    exact_mod_cast this
  have hpow7 : (x.cardA : ℝ) ^ 7 ≤ (B : ℝ) ^ 7 * (Real.log (N : ℝ)) ^ (7 * r) := by
    calc (x.cardA : ℝ) ^ 7
        ≤ ((B : ℝ) * (Real.log (N : ℝ)) ^ r) ^ 7 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) x.hpolylog 7
      _ = (B : ℝ) ^ 7 * ((Real.log (N : ℝ)) ^ r) ^ 7 := mul_pow _ _ 7
      _ = (B : ℝ) ^ 7 * (Real.log (N : ℝ)) ^ (7 * r) := by rw [← pow_mul, mul_comm r 7]
  have hmax : max 0 (Real.log (N : ℝ)) = Real.log (N : ℝ) := max_eq_right hlog_nn
  dsimp only [f, C]
  rw [hmax]
  calc (algComputePCost cBB cVol x.m x.numVerts x.sPi x.oracleCalls x.n x.cardA x.sA : ℝ)
      ≤ (4 * (cBB + cVol) : ℕ) * (x.cardA : ℝ) ^ 7 * (N : ℝ) := hcast
    _ ≤ (4 * (cBB + cVol) : ℕ) * ((B : ℝ) ^ 7 * (Real.log (N : ℝ)) ^ (7 * r)) * (N : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N)
        exact mul_le_mul_of_nonneg_left hpow7 (Nat.cast_nonneg _)
    _ = ((4 * (cBB + cVol) * B ^ 7 : ℕ) : ℝ) * ((N : ℝ) * (Real.log (N : ℝ)) ^ (7 * r)) := by
        push_cast
        ring

end ComplexityTheorem1

end Papers.arxiv_1108_5985
