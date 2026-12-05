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
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope Projections, Minkowski Summands, and the Vertex Oracle (Lemma 2)

Formalizes the convex-geometric foundations of Section 3 of `arXiv:1108.5985` on top of
`Cslib.Polyhedra.IsPolytope`:

* Exposed faces `exposedFace P w` and support values `supportVal P w`, proving that every
  exposed face in a nonzero direction lies in the topological boundary `frontier P`.
* Compatibility of exposed faces with Minkowski sums `P + X` and continuous linear projections
  `π : E →L[ℝ] F` via `π.adjoint w` (the lifted direction `ŵ`), plus the coordinate projection
  `coordProj` onto the first `m` coordinates (`main.tex:701–708, 861–870`).
* Constructive symbolic perturbation (`perturbedDir b w ε = w + ∑ ε^(j+1) • b j`) and
  lexicographic vertex selection (`lexMaxVertex b K w`), proving that for all sufficiently small
  `ε > 0`, `exposedFace K (perturbedDir b w ε) = {lexMaxVertex b K w}`.
* **Lemma 2 (`Lpointonboundary`, `main.tex:884–914`)**: every point computed by the perturbed
  Minkowski-summand projection oracle `VTX` is a vertex (extreme point) of `K = π(P)` maximizing
  `⟪w, ·⟫` and lying on `∂K` whenever `w ≠ 0`.
-/

public section

namespace Papers.arxiv_1108_5985

open Cslib.Polyhedra Set Finset
open scoped RealInnerProductSpace Pointwise

section ExposedAndSupport

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The support value `h_P(w) = sup_{x ∈ P} ⟪w, x⟫` of a set `P` in direction `w`. -/
noncomputable def supportVal (P : Set E) (w : E) : ℝ :=
  sSup ((fun x ↦ ⟪w, x⟫) '' P)

/-- The exposed face of `P` maximizing the linear functional `x ↦ ⟪w, x⟫`. -/
def exposedFace (P : Set E) (w : E) : Set E :=
  {x ∈ P | ∀ y ∈ P, ⟪w, y⟫ ≤ ⟪w, x⟫}

/-- Membership characterization for `exposedFace`. -/
theorem mem_exposedFace_iff {P : Set E} {w x : E} :
    x ∈ exposedFace P w ↔ x ∈ P ∧ ∀ y ∈ P, ⟪w, y⟫ ≤ ⟪w, x⟫ :=
  Iff.rfl

/-- Every exposed face is a subset of the ambient set. -/
theorem exposedFace_subset (P : Set E) (w : E) : exposedFace P w ⊆ P :=
  fun _ hx ↦ hx.1

/-- `exposedFace P w` agrees with Mathlib's `(innerSL ℝ w).toExposed P`. -/
theorem exposedFace_eq_toExposed (P : Set E) (w : E) :
    exposedFace P w = (innerSL ℝ w).toExposed P := by
  ext x
  simp [exposedFace, ContinuousLinearMap.toExposed]

/-- `exposedFace P w` is an exposed subset of `P`. -/
theorem isExposed_exposedFace (P : Set E) (w : E) : IsExposed ℝ P (exposedFace P w) := by
  rw [exposedFace_eq_toExposed]
  exact ContinuousLinearMap.toExposed.isExposed

/-- For a convex set `P`, `exposedFace P w` is a polytope face. -/
theorem isPolytopeFace_exposedFace {P : Set E} (hP : Convex ℝ P) (w : E) :
    IsPolytopeFace P (exposedFace P w) :=
  IsExposed.isPolytopeFace hP (isExposed_exposedFace P w)

/-- For a polytope `P` in a finite-dimensional space, `exposedFace P w` is itself a polytope. -/
theorem isPolytope_exposedFace [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (w : E) :
    IsPolytope (exposedFace P w) :=
  (isPolytopeFace_exposedFace hP.convex w).isPolytope hP

/-- On any nonempty polytope, every linear functional attains its maximum, so `exposedFace P w`
is nonempty. -/
theorem exposedFace_nonempty {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) (w : E) :
    (exposedFace P w).Nonempty := by
  have hcont : ContinuousOn (fun x : E ↦ ⟪w, x⟫) P :=
    (innerSL ℝ w).continuous.continuousOn
  obtain ⟨x, hxP, hmax⟩ := hP.isCompact.exists_isMaxOn hne hcont
  exact ⟨x, hxP, fun y hy ↦ hmax hy⟩

/-- Every point of a nonempty polytope satisfies `⟪w, x⟫ ≤ supportVal P w`. -/
theorem inner_le_supportVal {P : Set E} (hP : IsPolytope P) {x : E} (hx : x ∈ P) (w : E) :
    ⟪w, x⟫ ≤ supportVal P w := by
  obtain ⟨m, _, hm⟩ := exposedFace_nonempty hP ⟨x, hx⟩ w
  have hbdd : BddAbove ((fun z ↦ ⟪w, z⟫) '' P) :=
    ⟨⟪w, m⟫, by rintro _ ⟨y, hy, rfl⟩; exact hm y hy⟩
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Any point in `exposedFace P w` attains `supportVal P w`. -/
theorem supportVal_eq_of_mem_exposedFace {P : Set E} {w x : E} (hx : x ∈ exposedFace P w) :
    supportVal P w = ⟪w, x⟫ := by
  apply le_antisymm
  · refine csSup_le ⟨⟪w, x⟫, ⟨x, hx.1, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hx.2 y hy
  · have hbdd : BddAbove ((fun z ↦ ⟪w, z⟫) '' P) :=
      ⟨⟪w, x⟫, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩
    exact le_csSup hbdd ⟨x, hx.1, rfl⟩

/-- Every point in `exposedFace P w` for a nonzero direction `w ≠ 0` lies on the topological
boundary `frontier P` (`∂P`). -/
theorem exposedFace_subset_frontier {P : Set E} {w : E} (hw : w ≠ 0) :
    exposedFace P w ⊆ frontier P := by
  intro x hx
  refine ⟨subset_closure hx.1, ?_⟩
  intro hxint
  obtain ⟨r, hrpos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hxint)
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
  set t : ℝ := r / (2 * ‖w‖)
  have htpos : 0 < t := by positivity
  have hzball : x + t • w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg htpos.le]
    have : t * ‖w‖ = r / 2 := by
      dsimp only [t]
      field_simp [hwnorm.ne']
    linarith
  have hle := hx.2 (x + t • w) (hball hzball)
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < t * ‖w‖ ^ 2 := by positivity
  linarith

/-- Positive scaling of the direction preserves the exposed face. -/
theorem exposedFace_smul {P : Set E} {w : E} {c : ℝ} (hc : 0 < c) :
    exposedFace P (c • w) = exposedFace P w := by
  ext x
  simp only [exposedFace, mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real]
  exact ⟨fun ⟨hxP, h⟩ ↦ ⟨hxP, fun y hy ↦ le_of_mul_le_mul_left (h y hy) hc⟩,
    fun ⟨hxP, h⟩ ↦ ⟨hxP, fun y hy ↦ mul_le_mul_of_nonneg_left (h y hy) hc.le⟩⟩

/-! ### Minkowski sums and linear projections -/

/-- The Minkowski sum of two compact convex polytopes is a compact convex polytope. -/
theorem isPolytope_add {P X : Set E} (hP : IsPolytope P) (hX : IsPolytope X) :
    IsPolytope (P + X) := by
  have hsum : P + X = (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E).toAffineMap '' (P ×ˢ X) := by
    ext z
    simp only [Set.mem_add, Set.mem_image, Set.mem_prod, LinearMap.coe_toAffineMap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    exact ⟨fun ⟨p, hp, x, hx, hpx⟩ ↦ ⟨(p, x), ⟨hp, hx⟩, hpx⟩,
      fun ⟨⟨p, x⟩, ⟨hp, hx⟩, hpx⟩ ↦ ⟨p, hp, x, hx, hpx⟩⟩
  rw [hsum]
  exact (hP.prod hX).image _

/-- If `ρ + x` maximizes `⟪w, ·⟫` over the Minkowski sum `P + X` with `ρ ∈ P` and `x ∈ X`,
then `ρ` maximizes `⟪w, ·⟫` over `P` and `x` maximizes `⟪w, ·⟫` over `X`
(`main.tex:891–893`). -/
theorem mem_exposedFace_of_add_mem_exposedFace {P X : Set E} {w ρ x : E}
    (hρ : ρ ∈ P) (hx : x ∈ X) (hsum : ρ + x ∈ exposedFace (P + X) w) :
    ρ ∈ exposedFace P w ∧ x ∈ exposedFace X w := by
  refine ⟨⟨hρ, fun ρ' hρ' ↦ ?_⟩, ⟨hx, fun x' hx' ↦ ?_⟩⟩
  · have h := hsum.2 (ρ' + x) (Set.add_mem_add hρ' hx)
    rw [inner_add_right, inner_add_right] at h
    linarith
  · have h := hsum.2 (ρ + x') (Set.add_mem_add hρ hx')
    rw [inner_add_right, inner_add_right] at h
    linarith

/-- Exposed faces distribute over Minkowski sums: `(P + X)^w = P^w + X^w`. -/
theorem exposedFace_add (P X : Set E) (w : E) :
    exposedFace (P + X) w = exposedFace P w + exposedFace X w := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_add.1 hz.1 with ⟨ρ, hρ, x, hx, rfl⟩
    have ⟨hρw, hxw⟩ := mem_exposedFace_of_add_mem_exposedFace hρ hx hz
    exact Set.add_mem_add hρw hxw
  · rintro ⟨ρ, hρ, x, hx, rfl⟩
    refine ⟨Set.add_mem_add hρ.1 hx.1, fun y hy ↦ ?_⟩
    rcases Set.mem_add.1 hy with ⟨ρ', hρ', x', hx', rfl⟩
    rw [inner_add_right, inner_add_right]
    linarith [hρ.2 ρ' hρ', hx.2 x' hx']

/-- The continuous linear image of a polytope is a polytope. -/
theorem isPolytope_image_clm {P : Set E} (hP : IsPolytope P) (π : E →L[ℝ] F) :
    IsPolytope (π '' P) :=
  hP.image π.toLinearMap.toAffineMap

/-- Exposed faces commute with continuous linear projections via the adjoint lifting
`ŵ = π† w` (`main.tex:861, 894–901`). -/
theorem image_exposedFace_adjoint_eq [CompleteSpace E] [CompleteSpace F]
    (P : Set E) (π : E →L[ℝ] F) (w : F) :
    π '' exposedFace P (π.adjoint w) = exposedFace (π '' P) w := by
  ext y
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨⟨ρ, hρ.1, rfl⟩, ?_⟩
    rintro _ ⟨ρ', hρ', rfl⟩
    have h := hρ.2 ρ' hρ'
    rwa [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at h
  · rintro ⟨⟨ρ, hρ, rfl⟩, hmax⟩
    refine ⟨ρ, ⟨hρ, fun ρ' hρ' ↦ ?_⟩, rfl⟩
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact hmax (π ρ') ⟨ρ', hρ', rfl⟩

/-- Any `ρ` maximizing the lifted direction `π† w` over `P` projects to a point maximizing `w`
over `π(P)`. -/
theorem mem_exposedFace_image_of_mem_exposedFace [CompleteSpace E] [CompleteSpace F]
    {P : Set E} {π : E →L[ℝ] F} {w : F} {ρ : E}
    (hρ : ρ ∈ exposedFace P (π.adjoint w)) : π ρ ∈ exposedFace (π '' P) w := by
  rw [← image_exposedFace_adjoint_eq]
  exact ⟨ρ, hρ, rfl⟩

/-- Orthogonal projection `π : ℝ^N → ℝ^m` onto the first `m ≤ N` coordinates
(`main.tex:703–708`). -/
noncomputable def coordProj {N m : ℕ} (hm : m ≤ N) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ x (Fin.castLE hm i))
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

/-- Coordinate formula for `coordProj`. -/
@[simp] theorem coordProj_apply {N m : ℕ} (hm : m ≤ N) (x : EuclideanSpace ℝ (Fin N))
    (i : Fin m) : coordProj hm x i = x (Fin.castLE hm i) := by
  unfold coordProj
  rfl

/-- The adjoint of `coordProj hm` zero-pads `w ∈ ℝ^m` to `ŵ = (w, 0) ∈ ℝ^N`
(`main.tex:861, 870`). -/
theorem coordProj_adjoint_apply {N m : ℕ} (hm : m ≤ N) (w : EuclideanSpace ℝ (Fin m))
    (j : Fin N) :
    (coordProj hm).adjoint w j = if h : j.val < m then w ⟨j.val, h⟩ else 0 := by
  have hinner : (coordProj hm).adjoint w j =
      ⟪(coordProj hm).adjoint w, EuclideanSpace.basisFun (Fin N) ℝ j⟫ := by
    rw [EuclideanSpace.inner_basisFun_real]
  rw [hinner, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  have hbasis : ∀ i : Fin m,
      (coordProj hm (EuclideanSpace.basisFun (Fin N) ℝ j)) i =
        if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0 := fun i ↦ by
    rw [coordProj_apply, ← EuclideanSpace.basisFun_inner,
      orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal
        (Fin.castLE hm i) j]
    simp [Fin.ext_iff]
  have hsum : ∑ i : Fin m, ⟪w i, coordProj hm (EuclideanSpace.basisFun (Fin N) ℝ j) i⟫ =
      ∑ i : Fin m, if (i : ℕ) = (j : ℕ) then w i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbasis i]
    split_ifs <;> simp
  rw [hsum]
  by_cases hj : j.val < m
  · simp only [dite_eq_left hj]
    rw [Finset.sum_eq_single ⟨j.val, hj⟩]
    · simp
    · intro i _ hne
      have hne' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [dite_eq_right hj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (h ▸ i.isLt)
    simp [hne']

end ExposedAndSupport

section SymbolicPerturbation

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Iterated lexicographic exposed face `lexFace b K w k`, successively maximizing `w` and then
the first `k` basis coordinates `b 0, …, b (k - 1)`. -/
noncomputable def lexFace {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F) (K : Set F) (w : F) :
    ℕ → Set F
  | 0 => exposedFace K w
  | k + 1 => if hk : k < m then exposedFace (lexFace b K w k) (b ⟨k, hk⟩) else lexFace b K w k

omit [FiniteDimensional ℝ F] in
/-- Each `lexFace b K w k` is a polytope face of `K`. -/
theorem isPolytopeFace_lexFace {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {K : Set F} (hK : IsPolytope K) (w : F) (k : ℕ) :
    IsPolytopeFace K (lexFace b K w k) := by
  induction k with
  | zero => exact isPolytopeFace_exposedFace hK.convex w
  | succ k ih =>
    simp only [lexFace]
    split_ifs with hk
    · exact ih.trans (isPolytopeFace_exposedFace ih.convex _)
    · exact ih

/-- Each `lexFace b K w k` is nonempty whenever `K` is a nonempty polytope. -/
theorem lexFace_nonempty {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {K : Set F} (hK : IsPolytope K) (hne : K.Nonempty) (w : F) (k : ℕ) :
    (lexFace b K w k).Nonempty := by
  induction k with
  | zero => exact exposedFace_nonempty hK hne w
  | succ k ih =>
    simp only [lexFace]
    split_ifs with hk
    · exact exposedFace_nonempty ((isPolytopeFace_lexFace b hK w k).isPolytope hK) ih _
    · exact ih

omit [FiniteDimensional ℝ F] in
/-- `lexFace` is antitone in the step index `k`. -/
theorem lexFace_antitone {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F) (K : Set F) (w : F) :
    Antitone (lexFace b K w) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  simp only [lexFace]
  split_ifs with hk
  · exact exposedFace_subset _ _
  · exact Subset.rfl

omit [FiniteDimensional ℝ F] in
/-- All points in `lexFace b K w k` agree on the first `k` coordinates `b j` (`j < k`). -/
theorem lexFace_inner_eq {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F) (K : Set F) (w : F)
    {k : ℕ} {x y : F} (hx : x ∈ lexFace b K w k) (hy : y ∈ lexFace b K w k)
    {j : Fin m} (hjk : j.val < k) :
    ⟪b j, x⟫ = ⟪b j, y⟫ := by
  have hx1 : x ∈ lexFace b K w (j.val + 1) := lexFace_antitone b K w hjk hx
  have hy1 : y ∈ lexFace b K w (j.val + 1) := lexFace_antitone b K w hjk hy
  simp only [lexFace, dite_eq_left j.isLt] at hx1 hy1
  exact le_antisymm (hy1.2 x hx1.1) (hx1.2 y hy1.1)

omit [FiniteDimensional ℝ F] in
/-- At step `m`, `lexFace b K w m` contains at most one point. -/
theorem lexFace_subsingleton {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F) (K : Set F) (w : F) :
    (lexFace b K w m).Subsingleton := by
  intro x hx y hy
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply]
  exact lexFace_inner_eq b K w hx hy j.isLt

/-- The unique lexicographically maximal vertex `lexMaxVertex b K w` of a nonempty polytope `K`
in direction `w` with respect to an orthonormal basis `b` (modeling infinitesimal symbolic
perturbation of `w`, `main.tex:858–863`). -/
noncomputable def lexMaxVertex {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F) (K : Set F) (w : F) :
    F :=
  let _ := Classical.dec (lexFace b K w m).Nonempty
  if h : (lexFace b K w m).Nonempty then h.choose else 0

/-- For a nonempty polytope `K`, `lexFace b K w m = {lexMaxVertex b K w}`. -/
theorem lexFace_eq_singleton {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {K : Set F} (hK : IsPolytope K) (hne : K.Nonempty) (w : F) :
    lexFace b K w m = {lexMaxVertex b K w} := by
  classical
  have hne_m := lexFace_nonempty b hK hne w m
  have hmem : lexMaxVertex b K w ∈ lexFace b K w m := by
    unfold lexMaxVertex
    rw [dite_eq_left hne_m]
    exact hne_m.choose_spec
  ext x
  exact ⟨fun hx ↦ lexFace_subsingleton b K w hx hmem, fun hx ↦ hx ▸ hmem⟩

/-- `lexMaxVertex b K w` lies in `exposedFace K w`. -/
theorem lexMaxVertex_mem_exposedFace {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {K : Set F} (hK : IsPolytope K) (hne : K.Nonempty) (w : F) :
    lexMaxVertex b K w ∈ exposedFace K w := by
  have hmem : lexMaxVertex b K w ∈ lexFace b K w m := by
    rw [lexFace_eq_singleton b hK hne w]
    exact Set.mem_singleton _
  exact lexFace_antitone b K w (Nat.zero_le m) hmem

/-- `lexMaxVertex b K w` is an extreme point (vertex) of `K`. -/
theorem lexMaxVertex_mem_extremePoints {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {K : Set F} (hK : IsPolytope K) (hne : K.Nonempty) (w : F) :
    lexMaxVertex b K w ∈ K.extremePoints ℝ := by
  have hface := isPolytopeFace_lexFace b hK w m
  rw [lexFace_eq_singleton b hK hne w] at hface
  exact ⟨hface.subset rfl, fun x₁ hx₁ x₂ hx₂ hx ↦ hface.isExtreme.2 hx₁ hx₂ rfl hx⟩

/-- Explicit moment-curve perturbation `w_p(ε) = w + ∑_{j=0}^{m-1} ε^(j+1) • b j`
implementing infinitesimal symbolic perturbation of `w` (`main.tex:858–863`). -/
noncomputable def perturbedDir {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F) (w : F) (ε : ℝ) : F :=
  w + ∑ j : Fin m, ε ^ (j.val + 1) • b j

omit [FiniteDimensional ℝ F] in
private lemma inner_perturbedDir {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    (w : F) (ε : ℝ) (z : F) :
    ⟪perturbedDir b w ε, z⟫ =
      ⟪w, z⟫ + ∑ j : Fin m, ε ^ (j.val + 1) * ⟪b j, z⟫ := by
  simp only [perturbedDir, inner_add_left, sum_inner, inner_smul_left, RCLike.conj_to_real]

private lemma exists_eps_pos_for_vertex {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {K : Set F} (hK : IsPolytope K) (hne : K.Nonempty) (w : F)
    {u : F} (huK : u ∈ K) (huv : u ≠ lexMaxVertex b K w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < ⟪perturbedDir b w ε, lexMaxVertex b K w - u⟫ := by
  classical
  set v := lexMaxVertex b K w
  have hvexp : v ∈ exposedFace K w := lexMaxVertex_mem_exposedFace b hK hne w
  have hvw_ge : 0 ≤ ⟪w, v - u⟫ := by
    rw [inner_sub_right]
    linarith [hvexp.2 u huK]
  set M : ℝ := ∑ j : Fin m, |⟪b j, v - u⟫|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases hvw_ge.lt_or_eq with hpos | heq0
  · refine ⟨min 1 (⟪w, v - u⟫ / (2 * (M + 1))),
      lt_min one_pos (div_pos hpos (by positivity)), fun ε hε0 hε ↦ ?_⟩
    have hε1 : ε ≤ 1 := (hε.trans_le (min_le_left _ _)).le
    have hεM : ε * M ≤ ⟪w, v - u⟫ / 2 := by
      have h1 : ε < ⟪w, v - u⟫ / (2 * (M + 1)) := hε.trans_le (min_le_right _ _)
      have hden : 0 < 2 * (M + 1) := by positivity
      have h2 : ε * (2 * (M + 1)) < ⟪w, v - u⟫ := (lt_div_iff₀ hden).1 h1
      nlinarith
    have htail : |∑ j : Fin m, ε ^ (j.val + 1) * ⟪b j, v - u⟫| ≤ ε * M := by
      calc |∑ j : Fin m, ε ^ (j.val + 1) * ⟪b j, v - u⟫|
          ≤ ∑ j : Fin m, |ε ^ (j.val + 1) * ⟪b j, v - u⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, ε * |⟪b j, v - u⟫| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hε0.le _)]
            have hpow : ε ^ (j.val + 1) ≤ ε ^ 1 :=
              pow_le_pow_of_le_one hε0.le hε1 (Nat.succ_le_succ (Nat.zero_le _))
            rw [pow_one] at hpow
            exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
        _ = ε * M := by rw [← Finset.mul_sum]
    rw [inner_perturbedDir]
    linarith [neg_abs_le (∑ j : Fin m, ε ^ (j.val + 1) * ⟪b j, v - u⟫)]
  · have hu0 : u ∈ lexFace b K w 0 := by
      refine ⟨huK, fun y hy ↦ ?_⟩
      rw [inner_sub_right] at heq0
      linarith [hvexp.2 y hy]
    have hum : u ∉ lexFace b K w m := by
      rw [lexFace_eq_singleton b hK hne w]
      exact huv
    have hex : ∃ k : ℕ, u ∉ lexFace b K w k := ⟨m, hum⟩
    set k₁ := Nat.find hex
    have hk₁_not : u ∉ lexFace b K w k₁ := Nat.find_spec hex
    have hk₁_pos : 0 < k₁ := by
      by_contra h0
      have : k₁ = 0 := by omega
      exact hk₁_not (this ▸ hu0)
    set k := k₁ - 1
    have hk_succ : k + 1 = k₁ := Nat.sub_add_cancel hk₁_pos
    have huk : u ∈ lexFace b K w k := of_not_not (Nat.find_min hex (by omega))
    have hkm : k < m := by
      by_contra hge
      have : k₁ ≤ m := Nat.find_min' hex hum
      omega
    have hvk1 : v ∈ lexFace b K w (k + 1) := by
      have hv_m : v ∈ lexFace b K w m := by
        rw [lexFace_eq_singleton b hK hne w]
        exact Set.mem_singleton _
      exact lexFace_antitone b K w hkm hv_m
    have hvk : v ∈ lexFace b K w k := lexFace_antitone b K w (Nat.le_succ k) hvk1
    have hlt_k : ⟪b ⟨k, hkm⟩, u⟫ < ⟪b ⟨k, hkm⟩, v⟫ := by
      simp only [lexFace, dite_eq_left hkm] at hvk1
      have hle : ⟪b ⟨k, hkm⟩, u⟫ ≤ ⟪b ⟨k, hkm⟩, v⟫ := hvk1.2 u huk
      refine hle.lt_of_ne fun heq ↦ hk₁_not ?_
      rw [← hk_succ]
      simp only [lexFace, dite_eq_left hkm]
      exact ⟨huk, fun y hy ↦ heq ▸ hvk1.2 y hy⟩
    set δ : ℝ := ⟪b ⟨k, hkm⟩, v - u⟫
    have hδ : 0 < δ := by
      change 0 < ⟪b ⟨k, hkm⟩, v - u⟫
      rw [inner_sub_right]
      linarith
    refine ⟨min 1 (δ / (2 * (M + 1))), lt_min one_pos (div_pos hδ (by positivity)),
      fun ε hε0 hε ↦ ?_⟩
    have hε1 : ε ≤ 1 := (hε.trans_le (min_le_left _ _)).le
    have hεM : ε * M ≤ δ / 2 := by
      have h1 : ε < δ / (2 * (M + 1)) := hε.trans_le (min_le_right _ _)
      have hden : 0 < 2 * (M + 1) := by positivity
      have h2 : ε * (2 * (M + 1)) < δ := (lt_div_iff₀ hden).1 h1
      nlinarith
    have hzero_lt : ∀ j : Fin m, j.val < k → ⟪b j, v - u⟫ = 0 := fun j hj ↦ by
      rw [inner_sub_right, lexFace_inner_eq b K w hvk huk hj, sub_self]
    have hsplit : ∑ j : Fin m, ε ^ (j.val + 1) * ⟪b j, v - u⟫ =
        ε ^ (k + 1) * (δ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val),
          ε ^ (j.val - k) * ⟪b j, v - u⟫) := by
      rw [mul_add, Finset.mul_sum]
      have hmain : ∀ j : Fin m, j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val) →
          ε ^ (k + 1) * (ε ^ (j.val - k) * ⟪b j, v - u⟫) =
            ε ^ (j.val + 1) * ⟪b j, v - u⟫ := fun j hj ↦ by
        have hkj : k < j.val := (Finset.mem_filter.1 hj).2
        rw [← mul_assoc, ← pow_add, show k + 1 + (j.val - k) = j.val + 1 by omega]
      rw [Finset.sum_congr rfl hmain]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hkm⟩ : Fin m))]
      congr 1
      refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.2
        ⟨fun h ↦ by simp [h] at hj, Finset.mem_univ j⟩) fun j hj hnot ↦ ?_).symm
      have hne : j ≠ ⟨k, hkm⟩ := Finset.ne_of_mem_erase hj
      have hlt : j.val < k := by
        have : ¬ k < j.val := fun h ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
        have : j.val ≠ k := fun h ↦ hne (Fin.ext h)
        omega
      rw [hzero_lt j hlt, mul_zero]
    have htail : |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val),
        ε ^ (j.val - k) * ⟪b j, v - u⟫| ≤ ε * M := by
      calc |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val),
            ε ^ (j.val - k) * ⟪b j, v - u⟫|
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val),
            |ε ^ (j.val - k) * ⟪b j, v - u⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val),
            ε * |⟪b j, v - u⟫| := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hkj : k < j.val := (Finset.mem_filter.1 hj).2
            rw [abs_mul, abs_of_nonneg (pow_nonneg hε0.le _)]
            have hpow : ε ^ (j.val - k) ≤ ε ^ 1 :=
              pow_le_pow_of_le_one hε0.le hε1 (by omega)
            rw [pow_one] at hpow
            exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
        _ ≤ ∑ j : Fin m, ε * |⟪b j, v - u⟫| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
        _ = ε * M := by rw [← Finset.mul_sum]
    rw [inner_perturbedDir, ← heq0, zero_add, hsplit]
    have hfactor : 0 < δ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val),
        ε ^ (j.val - k) * ⟪b j, v - u⟫ := by
      linarith [neg_abs_le (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val),
        ε ^ (j.val - k) * ⟪b j, v - u⟫)]
    exact mul_pos (pow_pos hε0 _) hfactor

/-- **Infinitesimal Symbolic Perturbation Theorem**: for any nonempty polytope `K`, orthonormal
basis `b`, and direction `w`, there exists `ε₀ > 0` such that for all `0 < ε < ε₀`, the
perturbed direction `w_p(ε) = w + ∑ ε^(j+1) • b j` uniquely maximizes at the vertex
`lexMaxVertex b K w` (`main.tex:858–875`). -/
theorem exists_perturbedDir_exposedFace_eq_singleton {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ F) {K : Set F} (hK : IsPolytope K) (hne : K.Nonempty)
    (w : F) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      exposedFace K (perturbedDir b w ε) = {lexMaxVertex b K w} := by
  classical
  set v := lexMaxVertex b K w
  have hvK : v ∈ K := (lexMaxVertex_mem_exposedFace b hK hne w).1
  set V : Finset F := hK.finite_extremePoints.toFinset
  set V' : Finset F := V.erase v
  have hchoose : ∀ u : V', ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < ⟪perturbedDir b w ε, v - u.1⟫ := fun u ↦
    exists_eps_pos_for_vertex b hK hne w
      ((hK.finite_extremePoints.mem_toFinset.1 (Finset.mem_of_mem_erase u.2)).1)
      (Finset.ne_of_mem_erase u.2)
  choose εf hεf_pos hεf_spec using hchoose
  let ε₀ : ℝ := if h : V'.Nonempty then
    Finset.inf' (Finset.univ : Finset V') (by
      obtain ⟨u, hu⟩ := h; exact ⟨⟨u, hu⟩, Finset.mem_univ _⟩) εf
    else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    split_ifs with h
    · exact (Finset.lt_inf'_iff _).2 fun u _ ↦ hεf_pos u
    · exact one_pos
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hε ↦ ?_⟩
  have hstrict_vert : ∀ u ∈ V, u ≠ v → 0 < ⟪perturbedDir b w ε, v - u⟫ := fun u hu hne_uv ↦ by
    have huV' : u ∈ V' := Finset.mem_erase.2 ⟨hne_uv, hu⟩
    have hV'ne : V'.Nonempty := ⟨u, huV'⟩
    have hle : ε₀ ≤ εf ⟨u, huV'⟩ := by
      dsimp only [ε₀]
      rw [dite_eq_left hV'ne]
      exact Finset.inf'_le εf (Finset.mem_univ ⟨u, huV'⟩)
    exact hεf_spec ⟨u, huV'⟩ ε hε0 (hε.trans_le hle)
  have hstrict_all : ∀ y ∈ K, y ≠ v → ⟪perturbedDir b w ε, y⟫ < ⟪perturbedDir b w ε, v⟫ := by
    intro y hyK hyv
    have hyhull : y ∈ convexHull ℝ (V : Set F) := by
      rwa [hK.finite_extremePoints.coe_toFinset, ← hK.eq_convexHull_extremePoints]
    obtain ⟨c, hc0, hc1, rfl⟩ := Finset.mem_convexHull'.1 hyhull
    have hdiff : ⟪perturbedDir b w ε, v - ∑ u ∈ V, c u • u⟫ =
        ∑ u ∈ V, c u * ⟪perturbedDir b w ε, v - u⟫ := by
      rw [show v - ∑ u ∈ V, c u • u = ∑ u ∈ V, c u • (v - u) by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1, one_smul]]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [inner_smul_right]
    have hnonneg : ∀ u ∈ V, 0 ≤ c u * ⟪perturbedDir b w ε, v - u⟫ := fun u hu ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · exact mul_nonneg (hc0 u hu) (hstrict_vert u hu huv).le
    have hpos_term : ∃ u ∈ V, u ≠ v ∧ 0 < c u := by
      by_contra hnone
      push Not at hnone
      have hcz : ∀ u ∈ V, u ≠ v → c u = 0 := fun u hu huv ↦ le_antisymm (hnone u hu huv) (hc0 u hu)
      have hvV : v ∈ V :=
        hK.finite_extremePoints.mem_toFinset.2 (lexMaxVertex_mem_extremePoints b hK hne w)
      have hcv : c v = 1 := by
        rw [← hc1, ← Finset.add_sum_erase _ _ hvV]
        have h0 : ∑ u ∈ V.erase v, c u = 0 :=
          Finset.sum_eq_zero fun u hu ↦
            hcz u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
        linarith
      have hsum_eq : ∑ u ∈ V, c u • u = v := by
        rw [← Finset.add_sum_erase _ _ hvV, hcv, one_smul]
        have h0 : ∑ u ∈ V.erase v, c u • u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            rw [hcz u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu), zero_smul]
        rw [h0, add_zero]
      exact hyv hsum_eq
    obtain ⟨u₀, hu₀V, hu₀ne, hcu₀⟩ := hpos_term
    have hsum_pos : 0 < ∑ u ∈ V, c u * ⟪perturbedDir b w ε, v - u⟫ :=
      lt_of_lt_of_le (mul_pos hcu₀ (hstrict_vert u₀ hu₀V hu₀ne))
        (Finset.single_le_sum hnonneg hu₀V)
    rw [← hdiff, inner_sub_right] at hsum_pos
    linarith
  ext x
  simp only [mem_singleton_iff, exposedFace, mem_ofPred_eq]
  constructor
  · rintro ⟨hxK, hxmax⟩
    by_contra hne_xv
    linarith [hxmax v hvK, hstrict_all x hxK hne_xv]
  · rintro rfl
    refine ⟨hvK, fun y hyK ↦ ?_⟩
    by_cases hyv : y = v
    · rw [hyv]
    · exact (hstrict_all y hyK hyv).le

/-- **Lemma 2 (`Lpointonboundary`, `main.tex:884–914`)**: Let `P` be a nonempty polytope and a
Minkowski summand of `P + X` (as `N(ℛ)` is a Minkowski summand of `Σ(𝒜)`), let `π : E →L[ℝ] F`
be a continuous linear projection, and let `K = π(P)`. For any direction `w ∈ F` and sufficiently
small perturbation `w_p(ε)` (`0 < ε < ε₀`), every `ρ ∈ P` coming from a `π†(w_p(ε))`-extremal
point `ρ + x` of `P + X` projects to the vertex `v = lexMaxVertex b K w ∈ K.extremePoints ℝ`
maximizing `w` on `K` (and lying on `∂K` whenever `w ≠ 0`). Furthermore, every `ρ' ∈ P` coming
from any `π†(w)`-extremal point `ρ' + x'` of `P + X` projects into the same exposed face
`exposedFace K w` (lying on `∂K` whenever `w ≠ 0`). -/
theorem lemma_Lpointonboundary {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {P X : Set E} (hP : IsPolytope P) (hPne : P.Nonempty)
    (π : E →L[ℝ] F) (w : F) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ ρ ∈ P, ∀ x ∈ X, ρ + x ∈ exposedFace (P + X) (π.adjoint (perturbedDir b w ε)) →
          π ρ = lexMaxVertex b (π '' P) w ∧
          π ρ ∈ (π '' P).extremePoints ℝ ∧
          π ρ ∈ exposedFace (π '' P) w ∧
          (w ≠ 0 → π ρ ∈ frontier (π '' P))) ∧
      (∀ ρ' ∈ P, ∀ x' ∈ X, ρ' + x' ∈ exposedFace (P + X) (π.adjoint w) →
        π ρ' ∈ exposedFace (π '' P) w ∧ (w ≠ 0 → π ρ' ∈ frontier (π '' P))) := by
  have hK : IsPolytope (π '' P) := isPolytope_image_clm hP π
  have hKne : (π '' P).Nonempty := hPne.image π
  obtain ⟨ε₀, hε₀, hpert⟩ := exists_perturbedDir_exposedFace_eq_singleton b hK hKne w
  refine ⟨ε₀, hε₀, ?_, ?_⟩
  · intro ε hε0 hε ρ hρ x hx hsum
    have hρface : ρ ∈ exposedFace P (π.adjoint (perturbedDir b w ε)) :=
      (mem_exposedFace_of_add_mem_exposedFace hρ hx hsum).1
    have hπρ : π ρ ∈ exposedFace (π '' P) (perturbedDir b w ε) :=
      mem_exposedFace_image_of_mem_exposedFace hρface
    rw [hpert ε hε0 hε, mem_singleton_iff] at hπρ
    have hexp : π ρ ∈ exposedFace (π '' P) w :=
      hπρ ▸ lexMaxVertex_mem_exposedFace b hK hKne w
    exact ⟨hπρ, hπρ ▸ lexMaxVertex_mem_extremePoints b hK hKne w, hexp,
      fun hw ↦ exposedFace_subset_frontier hw hexp⟩
  · intro ρ' hρ' x' hx' hsum'
    have hρ'face : ρ' ∈ exposedFace P (π.adjoint w) :=
      (mem_exposedFace_of_add_mem_exposedFace hρ' hx' hsum').1
    have hexp' : π ρ' ∈ exposedFace (π '' P) w :=
      mem_exposedFace_image_of_mem_exposedFace hρ'face
    exact ⟨hexp', fun hw ↦ exposedFace_subset_frontier hw hexp'⟩

/-- Specification of a **vertex optimization oracle** `vtx : F → F` for a polytope `K ⊂ F`
(`main.tex:840–843, 1149–1164`): for every direction `w`, `vtx w` is a vertex (extreme point)
of `K` maximizing `⟪w, ·⟫` over `K`. -/
def IsVertexOracle (K : Set F) (vtx : F → F) : Prop :=
  ∀ w : F, vtx w ∈ K.extremePoints ℝ ∧ ∀ x ∈ K, ⟪w, x⟫ ≤ ⟪w, vtx w⟫

omit [FiniteDimensional ℝ F] in
/-- Every `vtx w` is an extreme point (vertex) of `K`. -/
theorem IsVertexOracle.mem_extremePoints {K : Set F} {vtx : F → F} (h : IsVertexOracle K vtx)
    (w : F) : vtx w ∈ K.extremePoints ℝ :=
  (h w).1

omit [FiniteDimensional ℝ F] in
/-- Every `vtx w` maximizes `⟪w, ·⟫` over `K`. -/
theorem IsVertexOracle.le {K : Set F} {vtx : F → F} (h : IsVertexOracle K vtx)
    (w : F) {x : F} (hx : x ∈ K) : ⟪w, x⟫ ≤ ⟪w, vtx w⟫ :=
  (h w).2 x hx

omit [FiniteDimensional ℝ F] in
/-- Every `vtx w` lies in `exposedFace K w`. -/
theorem IsVertexOracle.mem_exposedFace {K : Set F} {vtx : F → F} (h : IsVertexOracle K vtx)
    (w : F) : vtx w ∈ exposedFace K w :=
  ⟨(h w).1.1, (h w).2⟩

omit [FiniteDimensional ℝ F] in
/-- Every `vtx w` lies in `K`. -/
theorem IsVertexOracle.mem {K : Set F} {vtx : F → F} (h : IsVertexOracle K vtx) (w : F) :
    vtx w ∈ K :=
  (h w).1.1

omit [FiniteDimensional ℝ F] in
/-- For every nonzero direction `w ≠ 0`, `vtx w` lies on `frontier K`. -/
theorem IsVertexOracle.mem_frontier {K : Set F} {vtx : F → F} (h : IsVertexOracle K vtx)
    {w : F} (hw : w ≠ 0) : vtx w ∈ frontier K :=
  exposedFace_subset_frontier hw (h.mem_exposedFace w)

/-- Every nonempty polytope `K` admits a concrete vertex oracle realized by symbolic perturbation
(`lexMaxVertex b K`). -/
theorem isVertexOracle_lexMaxVertex {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ F)
    {K : Set F} (hK : IsPolytope K) (hne : K.Nonempty) :
    IsVertexOracle K (lexMaxVertex b K) :=
  fun w ↦ ⟨lexMaxVertex_mem_extremePoints b hK hne w,
    (lexMaxVertex_mem_exposedFace b hK hne w).2⟩

end SymbolicPerturbation

end Papers.arxiv_1108_5985
