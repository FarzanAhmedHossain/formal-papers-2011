module

public import Papers.arxiv_1111_3511.FacetGluing
public import Papers.arxiv_1111_3511.FiniteQuotientMetric

import Mathlib.GroupTheory.Perm.Fin

/-!
# Spherical Cone-Manifold, Reversal Involution, and the `n = 3` Case

This module constructs the `(n - 1)`-dimensional spherical cone-manifold `ConeManifold` and its
isometric angle-reversal involution for Section 7 (`Spherical cone-manifolds`) of François
Fillastre, *Polygons of the Lorentzian plane and spherical simplexes* (`arXiv:1111.3511v2`),
under standard Lean axioms, together with a formal verification of the `n = 3` discrepancy and the
separate spherical-double construction `SphereTriangleDouble`:

1. **Spherical cone-manifold `ConeManifold` (`3 ≤ n`)**: each cyclic coset representative
   `τ : TilePerm n` carries the compact geodesic spherical orthoscheme `ConeTile φ hφ τ`, glued
   isometrically along its closed facets `coneTileFacet φ hφ τ i` via the involutive facet-gluing
   map `tileFacetGlueMap`. Using `glueMetricSpace`, `ConeManifold hn φ hφ` is equipped with an
   intrinsic quotient `MetricSpace` structure, `CompactSpace`, and `Nontrivial`.
2. **Isometric reversal involution**: reversing the cyclic order of the angles induces an
   involutive, non-trivial isometry
   `coneManifoldReversal hn φ hφ : ConeManifold hn φ hφ ≃ᵢ ConeManifold hn φ hφ`.
3. **The `n = 3` discrepancy and `SphereTriangleDouble`**: for `n = 3`, all six vertices of the
   two spherical triangles in `ConeManifold` collapse to a single vertex
   (`coneManifold_fin_three_vertex_unique`) whose total cone angle lies strictly in `(2π, 3π)`
   (`coneManifold_fin_three_vertex_angle_gt_two_pi`), yielding a 1-vertex torus rather than a
   3-vertex sphere. Gluing two copies of the single triangle along corresponding edges via the
   identity (`SphereTriangleDouble`) yields the intended compact spherical cone-metric with three
   pairwise distinct vertices (`sphereTriangleDouble_vertex_injective`) and cone angles strictly in
   `(0, π)` (`sphereTriangleDouble_coneAngle_mem_Ioo`).

## Main declarations

- `ConeTile`, `coneTileFacet`, `tileGlueTarget`, `tileGlueFacetIdx`, `tileFacetGlueMap`,
  `coneGlueStep`, `ConeManifold`, `ConeManifold.mk`, `coneTileVertex`.
- `tileRevTarget`, `tileRevMap`, `coneManifoldReversal`, `coneManifoldReversal_involutive`,
  `coneManifoldReversal_ne_id`.
- `coneManifold_fin_three_vertex_unique`, `coneManifold_fin_three_vertex_angle_mem_Ioo`,
  `coneManifold_fin_three_vertex_angle_gt_two_pi`.
- `TriangleTile`, `triangleFacet`, `triangleVertex`, `triangleDoubleStep`,
  `SphereTriangleDouble`, `SphereTriangleDouble.mk`, `sphereTriangleDouble_vertex_injective`,
  `sphereTriangleDouble_coneAngle_mem_Ioo`.

## Source correspondence

- `polymink3b.tex` (`arXiv:1111.3511v2`), Section 7 (`Spherical
  cone-manifolds`, lines 642–655 and 685–686).

## Formalization notes

- For `n = 3` (`polymink3b.tex`, lines 653–655), the cyclic-swap gluing `ConeManifold` collapses
  all six triangle vertices into a single vertex with total angle in `(2π, 3π)` rather than three
  distinct vertices with cone angles `< π`. Both the refutation on `ConeManifold` and the separate
  identity-doubling construction `SphereTriangleDouble` are formalized below.
-/

public section

namespace Papers.arxiv_1111_3511

noncomputable section

/-! ### 1. Auxiliary permutation and edge-length lemmas -/

section Helpers

private lemma comp_mul_eq {n : ℕ} (φ : Fin n → ℝ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (φ ∘ ⇑σ₁) ∘ ⇑σ₂ = φ ∘ ⇑(σ₁ * σ₂) := funext fun _ ↦ rfl

private lemma formalEdgeLength_injective {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    {h₁ h₂ : Fin n → ℝ} (heq : ∀ i, formalEdgeLength φ i h₁ = formalEdgeLength φ i h₂) :
    h₁ = h₂ := by
  have hsub : ∀ i, formalEdgeLength φ i (h₁ - h₂) = 0 := fun i ↦ by
    rw [formalEdgeLength_sub, heq i, sub_self]
  exact sub_eq_zero.mp ((coarea_eq_zero_iff hφ).mp (by rw [coarea_eq_half_sum]; simp [hsub]))

private lemma val_finRotate_pow_aux {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    (((finRotate n) ^ k) x : ℕ) = ((x : ℕ) + k) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
    split_ifs with hlast
    · have hk : ((finRotate m.succ ^ k) x : ℕ) = m := congr_arg Fin.val hlast
      have hmod : (m + 1 % m.succ) % m.succ = (m + 1) % m.succ := by
        rw [Nat.add_mod m 1 m.succ, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
      rw [show (x : ℕ) + (k + 1) = (x : ℕ) + k + 1 by omega,
        Nat.add_mod ((x : ℕ) + k) 1 m.succ, ← ih, hk, hmod,
        show m + 1 = m.succ by rfl, Nat.mod_self]
    · have hk_lt : ((finRotate m.succ ^ k) x : ℕ) < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ((finRotate m.succ ^ k) x).isLt)
          fun h ↦ hlast (Fin.ext h)
      rw [show (x : ℕ) + (k + 1) = (x : ℕ) + k + 1 by omega,
        Nat.add_mod ((x : ℕ) + k) 1 m.succ, ← ih,
        Nat.mod_eq_of_lt (by omega : 1 < m.succ), Nat.mod_eq_of_lt (by omega)]

private lemma exists_collapseIndex_of_ne_aux {n : ℕ} (hn : 3 ≤ n) {i k : Fin n} (hk : k ≠ i) :
    ∃ j : Fin (n - 1), collapseIndex hn i j = k := by
  have : NeZero n := ⟨by omega⟩
  set q := ((finRotate n) ^ ((i : ℕ) + 1)).symm k
  have hq_lt : (q : ℕ) < n - 1 := by
    by_contra hge
    have hq_eq : q = ⟨n - 1, by omega⟩ := Fin.ext (by have := q.isLt; dsimp only; omega)
    have hki : k = i := by
      have h1 : ((finRotate n) ^ ((i : ℕ) + 1)) q = k := Equiv.apply_symm_apply _ k
      rw [hq_eq] at h1; rw [← h1]
      apply Fin.ext; rw [val_finRotate_pow_aux]; dsimp only
      rw [show n - 1 + ((i : ℕ) + 1) = (i : ℕ) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    exact hk hki
  exact ⟨⟨q.1, hq_lt⟩, by rw [collapseIndex_def]; exact Equiv.apply_symm_apply _ k⟩

private lemma finRotate_zpow_cyclicPrev_aux {n : ℕ} (k : ℤ) (i : Fin n) :
    ((finRotate n) ^ k) (cyclicPrev i) = cyclicPrev (((finRotate n) ^ k) i) := by
  have hc : Commute (finRotate n) ((finRotate n) ^ k) :=
    Commute.zpow_right (Commute.refl (finRotate n)) k
  symm
  rw [cyclicPrev_eq_iff_eq_cyclicNext, cyclicNext_def, ← Equiv.Perm.mul_apply, hc.eq,
    Equiv.Perm.mul_apply, ← cyclicNext_def, cyclicNext_cyclicPrev]

private lemma swapPrev_mul_finRotate_pow {n : ℕ} (i : Fin n) (k : ℕ) :
    swapPrev i * (finRotate n) ^ k =
      (finRotate n) ^ k * swapPrev (((finRotate n) ^ k).symm i) := by
  have hp : ((finRotate n) ^ k).symm (cyclicPrev i) =
      cyclicPrev (((finRotate n) ^ k).symm i) := by
    have h := finRotate_zpow_cyclicPrev_aux (-(k : ℤ)) i
    rwa [zpow_neg, zpow_natCast, Equiv.Perm.inv_def] at h
  refine Equiv.Perm.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply, swapPrev_def]
  rw [← hp]
  by_cases h1 : ((finRotate n) ^ k) x = cyclicPrev i
  · have hx : x = ((finRotate n) ^ k).symm (cyclicPrev i) := (Equiv.eq_symm_apply _).mpr h1
    rw [h1, hx, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  · by_cases h2 : ((finRotate n) ^ k) x = i
    · have hx : x = ((finRotate n) ^ k).symm i := (Equiv.eq_symm_apply _).mpr h2
      rw [h2, hx, Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.apply_symm_apply]
    · have hx1 : x ≠ ((finRotate n) ^ k).symm (cyclicPrev i) := fun h ↦
        h1 ((Equiv.eq_symm_apply _).mp h)
      have hx2 : x ≠ ((finRotate n) ^ k).symm i := fun h ↦ h2 ((Equiv.eq_symm_apply _).mp h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

private lemma revPerm_mul_finRotate_zpow {n : ℕ} (k : ℤ) :
    revPerm n * (finRotate n) ^ k = (finRotate n) ^ (-k) * revPerm n := by
  have h1 : revPerm n * finRotate n = (finRotate n)⁻¹ * revPerm n :=
    Equiv.Perm.ext fun x ↦ by
      simp only [Equiv.Perm.mul_apply, revPerm_apply, Equiv.Perm.inv_def]
      simpa only [cyclicNext_def, cyclicPrev_def] using rev_cyclicNext x
  have hpow : revPerm n * (finRotate n) ^ k * (revPerm n)⁻¹ = (finRotate n) ^ (-k) := by
    rw [← conj_zpow, show revPerm n * finRotate n * (revPerm n)⁻¹ = (finRotate n)⁻¹ by
      rw [h1, mul_assoc, mul_inv_cancel, mul_one], inv_zpow, zpow_neg]
  calc revPerm n * (finRotate n) ^ k
      = (revPerm n * (finRotate n) ^ k * (revPerm n)⁻¹) * revPerm n := by group
    _ = (finRotate n) ^ (-k) * revPerm n := by rw [hpow]

private lemma revAnglePerm_mul_finRotate_zpow {n : ℕ} (k : ℤ) :
    revAnglePerm n * (finRotate n) ^ k = (finRotate n) ^ (-k) * revAnglePerm n := by
  have hdef : revAnglePerm n = (finRotate n)⁻¹ * revPerm n :=
    Equiv.Perm.ext fun x ↦ by
      simp only [revAnglePerm_apply, Equiv.Perm.mul_apply, revPerm_apply, cyclicPrev_def,
        Equiv.Perm.inv_def]
  rw [hdef, mul_assoc, revPerm_mul_finRotate_zpow, ← mul_assoc,
    ((Commute.zpow_right (Commute.refl (finRotate n)) (-k)).inv_left).eq, mul_assoc]

private lemma revAnglePerm_mul_swapPrev {n : ℕ} (i : Fin n) :
    revAnglePerm n * swapPrev (Fin.rev i) = swapPrev i * revAnglePerm n := by
  have ha : revAnglePerm n (Fin.rev i) = cyclicPrev i := by rw [revAnglePerm_apply, Fin.rev_rev]
  have hb : revAnglePerm n (cyclicPrev (Fin.rev i)) = i := by
    rw [revAnglePerm_apply, rev_cyclicPrev, Fin.rev_rev, cyclicPrev_cyclicNext]
  refine Equiv.Perm.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply, swapPrev_def]
  by_cases h1 : x = cyclicPrev (Fin.rev i)
  · subst h1; simp [ha, hb]
  · by_cases h2 : x = Fin.rev i
    · subst h2; simp [ha, hb]
    · have h1' : revAnglePerm n x ≠ i := fun h ↦
        h1 (by have := congrArg (revAnglePerm n) h; simpa [revAnglePerm_involutive, hb] using this)
      have h2' : revAnglePerm n x ≠ cyclicPrev i := fun h ↦
        h2 (by have := congrArg (revAnglePerm n) h; simpa [revAnglePerm_involutive, ha] using this)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h2' h1']

end Helpers

/-! ### 2. `ConeTile`, facet-gluing map, and involution -/

section ConeTile

/-- Geodesic closed spherical orthoscheme tile associated to a cyclic coset representative
`τ : TilePerm n`, equipped with the geodesic `MetricSpace` inherited from `SphericalUnit`. -/
abbrev ConeTile {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (τ : TilePerm n) : Type :=
  {x : SphericalUnit (CoareaSpace (φ ∘ τ.1) (fun i ↦ hφ (τ.1 i))) //
    x.toSphere ∈ closedOrthoscheme (φ ∘ τ.1) (fun i ↦ hφ (τ.1 i))}

/-- Every orthoscheme tile `ConeTile φ hφ τ` is compact. -/
instance instCompactSpaceConeTile {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (τ : TilePerm n) : CompactSpace (ConeTile φ hφ τ) := by
  have heq : {x : SphericalUnit (CoareaSpace (φ ∘ τ.1) (fun i ↦ hφ (τ.1 i))) |
      x.toSphere ∈ closedOrthoscheme (φ ∘ τ.1) (fun i ↦ hφ (τ.1 i))} =
      SphericalUnit.homeomorphSphere _ ⁻¹' closedOrthoscheme (φ ∘ τ.1) (fun i ↦ hφ (τ.1 i)) := by
    ext x; simp
  exact isCompact_iff_compactSpace.mp
    (heq ▸ (isClosed_closedOrthoscheme _ _).preimage
      (SphericalUnit.homeomorphSphere _).continuous).isCompact

/-- The `i`-th closed facet of the tile `ConeTile φ hφ τ`. -/
def coneTileFacet {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (τ : TilePerm n)
    (i : Fin n) : Set (ConeTile φ hφ τ) :=
  {x | x.1.toSphere ∈ orthoschemeFacet (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) i}

/-- Definitional unfolding of `coneTileFacet`. -/
theorem coneTileFacet_def {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (τ : TilePerm n)
    (i : Fin n) :
    coneTileFacet φ hφ τ i =
      {x | x.1.toSphere ∈ orthoschemeFacet (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) i} := by rfl

/-- Membership characterization for `coneTileFacet`. -/
@[simp, grind =] theorem mem_coneTileFacet_iff {n : ℕ} [NeZero n] {φ : Fin n → ℝ}
    {hφ : ∀ i, 0 < φ i} {τ : TilePerm n} {i : Fin n} {x : ConeTile φ hφ τ} :
    x ∈ coneTileFacet φ hφ τ i ↔
      x.1.toSphere ∈ orthoschemeFacet (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) i := by rfl

/-- Every facet `coneTileFacet φ hφ τ i` is a closed subset of `ConeTile φ hφ τ`. -/
theorem isClosed_coneTileFacet {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (τ : TilePerm n) (i : Fin n) : IsClosed (coneTileFacet φ hφ τ i) := by
  have heq : coneTileFacet φ hφ τ i =
      ((SphericalUnit.homeomorphSphere _ ∘ Subtype.val) ⁻¹'
        orthoschemeFacet (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) i) := by ext x; simp
  rw [heq]
  exact (isClosed_orthoschemeFacet _ _ i).preimage
    ((SphericalUnit.homeomorphSphere _).continuous.comp continuous_subtype_val)

private lemma sigma_coneTile_ext_of_formalEdgeLength {n : ℕ} [NeZero n] {φ : Fin n → ℝ}
    (hφ : ∀ k, 0 < φ k) {σ τ : TilePerm n} (hστ : σ = τ)
    {u : ConeTile φ hφ σ} {x : ConeTile φ hφ τ}
    (hu : ∀ m, formalEdgeLength (φ ∘ σ.1) m
        (CoareaSpace.toVec (φ ∘ σ.1) (fun k ↦ hφ (σ.1 k)) u.1.toSphere.1) =
      formalEdgeLength (φ ∘ τ.1) m
        (CoareaSpace.toVec (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) x.1.toSphere.1)) :
    (⟨σ, u⟩ : Σ s : TilePerm n, ConeTile φ hφ s) = ⟨τ, x⟩ := by
  subst hστ; congr 1
  apply Subtype.ext; apply SphericalUnit.ext; apply Subtype.ext
  exact (CoareaSpace.toVec (φ ∘ σ.1) (fun k ↦ hφ (σ.1 k))).injective
    (formalEdgeLength_injective (fun k ↦ hφ (σ.1 k)) hu)

/-- Target tile obtained by gluing `τ` across facet `i`. -/
def tileGlueTarget {n : ℕ} [NeZero n] (τ : TilePerm n) (i : Fin n) : TilePerm n :=
  normalizeTile (τ.1 * swapPrev i)

/-- Definitional unfolding of `tileGlueTarget`. -/
theorem tileGlueTarget_def {n : ℕ} [NeZero n] (τ : TilePerm n) (i : Fin n) :
    tileGlueTarget τ i = normalizeTile (τ.1 * swapPrev i) := by rfl

/-- Corresponding facet index on `tileGlueTarget τ i` paired with facet `i` of `τ`. -/
def tileGlueFacetIdx {n : ℕ} [NeZero n] (τ : TilePerm n) (i : Fin n) : Fin n :=
  ((finRotate n) ^ tileShift (τ.1 * swapPrev i)).symm i

/-- Definitional unfolding of `tileGlueFacetIdx`. -/
theorem tileGlueFacetIdx_def {n : ℕ} [NeZero n] (τ : TilePerm n) (i : Fin n) :
    tileGlueFacetIdx τ i = ((finRotate n) ^ tileShift (τ.1 * swapPrev i)).symm i := by rfl

private lemma tileGlueTarget_mul_swapPrev {n : ℕ} [NeZero n] (τ : TilePerm n) (i : Fin n) :
    (tileGlueTarget τ i).1 * swapPrev (tileGlueFacetIdx τ i) =
      τ.1 * (finRotate n) ^ tileShift (τ.1 * swapPrev i) :=
  calc (tileGlueTarget τ i).1 * swapPrev (tileGlueFacetIdx τ i)
      = τ.1 * (swapPrev i * (finRotate n) ^ tileShift (τ.1 * swapPrev i)) *
          swapPrev (((finRotate n) ^ tileShift (τ.1 * swapPrev i)).symm i) := by
        rw [tileGlueTarget_def, normalizeTile_def, tileGlueFacetIdx_def, mul_assoc τ.1]
    _ = τ.1 * (finRotate n) ^ tileShift (τ.1 * swapPrev i) := by
        rw [swapPrev_mul_finRotate_pow, mul_assoc, mul_assoc, swapPrev_sq, mul_one]

/-- Gluing across facet `i` and then back across `tileGlueFacetIdx τ i` returns to tile `τ`. -/
@[simp, grind =] theorem tileGlueTarget_involutive {n : ℕ} [NeZero n] (τ : TilePerm n)
    (i : Fin n) : tileGlueTarget (tileGlueTarget τ i) (tileGlueFacetIdx τ i) = τ := by
  rw [tileGlueTarget_def, tileGlueTarget_mul_swapPrev]
  have h1 : normalizeTile (τ.1 * (finRotate n) ^ tileShift (τ.1 * swapPrev i)) =
      normalizeTile τ.1 := by
    rw [normalizeTile_eq_iff]
    exact ⟨-(tileShift (τ.1 * swapPrev i) : ℤ), by rw [zpow_neg, zpow_natCast]; group⟩
  rw [h1, normalizeTile_of_fix τ.2]

private lemma finRotate_pow_tileShift_comp {n : ℕ} [NeZero n] (τ : TilePerm n) (i : Fin n) :
    (finRotate n) ^ tileShift (τ.1 * swapPrev i) *
      (finRotate n) ^ tileShift ((tileGlueTarget τ i).1 * swapPrev (tileGlueFacetIdx τ i)) = 1 := by
  set k' := tileShift ((tileGlueTarget τ i).1 * swapPrev (tileGlueFacetIdx τ i))
  have hinv := congrArg Subtype.val (tileGlueTarget_involutive τ i)
  rw [tileGlueTarget_def, normalizeTile_def, show tileShift _ = k' from rfl,
    tileGlueTarget_mul_swapPrev, mul_assoc] at hinv
  exact mul_left_cancel (by simpa only [mul_one] using hinv)

/-- The facet-pairing index `(τ, i) ↦ (tileGlueTarget τ i, tileGlueFacetIdx τ i)` is involutive
in the facet index as well. -/
@[simp, grind =] theorem tileGlueFacetIdx_involutive {n : ℕ} [NeZero n] (τ : TilePerm n)
    (i : Fin n) : tileGlueFacetIdx (tileGlueTarget τ i) (tileGlueFacetIdx τ i) = i := by
  have hinv : ((finRotate n) ^
      tileShift ((tileGlueTarget τ i).1 * swapPrev (tileGlueFacetIdx τ i)))⁻¹ =
      (finRotate n) ^ tileShift (τ.1 * swapPrev i) :=
    (eq_inv_of_mul_eq_one_left (finRotate_pow_tileShift_comp τ i)).symm
  conv_lhs => rw [tileGlueFacetIdx_def]
  rw [← Equiv.Perm.inv_def, hinv, tileGlueFacetIdx_def, Equiv.apply_symm_apply]

/-- Isometric facet-gluing map from `coneTileFacet φ hφ τ i` into
`ConeTile φ hφ (tileGlueTarget τ i)`, obtained by composing `facetGlueEquiv` with
`tileRotateEquiv`. -/
def tileFacetGlueMap {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (τ : TilePerm n) (i : Fin n) (x : ConeTile φ hφ τ) (hx : x ∈ coneTileFacet φ hφ τ i) :
    ConeTile φ hφ (tileGlueTarget τ i) :=
  let hτ := fun k ↦ hφ (τ.1 k)
  let σ : Equiv.Perm (Fin n) := τ.1 * swapPrev i
  let y₁ := facetGlueEquiv hn (φ ∘ τ.1) hτ i ⟨x.1.toSphere, hx⟩
  let c := CoareaSpace.congr (fun k ↦ hτ (swapPrev i k)) (fun k ↦ hφ (σ k))
    (comp_mul_eq φ τ.1 (swapPrev i))
  let y₁' := c.sphereEquiv 1 y₁.1
  let y₂ := (tileRotateEquiv φ hφ σ).sphereEquiv 1 y₁'
  have hy₁'_mem : y₁' ∈ closedOrthoscheme (φ ∘ σ) (fun k ↦ hφ (σ k)) := by
    rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff]; intro j
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, CoareaSpace.toVec_congr, ← comp_mul_eq]
    exact (mem_closedSupportCone_iff.mp
      (mem_closedOrthoscheme_iff.mp (orthoschemeFacet_subset_closedOrthoscheme _ _ i y₁.2))) j
  have hy₂_mem : y₂ ∈ closedOrthoscheme (φ ∘ (normalizeTile σ).1)
      (fun k ↦ hφ ((normalizeTile σ).1 k)) := by
    rw [← image_sphereEquiv_tileRotateEquiv_closedOrthoscheme φ hφ σ]
    exact ⟨y₁', hy₁'_mem, rfl⟩
  ⟨⟨y₂⟩, hy₂_mem⟩

/-- Action of `tileFacetGlueMap` on all formal edge lengths: it cyclically shifts them by
`(finRotate n) ^ tileShift (τ.1 * swapPrev i)`. -/
theorem formalEdgeLength_toVec_tileFacetGlueMap {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (τ : TilePerm n) (i : Fin n) (x : ConeTile φ hφ τ)
    (hx : x ∈ coneTileFacet φ hφ τ i) (m : Fin n) :
    formalEdgeLength (φ ∘ (tileGlueTarget τ i).1) m
        (CoareaSpace.toVec (φ ∘ (tileGlueTarget τ i).1)
          (fun k ↦ hφ ((tileGlueTarget τ i).1 k))
          (tileFacetGlueMap hn φ hφ τ i x hx).1.toSphere.1) =
      formalEdgeLength (φ ∘ τ.1) (((finRotate n) ^ tileShift (τ.1 * swapPrev i)) m)
        (CoareaSpace.toVec (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) x.1.toSphere.1) := by
  let hτ := fun k ↦ hφ (τ.1 k)
  let σ : Equiv.Perm (Fin n) := τ.1 * swapPrev i
  let y₁ := facetGlueEquiv hn (φ ∘ τ.1) hτ i ⟨x.1.toSphere, hx⟩
  let c := CoareaSpace.congr (fun k ↦ hτ (swapPrev i k)) (fun k ↦ hφ (σ k))
    (comp_mul_eq φ τ.1 (swapPrev i))
  change formalEdgeLength (φ ∘ (normalizeTile σ).1) m
      (CoareaSpace.toVec (φ ∘ (normalizeTile σ).1) (fun k ↦ hφ ((normalizeTile σ).1 k))
        ((tileRotateEquiv φ hφ σ).sphereEquiv 1 (c.sphereEquiv 1 y₁.1)).1) = _
  rw [LinearIsometryEquiv.coe_sphereEquiv_apply, formalEdgeLength_toVec_tileRotateEquiv,
    LinearIsometryEquiv.coe_sphereEquiv_apply, CoareaSpace.toVec_congr, ← comp_mul_eq]
  set r := ((finRotate n) ^ tileShift σ) m
  by_cases hr : r = i
  · rw [hr]
    exact (formalEdgeLength_toVec_facetGlueEquiv_self hn (φ ∘ τ.1) hτ i ⟨x.1.toSphere, hx⟩).trans
      (mem_orthoschemeFacet_iff.mp hx).2.symm
  · obtain ⟨j, hj⟩ := exists_collapseIndex_of_ne_aux hn hr
    rw [← hj]
    exact formalEdgeLength_toVec_facetGlueEquiv_collapseIndex hn (φ ∘ τ.1) hτ i
      ⟨x.1.toSphere, hx⟩ j

/-- `tileFacetGlueMap` maps `coneTileFacet φ hφ τ i` into
`coneTileFacet φ hφ (tileGlueTarget τ i) (tileGlueFacetIdx τ i)`. -/
theorem tileFacetGlueMap_mem_facet {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (τ : TilePerm n) (i : Fin n) (x : ConeTile φ hφ τ)
    (hx : x ∈ coneTileFacet φ hφ τ i) :
    tileFacetGlueMap hn φ hφ τ i x hx ∈
      coneTileFacet φ hφ (tileGlueTarget τ i) (tileGlueFacetIdx τ i) := by
  rw [mem_coneTileFacet_iff, mem_orthoschemeFacet_iff]
  refine ⟨(tileFacetGlueMap hn φ hφ τ i x hx).2, ?_⟩
  rw [formalEdgeLength_toVec_tileFacetGlueMap hn φ hφ τ i x hx, tileGlueFacetIdx_def,
    Equiv.apply_symm_apply]
  exact (mem_orthoschemeFacet_iff.mp hx).2

/-- `tileFacetGlueMap` preserves the geodesic spherical distance `dist` (`Metric.sphericalDist 1`)
on the `i`-th facet. -/
theorem dist_tileFacetGlueMap {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (τ : TilePerm n) (i : Fin n) (x y : ConeTile φ hφ τ)
    (hx : x ∈ coneTileFacet φ hφ τ i) (hy : y ∈ coneTileFacet φ hφ τ i) :
    dist (tileFacetGlueMap hn φ hφ τ i x hx) (tileFacetGlueMap hn φ hφ τ i y hy) = dist x y := by
  let hτ := fun k ↦ hφ (τ.1 k)
  let σ : Equiv.Perm (Fin n) := τ.1 * swapPrev i
  let c := CoareaSpace.congr (fun k ↦ hτ (swapPrev i k)) (fun k ↦ hφ (σ k))
    (comp_mul_eq φ τ.1 (swapPrev i))
  rw [Subtype.dist_eq, Subtype.dist_eq, SphericalUnit.dist_def, SphericalUnit.dist_def]
  change Metric.sphericalDist 1
      ((tileRotateEquiv φ hφ σ).sphereEquiv 1
        (c.sphereEquiv 1 (facetGlueEquiv hn (φ ∘ τ.1) hτ i ⟨x.1.toSphere, hx⟩).1))
      ((tileRotateEquiv φ hφ σ).sphereEquiv 1
        (c.sphereEquiv 1 (facetGlueEquiv hn (φ ∘ τ.1) hτ i ⟨y.1.toSphere, hy⟩).1)) =
    Metric.sphericalDist 1 x.1.toSphere y.1.toSphere
  rw [Metric.sphericalDist_sphereEquiv, Metric.sphericalDist_sphereEquiv,
    sphericalDist_facetGlueEquiv hn (φ ∘ τ.1) hτ i ⟨x.1.toSphere, hx⟩ ⟨y.1.toSphere, hy⟩]

/-- Applying `tileFacetGlueMap` twice recovers the original point in
`Σ τ : TilePerm n, ConeTile φ hφ τ`. -/
theorem tileFacetGlueMap_involutive {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (τ : TilePerm n) (i : Fin n) (x : ConeTile φ hφ τ)
    (hx : x ∈ coneTileFacet φ hφ τ i) :
    (⟨tileGlueTarget (tileGlueTarget τ i) (tileGlueFacetIdx τ i),
      tileFacetGlueMap hn φ hφ (tileGlueTarget τ i) (tileGlueFacetIdx τ i)
        (tileFacetGlueMap hn φ hφ τ i x hx)
        (tileFacetGlueMap_mem_facet hn φ hφ τ i x hx)⟩ :
      Σ σ : TilePerm n, ConeTile φ hφ σ) = ⟨τ, x⟩ := by
  refine sigma_coneTile_ext_of_formalEdgeLength hφ (tileGlueTarget_involutive τ i) fun m ↦ ?_
  rw [formalEdgeLength_toVec_tileFacetGlueMap, formalEdgeLength_toVec_tileFacetGlueMap,
    ← Equiv.Perm.mul_apply, finRotate_pow_tileShift_comp τ i, Equiv.Perm.one_apply]

/-- The `j`-th vertex of the spherical orthoscheme tile `ConeTile φ hφ τ`. -/
def coneTileVertex {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (τ : TilePerm n)
    (j : Fin n) : ConeTile φ hφ τ :=
  ⟨⟨orthoschemeVertex (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) j⟩,
    orthoschemeVertex_mem_closedOrthoscheme (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) j⟩

/-- Definitional unfolding of `coneTileVertex`. -/
theorem coneTileVertex_def {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (τ : TilePerm n) (j : Fin n) :
    (coneTileVertex φ hφ τ j).1.toSphere =
      orthoschemeVertex (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) j := by rfl

/-- `coneTileVertex φ hφ τ j` lies on facet `i` if and only if `i ≠ j`. -/
theorem coneTileVertex_mem_facet_iff {n : ℕ} [NeZero n] (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (τ : TilePerm n) (i j : Fin n) :
    coneTileVertex φ hφ τ j ∈ coneTileFacet φ hφ τ i ↔ i ≠ j :=
  orthoschemeVertex_mem_orthoschemeFacet_iff (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) i j

end ConeTile

/-! ### 3. `coneGlueStep`, `ConeManifold`, metric, compactness, and nontriviality -/

section ConeManifoldDef

/-- Single facet-gluing step between points of `Σ τ : TilePerm n, ConeTile φ hφ τ`. -/
def coneGlueStep {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (a b : Σ τ : TilePerm n, ConeTile φ hφ τ) : Prop :=
  ∃ (i : Fin n) (ha : a.2 ∈ coneTileFacet φ hφ a.1 i),
    b = ⟨tileGlueTarget a.1 i, tileFacetGlueMap hn φ hφ a.1 i a.2 ha⟩

/-- Definitional unfolding of `coneGlueStep`. -/
theorem coneGlueStep_def {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (a b : Σ τ : TilePerm n, ConeTile φ hφ τ) :
    coneGlueStep hn φ hφ a b ↔
      ∃ (i : Fin n) (ha : a.2 ∈ coneTileFacet φ hφ a.1 i),
        b = ⟨tileGlueTarget a.1 i, tileFacetGlueMap hn φ hφ a.1 i a.2 ha⟩ := by rfl

/-- `coneGlueStep` is symmetric, by involutivity of `tileFacetGlueMap`. -/
theorem coneGlueStep_symm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    ∀ ⦃a b : Σ τ : TilePerm n, ConeTile φ hφ τ⦄,
      coneGlueStep hn φ hφ a b → coneGlueStep hn φ hφ b a := by
  rintro ⟨τ, x⟩ b ⟨i, hx, rfl⟩
  exact ⟨tileGlueFacetIdx τ i, tileFacetGlueMap_mem_facet hn φ hφ τ i x hx,
    (tileFacetGlueMap_involutive hn φ hφ τ i x hx).symm⟩

/-- Every equivalence class of `Relation.EqvGen (coneGlueStep hn φ hφ)` is finite. -/
theorem coneGlueStep_finite_class {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (p : Σ τ : TilePerm n, ConeTile φ hφ τ) :
    {y : Σ τ : TilePerm n, ConeTile φ hφ τ |
      Relation.EqvGen (coneGlueStep hn φ hφ) p y}.Finite := by
  let L : (Σ τ : TilePerm n, ConeTile φ hφ τ) → Fin n → ℝ := fun a m ↦
    formalEdgeLength (φ ∘ a.1.1) m
      (CoareaSpace.toVec (φ ∘ a.1.1) (fun k ↦ hφ (a.1.1 k)) a.2.1.toSphere.1)
  have hperm : ∀ ⦃a b⦄, Relation.EqvGen (coneGlueStep hn φ hφ) a b →
      ∃ π : Equiv.Perm (Fin n), ∀ m, L b m = L a (π m) := by
    intro a b hab
    induction hab with
    | rel u v huv =>
      rcases huv with ⟨i, hu, rfl⟩
      exact ⟨(finRotate n) ^ tileShift (u.1.1 * swapPrev i),
        fun m ↦ formalEdgeLength_toVec_tileFacetGlueMap hn φ hφ u.1 i u.2 hu m⟩
    | refl _ => exact ⟨1, fun _ ↦ rfl⟩
    | symm _ _ _ ih =>
      rcases ih with ⟨π, hπ⟩
      exact ⟨π.symm, fun m ↦ by simpa only [Equiv.apply_symm_apply] using (hπ (π.symm m)).symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨π₁, hπ₁⟩; rcases ih₂ with ⟨π₂, hπ₂⟩
      exact ⟨π₂.trans π₁, fun m ↦ (hπ₂ m).trans (hπ₁ (π₂ m))⟩
  have hsub : {y | Relation.EqvGen (coneGlueStep hn φ hφ) p y} ⊆
      ⋃ (τ : TilePerm n) (π : Equiv.Perm (Fin n)),
        {y | y.1 = τ ∧ ∀ m, L y m = L p (π m)} := by
    intro y hy; obtain ⟨π, hπ⟩ := hperm hy
    exact Set.mem_iUnion.mpr ⟨y.1, Set.mem_iUnion.mpr ⟨π, rfl, hπ⟩⟩
  refine (Set.finite_iUnion fun τ ↦ Set.finite_iUnion fun π ↦ ?_).subset hsub
  refine Set.Subsingleton.finite fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rcases y₁ with ⟨τ₁, x₁⟩; rcases y₂ with ⟨τ₂, x₂⟩
  rcases hy₁ with ⟨rfl, h1⟩; rcases hy₂ with ⟨rfl, h2⟩
  exact sigma_coneTile_ext_of_formalEdgeLength hφ rfl fun m ↦ (h1 m).trans (h2 m).symm

/-- Local isometric facet-gluing property for `coneGlueStep`, discharging the `hstep` hypothesis
of `glueMetricSpace`. -/
theorem coneGlueStep_localIsometry {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (a b : Σ τ : TilePerm n, ConeTile φ hφ τ)
    (h : coneGlueStep hn φ hφ a b) :
    ∃ (i : Fin n) (g : ConeTile φ hφ a.1 → ConeTile φ hφ b.1),
      a.2 ∈ coneTileFacet φ hφ a.1 i ∧ g a.2 = b.2 ∧
      (∀ z ∈ coneTileFacet φ hφ a.1 i, dist (g z) b.2 = dist z a.2) ∧
      (∀ z ∈ coneTileFacet φ hφ a.1 i,
        Relation.EqvGen (coneGlueStep hn φ hφ) ⟨a.1, z⟩ ⟨b.1, g z⟩) := by
  classical
  rcases a with ⟨τ, x⟩; rcases h with ⟨i, hx, rfl⟩
  let g : ConeTile φ hφ τ → ConeTile φ hφ (tileGlueTarget τ i) := fun z ↦
    if hz : z ∈ coneTileFacet φ hφ τ i then tileFacetGlueMap hn φ hφ τ i z hz
    else tileFacetGlueMap hn φ hφ τ i x hx
  refine ⟨i, g, hx, by simp [g], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [g, hz, ↓reduceDIte]
    exact dist_tileFacetGlueMap hn φ hφ τ i z x hz hx
  · simp only [g, hz, ↓reduceDIte]
    exact Relation.EqvGen.rel _ _ ⟨i, hz, rfl⟩

/-- The `(n - 1)`-dimensional spherical cone-manifold `𝒞(φ₁, …, φₙ)` (`3 ≤ n`) obtained by gluing
the `(n - 1)!` spherical orthoscheme tiles `ConeTile φ hφ τ` along their facets via
`coneGlueStep`. -/
@[ext] structure ConeManifold {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) where
  ofQuot ::
  /-- Underlying quotient equivalence class in `Σ τ : TilePerm n, ConeTile φ hφ τ`. -/
  toQuot : Quotient (Relation.EqvGen.setoid (coneGlueStep hn φ hφ))

/-- Canonical quotient map from a tile `ConeTile φ hφ τ` into `ConeManifold hn φ hφ`. -/
def ConeManifold.mk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (τ : TilePerm n) (x : ConeTile φ hφ τ) : ConeManifold hn φ hφ :=
  ⟨Quotient.mk (Relation.EqvGen.setoid (coneGlueStep hn φ hφ)) ⟨τ, x⟩⟩

/-- Definitional unfolding of `ConeManifold.mk`. -/
theorem ConeManifold.mk_def {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (τ : TilePerm n) (x : ConeTile φ hφ τ) :
    (ConeManifold.mk hn φ hφ τ x).toQuot =
      Quotient.mk (Relation.EqvGen.setoid (coneGlueStep hn φ hφ)) ⟨τ, x⟩ := by rfl

/-- Intrinsic quotient `MetricSpace` structure on `ConeManifold hn φ hφ` induced by
`glueMetricSpace`. -/
@[instance_reducible]
instance instMetricSpaceConeManifold {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) : MetricSpace (ConeManifold hn φ hφ) :=
  @MetricSpace.induced (ConeManifold hn φ hφ) _ ConeManifold.toQuot
    (fun _ _ h ↦ ConeManifold.ext h)
    (glueMetricSpace (coneTileFacet φ hφ) (isClosed_coneTileFacet φ hφ)
      (coneGlueStep_symm hn φ hφ) (coneGlueStep_finite_class hn φ hφ)
      (coneGlueStep_localIsometry hn φ hφ))

/-- Distance formula on `ConeManifold hn φ hφ` in terms of `glueDist`. -/
theorem ConeManifold.dist_def {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (p q : ConeManifold hn φ hφ) :
    dist p q = glueDist (Relation.EqvGen.setoid (coneGlueStep hn φ hφ)) p.toQuot q.toQuot :=
  glueMetricSpace_dist (coneTileFacet φ hφ) (isClosed_coneTileFacet φ hφ)
    (coneGlueStep_symm hn φ hφ) (coneGlueStep_finite_class hn φ hφ)
    (coneGlueStep_localIsometry hn φ hφ) p.toQuot q.toQuot

/-- The quotient projection `(Σ τ, ConeTile φ hφ τ) → ConeManifold hn φ hφ` is continuous. -/
theorem ConeManifold.continuous_mk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) :
    Continuous (fun p : Σ τ : TilePerm n, ConeTile φ hφ τ ↦
      ConeManifold.mk hn φ hφ p.1 p.2) := by
  rw [continuous_induced_rng]
  exact continuous_quotient_mk_glueMetricSpace (coneTileFacet φ hφ) (isClosed_coneTileFacet φ hφ)
    (coneGlueStep_symm hn φ hφ) (coneGlueStep_finite_class hn φ hφ)
    (coneGlueStep_localIsometry hn φ hφ)

/-- `ConeManifold hn φ hφ` is compact as the continuous image of finitely many compact tiles. -/
instance instCompactSpaceConeManifold {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) : CompactSpace (ConeManifold hn φ hφ) := by
  refine ⟨?_⟩
  have hsurj : Function.Surjective
      (fun p : Σ τ : TilePerm n, ConeTile φ hφ τ ↦ ConeManifold.mk hn φ hφ p.1 p.2) := by
    rintro ⟨q⟩; induction q using Quotient.inductionOn with | h p => exact ⟨p, rfl⟩
  rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
  exact isCompact_univ.image (ConeManifold.continuous_mk hn φ hφ)

/-- Identity tile `1 : Equiv.Perm (Fin n)` in `TilePerm n`. -/
def idTile (n : ℕ) [NeZero n] : TilePerm n := ⟨1, Equiv.Perm.one_apply 0⟩

/-- Definitional unfolding of `idTile`. -/
theorem idTile_def (n : ℕ) [NeZero n] : (idTile n).1 = 1 := by rfl

private lemma eqvGen_coneGlueStep_of_open {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) {τ : TilePerm n} {x : ConeTile φ hφ τ}
    (hx : x.1.toSphere ∈ openOrthoscheme (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)))
    {q : Σ σ : TilePerm n, ConeTile φ hφ σ}
    (hq : Relation.EqvGen (coneGlueStep hn φ hφ) ⟨τ, x⟩ q) : q = ⟨τ, x⟩ := by
  have hno : ∀ b, ¬ coneGlueStep hn φ hφ ⟨τ, x⟩ b := by
    rintro b ⟨i, hi, _⟩
    exact Set.disjoint_left.mp
      (disjoint_openOrthoscheme_orthoschemeFacet (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) i) hx hi
  have hrec : ∀ {a b}, Relation.EqvGen (coneGlueStep hn φ hφ) a b →
      (a = ⟨τ, x⟩ → b = ⟨τ, x⟩) ∧ (b = ⟨τ, x⟩ → a = ⟨τ, x⟩) := by
    intro a b hab
    induction hab with
    | rel u v huv =>
      exact ⟨fun hu ↦ absurd (hu ▸ huv) (hno v),
        fun hv ↦ absurd (hv ▸ coneGlueStep_symm hn φ hφ huv) (hno u)⟩
    | refl _ => exact ⟨id, id⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨fun ha ↦ ih₂.1 (ih₁.1 ha), fun hc ↦ ih₁.2 (ih₂.2 hc)⟩
  exact (hrec hq).1 rfl

private lemma swap_conj_adj {n : ℕ} {a b : ℕ} (hab : a + 1 < b) (hb : b < n) :
    Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨b, hb⟩ =
      Equiv.swap ⟨b - 1, by omega⟩ ⟨b, hb⟩ * Equiv.swap ⟨a, by omega⟩ ⟨b - 1, by omega⟩ *
        Equiv.swap ⟨b - 1, by omega⟩ ⟨b, hb⟩ := by
  let fa : Fin n := ⟨a, by omega⟩
  let fb1 : Fin n := ⟨b - 1, by omega⟩
  let fb : Fin n := ⟨b, hb⟩
  have h1 : fa ≠ fb1 := fun h ↦ by have := congrArg Fin.val h; dsimp [fa, fb1] at this; omega
  have h2 : fa ≠ fb := fun h ↦ by have := congrArg Fin.val h; dsimp [fa, fb] at this; omega
  have h3 : fb1 ≠ fb := fun h ↦ by have := congrArg Fin.val h; dsimp [fb1, fb] at this; omega
  refine Equiv.Perm.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hxa : x = fa
  · subst hxa
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left,
      Equiv.swap_apply_left]
  · by_cases hxb : x = fb
    · subst hxb
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
    · by_cases hxb1 : x = fb1
      · subst hxb1
        rw [Equiv.swap_apply_of_ne_of_ne h1.symm h3, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h2.symm h3.symm, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb1 hxb,
          Equiv.swap_apply_of_ne_of_ne hxa hxb1, Equiv.swap_apply_of_ne_of_ne hxb1 hxb]

private lemma coneManifold_walk_connected {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (a b : Σ τ : TilePerm n, ConeTile φ hφ τ) :
    Nonempty (GlueWalk (Relation.EqvGen (coneGlueStep hn φ hφ)) a b) := by
  let s := Relation.EqvGen.setoid (coneGlueStep hn φ hφ)
  let P : TilePerm n → Prop := fun τ ↦
    ∀ (x : ConeTile φ hφ (idTile n)) (y : ConeTile φ hφ τ),
      Nonempty (GlueWalk s.r ⟨idTile n, x⟩ ⟨τ, y⟩)
  let Q : Equiv.Perm (Fin n) → Prop := fun σ ↦ P (normalizeTile σ)
  have hP_step : ∀ {τ : TilePerm n} (i : Fin n), P τ → P (tileGlueTarget τ i) := by
    intro τ i hτ x y
    let v := coneTileVertex φ hφ τ (cyclicNext i)
    have hv : v ∈ coneTileFacet φ hφ τ i :=
      (coneTileVertex_mem_facet_iff φ hφ τ i _).mpr (cyclicNext_ne_self (by omega) i).symm
    obtain ⟨w₁⟩ := hτ x v
    exact ⟨w₁.append (GlueWalk.trans (b := ⟨τ, v⟩) rfl
      (Relation.EqvGen.rel _ _ ⟨i, hv, rfl⟩) (GlueWalk.here rfl))⟩
  have hQ_swapPrev : ∀ {σ : Equiv.Perm (Fin n)} (i : Fin n), Q σ → Q (σ * swapPrev i) := by
    intro σ i hσ
    let i' : Fin n := ((finRotate n) ^ tileShift σ).symm i
    have heq : normalizeTile (σ * swapPrev i) = tileGlueTarget (normalizeTile σ) i' := by
      rw [tileGlueTarget_def, normalizeTile_def, mul_assoc σ, ← swapPrev_mul_finRotate_pow,
        ← mul_assoc, normalizeTile_eq_iff]
      exact ⟨(tileShift σ : ℤ), by rw [zpow_natCast]; group⟩
    change P (normalizeTile (σ * swapPrev i))
    rw [heq]; exact hP_step i' hσ
  have hQ_adj : ∀ {σ : Equiv.Perm (Fin n)} (k : ℕ) (hk : k + 1 < n),
      Q σ → Q (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) := by
    intro σ k hk hσ
    have hp : cyclicPrev (⟨k + 1, hk⟩ : Fin n) = ⟨k, by omega⟩ := by
      rw [cyclicPrev_eq_iff_eq_cyclicNext]; apply Fin.ext
      rw [cyclicNext_def, ← pow_one (finRotate n), val_finRotate_pow_aux]
      dsimp only; rw [Nat.mod_eq_of_lt hk]
    simpa only [swapPrev_def, hp] using hQ_swapPrev ⟨k + 1, hk⟩ hσ
  have hQ_swap_lt : ∀ (d a b : ℕ) (hab : a < b) (hb : b < n) (_ : b - a = d)
      {σ : Equiv.Perm (Fin n)}, Q σ → Q (σ * Equiv.swap ⟨a, by omega⟩ ⟨b, hb⟩) := by
    intro d; induction d with
    | zero => intro _ _ hab _ hd; omega
    | succ d ih =>
      intro a b hab hb hd σ hσ
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt
      · exact hQ_adj a hb hσ
      · have h3 := hQ_adj (b - 1) (by omega)
          (ih a (b - 1) (by omega) (by omega) (by omega) (hQ_adj (b - 1) (by omega) hσ))
        have heq : (⟨b - 1 + 1, by omega⟩ : Fin n) = ⟨b, hb⟩ := Fin.ext (by dsimp; omega)
        rw [heq, mul_assoc, mul_assoc] at h3
        rw [swap_conj_adj hlt hb, mul_assoc]; exact h3
  have hQ_all : ∀ σ : Equiv.Perm (Fin n), Q σ := fun σ ↦ by
    induction σ using Equiv.Perm.swap_induction_on' with
    | one =>
      change P (normalizeTile 1)
      rw [show normalizeTile (1 : Equiv.Perm (Fin n)) = idTile n from
        normalizeTile_of_fix (Equiv.Perm.one_apply 0)]
      exact fun _ _ ↦ ⟨GlueWalk.here rfl⟩
    | mul_swap σ u v _ hσ =>
      rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · exact hQ_swap_lt (v.1 - u.1) u.1 v.1 hlt v.isLt rfl hσ
      · have hsw : Equiv.swap u v = 1 := Equiv.Perm.ext fun x ↦ by simp [Fin.ext heq]
        rwa [hsw, mul_one]
      · rw [Equiv.swap_comm]
        exact hQ_swap_lt (u.1 - v.1) v.1 u.1 hgt u.isLt rfl hσ
  have hreach : ∀ τ : TilePerm n, P τ := fun τ ↦ by
    have h : P (normalizeTile τ.1) := hQ_all τ.1
    rwa [show normalizeTile τ.1 = τ from normalizeTile_of_fix τ.2] at h
  obtain ⟨wa⟩ := hreach a.1 (coneTileVertex φ hφ (idTile n) 0) a.2
  obtain ⟨wb⟩ := hreach b.1 (coneTileVertex φ hφ (idTile n) 0) b.2
  exact ⟨(wa.reverse (fun _ _ h ↦ s.symm h)).append wb⟩

end ConeManifoldDef

/-! ### 4. Isometric angle-reversal involution on `ConeManifold` -/

section ReversalInvolution

/-- Reversed tile associated to `τ : TilePerm n`, normalized to fix `0`. -/
def tileRevTarget {n : ℕ} [NeZero n] (τ : TilePerm n) : TilePerm n :=
  normalizeTile (τ.1 * revAnglePerm n)

/-- Definitional unfolding of `tileRevTarget`. -/
theorem tileRevTarget_def {n : ℕ} [NeZero n] (τ : TilePerm n) :
    tileRevTarget τ = normalizeTile (τ.1 * revAnglePerm n) := by rfl

private lemma tileRevTarget_mul_revAnglePerm {n : ℕ} [NeZero n] (τ : TilePerm n) :
    (tileRevTarget τ).1 * revAnglePerm n =
      τ.1 * (finRotate n) ^ (-(tileShift (τ.1 * revAnglePerm n) : ℤ)) := by
  have hsq : revAnglePerm n * revAnglePerm n = 1 :=
    Equiv.Perm.ext fun x ↦ revAnglePerm_involutive n x
  rw [tileRevTarget_def, normalizeTile_def, ← zpow_natCast, mul_assoc, mul_assoc]
  have hr := revAnglePerm_mul_finRotate_zpow (n := n) (-(tileShift (τ.1 * revAnglePerm n) : ℤ))
  rw [neg_neg] at hr
  rw [← hr, ← mul_assoc (revAnglePerm n), hsq, one_mul]

/-- `tileRevTarget` is an involution on `TilePerm n`. -/
@[simp, grind =] theorem tileRevTarget_involutive {n : ℕ} [NeZero n] (τ : TilePerm n) :
    tileRevTarget (tileRevTarget τ) = τ := by
  rw [tileRevTarget_def, tileRevTarget_mul_revAnglePerm]
  have h1 : normalizeTile (τ.1 * (finRotate n) ^ (-(tileShift (τ.1 * revAnglePerm n) : ℤ))) =
      normalizeTile τ.1 := by
    rw [normalizeTile_eq_iff]; exact ⟨(tileShift (τ.1 * revAnglePerm n) : ℤ), by group⟩
  rw [h1, normalizeTile_of_fix τ.2]

private lemma finRotate_pow_tileRevTarget_shift {n : ℕ} [NeZero n] (τ : TilePerm n) :
    (finRotate n) ^ tileShift ((tileRevTarget τ).1 * revAnglePerm n) =
      (finRotate n) ^ tileShift (τ.1 * revAnglePerm n) := by
  set k' := tileShift ((tileRevTarget τ).1 * revAnglePerm n)
  have hinv := congrArg Subtype.val (tileRevTarget_involutive τ)
  rw [tileRevTarget_def, normalizeTile_def, show tileShift _ = k' from rfl,
    tileRevTarget_mul_revAnglePerm, mul_assoc] at hinv
  have hprod : (finRotate n) ^ (-(tileShift (τ.1 * revAnglePerm n) : ℤ)) *
      (finRotate n) ^ (k' : ℤ) = 1 := by
    rw [zpow_natCast]; exact mul_left_cancel (by simpa only [mul_one] using hinv)
  rw [← zpow_natCast, ← zpow_natCast]
  rw [zpow_neg] at hprod
  exact (inv_mul_eq_one.mp hprod).symm

/-- For `3 ≤ n`, `tileRevTarget (idTile n) ≠ idTile n`. -/
theorem tileRevTarget_idTile_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    tileRevTarget (idTile n) ≠ idTile n := by
  intro heq
  rw [tileRevTarget_def, idTile_def, one_mul] at heq
  have h1 : normalizeTile (revAnglePerm n) = normalizeTile (1 : Equiv.Perm (Fin n)) := by
    rw [heq, normalizeTile_of_fix (Equiv.Perm.one_apply 0)]; rfl
  obtain ⟨r, hr⟩ := (normalizeTile_eq_iff _ _).mp h1
  have hrev_pow : revAnglePerm n = (finRotate n) ^ (-r) := by
    rw [mul_one] at hr
    calc revAnglePerm n = ((revAnglePerm n)⁻¹)⁻¹ := (inv_inv _).symm
      _ = ((finRotate n) ^ r)⁻¹ := by rw [hr]
      _ = (finRotate n) ^ (-r) := (zpow_neg _ _).symm
  have hcomm : revAnglePerm n * finRotate n = finRotate n * revAnglePerm n := by
    rw [hrev_pow]; exact (Commute.zpow_right (Commute.refl (finRotate n)) (-r)).symm.eq
  have hanti : revAnglePerm n * finRotate n = (finRotate n)⁻¹ * revAnglePerm n := by
    simpa only [zpow_one, zpow_neg] using revAnglePerm_mul_finRotate_zpow (n := n) 1
  have hsq : finRotate n * finRotate n = 1 := by
    have he : finRotate n = (finRotate n)⁻¹ := mul_right_cancel (hcomm.symm.trans hanti)
    calc finRotate n * finRotate n = finRotate n * (finRotate n)⁻¹ := by nth_rw 2 [he]
      _ = 1 := mul_inv_cancel _
  have h0 : (((finRotate n) ^ 2) (0 : Fin n) : ℕ) = 0 := by
    rw [pow_two, hsq, Equiv.Perm.one_apply, Fin.val_zero]
  rw [val_finRotate_pow_aux, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega)] at h0
  omega

private def tileRevLinearEquiv {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (τ : TilePerm n) :
    CoareaSpace (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) ≃ₗᵢ[ℝ]
      CoareaSpace (φ ∘ (tileRevTarget τ).1) (fun k ↦ hφ ((tileRevTarget τ).1 k)) :=
  let hτ := fun k ↦ hφ (τ.1 k)
  let σ := τ.1 * revAnglePerm n
  let c := CoareaSpace.congr (fun k ↦ hτ (revAnglePerm n k)) (fun k ↦ hφ (σ k))
    (comp_mul_eq φ τ.1 (revAnglePerm n))
  ((CoareaSpace.revIsometry (φ ∘ τ.1) hτ).trans c).trans (tileRotateEquiv φ hφ σ)

private lemma formalEdgeLength_toVec_tileRevLinearEquiv {n : ℕ} [NeZero n] (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (τ : TilePerm n)
    (x : CoareaSpace (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k))) (m : Fin n) :
    formalEdgeLength (φ ∘ (tileRevTarget τ).1) m
        (CoareaSpace.toVec (φ ∘ (tileRevTarget τ).1) (fun k ↦ hφ ((tileRevTarget τ).1 k))
          (tileRevLinearEquiv φ hφ τ x)) =
      formalEdgeLength (φ ∘ τ.1)
        (Fin.rev (((finRotate n) ^ tileShift (τ.1 * revAnglePerm n)) m))
        (CoareaSpace.toVec (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) x) := by
  let hτ := fun k ↦ hφ (τ.1 k)
  let σ := τ.1 * revAnglePerm n
  let c := CoareaSpace.congr (fun k ↦ hτ (revAnglePerm n k)) (fun k ↦ hφ (σ k))
    (comp_mul_eq φ τ.1 (revAnglePerm n))
  change formalEdgeLength (φ ∘ (normalizeTile σ).1) m
      (CoareaSpace.toVec (φ ∘ (normalizeTile σ).1) (fun k ↦ hφ ((normalizeTile σ).1 k))
        (tileRotateEquiv φ hφ σ (c (CoareaSpace.revIsometry (φ ∘ τ.1) hτ x)))) = _
  rw [formalEdgeLength_toVec_tileRotateEquiv, CoareaSpace.toVec_congr, ← comp_mul_eq]
  change formalEdgeLength ((φ ∘ τ.1) ∘ ⇑(revAnglePerm n)) (((finRotate n) ^ tileShift σ) m)
      (CoareaSpace.toVec ((φ ∘ τ.1) ∘ ⇑(revAnglePerm n)) (fun k ↦ hτ (revAnglePerm n k))
        (CoareaSpace.revIsometry (φ ∘ τ.1) hτ x)) = _
  rw [CoareaSpace.toVec_revIsometry]
  have hrev := formalEdgeLength_comp_revAnglePerm (φ ∘ τ.1)
    (CoareaSpace.toVec (φ ∘ τ.1) hτ x) (Fin.rev (((finRotate n) ^ tileShift σ) m))
  simpa only [Fin.rev_rev] using hrev

/-- Fiberwise isometric equivalence `ConeTile φ hφ τ ≃ᵢ ConeTile φ hφ (tileRevTarget τ)`
induced by `CoareaSpace.revIsometry` followed by `tileRotateEquiv`. -/
def tileRevMap {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k) (τ : TilePerm n) :
    ConeTile φ hφ τ ≃ᵢ ConeTile φ hφ (tileRevTarget τ) :=
  let e := tileRevLinearEquiv φ hφ τ
  let hmem : ∀ x : Metric.sphere (0 : CoareaSpace (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k))) 1,
      e.sphereEquiv 1 x ∈ closedOrthoscheme (φ ∘ (tileRevTarget τ).1)
        (fun k ↦ hφ ((tileRevTarget τ).1 k)) ↔
        x ∈ closedOrthoscheme (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) := fun x ↦ by
    rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff, mem_closedOrthoscheme_iff,
      mem_closedSupportCone_iff]
    constructor
    · intro h m
      have hm := h (((finRotate n) ^ tileShift (τ.1 * revAnglePerm n)).symm (Fin.rev m))
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, formalEdgeLength_toVec_tileRevLinearEquiv,
        Equiv.apply_symm_apply, Fin.rev_rev] at hm
      exact hm
    · intro h m
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, formalEdgeLength_toVec_tileRevLinearEquiv]
      exact h _
  { toEquiv :=
      { toFun := fun x ↦ ⟨sphericalUnitEquiv e x.1, by
          rw [toSphere_sphericalUnitEquiv]; exact (hmem x.1.toSphere).mpr x.2⟩
        invFun := fun y ↦ ⟨(sphericalUnitEquiv e).symm y.1, by
          have h := (hmem ((e.sphereEquiv 1).symm y.1.toSphere)).mp
            (by simpa only [Equiv.apply_symm_apply] using y.2)
          simpa only [sphericalUnitEquiv_symm, toSphere_sphericalUnitEquiv,
            LinearIsometryEquiv.sphereEquiv_symm] using h⟩
        left_inv := fun x ↦ Subtype.ext ((sphericalUnitEquiv e).symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext ((sphericalUnitEquiv e).apply_symm_apply y.1) }
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, (sphericalUnitEquiv e).dist_eq] }

/-- Action of `tileRevMap` on formal edge lengths. -/
theorem formalEdgeLength_toVec_tileRevMap {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (τ : TilePerm n) (x : ConeTile φ hφ τ) (m : Fin n) :
    formalEdgeLength (φ ∘ (tileRevTarget τ).1) m
        (CoareaSpace.toVec (φ ∘ (tileRevTarget τ).1) (fun k ↦ hφ ((tileRevTarget τ).1 k))
          (tileRevMap φ hφ τ x).1.toSphere.1) =
      formalEdgeLength (φ ∘ τ.1)
        (Fin.rev (((finRotate n) ^ tileShift (τ.1 * revAnglePerm n)) m))
        (CoareaSpace.toVec (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) x.1.toSphere.1) := by
  have h1 : (tileRevMap φ hφ τ x).1 = sphericalUnitEquiv (tileRevLinearEquiv φ hφ τ) x.1 := rfl
  rw [h1, toSphere_sphericalUnitEquiv, LinearIsometryEquiv.coe_sphereEquiv_apply,
    formalEdgeLength_toVec_tileRevLinearEquiv]

/-- Applying `tileRevMap` twice is the identity on `Σ τ : TilePerm n, ConeTile φ hφ τ`. -/
theorem tileRevMap_involutive {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (τ : TilePerm n) (x : ConeTile φ hφ τ) :
    (⟨tileRevTarget (tileRevTarget τ),
      tileRevMap φ hφ (tileRevTarget τ) (tileRevMap φ hφ τ x)⟩ :
      Σ σ : TilePerm n, ConeTile φ hφ σ) = ⟨τ, x⟩ := by
  refine sigma_coneTile_ext_of_formalEdgeLength hφ (tileRevTarget_involutive τ) fun m ↦ ?_
  rw [formalEdgeLength_toVec_tileRevMap, formalEdgeLength_toVec_tileRevMap,
    finRotate_pow_tileRevTarget_shift]
  set k := tileShift (τ.1 * revAnglePerm n)
  have hidx : Fin.rev (((finRotate n) ^ k) (Fin.rev (((finRotate n) ^ k) m))) = m := by
    rw [← revPerm_apply, ← revPerm_apply, ← zpow_natCast (finRotate n) k,
      ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      revPerm_mul_finRotate_zpow, mul_assoc ((finRotate n) ^ (-(k : ℤ))),
      show revPerm n * revPerm n = 1 from Equiv.Perm.ext fun j ↦ by simp [revPerm_apply],
      mul_one, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  rw [hidx]

/-- `tileRevMap` maps every `coneGlueStep` to a `coneGlueStep`. -/
theorem coneGlueStep_tileRevMap {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) {a b : Σ τ : TilePerm n, ConeTile φ hφ τ}
    (hab : coneGlueStep hn φ hφ a b) :
    coneGlueStep hn φ hφ
      ⟨tileRevTarget a.1, tileRevMap φ hφ a.1 a.2⟩
      ⟨tileRevTarget b.1, tileRevMap φ hφ b.1 b.2⟩ := by
  rcases a with ⟨τ, x⟩; rcases hab with ⟨i, hx, rfl⟩
  set τ' := tileGlueTarget τ i
  set y := tileFacetGlueMap hn φ hφ τ i x hx
  set τ₁ := tileRevTarget τ
  set τ₂ := tileRevTarget τ'
  set k₁ := tileShift (τ.1 * swapPrev i)
  set kτ := tileShift (τ.1 * revAnglePerm n)
  set kτ' := tileShift (τ'.1 * revAnglePerm n)
  set i₁ : Fin n := ((finRotate n) ^ kτ).symm (Fin.rev i)
  have hx₁ : tileRevMap φ hφ τ x ∈ coneTileFacet φ hφ τ₁ i₁ := by
    rw [mem_coneTileFacet_iff, mem_orthoschemeFacet_iff]
    refine ⟨(tileRevMap φ hφ τ x).2, ?_⟩
    rw [formalEdgeLength_toVec_tileRevMap, Equiv.apply_symm_apply, Fin.rev_rev]
    exact (mem_orthoschemeFacet_iff.mp hx).2
  have hperm_eq : τ₁.1 * swapPrev i₁ =
      τ'.1 * revAnglePerm n * (finRotate n) ^ ((k₁ : ℤ) + (kτ : ℤ)) := by
    have hτ' : τ.1 * swapPrev i = τ'.1 * ((finRotate n) ^ (k₁ : ℤ))⁻¹ := by
      have h : τ'.1 = τ.1 * swapPrev i * (finRotate n) ^ k₁ := normalizeTile_def _
      rw [h, zpow_natCast]; group
    have hτ₁ : τ₁.1 = τ.1 * revAnglePerm n * (finRotate n) ^ kτ := normalizeTile_def _
    have hsw : (finRotate n) ^ kτ * swapPrev i₁ = swapPrev (Fin.rev i) * (finRotate n) ^ kτ := by
      simpa only [i₁] using (swapPrev_mul_finRotate_pow (Fin.rev i) kτ).symm
    have hr := revAnglePerm_mul_finRotate_zpow (n := n) (k₁ : ℤ)
    rw [zpow_neg] at hr
    calc τ₁.1 * swapPrev i₁
        = τ.1 * revAnglePerm n * ((finRotate n) ^ kτ * swapPrev i₁) := by rw [hτ₁]; group
      _ = τ.1 * (revAnglePerm n * swapPrev (Fin.rev i)) * (finRotate n) ^ kτ := by rw [hsw]; group
      _ = (τ.1 * swapPrev i) * revAnglePerm n * (finRotate n) ^ kτ := by
          rw [revAnglePerm_mul_swapPrev]; group
      _ = τ'.1 * (((finRotate n) ^ (k₁ : ℤ))⁻¹ * revAnglePerm n) * (finRotate n) ^ (kτ : ℤ) := by
          rw [hτ', zpow_natCast]; group
      _ = τ'.1 * (revAnglePerm n * (finRotate n) ^ (k₁ : ℤ)) * (finRotate n) ^ (kτ : ℤ) := by
          rw [← hr]
      _ = τ'.1 * revAnglePerm n * (finRotate n) ^ ((k₁ : ℤ) + (kτ : ℤ)) := by
          rw [zpow_add]; group
  have htarget : tileGlueTarget τ₁ i₁ = τ₂ := by
    rw [tileGlueTarget_def, hperm_eq, show τ₂ = normalizeTile (τ'.1 * revAnglePerm n) from rfl,
      normalizeTile_eq_iff]
    exact ⟨-((k₁ : ℤ) + (kτ : ℤ)), by group⟩
  set k₂ := tileShift (τ₁.1 * swapPrev i₁)
  have hshift : (finRotate n) ^ (kτ' : ℤ) =
      (finRotate n) ^ (k₁ : ℤ) * (finRotate n) ^ (kτ : ℤ) * (finRotate n) ^ (k₂ : ℤ) := by
    have hval := congrArg Subtype.val htarget
    have hL : (tileGlueTarget τ₁ i₁).1 = τ₁.1 * swapPrev i₁ * (finRotate n) ^ k₂ :=
      normalizeTile_def _
    have hR : τ₂.1 = τ'.1 * revAnglePerm n * (finRotate n) ^ kτ' := normalizeTile_def _
    rw [hL, hR, hperm_eq, ← zpow_natCast, ← zpow_natCast, zpow_add] at hval
    exact mul_left_cancel (by
      simpa only [mul_assoc] using hval.symm :
        (τ'.1 * revAnglePerm n) * (finRotate n) ^ (kτ' : ℤ) =
        (τ'.1 * revAnglePerm n) * ((finRotate n) ^ (k₁ : ℤ) * (finRotate n) ^ (kτ : ℤ) *
          (finRotate n) ^ (k₂ : ℤ)))
  refine ⟨i₁, hx₁, (sigma_coneTile_ext_of_formalEdgeLength hφ htarget fun m ↦ ?_).symm⟩
  rw [formalEdgeLength_toVec_tileFacetGlueMap hn φ hφ τ₁ i₁ _ hx₁ m,
    formalEdgeLength_toVec_tileRevMap, formalEdgeLength_toVec_tileRevMap,
    formalEdgeLength_toVec_tileFacetGlueMap hn φ hφ τ i x hx]
  congr 1
  have hcomm : (finRotate n) ^ (k₁ : ℤ) * revPerm n =
      revPerm n * (finRotate n) ^ (-(k₁ : ℤ)) := by
    have hr := revPerm_mul_finRotate_zpow (n := n) (-(k₁ : ℤ)); rw [neg_neg] at hr; exact hr.symm
  rw [← revPerm_apply, ← revPerm_apply,
    show tileShift (τ₁.1 * swapPrev i₁) = k₂ from rfl,
    show tileShift (τ.1 * revAnglePerm n) = kτ from rfl,
    show tileShift (τ.1 * swapPrev i) = k₁ from rfl,
    show tileShift (τ'.1 * revAnglePerm n) = kτ' from rfl,
    ← zpow_natCast (finRotate n) k₂, ← zpow_natCast (finRotate n) kτ,
    ← zpow_natCast (finRotate n) k₁, ← zpow_natCast (finRotate n) kτ',
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply]
  congr 1
  rw [hcomm, hshift, zpow_neg]
  group

private lemma eqvGen_tileRevMap_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (a b : Σ τ : TilePerm n, ConeTile φ hφ τ) :
    Relation.EqvGen (coneGlueStep hn φ hφ) a b ↔
      Relation.EqvGen (coneGlueStep hn φ hφ)
        ⟨tileRevTarget a.1, tileRevMap φ hφ a.1 a.2⟩
        ⟨tileRevTarget b.1, tileRevMap φ hφ b.1 b.2⟩ := by
  have hfwd : ∀ {u v : Σ τ : TilePerm n, ConeTile φ hφ τ},
      Relation.EqvGen (coneGlueStep hn φ hφ) u v →
      Relation.EqvGen (coneGlueStep hn φ hφ)
        ⟨tileRevTarget u.1, tileRevMap φ hφ u.1 u.2⟩
        ⟨tileRevTarget v.1, tileRevMap φ hφ v.1 v.2⟩ := by
    intro u v huv
    induction huv with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (coneGlueStep_tileRevMap hn φ hφ h)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  refine ⟨hfwd, fun h ↦ ?_⟩
  have h2 := hfwd h
  rwa [tileRevMap_involutive φ hφ a.1 a.2, tileRevMap_involutive φ hφ b.1 b.2] at h2

/-- The isometric angle-reversal involution `ConeManifold hn φ hφ ≃ᵢ ConeManifold hn φ hφ`
reversing the cyclic order of the angles `(φ₁, …, φₙ)`. -/
def coneManifoldReversal {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k) :
    ConeManifold hn φ hφ ≃ᵢ ConeManifold hn φ hφ :=
  let s := Relation.EqvGen.setoid (coneGlueStep hn φ hφ)
  let σ : TilePerm n ≃ TilePerm n :=
    ⟨tileRevTarget, tileRevTarget, tileRevTarget_involutive, tileRevTarget_involutive⟩
  let qmap : Quotient s → Quotient s :=
    glueQuotientMap s s σ (fun τ ↦ tileRevMap φ hφ τ)
      (fun _ _ h ↦ (eqvGen_tileRevMap_iff hn φ hφ _ _).mp h)
  have hinv : Function.Involutive qmap := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h p =>
      dsimp only [qmap]
      rw [glueQuotientMap_mk, glueQuotientMap_mk]
      exact congrArg (Quotient.mk s) (tileRevMap_involutive φ hφ p.1 p.2)
  { toEquiv :=
      { toFun := fun p ↦ ⟨qmap p.toQuot⟩
        invFun := fun p ↦ ⟨qmap p.toQuot⟩
        left_inv := fun p ↦ ConeManifold.ext (hinv p.toQuot)
        right_inv := fun p ↦ ConeManifold.ext (hinv p.toQuot) }
    isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
      rcases p with ⟨p⟩; rcases q with ⟨q⟩
      induction p using Quotient.inductionOn with
      | h a =>
        induction q using Quotient.inductionOn with
        | h b =>
          rw [ConeManifold.dist_def, ConeManifold.dist_def]
          exact glueDist_glueQuotientMap_eq (s₁ := s) (s₂ := s) σ (tileRevMap φ hφ)
            (eqvGen_tileRevMap_iff hn φ hφ) (coneManifold_walk_connected hn φ hφ a b) }

/-- Evaluation of `coneManifoldReversal` on `ConeManifold.mk`. -/
@[simp, grind =] theorem coneManifoldReversal_mk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (τ : TilePerm n) (x : ConeTile φ hφ τ) :
    coneManifoldReversal hn φ hφ (ConeManifold.mk hn φ hφ τ x) =
      ConeManifold.mk hn φ hφ (tileRevTarget τ) (tileRevMap φ hφ τ x) :=
  ConeManifold.ext (glueQuotientMap_mk _ _ _ _ _ ⟨τ, x⟩)

/-- `coneManifoldReversal` is an involution. -/
theorem coneManifoldReversal_involutive {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) : Function.Involutive (coneManifoldReversal hn φ hφ) := fun p ↦ by
  rcases p with ⟨q⟩
  induction q using Quotient.inductionOn with
  | h a =>
    change coneManifoldReversal hn φ hφ
        (coneManifoldReversal hn φ hφ (ConeManifold.mk hn φ hφ a.1 a.2)) =
      ConeManifold.mk hn φ hφ a.1 a.2
    rw [coneManifoldReversal_mk, coneManifoldReversal_mk]
    exact ConeManifold.ext (congrArg (Quotient.mk _) (tileRevMap_involutive φ hφ a.1 a.2))

/-- `coneManifoldReversal` is not the identity on `ConeManifold hn φ hφ` (`3 ≤ n`). -/
theorem coneManifoldReversal_ne_id {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) : ∃ x : ConeManifold hn φ hφ, coneManifoldReversal hn φ hφ x ≠ x := by
  let τ := idTile n
  obtain ⟨u, hu⟩ := openOrthoscheme_nonempty (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k))
  let x : ConeTile φ hφ τ := ⟨⟨u⟩, openOrthoscheme_subset_closedOrthoscheme _ _ hu⟩
  refine ⟨ConeManifold.mk hn φ hφ τ x, fun h ↦ ?_⟩
  rw [coneManifoldReversal_mk] at h
  have hq : Relation.EqvGen (coneGlueStep hn φ hφ) ⟨τ, x⟩
      ⟨tileRevTarget τ, tileRevMap φ hφ τ x⟩ :=
    (Quotient.exact (congrArg ConeManifold.toQuot h)).symm
  exact tileRevTarget_idTile_ne hn (congrArg Sigma.fst (eqvGen_coneGlueStep_of_open hn φ hφ hu hq))

/-- `ConeManifold hn φ hφ` is nontrivial (`3 ≤ n`), witnessed by any non-fixed point of
`coneManifoldReversal`. -/
instance instNontrivialConeManifold {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) : Nontrivial (ConeManifold hn φ hφ) :=
  let ⟨x, hx⟩ := coneManifoldReversal_ne_id hn φ hφ
  ⟨coneManifoldReversal hn φ hφ x, x, hx⟩

end ReversalInvolution

/-! ### 5. The `n = 3` discrepancy and `SphereTriangleDouble` construction -/

section FinThreeErratum

private lemma eq_coneTileVertex_of_formalEdgeLength_eq_zero {n : ℕ} [NeZero n] (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (τ : TilePerm n) (j : Fin n) (x : ConeTile φ hφ τ)
    (hzero : ∀ m, m ≠ j →
      formalEdgeLength (φ ∘ τ.1) m
        (CoareaSpace.toVec (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) x.1.toSphere.1) = 0) :
    x = coneTileVertex φ hφ τ j := by
  let ψ := φ ∘ τ.1
  have hψ : ∀ k, 0 < ψ k := fun k ↦ hφ (τ.1 k)
  let v := orthoschemeVertex ψ hψ j
  let c := formalEdgeLength ψ j (CoareaSpace.toVec ψ hψ x.1.toSphere.1)
  have hc_nonneg : 0 ≤ c := (mem_closedSupportCone_iff.mp (mem_closedOrthoscheme_iff.mp x.2)) j
  have hv_ray_pos : 0 < ‖orthoschemeDualRay ψ hψ j‖ :=
    norm_pos_iff.mpr fun h0 ↦ by
      have hv1 : ‖(v : CoareaSpace ψ hψ)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      rw [coe_orthoschemeVertex, h0, smul_zero, norm_zero] at hv1
      exact zero_ne_one hv1
  let t : ℝ := c * ‖orthoschemeDualRay ψ hψ j‖
  have hvec : CoareaSpace.toVec ψ hψ x.1.toSphere.1 = t • CoareaSpace.toVec ψ hψ v.1 := by
    refine formalEdgeLength_injective hψ fun m ↦ ?_
    rw [formalEdgeLength_smul, formalEdgeLength_toVec_orthoschemeVertex]
    split_ifs with hmj
    · subst hmj; dsimp only [t, c]; field_simp [hv_ray_pos.ne']
    · rw [mul_zero]; exact hzero m hmj
  have hx_eq : x.1.toSphere.1 = t • v.1 :=
    (CoareaSpace.toVec ψ hψ).injective (by rw [map_smul, hvec])
  have hnorm : t = 1 := by
    have hnx : ‖x.1.toSphere.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.toSphere.2
    have hnv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rw [hx_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg hc_nonneg hv_ray_pos.le), hnv,
      mul_one] at hnx
    exact hnx
  rw [hnorm, one_smul] at hx_eq
  exact Subtype.ext (SphericalUnit.ext (Subtype.ext hx_eq))

/-- Gluing a vertex `coneTileVertex φ hφ τ j` across any incident facet `i ≠ j` maps it to the
cyclically shifted vertex on `tileGlueTarget τ i`. -/
theorem tileFacetGlueMap_coneTileVertex {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (τ : TilePerm n) {i j : Fin n} (hij : i ≠ j) :
    tileFacetGlueMap hn φ hφ τ i (coneTileVertex φ hφ τ j)
        ((coneTileVertex_mem_facet_iff φ hφ τ i j).mpr hij) =
      coneTileVertex φ hφ (tileGlueTarget τ i)
        (((finRotate n) ^ tileShift (τ.1 * swapPrev i)).symm j) := by
  refine eq_coneTileVertex_of_formalEdgeLength_eq_zero φ hφ (tileGlueTarget τ i) _ _ fun m hm ↦ ?_
  rw [formalEdgeLength_toVec_tileFacetGlueMap hn φ hφ τ i, coneTileVertex_def,
    formalEdgeLength_toVec_orthoschemeVertex]
  have hne : ((finRotate n) ^ tileShift (τ.1 * swapPrev i)) m ≠ j := fun h ↦
    hm ((Equiv.eq_symm_apply _).mpr h)
  simp [hne]

/-- **Formalization note (`n = 3`, vertex collapse)**: for any positive angles `φ : Fin 3 → ℝ`,
all six vertices across the two tiles of `ConeManifold` represent the exact same point in
`ConeManifold (by omega) φ hφ`. -/
theorem coneManifold_fin_three_vertex_unique (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i)
    (τ₁ τ₂ : TilePerm 3) (j₁ j₂ : Fin 3) :
    ConeManifold.mk (by omega) φ hφ τ₁ (coneTileVertex φ hφ τ₁ j₁) =
      ConeManifold.mk (by omega) φ hφ τ₂ (coneTileVertex φ hφ τ₂ j₂) := by
  let τ₀ : TilePerm 3 := idTile 3
  let τs : TilePerm 3 := ⟨Equiv.swap 1 2, by decide⟩
  let V : TilePerm 3 → Fin 3 → ConeManifold (by omega) φ hφ :=
    fun τ j ↦ ConeManifold.mk (by omega) φ hφ τ (coneTileVertex φ hφ τ j)
  have hmk_congr : ∀ {τ τ' : TilePerm 3} (_ : τ = τ') {j j' : Fin 3} (_ : j = j'),
      V τ j = V τ' j' := by rintro τ _ rfl j _ rfl; rfl
  have hstep_v : ∀ (i j : Fin 3) (hij : i ≠ j) {k : ℕ} (_ : tileShift (τ₀.1 * swapPrev i) = k)
      (_ : tileGlueTarget τ₀ i = τs) {j' : Fin 3} (_ : ((finRotate 3) ^ k).symm j = j'),
      V τ₀ j = V τs j' := by
    intro i j hij k hk ht j' hj'
    have h1 : V τ₀ j = V (tileGlueTarget τ₀ i)
        (((finRotate 3) ^ tileShift (τ₀.1 * swapPrev i)).symm j) := by
      apply ConeManifold.ext
      refine Quotient.sound (Relation.EqvGen.rel _ _
        ⟨i, (coneTileVertex_mem_facet_iff φ hφ τ₀ i j).mpr hij, ?_⟩)
      rw [tileFacetGlueMap_coneTileVertex (by omega) φ hφ τ₀ hij]
    exact h1.trans (hmk_congr ht (by rw [hk, hj']))
  have hs : tileShift (τ₀.1 * swapPrev (2 : Fin 3)) = 0 ∧
      tileShift (τ₀.1 * swapPrev (1 : Fin 3)) = 1 ∧
      tileShift (τ₀.1 * swapPrev (0 : Fin 3)) = 2 := by
    simp only [tileShift_def, swapPrev_def, cyclicPrev_def]; decide
  have ht : ∀ i : Fin 3, tileGlueTarget τ₀ i = τs := fun i ↦ by
    apply Subtype.ext; rw [tileGlueTarget_def, normalizeTile_def, tileShift_def, idTile_def,
      one_mul, swapPrev_def, cyclicPrev_def]
    refine Equiv.Perm.ext fun x ↦ ?_; fin_cases i <;> fin_cases x <;> decide
  have heq_0_0 := hstep_v 2 0 (by decide) hs.1 (ht 2) (j' := 0) (by decide)
  have heq_1_1 := hstep_v 2 1 (by decide) hs.1 (ht 2) (j' := 1) (by decide)
  have heq_0_2 := hstep_v 1 0 (by decide) hs.2.1 (ht 1) (j' := 2) (by decide)
  have heq_2_1 := hstep_v 1 2 (by decide) hs.2.1 (ht 1) (j' := 1) (by decide)
  have heq_1_2 := hstep_v 0 1 (by decide) hs.2.2 (ht 0) (j' := 2) (by decide)
  have htile_cases : ∀ τ : TilePerm 3, τ = τ₀ ∨ τ = τs := by
    intro τ
    have hne : ∀ a b : Fin 3, a ≠ b → τ.1 a ≠ τ.1 b := fun a b h heq ↦ h (τ.1.injective heq)
    have h01 : τ.1 1 ≠ 0 := fun h ↦ hne 1 0 (by decide) (h.trans τ.2.symm)
    have h02 : τ.1 2 ≠ 0 := fun h ↦ hne 2 0 (by decide) (h.trans τ.2.symm)
    have h12 : τ.1 2 ≠ τ.1 1 := hne 2 1 (by decide)
    have h12_cases : (τ.1 1 = 1 ∧ τ.1 2 = 2) ∨ (τ.1 1 = 2 ∧ τ.1 2 = 1) := by
      generalize hv1 : τ.1 1 = v1 at h01 h12
      generalize hv2 : τ.1 2 = v2 at h02 h12
      fin_cases v1 <;> fin_cases v2 <;> simp_all
    rcases h12_cases with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · left; apply Subtype.ext; refine Equiv.Perm.ext fun x ↦ ?_
      fin_cases x
      · exact τ.2
      · exact hv1
      · exact hv2
    · right; apply Subtype.ext; refine Equiv.Perm.ext fun x ↦ ?_
      fin_cases x
      · exact τ.2
      · exact hv1
      · exact hv2
  have hall : ∀ (τ : TilePerm 3) (j : Fin 3), V τ j = V τ₀ 0 := by
    intro τ j
    rcases htile_cases τ with rfl | rfl <;> fin_cases j
    · rfl
    · exact heq_1_2.trans heq_0_2.symm
    · exact heq_2_1.trans (heq_1_1.symm.trans (heq_1_2.trans heq_0_2.symm))
    · exact heq_0_0.symm
    · exact heq_1_1.symm.trans (heq_1_2.trans heq_0_2.symm)
    · exact heq_0_2.symm
  exact (hall τ₁ j₁).trans (hall τ₂ j₂).symm

private lemma sinh_add_gt_sinh_add_sinh {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sinh x + Real.sinh y < Real.sinh (x + y) := by
  rw [Real.sinh_add]
  nlinarith [Real.sinh_pos_iff.mpr hx, Real.sinh_pos_iff.mpr hy,
    Real.one_lt_cosh.mpr hx.ne', Real.one_lt_cosh.mpr hy.ne']

private lemma sin_orthoschemeDihedralAngle_fin_three (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i)
    (k : Fin 3) :
    Real.sin (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) =
      Real.sqrt ((Real.sinh (φ k) * Real.sinh (φ (cyclicPrev k) + φ k + φ (cyclicNext k))) /
        (Real.sinh (φ (cyclicPrev k) + φ k) * Real.sinh (φ k + φ (cyclicNext k)))) := by
  have hθ := orthoschemeDihedralAngle_cyclicNext_mem_Ioo (by omega) φ hφ k
  have hsin_pos : 0 < Real.sin (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hs1 : 0 < Real.sinh (φ (cyclicPrev k) + φ k) :=
    Real.sinh_pos_iff.mpr (add_pos (hφ _) (hφ _))
  have hs2 : 0 < Real.sinh (φ k + φ (cyclicNext k)) :=
    Real.sinh_pos_iff.mpr (add_pos (hφ _) (hφ _))
  have hsq : Real.sin (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) ^ 2 =
      (Real.sinh (φ k) * Real.sinh (φ (cyclicPrev k) + φ k + φ (cyclicNext k))) /
        (Real.sinh (φ (cyclicPrev k) + φ k) * Real.sinh (φ k + φ (cyclicNext k))) := by
    have hcos_sq : Real.cos (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) ^ 2 =
        (Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ (cyclicNext k))) /
          (Real.sinh (φ (cyclicPrev k) + φ k) * Real.sinh (φ k + φ (cyclicNext k))) := by
      rw [cos_orthoschemeDihedralAngle_cyclicNext (by omega) φ hφ k, Real.sq_sqrt (by
        have ha : 0 < Real.sinh (φ (cyclicPrev k)) := Real.sinh_pos_iff.mpr (hφ _)
        have hc : 0 < Real.sinh (φ (cyclicNext k)) := Real.sinh_pos_iff.mpr (hφ _)
        positivity)]
    have hid := sinh_add_mul_sinh_add_sub_sinh_mul_sinh (φ (cyclicPrev k)) (φ k) (φ (cyclicNext k))
    have hsin_eq : Real.sin (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) ^ 2 =
        1 - Real.cos (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (orthoschemeDihedralAngle φ hφ k (cyclicNext k))]
    rw [hsin_eq, hcos_sq]; field_simp [hs1.ne', hs2.ne']; linarith
  rw [← hsq, Real.sqrt_sq hsin_pos.le]

/-- For `n = 3`, the sum of the three interior dihedral angles of a single orthoscheme
`closedOrthoscheme φ hφ` lies strictly in `(π, 3π / 2)`. -/
theorem sum_orthoschemeDihedralAngle_fin_three_mem_Ioo (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) :
    (∑ j : Fin 3, orthoschemeDihedralAngle φ hφ (cyclicNext j) (cyclicPrev j)) ∈
      Set.Ioo Real.pi (3 * Real.pi / 2) := by
  have hn0 : cyclicNext (0 : Fin 3) = 1 := by rw [cyclicNext_def]; decide
  have hn1 : cyclicNext (1 : Fin 3) = 2 := by rw [cyclicNext_def]; decide
  have hn2 : cyclicNext (2 : Fin 3) = 0 := by rw [cyclicNext_def]; decide
  have hp0 : cyclicPrev (0 : Fin 3) = 2 := by rw [cyclicPrev_def]; decide
  have hp1 : cyclicPrev (1 : Fin 3) = 0 := by rw [cyclicPrev_def]; decide
  have hp2 : cyclicPrev (2 : Fin 3) = 1 := by rw [cyclicPrev_def]; decide
  let θ : Fin 3 → ℝ := fun k ↦ orthoschemeDihedralAngle φ hφ k (cyclicNext k)
  have hsum_eq : (∑ j : Fin 3, orthoschemeDihedralAngle φ hφ (cyclicNext j) (cyclicPrev j)) =
      θ 0 + θ 1 + θ 2 := by
    rw [Fin.sum_univ_three]; simp only [θ, hn0, hn1, hn2, hp0, hp1, hp2]; ring
  rw [hsum_eq, Set.mem_Ioo]
  have hθ0 := orthoschemeDihedralAngle_cyclicNext_mem_Ioo (by omega) φ hφ 0
  have hθ1 := orthoschemeDihedralAngle_cyclicNext_mem_Ioo (by omega) φ hφ 1
  have hθ2 := orthoschemeDihedralAngle_cyclicNext_mem_Ioo (by omega) φ hφ 2
  refine ⟨?_, by linarith [hθ0.2, hθ1.2, hθ2.2]⟩
  set a := φ 0; set b := φ 1; set c := φ 2
  have ha : 0 < a := hφ 0; have hb : 0 < b := hφ 1; have hc : 0 < c := hφ 2
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have hsab : 0 < Real.sinh (a + b) := Real.sinh_pos_iff.mpr (add_pos ha hb)
  have hsbc : 0 < Real.sinh (b + c) := Real.sinh_pos_iff.mpr (add_pos hb hc)
  have hsca : 0 < Real.sinh (c + a) := Real.sinh_pos_iff.mpr (add_pos hc ha)
  have hsabc : 0 < Real.sinh (a + b + c) := Real.sinh_pos_iff.mpr (add_pos (add_pos ha hb) hc)
  have hc0 : Real.cos (θ 0) =
      Real.sqrt ((Real.sinh c * Real.sinh b) / (Real.sinh (c + a) * Real.sinh (a + b))) := by
    simpa [θ, a, b, c, hp0, hn0] using cos_orthoschemeDihedralAngle_cyclicNext (by omega) φ hφ 0
  have hc1 : Real.cos (θ 1) =
      Real.sqrt ((Real.sinh a * Real.sinh c) / (Real.sinh (a + b) * Real.sinh (b + c))) := by
    simpa [θ, a, b, c, hp1, hn1] using cos_orthoschemeDihedralAngle_cyclicNext (by omega) φ hφ 1
  have hc2 : Real.cos (θ 2) =
      Real.sqrt ((Real.sinh b * Real.sinh a) / (Real.sinh (b + c) * Real.sinh (c + a))) := by
    simpa [θ, a, b, c, hp2, hn2] using cos_orthoschemeDihedralAngle_cyclicNext (by omega) φ hφ 2
  have hs0 : Real.sin (θ 0) =
      Real.sqrt ((Real.sinh a * Real.sinh (a + b + c)) /
        (Real.sinh (c + a) * Real.sinh (a + b))) := by
    have h := sin_orthoschemeDihedralAngle_fin_three φ hφ 0
    have heq : c + a + b = a + b + c := by ring
    simpa [θ, a, b, c, hp0, hn0, heq] using h
  have hs1' : Real.sin (θ 1) =
      Real.sqrt ((Real.sinh b * Real.sinh (a + b + c)) /
        (Real.sinh (a + b) * Real.sinh (b + c))) := by
    simpa [θ, a, b, c, hp1, hn1] using sin_orthoschemeDihedralAngle_fin_three φ hφ 1
  have hprod_cos : Real.cos (θ 0) * Real.cos (θ 1) =
      (Real.sinh c / Real.sinh (a + b)) * Real.cos (θ 2) := by
    rw [hc0, hc1, hc2, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq (show 0 ≤ Real.sinh c / Real.sinh (a + b) by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hsab.ne', hsbc.ne', hsca.ne']
  have hprod_sin : Real.sin (θ 0) * Real.sin (θ 1) =
      (Real.sinh (a + b + c) / Real.sinh (a + b)) * Real.cos (θ 2) := by
    rw [hs0, hs1', hc2, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq (show 0 ≤ Real.sinh (a + b + c) / Real.sinh (a + b) by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hsab.ne', hsbc.ne', hsca.ne']
  have hlt_neg : Real.cos (θ 0 + θ 1) < Real.cos (Real.pi - θ 2) := by
    rw [Real.cos_pi_sub, Real.cos_add, hprod_cos, hprod_sin]
    have hcos2_pos : 0 < Real.cos (θ 2) :=
      (cos_orthoschemeDihedralAngle_cyclicNext_mem_Ioo (by omega) φ hφ 2).1
    have hsinh_lt := sinh_add_gt_sinh_add_sinh (add_pos ha hb) hc
    have hfrac : (Real.sinh c - Real.sinh (a + b + c)) / Real.sinh (a + b) < -1 := by
      rw [div_lt_iff₀ hsab]; linarith
    have hfac : Real.sinh c / Real.sinh (a + b) * Real.cos (θ 2) -
        Real.sinh (a + b + c) / Real.sinh (a + b) * Real.cos (θ 2) =
        ((Real.sinh c - Real.sinh (a + b + c)) / Real.sinh (a + b)) * Real.cos (θ 2) := by ring
    nlinarith
  have hlt : Real.pi - θ 2 < θ 0 + θ 1 := by
    by_contra hle
    have hge := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hθ0.1, hθ1.1], by linarith [hθ0.2, hθ1.2]⟩
      ⟨by linarith [hθ2.2, Real.pi_pos], by linarith [hθ2.1]⟩ (not_lt.mp hle)
    linarith
  linarith

/-- **Formalization note (`n = 3`, total vertex angle)**: the sum of the six interior dihedral
angles meeting at the unique vertex of `ConeManifold (by omega) φ hφ` lies strictly in
`(2π, 3π)`. -/
theorem coneManifold_fin_three_vertex_angle_mem_Ioo (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) :
    (∑ τ : TilePerm 3, ∑ j : Fin 3,
      orthoschemeDihedralAngle (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) (cyclicNext j) (cyclicPrev j)) ∈
      Set.Ioo (2 * Real.pi) (3 * Real.pi) := by
  have hcard : (Finset.univ : Finset (TilePerm 3)).card = 2 := by
    rw [Finset.card_univ, card_tilePerm (n := 3) (by omega)]; decide
  refine ⟨?_, ?_⟩
  · have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (TilePerm 3)))
      ⟨idTile 3, Finset.mem_univ _⟩ (f := fun _ : TilePerm 3 ↦ Real.pi)
      (g := fun τ : TilePerm 3 ↦ ∑ j : Fin 3,
        orthoschemeDihedralAngle (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) (cyclicNext j) (cyclicPrev j))
      (fun τ _ ↦ (sum_orthoschemeDihedralAngle_fin_three_mem_Ioo (φ ∘ τ.1)
        (fun k ↦ hφ (τ.1 k))).1)
    simpa only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] using hlt
  · have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (TilePerm 3)))
      ⟨idTile 3, Finset.mem_univ _⟩
      (f := fun τ : TilePerm 3 ↦ ∑ j : Fin 3,
        orthoschemeDihedralAngle (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) (cyclicNext j) (cyclicPrev j))
      (g := fun _ : TilePerm 3 ↦ 3 * Real.pi / 2)
      (fun τ _ ↦ (sum_orthoschemeDihedralAngle_fin_three_mem_Ioo (φ ∘ τ.1)
        (fun k ↦ hφ (τ.1 k))).2)
    simpa only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (3 * Real.pi / 2) = 3 * Real.pi by ring] using hlt

/-- **Formalization note (`n = 3`)**: the total cone angle at the unique vertex of
`ConeManifold (by omega) φ hφ` is strictly greater than `2π`, refuting the claim of three
conical singularities with cone angles `< π`. -/
theorem coneManifold_fin_three_vertex_angle_gt_two_pi (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) :
    2 * Real.pi < ∑ τ : TilePerm 3, ∑ j : Fin 3,
      orthoschemeDihedralAngle (φ ∘ τ.1) (fun k ↦ hφ (τ.1 k)) (cyclicNext j) (cyclicPrev j) :=
  (coneManifold_fin_three_vertex_angle_mem_Ioo φ hφ).1

/-- Single closed spherical triangle tile for `n = 3`, equipped with the geodesic `MetricSpace`. -/
abbrev TriangleTile (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) : Type :=
  {x : SphericalUnit (CoareaSpace φ hφ) // x.toSphere ∈ closedOrthoscheme φ hφ}

/-- `TriangleTile φ hφ` is compact. -/
instance instCompactSpaceTriangleTile (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) :
    CompactSpace (TriangleTile φ hφ) := by
  have heq : {x : SphericalUnit (CoareaSpace φ hφ) | x.toSphere ∈ closedOrthoscheme φ hφ} =
      SphericalUnit.homeomorphSphere _ ⁻¹' closedOrthoscheme φ hφ := by ext x; simp
  exact isCompact_iff_compactSpace.mp
    (heq ▸ (isClosed_closedOrthoscheme φ hφ).preimage
      (SphericalUnit.homeomorphSphere _).continuous).isCompact

/-- The `i`-th closed edge of `TriangleTile φ hφ`. -/
def triangleFacet (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin 3) : Set (TriangleTile φ hφ) :=
  {x | x.1.toSphere ∈ orthoschemeFacet φ hφ i}

/-- Definitional unfolding of `triangleFacet`. -/
theorem triangleFacet_def (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin 3) :
    triangleFacet φ hφ i = {x | x.1.toSphere ∈ orthoschemeFacet φ hφ i} := by rfl

/-- Membership characterization for `triangleFacet`. -/
@[simp, grind =] theorem mem_triangleFacet_iff {φ : Fin 3 → ℝ} {hφ : ∀ i, 0 < φ i} {i : Fin 3}
    {x : TriangleTile φ hφ} :
    x ∈ triangleFacet φ hφ i ↔ x.1.toSphere ∈ orthoschemeFacet φ hφ i := by rfl

/-- Every edge `triangleFacet φ hφ i` is closed in `TriangleTile φ hφ`. -/
theorem isClosed_triangleFacet (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin 3) :
    IsClosed (triangleFacet φ hφ i) := by
  have heq : triangleFacet φ hφ i =
      ((SphericalUnit.homeomorphSphere _ ∘ Subtype.val) ⁻¹' orthoschemeFacet φ hφ i) := by
    ext x; simp
  rw [heq]
  exact (isClosed_orthoschemeFacet φ hφ i).preimage
    ((SphericalUnit.homeomorphSphere _).continuous.comp continuous_subtype_val)

/-- The `j`-th vertex of `TriangleTile φ hφ`. -/
def triangleVertex (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin 3) : TriangleTile φ hφ :=
  ⟨⟨orthoschemeVertex φ hφ j⟩, orthoschemeVertex_mem_closedOrthoscheme φ hφ j⟩

/-- Definitional unfolding of `triangleVertex`. -/
theorem triangleVertex_def (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin 3) :
    (triangleVertex φ hφ j).1.toSphere = orthoschemeVertex φ hφ j := by rfl

/-- `triangleVertex φ hφ j` lies on edge `i` if and only if `i ≠ j`. -/
theorem triangleVertex_mem_facet_iff (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i)
    (i j : Fin 3) : triangleVertex φ hφ j ∈ triangleFacet φ hφ i ↔ i ≠ j :=
  orthoschemeVertex_mem_orthoschemeFacet_iff φ hφ i j

/-- Identity edge-gluing step between the two copies (`Bool`) of `TriangleTile φ hφ`. -/
def triangleDoubleStep (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i)
    (a b : Σ _ : Bool, TriangleTile φ hφ) : Prop :=
  b.1 = !a.1 ∧ b.2 = a.2 ∧ ∃ i : Fin 3, a.2 ∈ triangleFacet φ hφ i

/-- Definitional unfolding of `triangleDoubleStep`. -/
theorem triangleDoubleStep_def (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i)
    (a b : Σ _ : Bool, TriangleTile φ hφ) :
    triangleDoubleStep φ hφ a b ↔
      b.1 = !a.1 ∧ b.2 = a.2 ∧ ∃ i : Fin 3, a.2 ∈ triangleFacet φ hφ i := by rfl

/-- `triangleDoubleStep` is symmetric. -/
theorem triangleDoubleStep_symm (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) :
    ∀ ⦃a b : Σ _ : Bool, TriangleTile φ hφ⦄,
      triangleDoubleStep φ hφ a b → triangleDoubleStep φ hφ b a := by
  rintro ⟨ba, xa⟩ ⟨bb, xb⟩ ⟨h1, h2, i, hi⟩
  dsimp only at h1 h2; subst h1; subst h2
  exact ⟨(Bool.not_not ba).symm, rfl, i, hi⟩

private lemma eqvGen_triangleDoubleStep_snd {φ : Fin 3 → ℝ} {hφ : ∀ i, 0 < φ i}
    {a b : Σ _ : Bool, TriangleTile φ hφ}
    (h : Relation.EqvGen (triangleDoubleStep φ hφ) a b) : b.2 = a.2 := by
  induction h with
  | rel _ _ hstep => exact hstep.2.1
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- Every equivalence class of `Relation.EqvGen (triangleDoubleStep φ hφ)` is finite. -/
theorem triangleDoubleStep_finite_class (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i)
    (p : Σ _ : Bool, TriangleTile φ hφ) :
    {y : Σ _ : Bool, TriangleTile φ hφ |
      Relation.EqvGen (triangleDoubleStep φ hφ) p y}.Finite := by
  have hsub : {y | Relation.EqvGen (triangleDoubleStep φ hφ) p y} ⊆
      ({⟨false, p.2⟩, ⟨true, p.2⟩} : Set (Σ _ : Bool, TriangleTile φ hφ)) := by
    rintro ⟨b, x⟩ hy
    have hx : x = p.2 := eqvGen_triangleDoubleStep_snd hy
    subst hx; cases b <;> simp
  exact ((Set.finite_singleton _).insert _).subset hsub

/-- Local isometric facet-gluing property for `triangleDoubleStep`. -/
theorem triangleDoubleStep_localIsometry (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i)
    (a b : Σ _ : Bool, TriangleTile φ hφ) (h : triangleDoubleStep φ hφ a b) :
    ∃ (i : Fin 3) (g : TriangleTile φ hφ → TriangleTile φ hφ),
      a.2 ∈ triangleFacet φ hφ i ∧ g a.2 = b.2 ∧
      (∀ z ∈ triangleFacet φ hφ i, dist (g z) b.2 = dist z a.2) ∧
      (∀ z ∈ triangleFacet φ hφ i,
        Relation.EqvGen (triangleDoubleStep φ hφ) ⟨a.1, z⟩ ⟨b.1, g z⟩) := by
  rcases h with ⟨hb1, hb2, i, hi⟩
  exact ⟨i, id, hi, hb2.symm, fun z _ ↦ by rw [id, hb2],
    fun z hz ↦ Relation.EqvGen.rel _ _ ⟨hb1, rfl, i, hz⟩⟩

/-- **Sharp repair (`n = 3`)**: the spherical double obtained by gluing two isometric copies of
`TriangleTile φ hφ` along corresponding edges via the identity map. -/
@[ext] structure SphereTriangleDouble (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) where
  ofQuot ::
  /-- Underlying quotient equivalence class in `Σ _ : Bool, TriangleTile φ hφ`. -/
  toQuot : Quotient (Relation.EqvGen.setoid (triangleDoubleStep φ hφ))

/-- Canonical quotient map from `Bool × TriangleTile φ hφ` into `SphereTriangleDouble φ hφ`. -/
def SphereTriangleDouble.mk (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) (b : Bool)
    (x : TriangleTile φ hφ) : SphereTriangleDouble φ hφ :=
  ⟨Quotient.mk (Relation.EqvGen.setoid (triangleDoubleStep φ hφ)) ⟨b, x⟩⟩

/-- Definitional unfolding of `SphereTriangleDouble.mk`. -/
theorem SphereTriangleDouble.mk_def (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) (b : Bool)
    (x : TriangleTile φ hφ) :
    (SphereTriangleDouble.mk φ hφ b x).toQuot =
      Quotient.mk (Relation.EqvGen.setoid (triangleDoubleStep φ hφ)) ⟨b, x⟩ := by rfl

/-- Intrinsic quotient `MetricSpace` structure on `SphereTriangleDouble φ hφ`. -/
@[instance_reducible]
instance instMetricSpaceSphereTriangleDouble (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) :
    MetricSpace (SphereTriangleDouble φ hφ) :=
  @MetricSpace.induced (SphereTriangleDouble φ hφ) _ SphereTriangleDouble.toQuot
    (fun _ _ h ↦ SphereTriangleDouble.ext h)
    (glueMetricSpace (fun _ : Bool ↦ triangleFacet φ hφ) (fun _ ↦ isClosed_triangleFacet φ hφ)
      (triangleDoubleStep_symm φ hφ) (triangleDoubleStep_finite_class φ hφ)
      (triangleDoubleStep_localIsometry φ hφ))

/-- `SphereTriangleDouble φ hφ` is compact. -/
instance instCompactSpaceSphereTriangleDouble (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) :
    CompactSpace (SphereTriangleDouble φ hφ) := by
  refine ⟨?_⟩
  have hcont : Continuous
      (fun p : Σ _ : Bool, TriangleTile φ hφ ↦ SphereTriangleDouble.mk φ hφ p.1 p.2) := by
    rw [continuous_induced_rng]
    exact continuous_quotient_mk_glueMetricSpace (fun _ : Bool ↦ triangleFacet φ hφ)
      (fun _ ↦ isClosed_triangleFacet φ hφ) (triangleDoubleStep_symm φ hφ)
      (triangleDoubleStep_finite_class φ hφ) (triangleDoubleStep_localIsometry φ hφ)
  have hsurj : Function.Surjective
      (fun p : Σ _ : Bool, TriangleTile φ hφ ↦ SphereTriangleDouble.mk φ hφ p.1 p.2) := by
    rintro ⟨q⟩; induction q using Quotient.inductionOn with | h p => exact ⟨p, rfl⟩
  rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
  exact isCompact_univ.image hcont

/-- In `SphereTriangleDouble φ hφ`, the `j`-th vertex on the `false` copy is identified with the
`j`-th vertex on the `true` copy. -/
theorem sphereTriangleDouble_mk_vertex_false_eq_true (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i)
    (j : Fin 3) :
    SphereTriangleDouble.mk φ hφ false (triangleVertex φ hφ j) =
      SphereTriangleDouble.mk φ hφ true (triangleVertex φ hφ j) := by
  apply SphereTriangleDouble.ext
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl, cyclicNext j, ?_⟩)
  exact (triangleVertex_mem_facet_iff φ hφ (cyclicNext j) j).mpr (cyclicNext_ne_self (by omega) j)

/-- In `SphereTriangleDouble φ hφ`, the three vertices are pairwise distinct. -/
theorem sphereTriangleDouble_vertex_injective (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) :
    Function.Injective (fun j : Fin 3 ↦
      SphereTriangleDouble.mk φ hφ false (triangleVertex φ hφ j)) := by
  intro j₁ j₂ h
  have hq : Relation.EqvGen (triangleDoubleStep φ hφ)
      ⟨false, triangleVertex φ hφ j₁⟩ ⟨false, triangleVertex φ hφ j₂⟩ :=
    Quotient.exact (congrArg SphereTriangleDouble.toQuot h)
  have hv : triangleVertex φ hφ j₂ = triangleVertex φ hφ j₁ := eqvGen_triangleDoubleStep_snd hq
  have hvec : (orthoschemeVertex φ hφ j₂ : CoareaSpace φ hφ) = orthoschemeVertex φ hφ j₁ :=
    congrArg (fun x : TriangleTile φ hφ ↦ (x.1.toSphere : CoareaSpace φ hφ)) hv
  exact ((linearIndependent_orthoschemeVertex φ hφ).injective hvec).symm

/-- Each of the three vertices of `SphereTriangleDouble φ hφ` has cone angle strictly in
`(0, π)`. -/
theorem sphereTriangleDouble_coneAngle_mem_Ioo (φ : Fin 3 → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin 3) :
    2 * orthoschemeDihedralAngle φ hφ (cyclicNext j) (cyclicPrev j) ∈ Set.Ioo 0 Real.pi := by
  have hcp : cyclicPrev j = cyclicNext (cyclicNext j) := by
    rw [cyclicPrev_def, cyclicNext_def, cyclicNext_def]; fin_cases j <;> decide
  rw [hcp]
  have hθ := orthoschemeDihedralAngle_cyclicNext_mem_Ioo (by omega) φ hφ (cyclicNext j)
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

end FinThreeErratum

end

end Papers.arxiv_1111_3511
