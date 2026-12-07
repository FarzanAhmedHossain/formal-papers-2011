module

public import PaperLib.Geometry.Sphere.LinearIsometry
public import Papers.arxiv_1111_3511.OrthoschemeGeometry

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Facet Collapse, Swap Gluing, Cyclic Coset Representatives, and Spherical Geodesic Metric

This module develops the facet-gluing machinery for Section 7 (`Spherical cone-manifolds`) of
François Fillastre, *Polygons of the Lorentzian plane and spherical simplexes*
(`arXiv:1111.3511v2`), under standard Lean axioms:

1. **Facet collapse and lifting**: `collapseIndex`, `collapseAngles`, `collapseLiftVec`,
   `collapseLinearIsometry`, and the isometric identification `facetEquivCollapse` between
   `orthoschemeFacet φ hφ i` and `closedOrthoscheme (collapseAngles hn φ i) _`.
2. **Swap gluing**: `swapPrev`, `collapseAngles_comp_swapPrev`, and the involutive isometric gluing
   `facetGlueEquiv` between `orthoschemeFacet φ hφ i` and
   `orthoschemeFacet (φ ∘ swapPrev i) _ i`.
3. **Cyclic coset representatives**: `TilePerm`, `card_tilePerm`, `tileShift`, `normalizeTile`,
   `CoareaSpace.rotatePowIsometry`, and `tileRotateEquiv`.
4. **Intrinsic spherical geodesic metric**: `SphericalUnit`, its geodesic `MetricSpace` structure
   matching `Metric.sphere (0 : E) 1`, `CompactSpace (SphericalUnit E)`, and `sphericalUnitEquiv`.

## Main declarations

- `collapseIndex`, `collapseAngles`, `collapseAngles_pos`, `collapseLiftVec`,
  `formalEdgeLength_collapseLiftVec_self`, `formalEdgeLength_collapseLiftVec_collapseIndex`,
  `coarea_collapseLiftVec`, `collapseLiftVec_toVec_of_formalEdgeLength_eq_zero`,
  `collapseLinearIsometry`, `facetEquivCollapse`, `sphericalDist_facetEquivCollapse`.
- `swapPrev`, `collapseAngles_comp_swapPrev`, `facetGlueEquiv`, `facetGlueEquiv_involution`,
  `formalEdgeLength_toVec_facetGlueEquiv_self`,
  `formalEdgeLength_toVec_facetGlueEquiv_collapseIndex`, `sphericalDist_facetGlueEquiv`.
- `TilePerm`, `card_tilePerm`, `tileShift`, `normalizeTile`, `CoareaSpace.rotatePowIsometry`,
  `tileRotateEquiv`.
- `SphericalUnit`, `SphericalUnit.homeomorphSphere`, `sphericalUnitEquiv`.

## Source correspondence

- `polymink3b.tex` (`arXiv:1111.3511v2`), Section 7 (`Spherical
  cone-manifolds`, lines 642–652).

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1111_3511

noncomputable section

/-! ### 1. CoareaSpace equality transport and cyclic power arithmetic -/

section AuxTransport

/-- Linear isometric equivalence `CoareaSpace φ₁ h₁ ≃ₗᵢ[ℝ] CoareaSpace φ₂ h₂` induced by
`h : φ₁ = φ₂`, acting as the identity on underlying coordinate vectors. -/
def CoareaSpace.congr {n : ℕ} {φ₁ φ₂ : Fin n → ℝ} (h₁ : ∀ i, 0 < φ₁ i) (h₂ : ∀ i, 0 < φ₂ i)
    (h : φ₁ = φ₂) : CoareaSpace φ₁ h₁ ≃ₗᵢ[ℝ] CoareaSpace φ₂ h₂ where
  toFun x := CoareaSpace.ofVec φ₂ h₂ (CoareaSpace.toVec φ₁ h₁ x)
  invFun y := CoareaSpace.ofVec φ₁ h₁ (CoareaSpace.toVec φ₂ h₂ y)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  norm_map' x := by
    change ‖CoareaSpace.ofVec φ₂ h₂ (CoareaSpace.toVec φ₁ h₁ x)‖ = ‖x‖
    rw [norm_coareaSpace_eq, norm_coareaSpace_eq, CoareaSpace.toVec_ofVec]
    exact congrArg Real.sqrt (h ▸ rfl)

/-- Definitional forward evaluation of `CoareaSpace.congr`. -/
theorem CoareaSpace.congr_def {n : ℕ} {φ₁ φ₂ : Fin n → ℝ} (h₁ : ∀ i, 0 < φ₁ i)
    (h₂ : ∀ i, 0 < φ₂ i) (h : φ₁ = φ₂) (x : CoareaSpace φ₁ h₁) :
    CoareaSpace.congr h₁ h₂ h x = CoareaSpace.ofVec φ₂ h₂ (CoareaSpace.toVec φ₁ h₁ x) := by rfl

@[simp, grind =] theorem CoareaSpace.toVec_congr {n : ℕ} {φ₁ φ₂ : Fin n → ℝ} (h₁ : ∀ i, 0 < φ₁ i)
    (h₂ : ∀ i, 0 < φ₂ i) (h : φ₁ = φ₂) (x : CoareaSpace φ₁ h₁) :
    CoareaSpace.toVec φ₂ h₂ (CoareaSpace.congr h₁ h₂ h x) = CoareaSpace.toVec φ₁ h₁ x := by
  rw [CoareaSpace.congr_def, CoareaSpace.toVec_ofVec]

@[simp, grind =] theorem CoareaSpace.congr_symm {n : ℕ} {φ₁ φ₂ : Fin n → ℝ} (h₁ : ∀ i, 0 < φ₁ i)
    (h₂ : ∀ i, 0 < φ₂ i) (h : φ₁ = φ₂) :
    (CoareaSpace.congr h₁ h₂ h).symm = CoareaSpace.congr h₂ h₁ h.symm := by
  ext y i
  have hsymm : (CoareaSpace.congr h₁ h₂ h).symm y =
      CoareaSpace.ofVec φ₁ h₁ (CoareaSpace.toVec φ₂ h₂ y) := by rfl
  rw [hsymm, CoareaSpace.toVec_ofVec, CoareaSpace.toVec_congr]

@[simp, grind =] theorem CoareaSpace.congr_refl {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) :
    CoareaSpace.congr hφ hφ rfl = LinearIsometryEquiv.refl ℝ (CoareaSpace φ hφ) := by
  ext x i; simp

@[simp, grind =] theorem CoareaSpace.congr_trans {n : ℕ} {φ₁ φ₂ φ₃ : Fin n → ℝ}
    (h₁ : ∀ i, 0 < φ₁ i) (h₂ : ∀ i, 0 < φ₂ i) (h₃ : ∀ i, 0 < φ₃ i)
    (h₁₂ : φ₁ = φ₂) (h₂₃ : φ₂ = φ₃) :
    (CoareaSpace.congr h₁ h₂ h₁₂).trans (CoareaSpace.congr h₂ h₃ h₂₃) =
      CoareaSpace.congr h₁ h₃ (h₁₂.trans h₂₃) := by
  ext x i; simp

private lemma val_finRotate_pow {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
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

private lemma val_finRotate_symm {n : ℕ} [NeZero n] (x : Fin n) :
    ((finRotate n).symm x : ℕ) = ((x : ℕ) + n - 1) % n := by
  have h1 := val_finRotate_pow 1 ((finRotate n).symm x)
  rw [pow_one, (finRotate n).apply_symm_apply x] at h1
  have hy_lt : ((finRotate n).symm x : ℕ) < n := ((finRotate n).symm x).isLt
  have hx_lt : (x : ℕ) < n := x.isLt
  by_cases hx0 : (x : ℕ) = 0
  · rw [hx0] at h1 ⊢
    by_cases hy0 : ((finRotate n).symm x : ℕ) + 1 = n
    · rw [show ((finRotate n).symm x : ℕ) = n - 1 by omega,
        show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  · have hlt : ((finRotate n).symm x : ℕ) + 1 < n := by
      by_contra hge
      have heq : ((finRotate n).symm x : ℕ) + 1 = n := by omega
      rw [heq, Nat.mod_self] at h1; omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    rw [show (x : ℕ) + n - 1 = n + ((x : ℕ) - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega

end AuxTransport

/-! ### 2. Facet collapse and lifting isometry -/

section FacetCollapse

/-- Index embedding `Fin (n - 1) → Fin n` skipping `i`, given by `(finRotate n) ^ (i + 1)`
applied to `⟨j.1, _⟩`. -/
def collapseIndex {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin (n - 1)) : Fin n :=
  ((finRotate n) ^ ((i : ℕ) + 1)) ⟨j.1, by omega⟩

/-- Definitional unfolding of `collapseIndex`. -/
theorem collapseIndex_def {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin (n - 1)) :
    collapseIndex hn i j = ((finRotate n) ^ ((i : ℕ) + 1)) ⟨j.1, by omega⟩ := by rfl

private lemma val_collapseIndex {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin (n - 1)) :
    (collapseIndex hn i j : ℕ) = ((j : ℕ) + ((i : ℕ) + 1)) % n := by
  have : NeZero n := ⟨by omega⟩; rw [collapseIndex_def, val_finRotate_pow]

private lemma finRotate_pow_succ_last {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((finRotate n) ^ ((i : ℕ) + 1)) ⟨n - 1, by omega⟩ = i := by
  have : NeZero n := ⟨by omega⟩
  apply Fin.ext; rw [val_finRotate_pow]; dsimp only
  rw [show n - 1 + ((i : ℕ) + 1) = (i : ℕ) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

private lemma finRotate_pow_succ_symm_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((finRotate n) ^ ((i : ℕ) + 1)).symm i = ⟨n - 1, by omega⟩ :=
  (Equiv.symm_apply_eq _).mpr (finRotate_pow_succ_last hn i).symm

/-- `collapseIndex hn i` is injective. -/
theorem collapseIndex_injective {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Function.Injective (collapseIndex hn i) := fun _ _ h ↦
  Fin.ext (congr_arg (Fin.val : Fin n → ℕ) (((finRotate n) ^ ((i : ℕ) + 1)).injective h))

/-- `collapseIndex hn i j` is never equal to `i`. -/
theorem collapseIndex_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin (n - 1)) :
    collapseIndex hn i j ≠ i := fun h ↦ by
  have hv := congr_arg Fin.val h; rw [val_collapseIndex] at hv
  have hj := j.isLt; have hi := i.isLt
  by_cases hlt : (j : ℕ) + ((i : ℕ) + 1) < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- `collapseIndex hn i 0` equals `cyclicNext i`. -/
@[simp, grind =] theorem collapseIndex_zero {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    collapseIndex hn i ⟨0, by omega⟩ = cyclicNext i := by
  have : NeZero n := ⟨by omega⟩; apply Fin.ext
  rw [val_collapseIndex, cyclicNext_def, ← pow_one (finRotate n), val_finRotate_pow]; simp

/-- `collapseIndex hn i ⟨n - 2, _⟩` equals `cyclicPrev i`. -/
@[simp, grind =] theorem collapseIndex_last {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    collapseIndex hn i ⟨n - 2, by omega⟩ = cyclicPrev i := by
  have : NeZero n := ⟨by omega⟩; apply Fin.ext
  rw [val_collapseIndex, cyclicPrev_def, val_finRotate_symm,
    show n - 2 + ((i : ℕ) + 1) = (i : ℕ) + n - 1 by omega]

private lemma collapseIndex_succ_succ {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin (n - 1))
    (hj : (j : ℕ) + 1 < n - 1) :
    collapseIndex hn i (cyclicNext j) = cyclicNext (collapseIndex hn i j) := by
  have : NeZero n := ⟨by omega⟩; have : NeZero (n - 1) := ⟨by omega⟩; apply Fin.ext
  rw [cyclicNext_def, cyclicNext_def, val_collapseIndex, ← pow_one (finRotate (n - 1)),
    val_finRotate_pow, ← pow_one (finRotate n), val_finRotate_pow, val_collapseIndex,
    Nat.mod_eq_of_lt hj, show (j : ℕ) + 1 + ((i : ℕ) + 1) = ((j : ℕ) + ((i : ℕ) + 1)) + 1 by omega,
    Nat.add_mod ((j : ℕ) + ((i : ℕ) + 1)) 1 n, Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma collapseIndex_pred_succ {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin (n - 1))
    (hj : 0 < (j : ℕ)) :
    collapseIndex hn i (cyclicPrev j) = cyclicPrev (collapseIndex hn i j) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hlt : (cyclicPrev j : ℕ) + 1 < n - 1 := by
    have hjlt := j.isLt
    rw [cyclicPrev_def, val_finRotate_symm,
      show (j : ℕ) + (n - 1) - 1 = (j : ℕ) - 1 + (n - 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  symm
  rw [cyclicPrev_eq_iff_eq_cyclicNext, ← collapseIndex_succ_succ hn i (cyclicPrev j) hlt,
    cyclicNext_cyclicPrev]

private def collapseSplit {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Unit ⊕ Fin (n - 1) ≃ Fin n where
  toFun := Sum.elim (fun _ ↦ i) (collapseIndex hn i)
  invFun k :=
    let q := ((finRotate n) ^ ((i : ℕ) + 1)).symm k
    if hq : q.1 < n - 1 then Sum.inr ⟨q.1, hq⟩ else Sum.inl ()
  left_inv := by
    rintro (⟨⟩ | j)
    · dsimp only [Sum.elim]; rw [finRotate_pow_succ_symm_self hn i]; simp
    · dsimp only [Sum.elim, collapseIndex]; rw [Equiv.symm_apply_apply]; simp [j.isLt]
  right_inv k := by
    dsimp only; split_ifs with hq
    · exact ((finRotate n) ^ ((i : ℕ) + 1)).apply_symm_apply k
    · have hk : (((finRotate n) ^ ((i : ℕ) + 1)).symm k : ℕ) < n :=
        (((finRotate n) ^ ((i : ℕ) + 1)).symm k).isLt
      have hq_val : (((finRotate n) ^ ((i : ℕ) + 1)).symm k : ℕ) = n - 1 := by omega
      have hq_eq : ((finRotate n) ^ ((i : ℕ) + 1)).symm k = ⟨n - 1, by omega⟩ := Fin.ext hq_val
      have hki : k = i := by
        have h := (Equiv.symm_apply_eq _).mp hq_eq
        rwa [finRotate_pow_succ_last hn i] at h
      exact hki.symm

private lemma exists_collapseIndex_of_ne {n : ℕ} (hn : 3 ≤ n) {i k : Fin n} (hk : k ≠ i) :
    ∃ j : Fin (n - 1), collapseIndex hn i j = k := by
  have hmem : ∀ u, collapseSplit hn i u = k → ∃ j, collapseIndex hn i j = k := by
    rintro (⟨⟩ | j) h
    · exact absurd h.symm hk
    · exact ⟨j, h⟩
  exact hmem _ ((collapseSplit hn i).apply_symm_apply k)

/-- Hyperbolic dihedral angle parameters on `Fin (n - 1)` induced by deleting `i` and summing
`φ (cyclicPrev i) + φ i`. -/
def collapseAngles {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (i : Fin n) (j : Fin (n - 1)) : ℝ :=
  if j.1 + 1 = n - 1 then φ (cyclicPrev i) + φ i else φ (collapseIndex hn i j)

/-- Definitional unfolding of `collapseAngles`. -/
theorem collapseAngles_def {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (i : Fin n) (j : Fin (n - 1)) :
    collapseAngles hn φ i j =
      if j.1 + 1 = n - 1 then φ (cyclicPrev i) + φ i else φ (collapseIndex hn i j) := by rfl

/-- Positivity of `collapseAngles hn φ i` when all entries of `φ` are strictly positive. -/
theorem collapseAngles_pos {n : ℕ} (hn : 3 ≤ n) {φ : Fin n → ℝ} (hφ : ∀ k, 0 < φ k)
    (i : Fin n) : ∀ j, 0 < collapseAngles hn φ i j := fun j ↦ by
  rw [collapseAngles_def]; split_ifs
  · exact add_pos (hφ (cyclicPrev i)) (hφ i)
  · exact hφ (collapseIndex hn i j)

/-- Linear lifting map `(Fin (n - 1) → ℝ) → (Fin n → ℝ)` restoring the `i`-th coordinate
so that `formalEdgeLength φ i` vanishes identically. -/
def collapseLiftVec {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (i : Fin n)
    (h' : Fin (n - 1) → ℝ) (k : Fin n) : ℝ :=
  let q := ((finRotate n) ^ ((i : ℕ) + 1)).symm k
  if hq : q.1 < n - 1 then h' ⟨q.1, hq⟩
  else
    (h' ⟨n - 2, by omega⟩ * Real.sinh (φ i) +
        h' ⟨0, by omega⟩ * Real.sinh (φ (cyclicPrev i))) /
      Real.sinh (φ (cyclicPrev i) + φ i)

/-- Definitional unfolding of `collapseLiftVec`. -/
theorem collapseLiftVec_def {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (i : Fin n)
    (h' : Fin (n - 1) → ℝ) (k : Fin n) :
    collapseLiftVec hn φ i h' k =
      let q := ((finRotate n) ^ ((i : ℕ) + 1)).symm k
      if hq : q.1 < n - 1 then h' ⟨q.1, hq⟩
      else
        (h' ⟨n - 2, by omega⟩ * Real.sinh (φ i) +
            h' ⟨0, by omega⟩ * Real.sinh (φ (cyclicPrev i))) /
          Real.sinh (φ (cyclicPrev i) + φ i) := by rfl

@[simp, grind =] theorem collapseLiftVec_self {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (i : Fin n)
    (h' : Fin (n - 1) → ℝ) :
    collapseLiftVec hn φ i h' i =
      (h' ⟨n - 2, by omega⟩ * Real.sinh (φ i) +
          h' ⟨0, by omega⟩ * Real.sinh (φ (cyclicPrev i))) /
        Real.sinh (φ (cyclicPrev i) + φ i) := by
  rw [collapseLiftVec_def]; dsimp only; rw [finRotate_pow_succ_symm_self hn i]; simp

@[simp, grind =] theorem collapseLiftVec_collapseIndex {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (i : Fin n) (h' : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    collapseLiftVec hn φ i h' (collapseIndex hn i j) = h' j := by
  rw [collapseLiftVec_def, collapseIndex_def]; dsimp only
  rw [Equiv.symm_apply_apply]; simp [j.isLt]

theorem collapseLiftVec_add {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (i : Fin n)
    (h₁ h₂ : Fin (n - 1) → ℝ) :
    collapseLiftVec hn φ i (h₁ + h₂) =
      collapseLiftVec hn φ i h₁ + collapseLiftVec hn φ i h₂ := by
  ext k; rw [Pi.add_apply, collapseLiftVec_def, collapseLiftVec_def, collapseLiftVec_def]
  dsimp only; split_ifs <;> simp [Pi.add_apply]; ring

theorem collapseLiftVec_smul {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (i : Fin n)
    (c : ℝ) (h' : Fin (n - 1) → ℝ) :
    collapseLiftVec hn φ i (c • h') = c • collapseLiftVec hn φ i h' := by
  ext k; rw [Pi.smul_apply, smul_eq_mul, collapseLiftVec_def, collapseLiftVec_def]
  dsimp only; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]; ring

/-- The `i`-th formal edge length of `collapseLiftVec hn φ i h'` vanishes. -/
theorem formalEdgeLength_collapseLiftVec_self {n : ℕ} (hn : 3 ≤ n) {φ : Fin n → ℝ}
    (hφ : ∀ k, 0 < φ k) (i : Fin n) (h' : Fin (n - 1) → ℝ) :
    formalEdgeLength φ i (collapseLiftVec hn φ i h') = 0 := by
  have hprev : collapseLiftVec hn φ i h' (cyclicPrev i) = h' ⟨n - 2, by omega⟩ := by
    rw [← collapseIndex_last hn i, collapseLiftVec_collapseIndex]
  have hnext : collapseLiftVec hn φ i h' (cyclicNext i) = h' ⟨0, by omega⟩ := by
    rw [← collapseIndex_zero hn i, collapseLiftVec_collapseIndex]
  rw [formalEdgeLength_def, hprev, hnext, collapseLiftVec_self]
  have hs1 : Real.sinh (φ (cyclicPrev i)) ≠ 0 := (Real.sinh_pos_iff.mpr (hφ (cyclicPrev i))).ne'
  have hs2 : Real.sinh (φ i) ≠ 0 := (Real.sinh_pos_iff.mpr (hφ i)).ne'
  have hs3 : Real.sinh (φ (cyclicPrev i) + φ i) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (add_pos (hφ (cyclicPrev i)) (hφ i))).ne'
  field_simp; rw [Real.sinh_add]; ring

private lemma collapse_sinh_cosh_id (a b : ℝ) :
    Real.cosh b * Real.sinh (a + b) - Real.sinh a = Real.sinh b * Real.cosh (a + b) := by
  rw [Real.sinh_add, Real.cosh_add]; linear_combination Real.sinh a * Real.cosh_sq' b

/-- Under `collapseLiftVec`, the formal edge length at `collapseIndex hn i j` equals the
`j`-th formal edge length with respect to `collapseAngles hn φ i`. -/
theorem formalEdgeLength_collapseLiftVec_collapseIndex {n : ℕ} (hn : 3 ≤ n) {φ : Fin n → ℝ}
    (hφ : ∀ k, 0 < φ k) (i : Fin n) (h' : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    formalEdgeLength φ (collapseIndex hn i j) (collapseLiftVec hn φ i h') =
      formalEdgeLength (collapseAngles hn φ i) j h' := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hs1 : Real.sinh (φ (cyclicPrev i)) ≠ 0 := (Real.sinh_pos_iff.mpr (hφ (cyclicPrev i))).ne'
  have hs2 : Real.sinh (φ i) ≠ 0 := (Real.sinh_pos_iff.mpr (hφ i)).ne'
  have hs3 : Real.sinh (φ (cyclicPrev i) + φ i) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (add_pos (hφ (cyclicPrev i)) (hφ i))).ne'
  have hc_prev : ∀ (k' : Fin (n - 1)), (k' : ℕ) + 1 ≠ n - 1 →
      collapseAngles hn φ i k' = φ (collapseIndex hn i k') := fun k' hk' ↦ by
    rw [collapseAngles_def, ite_eq_right_iff.mpr fun h ↦ (hk' h).elim]
  rcases eq_or_lt_of_le (Nat.zero_le (j : ℕ)) with hj0 | hj_pos
  · have hj_zero : j = ⟨0, by omega⟩ := Fin.ext hj0.symm
    have hprev_j : cyclicPrev j = ⟨n - 2, by omega⟩ := by
      apply Fin.ext; rw [cyclicPrev_def, val_finRotate_symm, ← hj0]; dsimp only
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hsucc_idx : cyclicNext (collapseIndex hn i j) = collapseIndex hn i (cyclicNext j) :=
      (collapseIndex_succ_succ hn i j (by omega)).symm
    have hprev_idx : cyclicPrev (collapseIndex hn i j) = i := by
      rw [hj_zero, collapseIndex_zero, cyclicPrev_cyclicNext]
    have hc_j : collapseAngles hn φ i j = φ (collapseIndex hn i j) := hc_prev j (by omega)
    have hc_pj : collapseAngles hn φ i (cyclicPrev j) = φ (cyclicPrev i) + φ i := by
      rw [hprev_j, collapseAngles_def]; exact ite_eq_left_iff.mpr fun h ↦ by simp at h; omega
    rw [formalEdgeLength_def, formalEdgeLength_def, collapseLiftVec_collapseIndex,
      hprev_idx, hsucc_idx, collapseLiftVec_collapseIndex, collapseLiftVec_self, hc_j, hc_pj,
      hprev_j]
    congr 1
    have hjv : h' ⟨0, by omega⟩ = h' j := congrArg h' hj_zero.symm
    rw [hjv]; field_simp
    linear_combination h' j * collapse_sinh_cosh_id (φ (cyclicPrev i)) (φ i)
  · have hprev_idx : cyclicPrev (collapseIndex hn i j) = collapseIndex hn i (cyclicPrev j) :=
      (collapseIndex_pred_succ hn i j hj_pos).symm
    have hprev_val : (cyclicPrev j : ℕ) = (j : ℕ) - 1 := by
      have hjlt := j.isLt
      rw [cyclicPrev_def, val_finRotate_symm,
        show (j : ℕ) + (n - 1) - 1 = (j : ℕ) - 1 + (n - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hprev_lt : (cyclicPrev j : ℕ) + 1 ≠ n - 1 := by omega
    by_cases hj_last : (j : ℕ) + 1 = n - 1
    · have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hsucc_j : cyclicNext j = ⟨0, by omega⟩ := by
        apply Fin.ext
        rw [cyclicNext_def, ← pow_one (finRotate (n - 1)), val_finRotate_pow,
          show (j : ℕ) + 1 = n - 1 by omega, Nat.mod_self]
      have hnext_idx : cyclicNext (collapseIndex hn i j) = i := by
        rw [hj_eq, collapseIndex_last, cyclicNext_cyclicPrev]
      have hc_j : collapseAngles hn φ i j = φ (cyclicPrev i) + φ i :=
        by rw [collapseAngles_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj_last h
      rw [formalEdgeLength_def, formalEdgeLength_def, collapseLiftVec_collapseIndex,
        hprev_idx, hnext_idx, collapseLiftVec_collapseIndex, collapseLiftVec_self,
        hc_prev _ hprev_lt, hc_j, hsucc_j]
      congr 1
      have hc_last : collapseIndex hn i j = cyclicPrev i := by rw [hj_eq, collapseIndex_last]
      have hjv : h' ⟨n - 2, by omega⟩ = h' j := congrArg h' hj_eq.symm
      rw [hc_last, hjv]; field_simp
      have hid := collapse_sinh_cosh_id (φ i) (φ (cyclicPrev i))
      rw [add_comm (φ i)] at hid
      linear_combination h' j * hid
    · have hsucc_idx : cyclicNext (collapseIndex hn i j) = collapseIndex hn i (cyclicNext j) :=
        (collapseIndex_succ_succ hn i j (by omega)).symm
      rw [formalEdgeLength_def, formalEdgeLength_def, collapseLiftVec_collapseIndex,
        hprev_idx, hsucc_idx, collapseLiftVec_collapseIndex, collapseLiftVec_collapseIndex,
        hc_prev _ hprev_lt, hc_prev j hj_last]

/-- `coarea` is preserved by `collapseLiftVec hn φ i`. -/
theorem coarea_collapseLiftVec {n : ℕ} (hn : 3 ≤ n) {φ : Fin n → ℝ} (hφ : ∀ k, 0 < φ k)
    (i : Fin n) (h' : Fin (n - 1) → ℝ) :
    coarea φ (collapseLiftVec hn φ i h') = coarea (collapseAngles hn φ i) h' := by
  rw [coarea_eq_half_sum, coarea_eq_half_sum]; congr 1
  rw [← Equiv.sum_comp (collapseSplit hn i), Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  have h0 : collapseSplit hn i (Sum.inl ()) = i := rfl
  rw [h0, formalEdgeLength_collapseLiftVec_self hn hφ i h', mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : collapseSplit hn i (Sum.inr j) = collapseIndex hn i j := rfl
  rw [hj, collapseLiftVec_collapseIndex, formalEdgeLength_collapseLiftVec_collapseIndex hn hφ i h']

/-- A vector `h : Fin n → ℝ` with `formalEdgeLength φ i h = 0` is uniquely recovered by
`collapseLiftVec` from its restriction along `collapseIndex hn i`. -/
theorem collapseLiftVec_toVec_of_formalEdgeLength_eq_zero {n : ℕ} (hn : 3 ≤ n) {φ : Fin n → ℝ}
    (hφ : ∀ k, 0 < φ k) (i : Fin n) {h : Fin n → ℝ} (hl : formalEdgeLength φ i h = 0) :
    collapseLiftVec hn φ i (fun j ↦ h (collapseIndex hn i j)) = h := by
  let k := collapseLiftVec hn φ i (fun j ↦ h (collapseIndex hn i j))
  have hdiff : formalEdgeLength φ i (k - h) = 0 := by
    rw [formalEdgeLength_sub, formalEdgeLength_collapseLiftVec_self hn hφ i _, hl, sub_zero]
  have hdiff_coord : ∀ m : Fin n, m ≠ i → (k - h) m = 0 := fun m hm ↦ by
    obtain ⟨j, rfl⟩ := exists_collapseIndex_of_ne hn hm; simp [k, Pi.sub_apply]
  have hn2 : 2 ≤ n := by omega
  rw [formalEdgeLength_def, hdiff_coord _ (cyclicPrev_ne_self hn2 i),
    hdiff_coord _ (cyclicNext_ne_self hn2 i), sub_zero, sub_zero] at hdiff
  have hs1 : 0 < Real.sinh (φ (cyclicPrev i)) := Real.sinh_pos_iff.mpr (hφ (cyclicPrev i))
  have hs2 : 0 < Real.sinh (φ i) := Real.sinh_pos_iff.mpr (hφ i)
  have hc1 : 0 < Real.cosh (φ (cyclicPrev i)) := Real.cosh_pos _
  have hc2 : 0 < Real.cosh (φ i) := Real.cosh_pos _
  have hcoeff : 0 < Real.cosh (φ (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i)) +
      Real.cosh (φ i) / Real.sinh (φ i) := by positivity
  have hi0 : (k - h) i = 0 := by
    have hfac : (k - h) i * (Real.cosh (φ (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i)) +
        Real.cosh (φ i) / Real.sinh (φ i)) = 0 := by
      calc (k - h) i * (Real.cosh (φ (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i)) +
              Real.cosh (φ i) / Real.sinh (φ i))
          = ((k - h) i * Real.cosh (φ (cyclicPrev i))) / Real.sinh (φ (cyclicPrev i)) +
              ((k - h) i * Real.cosh (φ i)) / Real.sinh (φ i) := by ring
        _ = 0 := hdiff
    exact (mul_eq_zero.mp hfac).resolve_right hcoeff.ne'
  ext m; by_cases hm : m = i
  · subst hm; exact sub_eq_zero.mp hi0
  · exact sub_eq_zero.mp (hdiff_coord m hm)

/-- Linear isometric embedding `CoareaSpace (collapseAngles hn φ i) _ →ₗᵢ[ℝ] CoareaSpace φ hφ`
induced by `collapseLiftVec hn φ i`. -/
def collapseLinearIsometry {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (i : Fin n) :
    CoareaSpace (collapseAngles hn φ i) (collapseAngles_pos hn hφ i) →ₗᵢ[ℝ] CoareaSpace φ hφ where
  toFun x' := CoareaSpace.ofVec φ hφ
    (collapseLiftVec hn φ i (CoareaSpace.toVec _ (collapseAngles_pos hn hφ i) x'))
  map_add' _ _ := by ext k; simp [collapseLiftVec_add]
  map_smul' _ _ := by ext k; simp [collapseLiftVec_smul]
  norm_map' x' := by
    change ‖CoareaSpace.ofVec φ hφ
      (collapseLiftVec hn φ i (CoareaSpace.toVec _ (collapseAngles_pos hn hφ i) x'))‖ = ‖x'‖
    rw [norm_coareaSpace_eq, norm_coareaSpace_eq, CoareaSpace.toVec_ofVec,
      coarea_collapseLiftVec hn hφ i]

/-- Definitional evaluation of `collapseLinearIsometry`. -/
theorem collapseLinearIsometry_def {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (i : Fin n) (x' : CoareaSpace (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)) :
    collapseLinearIsometry hn φ hφ i x' =
      CoareaSpace.ofVec φ hφ
        (collapseLiftVec hn φ i (CoareaSpace.toVec _ (collapseAngles_pos hn hφ i) x')) := by rfl

@[simp, grind =] theorem toVec_collapseLinearIsometry {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (i : Fin n)
    (x' : CoareaSpace (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)) :
    CoareaSpace.toVec φ hφ (collapseLinearIsometry hn φ hφ i x') =
      collapseLiftVec hn φ i (CoareaSpace.toVec _ (collapseAngles_pos hn hφ i) x') := by
  rw [collapseLinearIsometry_def, CoareaSpace.toVec_ofVec]

/-- Isometric equivalence between the `i`-th facet `orthoschemeFacet φ hφ i` and the
`(n - 1)`-orthoscheme `closedOrthoscheme (collapseAngles hn φ i) _`. -/
def facetEquivCollapse {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (i : Fin n) :
    orthoschemeFacet φ hφ i ≃ᵢ
      closedOrthoscheme (collapseAngles hn φ i) (collapseAngles_pos hn hφ i) where
  toEquiv :=
    { toFun := fun x ↦
        let hx := mem_orthoschemeFacet_iff.mp x.2
        let h' : Fin (n - 1) → ℝ := fun j ↦ CoareaSpace.toVec φ hφ x.1.1 (collapseIndex hn i j)
        let u' := CoareaSpace.ofVec (collapseAngles hn φ i) (collapseAngles_pos hn hφ i) h'
        have hx_lift := collapseLiftVec_toVec_of_formalEdgeLength_eq_zero hn hφ i hx.2
        have hu_sphere : u' ∈ Metric.sphere
            (0 : CoareaSpace (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)) 1 := by
          rw [mem_sphere_zero_one_coareaSpace_iff, CoareaSpace.toVec_ofVec,
            ← coarea_collapseLiftVec hn hφ i, hx_lift]
          exact mem_sphere_zero_one_coareaSpace_iff.mp x.1.2
        have hu_closed : ⟨u', hu_sphere⟩ ∈
            closedOrthoscheme (collapseAngles hn φ i) (collapseAngles_pos hn hφ i) := by
          rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff]; intro j
          rw [CoareaSpace.toVec_ofVec,
            ← formalEdgeLength_collapseLiftVec_collapseIndex hn hφ i h' j, hx_lift]
          exact (mem_closedSupportCone_iff.mp (mem_closedOrthoscheme_iff.mp hx.1))
            (collapseIndex hn i j)
        ⟨⟨u', hu_sphere⟩, hu_closed⟩
      invFun := fun y ↦
        let z := (collapseLinearIsometry hn φ hφ i).sphereMap 1 y.1
        have hz_closed : z ∈ closedOrthoscheme φ hφ := by
          rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff]; intro k
          dsimp only [z]; rw [LinearIsometry.coe_sphereMap_apply, toVec_collapseLinearIsometry]
          by_cases hk : k = i
          · rw [hk, formalEdgeLength_collapseLiftVec_self hn hφ i]
          · obtain ⟨j, rfl⟩ := exists_collapseIndex_of_ne hn hk
            rw [formalEdgeLength_collapseLiftVec_collapseIndex hn hφ i]
            exact (mem_closedSupportCone_iff.mp (mem_closedOrthoscheme_iff.mp y.2)) j
        ⟨z, mem_orthoschemeFacet_iff.mpr ⟨hz_closed, by
          dsimp only [z]
          rw [LinearIsometry.coe_sphereMap_apply, toVec_collapseLinearIsometry,
            formalEdgeLength_collapseLiftVec_self hn hφ i]⟩⟩
      left_inv := fun x ↦ Subtype.ext <| Subtype.ext <| by
        rw [LinearIsometry.coe_sphereMap_apply]; dsimp only
        rw [collapseLinearIsometry_def, CoareaSpace.toVec_ofVec,
          collapseLiftVec_toVec_of_formalEdgeLength_eq_zero hn hφ i
            (mem_orthoschemeFacet_iff.mp x.2).2,
          CoareaSpace.ofVec_toVec]
      right_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
        ext j; dsimp only
        rw [CoareaSpace.toVec_ofVec, LinearIsometry.coe_sphereMap_apply,
          toVec_collapseLinearIsometry, collapseLiftVec_collapseIndex] }
  isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    have hx₁ := (mem_orthoschemeFacet_iff.mp x₁.2).2
    have hx₂ := (mem_orthoschemeFacet_iff.mp x₂.2).2
    change dist (CoareaSpace.ofVec _ _ _) (CoareaSpace.ofVec _ _ _) = dist x₁.1.1 x₂.1.1
    have hdiff : CoareaSpace.ofVec (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)
          (fun j ↦ CoareaSpace.toVec φ hφ x₁.1.1 (collapseIndex hn i j)) -
        CoareaSpace.ofVec (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)
          (fun j ↦ CoareaSpace.toVec φ hφ x₂.1.1 (collapseIndex hn i j)) =
        CoareaSpace.ofVec (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)
          (fun j ↦ CoareaSpace.toVec φ hφ (x₁.1.1 - x₂.1.1) (collapseIndex hn i j)) := by
      ext j; simp
    rw [dist_eq_norm, dist_eq_norm, hdiff, ← (collapseLinearIsometry hn φ hφ i).norm_map]
    congr 1; rw [collapseLinearIsometry_def, CoareaSpace.toVec_ofVec]
    have hl0 : formalEdgeLength φ i (CoareaSpace.toVec φ hφ (x₁.1.1 - x₂.1.1)) = 0 := by
      rw [map_sub, formalEdgeLength_sub, hx₁, hx₂, sub_self]
    rw [collapseLiftVec_toVec_of_formalEdgeLength_eq_zero hn hφ i hl0, CoareaSpace.ofVec_toVec]

/-- Definitional unfolding of `facetEquivCollapse`. -/
theorem facetEquivCollapse_apply_val {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (i : Fin n) (x : orthoschemeFacet φ hφ i) :
    (facetEquivCollapse hn φ hφ i x).1.1 =
      CoareaSpace.ofVec (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)
        (fun j ↦ CoareaSpace.toVec φ hφ x.1.1 (collapseIndex hn i j)) := by rfl

@[simp, grind =] theorem toVec_facetEquivCollapse {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (i : Fin n) (x : orthoschemeFacet φ hφ i) :
    CoareaSpace.toVec (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)
        (facetEquivCollapse hn φ hφ i x).1.1 =
      fun j ↦ CoareaSpace.toVec φ hφ x.1.1 (collapseIndex hn i j) := by
  rw [facetEquivCollapse_apply_val, CoareaSpace.toVec_ofVec]

@[simp, grind =] theorem toVec_facetEquivCollapse_symm {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (i : Fin n)
    (y : closedOrthoscheme (collapseAngles hn φ i) (collapseAngles_pos hn hφ i)) :
    CoareaSpace.toVec φ hφ ((facetEquivCollapse hn φ hφ i).symm y).1.1 =
      collapseLiftVec hn φ i (CoareaSpace.toVec _ (collapseAngles_pos hn hφ i) y.1.1) := by
  have hy : ((facetEquivCollapse hn φ hφ i).symm y).1 =
      (collapseLinearIsometry hn φ hφ i).sphereMap 1 y.1 := by rfl
  rw [congrArg Subtype.val hy, LinearIsometry.coe_sphereMap_apply, toVec_collapseLinearIsometry]

/-- `facetEquivCollapse` preserves geodesic distance `Metric.sphericalDist 1`. -/
theorem sphericalDist_facetEquivCollapse {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (i : Fin n) (x y : orthoschemeFacet φ hφ i) :
    Metric.sphericalDist 1
        (facetEquivCollapse hn φ hφ i x).1 (facetEquivCollapse hn φ hφ i y).1 =
      Metric.sphericalDist 1 x.1 y.1 := by
  have hx : ((collapseLinearIsometry hn φ hφ i).sphereMap 1
      (facetEquivCollapse hn φ hφ i x).1) = x.1 :=
    congrArg Subtype.val ((facetEquivCollapse hn φ hφ i).symm_apply_apply x)
  have hy : ((collapseLinearIsometry hn φ hφ i).sphereMap 1
      (facetEquivCollapse hn φ hφ i y).1) = y.1 :=
    congrArg Subtype.val ((facetEquivCollapse hn φ hφ i).symm_apply_apply y)
  rw [← hx, ← hy, Metric.sphericalDist_sphereMap]

end FacetCollapse

/-! ### 3. Swap gluing across the `i`-th facet -/

section SwapGluing

/-- Adjacent transposition swapping `cyclicPrev i` and `i` in `Fin n`. -/
def swapPrev {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n) := Equiv.swap (cyclicPrev i) i

/-- Definitional unfolding of `swapPrev`. -/
theorem swapPrev_def {n : ℕ} (i : Fin n) : swapPrev i = Equiv.swap (cyclicPrev i) i := by rfl

@[simp, grind =] theorem swapPrev_self {n : ℕ} (i : Fin n) : swapPrev i i = cyclicPrev i :=
  Equiv.swap_apply_right (cyclicPrev i) i

@[simp, grind =] theorem swapPrev_cyclicPrev {n : ℕ} (i : Fin n) :
    swapPrev i (cyclicPrev i) = i := Equiv.swap_apply_left (cyclicPrev i) i

@[simp, grind =] theorem swapPrev_sq {n : ℕ} (i : Fin n) : swapPrev i * swapPrev i = 1 :=
  Equiv.swap_mul_self (cyclicPrev i) i

@[simp, grind =] theorem swapPrev_inv {n : ℕ} (i : Fin n) : (swapPrev i)⁻¹ = swapPrev i :=
  Equiv.swap_inv (cyclicPrev i) i

theorem comp_swapPrev_swapPrev {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) :
    (φ ∘ swapPrev i) ∘ swapPrev i = φ := by
  ext k; simp [swapPrev_def]

/-- Swapping `φ (cyclicPrev i)` and `φ i` leaves `collapseAngles hn φ i` invariant. -/
theorem collapseAngles_comp_swapPrev {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (i : Fin n) :
    collapseAngles hn (φ ∘ swapPrev i) i = collapseAngles hn φ i := by
  ext j; rw [collapseAngles_def, collapseAngles_def]; split_ifs with hj
  · simp only [Function.comp_apply, swapPrev_cyclicPrev, swapPrev_self]; ring
  · have hne1 : collapseIndex hn i j ≠ i := collapseIndex_ne hn i j
    have hne2 : collapseIndex hn i j ≠ cyclicPrev i := fun h ↦ by
      rw [← collapseIndex_last hn i] at h
      exact hj (by have := congr_arg Fin.val (collapseIndex_injective hn i h); dsimp at this; omega)
    rw [Function.comp_apply, swapPrev_def, Equiv.swap_apply_of_ne_of_ne hne2 hne1]

private def collapseAnglesCongrEquiv {n : ℕ} (hn : 3 ≤ n) {φ₁ φ₂ : Fin n → ℝ}
    (h₁ : ∀ k, 0 < φ₁ k) (h₂ : ∀ k, 0 < φ₂ k) (i : Fin n)
    (heq : collapseAngles hn φ₁ i = collapseAngles hn φ₂ i) :
    closedOrthoscheme (collapseAngles hn φ₁ i) (collapseAngles_pos hn h₁ i) ≃ᵢ
      closedOrthoscheme (collapseAngles hn φ₂ i) (collapseAngles_pos hn h₂ i) :=
  let hc := CoareaSpace.congr (collapseAngles_pos hn h₁ i) (collapseAngles_pos hn h₂ i) heq
  { toEquiv :=
      { toFun := fun y ↦ ⟨hc.sphereEquiv 1 y.1, by
          rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff]; intro j
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply, CoareaSpace.toVec_congr, ← heq]
          exact (mem_closedSupportCone_iff.mp (mem_closedOrthoscheme_iff.mp y.2)) j⟩
        invFun := fun y ↦ ⟨hc.symm.sphereEquiv 1 y.1, by
          rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff]; intro j
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply, CoareaSpace.congr_symm,
            CoareaSpace.toVec_congr, heq]
          exact (mem_closedSupportCone_iff.mp (mem_closedOrthoscheme_iff.mp y.2)) j⟩
        left_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply]
          exact hc.symm_apply_apply y.1.1
        right_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply]
          exact hc.apply_symm_apply y.1.1 }
    isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
        LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply,
        hc.isometry.dist_eq] }

/-- Isometric facet-gluing equivalence
`orthoschemeFacet φ hφ i ≃ᵢ orthoschemeFacet (φ ∘ swapPrev i) _ i`. -/
def facetGlueEquiv {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k) (i : Fin n) :
    orthoschemeFacet φ hφ i ≃ᵢ
      orthoschemeFacet (φ ∘ swapPrev i) (fun k ↦ hφ (swapPrev i k)) i :=
  let hφ' := fun k ↦ hφ (swapPrev i k)
  let mid := collapseAnglesCongrEquiv hn hφ hφ' i (collapseAngles_comp_swapPrev hn φ i).symm
  ((facetEquivCollapse hn φ hφ i).trans mid).trans
    (facetEquivCollapse hn (φ ∘ swapPrev i) hφ' i).symm

/-- Underlying coordinate vector of `facetGlueEquiv hn φ hφ i x`. -/
@[simp, grind =] theorem toVec_facetGlueEquiv {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (i : Fin n) (x : orthoschemeFacet φ hφ i) :
    CoareaSpace.toVec (φ ∘ swapPrev i) (fun k ↦ hφ (swapPrev i k))
        ((facetGlueEquiv hn φ hφ i x).1.1) =
      collapseLiftVec hn (φ ∘ swapPrev i) i
        (fun j ↦ CoareaSpace.toVec φ hφ x.1.1 (collapseIndex hn i j)) := by
  have hdef : facetGlueEquiv hn φ hφ i x =
      (facetEquivCollapse hn (φ ∘ swapPrev i) (fun k ↦ hφ (swapPrev i k)) i).symm
        (collapseAnglesCongrEquiv hn hφ (fun k ↦ hφ (swapPrev i k)) i
          (collapseAngles_comp_swapPrev hn φ i).symm
          (facetEquivCollapse hn φ hφ i x)) := by rfl
  rw [hdef, toVec_facetEquivCollapse_symm]
  have hcoe : (collapseAnglesCongrEquiv hn hφ (fun k ↦ hφ (swapPrev i k)) i
      (collapseAngles_comp_swapPrev hn φ i).symm
      (facetEquivCollapse hn φ hφ i x)).1 =
      (CoareaSpace.congr _ _ (collapseAngles_comp_swapPrev hn φ i).symm).sphereEquiv 1
        (facetEquivCollapse hn φ hφ i x).1 := by rfl
  rw [congrArg Subtype.val hcoe, LinearIsometryEquiv.coe_sphereEquiv_apply,
    CoareaSpace.toVec_congr, toVec_facetEquivCollapse]

/-- Applying `facetGlueEquiv` for `φ ∘ swapPrev i` to `facetGlueEquiv hn φ hφ i x` recovers `x`
(under `CoareaSpace.congr` along `(φ ∘ swapPrev i) ∘ swapPrev i = φ`). -/
theorem facetGlueEquiv_involution {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (i : Fin n) (x : orthoschemeFacet φ hφ i) :
    (CoareaSpace.congr (fun k ↦ hφ (swapPrev i (swapPrev i k))) hφ
        (comp_swapPrev_swapPrev φ i)).sphereEquiv 1
      (facetGlueEquiv hn (φ ∘ swapPrev i) (fun k ↦ hφ (swapPrev i k)) i
        (facetGlueEquiv hn φ hφ i x)).1 = x.1 := by
  apply Subtype.ext; ext k
  rw [LinearIsometryEquiv.coe_sphereEquiv_apply, CoareaSpace.toVec_congr]
  have hfg := toVec_facetGlueEquiv hn (φ ∘ swapPrev i) (fun k ↦ hφ (swapPrev i k)) i
    (facetGlueEquiv hn φ hφ i x)
  change (CoareaSpace.toVec ((φ ∘ swapPrev i) ∘ swapPrev i)
      (fun k ↦ hφ (swapPrev i (swapPrev i k)))
      (facetGlueEquiv hn (φ ∘ swapPrev i) (fun k ↦ hφ (swapPrev i k)) i
        (facetGlueEquiv hn φ hφ i x)).1.1) k = CoareaSpace.toVec φ hφ x.1.1 k
  rw [hfg]
  have hcoord : (fun j ↦ CoareaSpace.toVec (φ ∘ swapPrev i) (fun m ↦ hφ (swapPrev i m))
      (facetGlueEquiv hn φ hφ i x).1.1 (collapseIndex hn i j)) =
      fun j ↦ CoareaSpace.toVec φ hφ x.1.1 (collapseIndex hn i j) := by
    ext j; rw [toVec_facetGlueEquiv, collapseLiftVec_collapseIndex]
  have h1 : collapseLiftVec hn ((φ ∘ swapPrev i) ∘ swapPrev i) i
      (fun j ↦ CoareaSpace.toVec φ hφ x.1.1 (collapseIndex hn i j)) =
      collapseLiftVec hn φ i (fun j ↦ CoareaSpace.toVec φ hφ x.1.1 (collapseIndex hn i j)) := by
    ext m; rw [collapseLiftVec_def, collapseLiftVec_def]; dsimp only
    split_ifs <;> simp
  rw [hcoord, h1, collapseLiftVec_toVec_of_formalEdgeLength_eq_zero hn hφ i
    (mem_orthoschemeFacet_iff.mp x.2).2]

/-- The `i`-th formal edge length of `facetGlueEquiv hn φ hφ i x` vanishes. -/
theorem formalEdgeLength_toVec_facetGlueEquiv_self {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) (i : Fin n) (x : orthoschemeFacet φ hφ i) :
    formalEdgeLength (φ ∘ swapPrev i) i
        (CoareaSpace.toVec (φ ∘ swapPrev i) (fun k ↦ hφ (swapPrev i k))
          (facetGlueEquiv hn φ hφ i x).1.1) = 0 :=
  (mem_orthoschemeFacet_iff.mp (facetGlueEquiv hn φ hφ i x).2).2

/-- The formal edge lengths at all `collapseIndex hn i j` are preserved by `facetGlueEquiv`. -/
theorem formalEdgeLength_toVec_facetGlueEquiv_collapseIndex {n : ℕ} (hn : 3 ≤ n)
    (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k) (i : Fin n) (x : orthoschemeFacet φ hφ i)
    (j : Fin (n - 1)) :
    formalEdgeLength (φ ∘ swapPrev i) (collapseIndex hn i j)
        (CoareaSpace.toVec (φ ∘ swapPrev i) (fun k ↦ hφ (swapPrev i k))
          (facetGlueEquiv hn φ hφ i x).1.1) =
      formalEdgeLength φ (collapseIndex hn i j) (CoareaSpace.toVec φ hφ x.1.1) := by
  have hφ' : ∀ k, 0 < (φ ∘ swapPrev i) k := fun k ↦ hφ (swapPrev i k)
  rw [toVec_facetGlueEquiv, formalEdgeLength_collapseLiftVec_collapseIndex hn hφ' i,
    collapseAngles_comp_swapPrev hn φ i,
    ← formalEdgeLength_collapseLiftVec_collapseIndex hn hφ i _ j,
    collapseLiftVec_toVec_of_formalEdgeLength_eq_zero hn hφ i
      (mem_orthoschemeFacet_iff.mp x.2).2]

/-- `facetGlueEquiv` preserves geodesic spherical distance `Metric.sphericalDist 1`. -/
theorem sphericalDist_facetGlueEquiv {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    (i : Fin n) (x y : orthoschemeFacet φ hφ i) :
    Metric.sphericalDist 1
        (facetGlueEquiv hn φ hφ i x).1 (facetGlueEquiv hn φ hφ i y).1 =
      Metric.sphericalDist 1 x.1 y.1 := by
  let hφ' := fun k ↦ hφ (swapPrev i k)
  let mid := collapseAnglesCongrEquiv hn hφ hφ' i (collapseAngles_comp_swapPrev hn φ i).symm
  let mx := mid (facetEquivCollapse hn φ hφ i x)
  let my := mid (facetEquivCollapse hn φ hφ i y)
  have hx : ((facetEquivCollapse hn (φ ∘ swapPrev i) hφ' i).symm mx).1 =
      (facetGlueEquiv hn φ hφ i x).1 := by rfl
  have hy : ((facetEquivCollapse hn (φ ∘ swapPrev i) hφ' i).symm my).1 =
      (facetGlueEquiv hn φ hφ i y).1 := by rfl
  have h1 : Metric.sphericalDist 1
      (facetGlueEquiv hn φ hφ i x).1 (facetGlueEquiv hn φ hφ i y).1 =
      Metric.sphericalDist 1 mx.1 my.1 := by
    rw [← hx, ← hy, ← sphericalDist_facetEquivCollapse hn (φ ∘ swapPrev i) hφ' i]
    simp [IsometryEquiv.apply_symm_apply]
  have h2 : Metric.sphericalDist 1 mx.1 my.1 =
      Metric.sphericalDist 1 (facetEquivCollapse hn φ hφ i x).1
        (facetEquivCollapse hn φ hφ i y).1 :=
    Metric.sphericalDist_sphereEquiv _ 1 _ _
  rw [h1, h2, sphericalDist_facetEquivCollapse hn φ hφ i x y]

end SwapGluing

/-! ### 4. Cyclic coset representatives `TilePerm` and `rotatePowIsometry` -/

section CyclicCosets

/-- Permutations of `Fin n` fixing `0`, serving as canonical coset representatives modulo cyclic
shifts. -/
abbrev TilePerm (n : ℕ) [NeZero n] : Type := {σ : Equiv.Perm (Fin n) // σ 0 = 0}

private def succEmb (m : ℕ) : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩

/-- Equivalence identifying `TilePerm (m + 1)` with `Equiv.Perm (Fin m)`. -/
def tilePermEquivPerm (m : ℕ) : TilePerm (m + 1) ≃ Equiv.Perm (Fin m) where
  toFun τ :=
    { toFun := fun j ↦
        (τ.1 (Fin.succ j)).pred fun h0 ↦ Fin.succ_ne_zero j (τ.1.injective (h0.trans τ.2.symm))
      invFun := fun j ↦
        (τ.1.symm (Fin.succ j)).pred fun h0 ↦
          Fin.succ_ne_zero j (τ.1.symm.injective (h0.trans (τ.1.symm_apply_eq.mpr τ.2.symm).symm))
      left_inv := fun j ↦ by simp [Fin.succ_pred]
      right_inv := fun j ↦ by simp [Fin.succ_pred] }
  invFun π := ⟨π.viaEmbedding (succEmb m),
    Equiv.Perm.viaEmbedding_apply_of_notMem π (succEmb m) 0
      (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)⟩
  left_inv τ := by
    apply Subtype.ext; ext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [τ.2, Equiv.Perm.viaEmbedding_apply_of_notMem]
      rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
    · dsimp only
      change ((Equiv.Perm.viaEmbedding _ (succEmb m)) (succEmb m j) : ℕ) = (τ.1 j.succ : ℕ)
      rw [Equiv.Perm.viaEmbedding_apply]; simp [succEmb, Fin.succ_pred]
  right_inv π := by
    ext j; simp only [Equiv.coe_fn_mk]
    have hvia : (π.viaEmbedding (succEmb m)) (succEmb m j) = succEmb m (π j) :=
      Equiv.Perm.viaEmbedding_apply π (succEmb m) j
    have hpred : ∀ (h : (π.viaEmbedding (succEmb m)) (Fin.succ j) ≠ 0),
        (((π.viaEmbedding (succEmb m)) (Fin.succ j)).pred h : ℕ) = (π j : ℕ) := fun h ↦ by
      rw [Fin.val_pred]
      have hv : ((π.viaEmbedding (succEmb m)) (Fin.succ j) : ℕ) = (π j : ℕ) + 1 :=
        congr_arg Fin.val hvia
      omega
    exact hpred _

/-- There are `(n - 1)!` cyclic coset representatives in `TilePerm n` (`1 ≤ n`). -/
theorem card_tilePerm {n : ℕ} [NeZero n] (_ : 1 ≤ n) :
    Fintype.card (TilePerm n) = Nat.factorial (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Nat.succ_sub_one, Fintype.card_congr (tilePermEquivPerm m), Fintype.card_perm,
    Fintype.card_fin]

/-- Cyclic shift index `(σ.symm 0).1 : ℕ` bringing `0` to `σ.symm 0`. -/
def tileShift {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : ℕ := (σ.symm 0).1

/-- Definitional unfolding of `tileShift`. -/
theorem tileShift_def {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    tileShift σ = (σ.symm 0).1 := by rfl

/-- Canonical representative in `TilePerm n` of the right-cyclic coset `σ * ⟨finRotate n⟩`. -/
def normalizeTile {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : TilePerm n :=
  ⟨σ * (finRotate n) ^ (tileShift σ), by
    rw [Equiv.Perm.mul_apply]
    have h0 : ((finRotate n) ^ (tileShift σ)) 0 = σ.symm 0 := by
      apply Fin.ext
      rw [val_finRotate_pow, Fin.val_zero, zero_add, tileShift_def,
        Nat.mod_eq_of_lt (σ.symm 0).isLt]
    rw [h0, Equiv.apply_symm_apply]⟩

/-- Definitional unfolding of `normalizeTile`. -/
theorem normalizeTile_def {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (normalizeTile σ).1 = σ * (finRotate n) ^ (tileShift σ) := by rfl

@[simp, grind =] theorem normalizeTile_of_fix {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)}
    (hσ : σ 0 = 0) : normalizeTile σ = ⟨σ, hσ⟩ := by
  apply Subtype.ext
  have hsh : tileShift σ = 0 := by
    rw [tileShift_def, (Equiv.symm_apply_eq σ).mpr hσ.symm, Fin.val_zero]
  rw [normalizeTile_def, hsh, pow_zero, mul_one]

/-- Two permutations have the same `normalizeTile` iff they differ by a power of `finRotate n`. -/
theorem normalizeTile_eq_iff {n : ℕ} [NeZero n] (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    normalizeTile σ₁ = normalizeTile σ₂ ↔
      ∃ r : ℤ, σ₁⁻¹ * σ₂ = (finRotate n) ^ r := by
  constructor
  · intro h
    have hv := congr_arg Subtype.val h
    rw [normalizeTile_def, normalizeTile_def] at hv
    refine ⟨(tileShift σ₁ : ℤ) - (tileShift σ₂ : ℤ), ?_⟩
    rw [zpow_sub, zpow_natCast, zpow_natCast]
    calc σ₁⁻¹ * σ₂ = σ₁⁻¹ * (σ₁ * (finRotate n) ^ tileShift σ₁ *
          ((finRotate n) ^ tileShift σ₂)⁻¹) := by rw [hv]; group
      _ = (finRotate n) ^ tileShift σ₁ * ((finRotate n) ^ tileShift σ₂)⁻¹ := by group
  · rintro ⟨r, hr⟩
    apply Subtype.ext
    have h1 := (normalizeTile σ₁).2
    have h2 := (normalizeTile σ₂).2
    have hdiff : ((normalizeTile σ₁).1)⁻¹ * (normalizeTile σ₂).1 =
        (finRotate n) ^ (r + (tileShift σ₂ : ℤ) - (tileShift σ₁ : ℤ)) := by
      rw [normalizeTile_def, normalizeTile_def]
      calc ((finRotate n) ^ tileShift σ₁)⁻¹ * (σ₁⁻¹ * σ₂) * (finRotate n) ^ tileShift σ₂
          = ((finRotate n) ^ (tileShift σ₁ : ℤ))⁻¹ * (finRotate n) ^ r *
              (finRotate n) ^ (tileShift σ₂ : ℤ) := by rw [hr, zpow_natCast, zpow_natCast]
        _ = (finRotate n) ^ (r + (tileShift σ₂ : ℤ) - (tileShift σ₁ : ℤ)) := by
            rw [zpow_sub, zpow_add]; group
    have hfix : (((normalizeTile σ₁).1)⁻¹ * (normalizeTile σ₂).1) 0 = 0 := by
      rw [Equiv.Perm.mul_apply, h2, Equiv.Perm.inv_eq_iff_eq, h1]
    have hk : ((finRotate n) ^ (r + (tileShift σ₂ : ℤ) - (tileShift σ₁ : ℤ))) 0 = 0 :=
      hdiff ▸ hfix
    have hid : (finRotate n) ^ (r + (tileShift σ₂ : ℤ) - (tileShift σ₁ : ℤ)) = 1 := by
      set s := r + (tileShift σ₂ : ℤ) - (tileShift σ₁ : ℤ)
      refine Equiv.Perm.ext fun x ↦ ?_
      have hx : ((finRotate n) ^ (x : ℕ)) 0 = x := by
        apply Fin.ext; rw [val_finRotate_pow, Fin.val_zero, zero_add, Nat.mod_eq_of_lt x.isLt]
      calc ((finRotate n) ^ s) x = ((finRotate n) ^ s) (((finRotate n) ^ (x : ℕ)) 0) := by
            rw [hx]
        _ = ((finRotate n) ^ (x : ℕ)) (((finRotate n) ^ s) 0) := by
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
              ← zpow_add, add_comm s]
        _ = (1 : Equiv.Perm (Fin n)) x := by rw [hk, hx]; rfl
    rw [hid] at hdiff
    exact eq_of_inv_mul_eq_one hdiff

private lemma commute_finRotate_zpow {n : ℕ} (k : ℤ) :
    Commute (finRotate n) ((finRotate n) ^ k) :=
  Commute.zpow_right (Commute.refl (finRotate n)) k

private lemma finRotate_zpow_cyclicNext {n : ℕ} (k : ℤ) (i : Fin n) :
    ((finRotate n) ^ k) (cyclicNext i) = cyclicNext (((finRotate n) ^ k) i) := by
  rw [cyclicNext_def, ← Equiv.Perm.mul_apply, (commute_finRotate_zpow k).symm.eq,
    Equiv.Perm.mul_apply, ← cyclicNext_def]

private lemma finRotate_zpow_cyclicPrev {n : ℕ} (k : ℤ) (i : Fin n) :
    ((finRotate n) ^ k) (cyclicPrev i) = cyclicPrev (((finRotate n) ^ k) i) := by
  symm; rw [cyclicPrev_eq_iff_eq_cyclicNext, ← finRotate_zpow_cyclicNext, cyclicNext_cyclicPrev]

/-- `formalEdgeLength` under simultaneous reindexing by `(finRotate n) ^ k`. -/
theorem formalEdgeLength_comp_finRotate_zpow {n : ℕ} (φ h : Fin n → ℝ) (k : ℤ) (i : Fin n) :
    formalEdgeLength (φ ∘ ⇑((finRotate n) ^ k)) i (h ∘ ⇑((finRotate n) ^ k)) =
      formalEdgeLength φ (((finRotate n) ^ k) i) h := by
  rw [formalEdgeLength_def, formalEdgeLength_def]
  simp only [Function.comp_apply, finRotate_zpow_cyclicPrev, finRotate_zpow_cyclicNext]

/-- `mixedCoarea` invariance under simultaneous reindexing by `(finRotate n) ^ k`. -/
theorem mixedCoarea_comp_finRotate_zpow {n : ℕ} (φ h₁ h₂ : Fin n → ℝ) (k : ℤ) :
    mixedCoarea (φ ∘ ⇑((finRotate n) ^ k)) (h₁ ∘ ⇑((finRotate n) ^ k))
        (h₂ ∘ ⇑((finRotate n) ^ k)) =
      mixedCoarea φ h₁ h₂ := by
  rw [mixedCoarea_apply, mixedCoarea_apply]; congr 1
  simp_rw [Function.comp_apply, formalEdgeLength_comp_finRotate_zpow]
  exact Equiv.sum_comp ((finRotate n) ^ k : Equiv.Perm (Fin n))
    fun j ↦ h₁ j * formalEdgeLength φ j h₂

/-- `coarea` invariance under simultaneous reindexing by `(finRotate n) ^ k`. -/
theorem coarea_comp_finRotate_zpow {n : ℕ} (φ h : Fin n → ℝ) (k : ℤ) :
    coarea (φ ∘ ⇑((finRotate n) ^ k)) (h ∘ ⇑((finRotate n) ^ k)) = coarea φ h := by
  rw [coarea_def, coarea_def, mixedCoarea_comp_finRotate_zpow]

/-- Direct linear isometric equivalence
`CoareaSpace φ hφ ≃ₗᵢ[ℝ] CoareaSpace (φ ∘ ⇑((finRotate n) ^ k)) _` for any `k : ℤ`. -/
def CoareaSpace.rotatePowIsometry {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (k : ℤ) :
    CoareaSpace φ hφ ≃ₗᵢ[ℝ]
      CoareaSpace (φ ∘ ⇑((finRotate n) ^ k)) (fun i ↦ hφ (((finRotate n) ^ k) i)) where
  toFun x := CoareaSpace.ofVec (φ ∘ ⇑((finRotate n) ^ k))
    (fun i ↦ hφ (((finRotate n) ^ k) i)) (CoareaSpace.toVec φ hφ x ∘ ⇑((finRotate n) ^ k))
  invFun y := CoareaSpace.ofVec φ hφ
    (CoareaSpace.toVec (φ ∘ ⇑((finRotate n) ^ k))
      (fun i ↦ hφ (((finRotate n) ^ k) i)) y ∘ ⇑((finRotate n) ^ k).symm)
  map_add' _ _ := by ext i; simp [Pi.add_apply]
  map_smul' _ _ := by ext i; simp [Pi.smul_apply]
  left_inv _ := by ext i; simp [Equiv.apply_symm_apply]
  right_inv _ := by ext i; simp [Equiv.symm_apply_apply]
  norm_map' x := by
    change ‖CoareaSpace.ofVec (φ ∘ ⇑((finRotate n) ^ k)) _
      (CoareaSpace.toVec φ hφ x ∘ ⇑((finRotate n) ^ k))‖ = ‖x‖
    rw [norm_coareaSpace_eq, norm_coareaSpace_eq, CoareaSpace.toVec_ofVec,
      coarea_comp_finRotate_zpow]

/-- Definitional forward evaluation of `CoareaSpace.rotatePowIsometry`. -/
theorem CoareaSpace.rotatePowIsometry_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (k : ℤ)
    (x : CoareaSpace φ hφ) :
    CoareaSpace.rotatePowIsometry φ hφ k x =
      CoareaSpace.ofVec (φ ∘ ⇑((finRotate n) ^ k)) (fun i ↦ hφ (((finRotate n) ^ k) i))
        (CoareaSpace.toVec φ hφ x ∘ ⇑((finRotate n) ^ k)) := by rfl

/-- Definitional inverse evaluation of `CoareaSpace.rotatePowIsometry`. -/
theorem CoareaSpace.rotatePowIsometry_symm_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (k : ℤ)
    (y : CoareaSpace (φ ∘ ⇑((finRotate n) ^ k)) (fun i ↦ hφ (((finRotate n) ^ k) i))) :
    (CoareaSpace.rotatePowIsometry φ hφ k).symm y =
      CoareaSpace.ofVec φ hφ
        (CoareaSpace.toVec (φ ∘ ⇑((finRotate n) ^ k))
          (fun i ↦ hφ (((finRotate n) ^ k) i)) y ∘ ⇑((finRotate n) ^ k).symm) := by rfl

@[simp, grind =] theorem CoareaSpace.toVec_rotatePowIsometry {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (k : ℤ) (x : CoareaSpace φ hφ) :
    CoareaSpace.toVec (φ ∘ ⇑((finRotate n) ^ k)) (fun i ↦ hφ (((finRotate n) ^ k) i))
        (CoareaSpace.rotatePowIsometry φ hφ k x) =
      CoareaSpace.toVec φ hφ x ∘ ⇑((finRotate n) ^ k) := by
  rw [CoareaSpace.rotatePowIsometry_def, CoareaSpace.toVec_ofVec]

@[simp, grind =] theorem CoareaSpace.toVec_rotatePowIsometry_symm {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (k : ℤ)
    (y : CoareaSpace (φ ∘ ⇑((finRotate n) ^ k)) (fun i ↦ hφ (((finRotate n) ^ k) i))) :
    CoareaSpace.toVec φ hφ ((CoareaSpace.rotatePowIsometry φ hφ k).symm y) =
      CoareaSpace.toVec (φ ∘ ⇑((finRotate n) ^ k)) (fun i ↦ hφ (((finRotate n) ^ k) i)) y ∘
        ⇑((finRotate n) ^ k).symm := by
  rw [CoareaSpace.rotatePowIsometry_symm_def, CoareaSpace.toVec_ofVec]

/-- Canonical linear isometric equivalence
`CoareaSpace (φ ∘ σ) _ ≃ₗᵢ[ℝ] CoareaSpace (φ ∘ (normalizeTile σ).1) _`
shifting coordinates by `tileShift σ`. -/
def tileRotateEquiv {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (σ : Equiv.Perm (Fin n)) :
    CoareaSpace (φ ∘ σ) (fun i ↦ hφ (σ i)) ≃ₗᵢ[ℝ]
      CoareaSpace (φ ∘ (normalizeTile σ).1) (fun i ↦ hφ ((normalizeTile σ).1 i)) :=
  let r := CoareaSpace.rotatePowIsometry (φ ∘ σ) (fun i ↦ hφ (σ i)) (tileShift σ : ℤ)
  have heq : (φ ∘ σ) ∘ ⇑((finRotate n) ^ (tileShift σ : ℤ)) = φ ∘ (normalizeTile σ).1 := by
    ext i; simp only [normalizeTile_def, zpow_natCast, Function.comp_apply, Equiv.Perm.mul_apply]
  r.trans (CoareaSpace.congr (fun i ↦ hφ (σ (((finRotate n) ^ (tileShift σ : ℤ)) i)))
    (fun i ↦ hφ ((normalizeTile σ).1 i)) heq)

/-- Definitional evaluation of `tileRotateEquiv`. -/
theorem tileRotateEquiv_def {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (σ : Equiv.Perm (Fin n)) (x : CoareaSpace (φ ∘ σ) (fun i ↦ hφ (σ i))) :
    CoareaSpace.toVec (φ ∘ (normalizeTile σ).1) (fun i ↦ hφ ((normalizeTile σ).1 i))
        (tileRotateEquiv φ hφ σ x) =
      CoareaSpace.toVec (φ ∘ σ) (fun i ↦ hφ (σ i)) x ∘ ⇑((finRotate n) ^ (tileShift σ)) := by
  have heq : (φ ∘ σ) ∘ ⇑((finRotate n) ^ (tileShift σ : ℤ)) = φ ∘ (normalizeTile σ).1 := by
    ext i; simp only [normalizeTile_def, zpow_natCast, Function.comp_apply, Equiv.Perm.mul_apply]
  have hcoe : tileRotateEquiv φ hφ σ x =
      CoareaSpace.congr _ _ heq
        (CoareaSpace.rotatePowIsometry (φ ∘ σ) (fun i ↦ hφ (σ i)) (tileShift σ : ℤ) x) := by rfl
  rw [hcoe, CoareaSpace.toVec_congr]
  have hrot := CoareaSpace.toVec_rotatePowIsometry (φ ∘ σ) (fun i ↦ hφ (σ i)) (tileShift σ : ℤ) x
  simpa only [zpow_natCast] using hrot

@[simp, grind =] theorem toVec_tileRotateEquiv {n : ℕ} [NeZero n] (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (σ : Equiv.Perm (Fin n))
    (x : CoareaSpace (φ ∘ σ) (fun i ↦ hφ (σ i))) :
    CoareaSpace.toVec (φ ∘ (normalizeTile σ).1) (fun i ↦ hφ ((normalizeTile σ).1 i))
        (tileRotateEquiv φ hφ σ x) =
      CoareaSpace.toVec (φ ∘ σ) (fun i ↦ hφ (σ i)) x ∘ ⇑((finRotate n) ^ (tileShift σ)) :=
  tileRotateEquiv_def φ hφ σ x

theorem formalEdgeLength_toVec_tileRotateEquiv {n : ℕ} [NeZero n]
    (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (σ : Equiv.Perm (Fin n))
    (x : CoareaSpace (φ ∘ σ) (fun i ↦ hφ (σ i))) (j : Fin n) :
    formalEdgeLength (φ ∘ (normalizeTile σ).1) j
        (CoareaSpace.toVec (φ ∘ (normalizeTile σ).1) (fun i ↦ hφ ((normalizeTile σ).1 i))
          (tileRotateEquiv φ hφ σ x)) =
      formalEdgeLength (φ ∘ σ) (((finRotate n) ^ (tileShift σ)) j)
        (CoareaSpace.toVec (φ ∘ σ) (fun i ↦ hφ (σ i)) x) := by
  have heq : (φ ∘ (normalizeTile σ).1 : Fin n → ℝ) =
      (φ ∘ σ) ∘ ⇑((finRotate n) ^ (tileShift σ : ℤ)) := by
    ext i; simp only [normalizeTile_def, zpow_natCast, Function.comp_apply, Equiv.Perm.mul_apply]
  rw [toVec_tileRotateEquiv, heq, ← zpow_natCast, formalEdgeLength_comp_finRotate_zpow]

theorem image_sphereEquiv_tileRotateEquiv_closedOrthoscheme {n : ℕ} [NeZero n] (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (σ : Equiv.Perm (Fin n)) :
    (tileRotateEquiv φ hφ σ).sphereEquiv 1 ''
        closedOrthoscheme (φ ∘ σ) (fun i ↦ hφ (σ i)) =
      closedOrthoscheme (φ ∘ (normalizeTile σ).1) (fun i ↦ hφ ((normalizeTile σ).1 i)) := by
  ext y; rw [Set.mem_image]; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff]; intro j
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, formalEdgeLength_toVec_tileRotateEquiv]
    exact (mem_closedSupportCone_iff.mp (mem_closedOrthoscheme_iff.mp hx)) _
  · intro hy
    refine ⟨((tileRotateEquiv φ hφ σ).sphereEquiv 1).symm y, ?_,
      ((tileRotateEquiv φ hφ σ).sphereEquiv 1).apply_symm_apply y⟩
    rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff]; intro j
    have hy' := (mem_closedSupportCone_iff.mp (mem_closedOrthoscheme_iff.mp hy))
      (((finRotate n) ^ (tileShift σ)).symm j)
    have hEq := formalEdgeLength_toVec_tileRotateEquiv φ hφ σ
      ((tileRotateEquiv φ hφ σ).symm y.1) (((finRotate n) ^ (tileShift σ)).symm j)
    rw [LinearIsometryEquiv.apply_symm_apply, Equiv.apply_symm_apply] at hEq
    simpa only [← hEq, LinearIsometryEquiv.sphereEquiv_symm,
      LinearIsometryEquiv.coe_sphereEquiv_apply] using hy'

end CyclicCosets

/-! ### 5. Geodesic sphere wrapper `SphericalUnit` -/

section SphericalUnit

private lemma eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

/-- Wrapper around `Metric.sphere (0 : E) 1` equipped with the intrinsic geodesic spherical
metric `Metric.sphericalDist 1`. -/
@[ext] structure SphericalUnit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Underlying point on the Euclidean unit sphere `Metric.sphere (0 : E) 1`. -/
  toSphere : Metric.sphere (0 : E) 1

private lemma dist_toSphere_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : Metric.sphere (0 : E) 1) :
    dist p q ^ 2 = 2 - 2 * Real.cos (Metric.sphericalDist 1 p q) := by
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hq : ‖(q : E)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hcos : Real.cos (Metric.sphericalDist 1 p q) = ⟪(p : E), (q : E)⟫_ℝ := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.cos_angle, hp, hq, mul_one, div_one]
  rw [hcos, Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hp, hq]; ring

private lemma dist_toSphere_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : Metric.sphere (0 : E) 1) :
    dist p q = 2 * Real.sin (Metric.sphericalDist 1 p q / 2) := by
  set θ := Metric.sphericalDist 1 p q
  have hnn : 0 ≤ θ := Metric.sphericalDist_nonneg zero_le_one p q
  have hpi : θ ≤ Real.pi := by
    simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one p q
  have hsin : 0 ≤ 2 * Real.sin (θ / 2) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hsq : dist p q ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [dist_toSphere_sq, show Metric.sphericalDist 1 p q = 2 * (θ / 2) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  exact eq_of_sq_eq_nonneg dist_nonneg hsin hsq

private lemma dist_toSphere_le_sphericalDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : Metric.sphere (0 : E) 1) :
    dist p q ≤ Metric.sphericalDist 1 p q := by
  rw [dist_toSphere_eq]
  have hle : Real.sin (Metric.sphericalDist 1 p q / 2) ≤ Metric.sphericalDist 1 p q / 2 :=
    Real.sin_le (div_nonneg (Metric.sphericalDist_nonneg zero_le_one p q) (by norm_num))
  linarith

private lemma sphericalDist_eq_arccos_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : Metric.sphere (0 : E) 1) :
    Metric.sphericalDist 1 p q = Real.arccos (1 - dist p q ^ 2 / 2) := by
  have hcos : 1 - dist p q ^ 2 / 2 = Real.cos (Metric.sphericalDist 1 p q) := by
    rw [dist_toSphere_sq]; ring
  rw [hcos, Real.arccos_cos (Metric.sphericalDist_nonneg zero_le_one p q)
    (by simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one p q)]

/-- Openness characterization for the topology induced on `SphericalUnit E` from
`Metric.sphere (0 : E) 1` in terms of `Metric.sphericalDist 1`-balls. -/
theorem isOpen_sphericalUnit_induced_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Set (SphericalUnit E)) :
    @IsOpen (SphericalUnit E) (TopologicalSpace.induced SphericalUnit.toSphere inferInstance) s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y : SphericalUnit E,
        Metric.sphericalDist 1 x.toSphere y.toSphere < ε → y ∈ s := by
  constructor
  · intro hs x hx
    rw [isOpen_induced_iff] at hs; obtain ⟨U, hU, rfl⟩ := hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x.toSphere hx
    refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
    exact lt_of_le_of_lt
      (by simpa [dist_comm] using dist_toSphere_le_sphericalDist x.toSphere y.toSphere) hy
  · intro hs
    rw [isOpen_induced_iff]
    refine ⟨SphericalUnit.mk ⁻¹' s, Metric.isOpen_iff.mpr fun p hp ↦ ?_, by ext ⟨p⟩; rfl⟩
    obtain ⟨ε, hε, hball⟩ := hs ⟨p⟩ hp
    let g : ℝ → ℝ := fun r ↦ Real.arccos (1 - r ^ 2 / 2)
    have hnhds : g ⁻¹' Set.Iio ε ∈ nhds (0 : ℝ) :=
      (isOpen_Iio.preimage (Real.continuous_arccos.comp (by fun_prop))).mem_nhds
        (by simpa [g] using hε)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ, hδ, fun q hq ↦ hball ⟨q⟩ ?_⟩
    rw [sphericalDist_eq_arccos_dist]
    exact hδ_ball (by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm] using hq)

/-- Geodesic `MetricSpace` structure on `SphericalUnit E` with distance `Metric.sphericalDist 1`,
inducing the same topology as `Metric.sphere (0 : E) 1`. -/
@[instance_reducible]
instance instMetricSpaceSphericalUnit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    MetricSpace (SphericalUnit E) :=
  @MetricSpace.ofDistTopology (SphericalUnit E)
    (TopologicalSpace.induced SphericalUnit.toSphere inferInstance)
    (fun x y ↦ Metric.sphericalDist 1 x.toSphere y.toSphere)
    (fun x ↦ Metric.sphericalDist_self zero_le_one x.toSphere)
    (fun x y ↦ Metric.sphericalDist_comm 1 x.toSphere y.toSphere)
    (fun x y z ↦ Metric.sphericalDist_triangle zero_le_one x.toSphere y.toSphere z.toSphere)
    (isOpen_sphericalUnit_induced_iff)
    (fun x y h ↦ SphericalUnit.ext
      ((Metric.sphericalDist_eq_zero_iff one_pos x.toSphere y.toSphere).mp h))

/-- Distance formula on `SphericalUnit E`. -/
@[simp, grind =] theorem SphericalUnit.dist_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : SphericalUnit E) :
    dist x y = Metric.sphericalDist 1 x.toSphere y.toSphere := by rfl

/-- Canonical homeomorphism `SphericalUnit E ≃ₜ Metric.sphere (0 : E) 1`. -/
def SphericalUnit.homeomorphSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SphericalUnit E ≃ₜ Metric.sphere (0 : E) 1 where
  toFun := SphericalUnit.toSphere
  invFun := SphericalUnit.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε, hε, fun y hy ↦ lt_of_le_of_lt (dist_toSphere_le_sphericalDist y.toSphere x.toSphere) hy⟩
  continuous_invFun := Metric.continuous_iff.mpr fun p ε hε ↦ by
    let g : ℝ → ℝ := fun r ↦ Real.arccos (1 - r ^ 2 / 2)
    have hnhds : g ⁻¹' Set.Iio ε ∈ nhds (0 : ℝ) :=
      (isOpen_Iio.preimage (Real.continuous_arccos.comp (by fun_prop))).mem_nhds
        (by simpa [g] using hε)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    rw [SphericalUnit.dist_def, sphericalDist_eq_arccos_dist]
    exact hδ_ball (by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg dist_nonneg] using hq)

@[simp, grind =] theorem SphericalUnit.homeomorphSphere_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : SphericalUnit E) :
    SphericalUnit.homeomorphSphere E x = x.toSphere := by rfl

@[simp, grind =] theorem SphericalUnit.homeomorphSphere_symm_apply {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Metric.sphere (0 : E) 1) :
    (SphericalUnit.homeomorphSphere E).symm p = ⟨p⟩ := by rfl

/-- `SphericalUnit E` is compact whenever `E` is finite-dimensional over `ℝ`. -/
instance instCompactSpaceSphericalUnit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : CompactSpace (SphericalUnit E) := by
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  exact (SphericalUnit.homeomorphSphere E).symm.compactSpace

/-- Isometric equivalence `SphericalUnit E ≃ᵢ SphericalUnit F` induced by a linear isometric
equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
def sphericalUnitEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) : SphericalUnit E ≃ᵢ SphericalUnit F where
  toEquiv :=
    { toFun := fun x ↦ ⟨e.sphereEquiv 1 x.toSphere⟩
      invFun := fun y ↦ ⟨(e.sphereEquiv 1).symm y.toSphere⟩
      left_inv := fun x ↦ SphericalUnit.ext ((e.sphereEquiv 1).symm_apply_apply x.toSphere)
      right_inv := fun y ↦ SphericalUnit.ext ((e.sphereEquiv 1).apply_symm_apply y.toSphere) }
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [SphericalUnit.dist_def, SphericalUnit.dist_def, Metric.sphericalDist_sphereEquiv]

/-- Definitional unfolding of `sphericalUnitEquiv`. -/
theorem sphericalUnitEquiv_def {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (x : SphericalUnit E) :
    sphericalUnitEquiv e x = ⟨e.sphereEquiv 1 x.toSphere⟩ := by rfl

@[simp, grind =] theorem toSphere_sphericalUnitEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (x : SphericalUnit E) :
    (sphericalUnitEquiv e x).toSphere = e.sphereEquiv 1 x.toSphere := by rfl

@[simp, grind =] theorem sphericalUnitEquiv_symm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    (sphericalUnitEquiv e).symm = sphericalUnitEquiv e.symm := by
  ext y
  change ((e.sphereEquiv 1).symm y.toSphere : E) = (e.symm.sphereEquiv 1 y.toSphere : E)
  rw [LinearIsometryEquiv.sphereEquiv_symm]

end SphericalUnit

end
end Papers.arxiv_1111_3511
