module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Papers.arxiv_1111_3511.FacetGluing

import Mathlib.Topology.Order.IntermediateValue

/-!
# Codimension-2 Cone Angles and the Equilateral Bijection

This module formalizes the codimension-2 face geometry and cone-angle computations from Section 7
(`Spherical cone-manifolds`) of François Fillastre, *Polygons of the Lorentzian plane and
spherical simplexes* (`arXiv:1111.3511v2`), under standard Lean axioms:

1. **Non-singular codimension-2 face `N` (`4 ≤ n`)**: for non-adjacent facets `i` and `j`,
   `swapPrev i` and `swapPrev j` commute (`swapPrev_comm_of_nonadj`), the four adjacent-swap
   products `codim2NPerm i j` project to four pairwise distinct cyclic coset tiles in `TilePerm n`
   (`injective_codim2NTile`), their interior dihedral angles at `(i, j)` are all `π / 2` and sum
   to `2 * π` (`sum_dihedralAngle_codim2N`), and the codimension-2 face
   `orthoschemeFacet φ hφ i ∩ orthoschemeFacet φ hφ j` is isometric for both Euclidean and
   geodesic spherical distance to the doubly collapsed `(n - 2)`-orthoscheme
   (`codim2NFaceEquivCollapse`, `sphericalDist_codim2NFaceEquivCollapse`).
2. **Singular codimension-2 face `S` and cone angle `Θ` (`4 ≤ n`)**: for adjacent facets `k` and
   `cyclicNext k`, the six permutations `codim2SPerm hn k` of `{cyclicPrev k, k, cyclicNext k}`
   project to six pairwise distinct tiles in `TilePerm n` (`injective_codim2STile`), their
   dihedral angles sum to `coneAngleS (φ (cyclicPrev k)) (φ k) (φ (cyclicNext k))`
   (`sum_dihedralAngle_codim2S`), the half-angle cosine satisfies the exact hyperbolic identity
   `cos_coneAngleS_div_two`, `coneAngleS a b c ∈ (2 * π, 3 * π)` (`coneAngleS_mem_Ioo`), and
   `coneAngleS a b c ≠ 2 * π / m` for every `m : ℕ` (`coneAngleS_ne_two_pi_div_nat`).
3. **Equilateral specialization (`φ_i = φ`)**: `equilateralCosHalf`,
   `cos_coneAngleS_equilateral_div_two`, the bijections `bijOn_equilateralCosHalf`,
   `bijOn_coneAngleS_equilateral`, and `bijOn_acuteDihedral_equilateral`, and the non-orbifold
   corollary `coneAngleS_equilateral_ne_two_pi_div_nat`.

## Main declarations

- `swapPrev_comm_of_nonadj`, `codim2NPerm`, `injective_codim2NTile`,
  `dihedralAngle_codim2N`, `sum_dihedralAngle_codim2N`, `collapsePreimage`,
  `codim2NFaceEquivCollapse`, `sphericalDist_codim2NFaceEquivCollapse`.
- `codim2SEmb`, `codim2SPerm`, `injective_codim2STile`, `acuteDihedral`, `coneAngleS`,
  `orthoschemeDihedralAngle_cyclicNext_eq_acuteDihedral`, `sum_dihedralAngle_codim2S`,
  `acuteDihedral_mem_Ioo`, `cos_coneAngleS_div_two`, `coneAngleS_mem_Ioo`,
  `coneAngleS_ne_two_pi_div_nat`.
- `equilateralCosHalf`, `cos_coneAngleS_equilateral_div_two`, `bijOn_equilateralCosHalf`,
  `bijOn_coneAngleS_equilateral`, `bijOn_acuteDihedral_equilateral`,
  `coneAngleS_equilateral_ne_two_pi_div_nat`.

## Source correspondence

- `polymink3b.tex` (`arXiv:1111.3511v2`), Section 7 (`Spherical
  cone-manifolds`, lines 656–684).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1111_3511

noncomputable section

/-! ### 0. Cyclic rotation helpers -/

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
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((finRotate m.succ ^ k) x).isLt)
          (fun heq ↦ hlast (Fin.ext heq))
      have hmod : ((finRotate m.succ ^ k) x : ℕ) + 1 < m.succ := by omega
      change (((finRotate m.succ ^ k) x : ℕ) + 1) = ((x : ℕ) + (k + 1)) % m.succ
      rw [show (x : ℕ) + (k + 1) = (x : ℕ) + k + 1 by omega,
        Nat.add_mod ((x : ℕ) + k) 1 m.succ, ← ih, Nat.mod_eq_of_lt (by omega : 1 < m.succ),
        Nat.mod_eq_of_lt hmod]

private lemma finRotate_zpow_cyclicNext {n : ℕ} (r : ℤ) (x : Fin n) :
    ((finRotate n) ^ r) (cyclicNext x) = cyclicNext (((finRotate n) ^ r) x) := by
  rw [cyclicNext_def, ← Equiv.Perm.mul_apply,
    (Commute.zpow_right (Commute.refl (finRotate n)) r).symm.eq,
    Equiv.Perm.mul_apply, ← cyclicNext_def]

private lemma finRotate_zpow_eq_one_of_fix {n : ℕ} [NeZero n] {r : ℤ} {x : Fin n}
    (hx : ((finRotate n) ^ r) x = x) : (finRotate n) ^ r = 1 := by
  refine Equiv.Perm.ext fun y ↦ ?_
  set d : ℕ := ((y : ℕ) + n - (x : ℕ)) % n
  have hxy : ((finRotate n) ^ d) x = y := by
    apply Fin.ext
    rw [val_finRotate_pow]
    have hxn : (x : ℕ) < n := x.isLt
    have hyn : (y : ℕ) < n := y.isLt
    have hadd : ((x : ℕ) + ((y : ℕ) + n - (x : ℕ)) % n) % n =
        ((x : ℕ) + ((y : ℕ) + n - (x : ℕ))) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hadd, show (x : ℕ) + ((y : ℕ) + n - (x : ℕ)) = (y : ℕ) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hyn]
  calc ((finRotate n) ^ r) y = ((finRotate n) ^ r) (((finRotate n) ^ d) x) := by rw [hxy]
    _ = ((finRotate n) ^ d) (((finRotate n) ^ r) x) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
          ← zpow_add, add_comm r]
    _ = (1 : Equiv.Perm (Fin n)) y := by rw [hx, hxy]; rfl

/-! ### 1. Codimension-2 non-singular face `N` (`4 ≤ n`) -/

section Codim2N

/-- For non-adjacent indices `i` and `j`, the adjacent transpositions `swapPrev i` and
`swapPrev j` have disjoint supports and therefore commute. -/
theorem swapPrev_comm_of_nonadj {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hni : i ≠ cyclicNext j) (hpi : i ≠ cyclicPrev j) :
    swapPrev i * swapPrev j = swapPrev j * swapPrev i := by
  have hci_j : cyclicPrev i ≠ j := fun h ↦ hni (cyclicPrev_eq_iff_eq_cyclicNext.mp h)
  have hci_cj : cyclicPrev i ≠ cyclicPrev j := fun h ↦ hij (cyclicPrev_injective n h)
  refine Equiv.Perm.ext fun k ↦ ?_
  simp only [Equiv.Perm.mul_apply, swapPrev_def]
  by_cases h1 : k = cyclicPrev i
  · subst h1
    rw [Equiv.swap_apply_of_ne_of_ne hci_cj hci_j, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hpi hij]
  · by_cases h2 : k = i
    · subst h2
      rw [Equiv.swap_apply_of_ne_of_ne hpi hij, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hci_cj hci_j]
    · by_cases h3 : k = cyclicPrev j
      · subst h3
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hci_j.symm hij.symm,
          Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left]
      · by_cases h4 : k = j
        · subst h4
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hci_cj.symm hpi.symm,
            Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne h3 h4]

/-- The four permutations around the non-singular codimension-2 face `N` indexed by
`b : Bool × Bool`, applying `swapPrev i` when `b.1` holds and `swapPrev j` when `b.2` holds. -/
def codim2NPerm {n : ℕ} (i j : Fin n) (b : Bool × Bool) : Equiv.Perm (Fin n) :=
  (if b.1 then swapPrev i else 1) * (if b.2 then swapPrev j else 1)

/-- Definitional unfolding of `codim2NPerm`. -/
theorem codim2NPerm_def {n : ℕ} (i j : Fin n) (b : Bool × Bool) :
    codim2NPerm i j b =
      (if b.1 then swapPrev i else 1) * (if b.2 then swapPrev j else 1) := by rfl

private lemma codim2NPerm_inv_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hni : i ≠ cyclicNext j) (hpi : i ≠ cyclicPrev j) (b₁ b₂ : Bool × Bool) :
    (codim2NPerm i j b₁)⁻¹ * codim2NPerm i j b₂ =
      codim2NPerm i j (xor b₁.1 b₂.1, xor b₁.2 b₂.2) := by
  have hcomm := swapPrev_comm_of_nonadj hij hni hpi
  have hinv_mul : ∀ (k : Fin n) (a₁ a₂ : Bool),
      (if a₁ then swapPrev k else 1)⁻¹ * (if a₂ then swapPrev k else 1) =
        if xor a₁ a₂ then swapPrev k else 1 := fun k a₁ a₂ ↦ by
    cases a₁ <;> cases a₂ <;> simp [swapPrev_sq]
  have hcomm_if : ∀ (a c : Bool),
      (if c then swapPrev j else 1)⁻¹ * (if a then swapPrev i else 1) =
        (if a then swapPrev i else 1) * (if c then swapPrev j else 1)⁻¹ := fun a c ↦ by
    cases a <;> cases c <;> simp [hcomm]
  rw [codim2NPerm_def, codim2NPerm_def, codim2NPerm_def, mul_inv_rev]
  calc (if b₁.2 then swapPrev j else 1)⁻¹ * (if b₁.1 then swapPrev i else 1)⁻¹ *
        ((if b₂.1 then swapPrev i else 1) * (if b₂.2 then swapPrev j else 1))
      = (if b₁.2 then swapPrev j else 1)⁻¹ *
          ((if b₁.1 then swapPrev i else 1)⁻¹ * (if b₂.1 then swapPrev i else 1)) *
          (if b₂.2 then swapPrev j else 1) := by group
    _ = (if b₁.2 then swapPrev j else 1)⁻¹ * (if xor b₁.1 b₂.1 then swapPrev i else 1) *
          (if b₂.2 then swapPrev j else 1) := by rw [hinv_mul i]
    _ = (if xor b₁.1 b₂.1 then swapPrev i else 1) *
          ((if b₁.2 then swapPrev j else 1)⁻¹ * (if b₂.2 then swapPrev j else 1)) := by
          rw [hcomm_if, mul_assoc]
    _ = (if xor b₁.1 b₂.1 then swapPrev i else 1) *
          (if xor b₁.2 b₂.2 then swapPrev j else 1) := by rw [hinv_mul j]

private lemma not_finRotate_zpow_of_swap_adjacent {n : ℕ} (hn : 3 ≤ n) {σ : Equiv.Perm (Fin n)}
    {k : Fin n} (hk1 : σ k = cyclicPrev k) (hk2 : σ (cyclicPrev k) = k) :
    ∀ r : ℤ, σ ≠ (finRotate n) ^ r := by
  intro r h
  have hnext := finRotate_zpow_cyclicNext r (cyclicPrev k)
  rw [← h, cyclicNext_cyclicPrev, hk1, hk2] at hnext
  exact cyclicPrev_ne_cyclicNext hn k hnext

/-- For `4 ≤ n` and non-adjacent `i, j`, the four permutations `codim2NPerm i j` project via
`normalizeTile` to four pairwise distinct cyclic coset tiles in `TilePerm n`. -/
theorem injective_codim2NTile {n : ℕ} [NeZero n] (hn : 4 ≤ n) {i j : Fin n}
    (hij : i ≠ j) (hni : i ≠ cyclicNext j) (hpi : i ≠ cyclicPrev j) :
    Function.Injective (fun b : Bool × Bool ↦ normalizeTile (codim2NPerm i j b)) := by
  have hci_j : cyclicPrev i ≠ j := fun h ↦ hni (cyclicPrev_eq_iff_eq_cyclicNext.mp h)
  have hci_cj : cyclicPrev i ≠ cyclicPrev j := fun h ↦ hij (cyclicPrev_injective n h)
  intro b₁ b₂ hEq
  rw [normalizeTile_eq_iff, codim2NPerm_inv_mul hij hni hpi] at hEq
  rcases hEq with ⟨r, hr⟩
  rcases b₁ with ⟨a₁, c₁⟩; rcases b₂ with ⟨a₂, c₂⟩
  have hfalse : ∀ x y : Bool, codim2NPerm i j (x, y) = (finRotate n) ^ r →
      x = false ∧ y = false := by
    intro x y hxy
    cases x <;> cases y
    · exact ⟨rfl, rfl⟩
    · exfalso
      simp only [codim2NPerm_def, Bool.false_eq_true, ↓reduceIte, one_mul] at hxy
      exact not_finRotate_zpow_of_swap_adjacent (by omega)
        (swapPrev_self j) (swapPrev_cyclicPrev j) r hxy
    · exfalso
      simp only [codim2NPerm_def, Bool.false_eq_true, ↓reduceIte, mul_one] at hxy
      exact not_finRotate_zpow_of_swap_adjacent (by omega)
        (swapPrev_self i) (swapPrev_cyclicPrev i) r hxy
    · exfalso
      simp only [codim2NPerm_def, ↓reduceIte] at hxy
      have hi1 : (swapPrev i * swapPrev j) i = cyclicPrev i := by
        rw [Equiv.Perm.mul_apply, swapPrev_def j, Equiv.swap_apply_of_ne_of_ne hpi hij,
          swapPrev_self]
      have hi2 : (swapPrev i * swapPrev j) (cyclicPrev i) = i := by
        rw [Equiv.Perm.mul_apply, swapPrev_def j, Equiv.swap_apply_of_ne_of_ne hci_cj hci_j,
          swapPrev_cyclicPrev]
      exact not_finRotate_zpow_of_swap_adjacent (by omega) hi1 hi2 r hxy
  obtain ⟨hx, hy⟩ := hfalse _ _ hr
  cases a₁ <;> cases a₂ <;> cases c₁ <;> cases c₂ <;> simp_all

/-- Each of the four orthoschemes meeting along the non-singular codimension-2 face `N` has
interior dihedral angle `π / 2` between facets `i` and `j`. -/
theorem dihedralAngle_codim2N {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    {i j : Fin n} (hij : i ≠ j) (hni : i ≠ cyclicNext j) (hpi : i ≠ cyclicPrev j)
    (b : Bool × Bool) :
    orthoschemeDihedralAngle (φ ∘ codim2NPerm i j b) (fun _ ↦ hφ _) i j = Real.pi / 2 := by
  rw [orthoschemeDihedralAngle_comm]
  exact orthoschemeDihedralAngle_of_nonadj (φ ∘ codim2NPerm i j b) (fun _ ↦ hφ _) hij hpi hni

/-- The total cone angle around the non-singular codimension-2 face `N` is `4 * (π / 2) = 2 * π`,
confirming that `N` is metrically non-singular. -/
theorem sum_dihedralAngle_codim2N {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    {i j : Fin n} (hij : i ≠ j) (hni : i ≠ cyclicNext j) (hpi : i ≠ cyclicPrev j) :
    ∑ b : Bool × Bool,
      orthoschemeDihedralAngle (φ ∘ codim2NPerm i j b) (fun _ ↦ hφ _) i j = 2 * Real.pi := by
  have hterm : ∀ b : Bool × Bool,
      orthoschemeDihedralAngle (φ ∘ codim2NPerm i j b) (fun _ ↦ hφ _) i j = Real.pi / 2 :=
    dihedralAngle_codim2N φ hφ hij hni hpi
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul]
  norm_num; ring

/-- Unique index in `Fin (n - 1)` mapped to `j` by `collapseIndex hn i` when `j ≠ i`. -/
def collapsePreimage {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : j ≠ i) : Fin (n - 1) :=
  ⟨(((finRotate n) ^ ((i : ℕ) + 1)).symm j).1, by
    have : NeZero n := ⟨by omega⟩
    set q := ((finRotate n) ^ ((i : ℕ) + 1)).symm j
    have hq_lt : (q : ℕ) < n := q.isLt
    have hne : (q : ℕ) ≠ n - 1 := by
      intro hlast
      have hq_eq : q = ⟨n - 1, by omega⟩ := Fin.ext hlast
      have hj : j = ((finRotate n) ^ ((i : ℕ) + 1)) ⟨n - 1, by omega⟩ :=
        (Equiv.symm_apply_eq _).mp hq_eq
      have hi : ((finRotate n) ^ ((i : ℕ) + 1)) ⟨n - 1, by omega⟩ = i := by
        apply Fin.ext; rw [val_finRotate_pow]; dsimp only
        rw [show n - 1 + ((i : ℕ) + 1) = (i : ℕ) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]
      exact hij (hj.trans hi)
    omega⟩

/-- Applying `collapseIndex hn i` to `collapsePreimage hn hij` recovers `j`. -/
@[simp, grind =] theorem collapseIndex_collapsePreimage {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (hij : j ≠ i) :
    collapseIndex hn i (collapsePreimage hn hij) = j := by
  rw [collapseIndex_def]
  change ((finRotate n) ^ ((i : ℕ) + 1)) (((finRotate n) ^ ((i : ℕ) + 1)).symm j) = j
  exact Equiv.apply_symm_apply _ j

/-- Double-collapse isometry identifying the codimension-2 face
`orthoschemeFacet φ hφ i ∩ orthoschemeFacet φ hφ j` (`i ≠ j`, `4 ≤ n`) with the doubly collapsed
`(n - 2)`-orthoscheme obtained by applying `facetEquivCollapse` at `i` and then at
`collapsePreimage _ hij.symm`. -/
def codim2NFaceEquivCollapse {n : ℕ} (hn : 4 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ k, 0 < φ k)
    {i j : Fin n} (hij : i ≠ j) :
    (orthoschemeFacet φ hφ i ∩ orthoschemeFacet φ hφ j :
        Set (Metric.sphere (0 : CoareaSpace φ hφ) 1)) ≃ᵢ
      closedOrthoscheme
        (collapseAngles (by omega : 3 ≤ n - 1)
          (collapseAngles (by omega : 3 ≤ n) φ i)
          (collapsePreimage (by omega : 3 ≤ n) hij.symm))
        (collapseAngles_pos (by omega : 3 ≤ n - 1)
          (collapseAngles_pos (by omega : 3 ≤ n) hφ i)
          (collapsePreimage (by omega : 3 ≤ n) hij.symm)) :=
  let hn3 : 3 ≤ n := by omega
  let hn4 : 3 ≤ n - 1 := by omega
  let j' := collapsePreimage hn3 hij.symm
  let φ₁ := collapseAngles hn3 φ i
  let hφ₁ := collapseAngles_pos hn3 hφ i
  let e₁ := facetEquivCollapse hn3 φ hφ i
  let e₂ := facetEquivCollapse hn4 φ₁ hφ₁ j'
  let restrictEquiv :
      (orthoschemeFacet φ hφ i ∩ orthoschemeFacet φ hφ j :
          Set (Metric.sphere (0 : CoareaSpace φ hφ) 1)) ≃ᵢ
        orthoschemeFacet φ₁ hφ₁ j' :=
    { toEquiv :=
        { toFun := fun x ↦
            ⟨(e₁ ⟨x.1, x.2.1⟩).1, mem_orthoschemeFacet_iff.mpr ⟨(e₁ ⟨x.1, x.2.1⟩).2, by
              have hxi := (mem_orthoschemeFacet_iff.mp x.2.1).2
              have hxj := (mem_orthoschemeFacet_iff.mp x.2.2).2
              have hlift := collapseLiftVec_toVec_of_formalEdgeLength_eq_zero hn3 hφ i hxi
              have hto := toVec_facetEquivCollapse hn3 φ hφ i ⟨x.1, x.2.1⟩
              rw [hto, ← formalEdgeLength_collapseLiftVec_collapseIndex hn3 hφ i _ j', hlift,
                collapseIndex_collapsePreimage hn3 hij.symm]
              exact hxj⟩⟩
          invFun := fun y ↦
            let z := e₁.symm ⟨y.1, (mem_orthoschemeFacet_iff.mp y.2).1⟩
            ⟨z.1, z.2, mem_orthoschemeFacet_iff.mpr ⟨(mem_orthoschemeFacet_iff.mp z.2).1, by
              have hyj := (mem_orthoschemeFacet_iff.mp y.2).2
              have hz_to := toVec_facetEquivCollapse_symm hn3 φ hφ i
                ⟨y.1, (mem_orthoschemeFacet_iff.mp y.2).1⟩
              rw [← collapseIndex_collapsePreimage hn3 hij.symm, hz_to,
                formalEdgeLength_collapseLiftVec_collapseIndex hn3 hφ i]
              exact hyj⟩⟩
          left_inv := fun x ↦ Subtype.ext <| by
            dsimp only
            exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x.1, x.2.1⟩)
          right_inv := fun y ↦ Subtype.ext <| by
            dsimp only
            exact congrArg Subtype.val
              (e₁.apply_symm_apply ⟨y.1, (mem_orthoschemeFacet_iff.mp y.2).1⟩) }
      isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦
        e₁.isometry.dist_eq ⟨x₁.1, x₁.2.1⟩ ⟨x₂.1, x₂.2.1⟩ }
  restrictEquiv.trans e₂

/-- `codim2NFaceEquivCollapse` preserves geodesic spherical distance `Metric.sphericalDist 1`. -/
theorem sphericalDist_codim2NFaceEquivCollapse {n : ℕ} (hn : 4 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ k, 0 < φ k) {i j : Fin n} (hij : i ≠ j)
    (x y : (orthoschemeFacet φ hφ i ∩ orthoschemeFacet φ hφ j :
      Set (Metric.sphere (0 : CoareaSpace φ hφ) 1))) :
    Metric.sphericalDist 1
        (codim2NFaceEquivCollapse hn φ hφ hij x).1
        (codim2NFaceEquivCollapse hn φ hφ hij y).1 =
      Metric.sphericalDist 1 x.1 y.1 := by
  have hstep : ∀ z : (orthoschemeFacet φ hφ i ∩ orthoschemeFacet φ hφ j :
      Set (Metric.sphere (0 : CoareaSpace φ hφ) 1)),
      (codim2NFaceEquivCollapse hn φ hφ hij z).1 =
        (facetEquivCollapse (by omega : 3 ≤ n - 1)
          (collapseAngles (by omega : 3 ≤ n) φ i)
          (collapseAngles_pos (by omega : 3 ≤ n) hφ i)
          (collapsePreimage (by omega : 3 ≤ n) hij.symm)
          ⟨(facetEquivCollapse (by omega : 3 ≤ n) φ hφ i ⟨z.1, z.2.1⟩).1,
            mem_orthoschemeFacet_iff.mpr
              ⟨(facetEquivCollapse (by omega : 3 ≤ n) φ hφ i ⟨z.1, z.2.1⟩).2, by
                have hzi := (mem_orthoschemeFacet_iff.mp z.2.1).2
                have hzj := (mem_orthoschemeFacet_iff.mp z.2.2).2
                have hlift := collapseLiftVec_toVec_of_formalEdgeLength_eq_zero
                  (by omega : 3 ≤ n) hφ i hzi
                rw [toVec_facetEquivCollapse,
                  ← formalEdgeLength_collapseLiftVec_collapseIndex (by omega : 3 ≤ n) hφ i,
                  hlift, collapseIndex_collapsePreimage]
                exact hzj⟩⟩).1 := fun _ ↦ rfl
  rw [hstep x, hstep y, sphericalDist_facetEquivCollapse]
  exact sphericalDist_facetEquivCollapse (by omega : 3 ≤ n) φ hφ i ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩

end Codim2N

/-! ### 2. Codimension-2 singular face `S` and cone angle `Θ` (`4 ≤ n`) -/

section Codim2S

/-- Three-element embedding `Fin 3 ↪ Fin n` selecting the consecutive triple
`(cyclicPrev k, k, cyclicNext k)` for `4 ≤ n`. -/
def codim2SEmb {n : ℕ} (hn : 4 ≤ n) (k : Fin n) : Fin 3 ↪ Fin n where
  toFun := ![cyclicPrev k, k, cyclicNext k]
  inj' := by
    have h1 : cyclicPrev k ≠ k := cyclicPrev_ne_self (by omega) k
    have h2 : cyclicNext k ≠ k := cyclicNext_ne_self (by omega) k
    have h3 : cyclicPrev k ≠ cyclicNext k := cyclicPrev_ne_cyclicNext (by omega) k
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h1
    · exact absurd hab h3
    · exact absurd hab.symm h1
    · rfl
    · exact absurd hab.symm h2
    · exact absurd hab.symm h3
    · exact absurd hab h2
    · rfl

/-- Definitional evaluation of `codim2SEmb`. -/
@[simp, grind =] theorem codim2SEmb_zero {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    codim2SEmb hn k 0 = cyclicPrev k := by rfl

@[simp, grind =] theorem codim2SEmb_one {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    codim2SEmb hn k 1 = k := by rfl

@[simp, grind =] theorem codim2SEmb_two {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    codim2SEmb hn k 2 = cyclicNext k := by rfl

/-- Embedding of `Equiv.Perm (Fin 3)` into `Equiv.Perm (Fin n)` acting on the three consecutive
indices `{cyclicPrev k, k, cyclicNext k}` and fixing all other indices. -/
def codim2SPerm {n : ℕ} (hn : 4 ≤ n) (k : Fin n) (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin n) :=
  π.viaEmbedding (codim2SEmb hn k)

/-- Definitional unfolding of `codim2SPerm`. -/
theorem codim2SPerm_def {n : ℕ} (hn : 4 ≤ n) (k : Fin n) (π : Equiv.Perm (Fin 3)) :
    codim2SPerm hn k π = π.viaEmbedding (codim2SEmb hn k) := by rfl

private lemma cyclicNext_cyclicNext_notMem_range {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    cyclicNext (cyclicNext k) ∉ Set.range (codim2SEmb hn k) := by
  have : NeZero n := ⟨by omega⟩
  rintro ⟨j, hj⟩
  have hpow : ∀ m : ℕ, (((finRotate n) ^ m) k : ℕ) = ((k : ℕ) + m) % n :=
    fun m ↦ val_finRotate_pow m k
  have h2 : cyclicNext (cyclicNext k) = ((finRotate n) ^ 2) k := by
    rw [pow_two, Equiv.Perm.mul_apply, cyclicNext_def, cyclicNext_def]
  fin_cases j
  · simp only [Fin.zero_eta, codim2SEmb_zero] at hj
    have h3 : ((finRotate n) ^ 3) k = k := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', Equiv.Perm.mul_apply, ← h2, ← hj,
        ← cyclicNext_def, cyclicNext_cyclicPrev]
    have hv := congr_arg Fin.val h3
    rw [hpow 3] at hv
    have hk := k.isLt
    by_cases hlt : (k : ℕ) + 3 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · simp only [Fin.mk_one, codim2SEmb_one] at hj
    have hv := congr_arg Fin.val (hj.trans h2)
    rw [hpow 2] at hv
    have hk := k.isLt
    by_cases hlt : (k : ℕ) + 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · simp only [Fin.reduceFinMk, codim2SEmb_two] at hj
    exact cyclicNext_ne_self (by omega) (cyclicNext k) hj.symm

/-- For `4 ≤ n`, the six permutations `codim2SPerm hn k` project via `normalizeTile` to six
pairwise distinct cyclic coset tiles in `TilePerm n`. -/
theorem injective_codim2STile {n : ℕ} [NeZero n] (hn : 4 ≤ n) (k : Fin n) :
    Function.Injective (fun π : Equiv.Perm (Fin 3) ↦ normalizeTile (codim2SPerm hn k π)) := by
  intro π₁ π₂ hEq
  rw [normalizeTile_eq_iff] at hEq
  rcases hEq with ⟨r, hr⟩
  have hhom : (codim2SPerm hn k π₁)⁻¹ * codim2SPerm hn k π₂ =
      codim2SPerm hn k (π₁⁻¹ * π₂) := by
    simp only [codim2SPerm_def, ← Equiv.Perm.viaEmbeddingHom_apply, ← map_inv, ← map_mul]
  rw [hhom] at hr
  have hfix : ((finRotate n) ^ r) (cyclicNext (cyclicNext k)) = cyclicNext (cyclicNext k) := by
    rw [← hr, codim2SPerm_def]
    exact Equiv.Perm.viaEmbedding_apply_of_notMem _ (codim2SEmb hn k) _
      (cyclicNext_cyclicNext_notMem_range hn k)
  have hid : (finRotate n) ^ r = 1 := finRotate_zpow_eq_one_of_fix hfix
  rw [hid] at hr
  have h1 : π₁⁻¹ * π₂ = 1 := by
    refine Equiv.Perm.ext fun j ↦ ?_
    apply (codim2SEmb hn k).injective
    have hj := Equiv.Perm.viaEmbedding_apply (π₁⁻¹ * π₂) (codim2SEmb hn k) j
    rw [← codim2SPerm_def, hr] at hj
    exact hj.symm
  exact eq_of_inv_mul_eq_one h1

/-- Adjacent acute dihedral angle `arccos √(sinh a * sinh c / (sinh (a + b) * sinh (b + c)))`
for three consecutive hyperbolic dihedral angles `(a, b, c)`. -/
def acuteDihedral (a b c : ℝ) : ℝ :=
  Real.arccos (Real.sqrt (Real.sinh a * Real.sinh c / (Real.sinh (a + b) * Real.sinh (b + c))))

/-- Definitional unfolding of `acuteDihedral`. -/
theorem acuteDihedral_def (a b c : ℝ) :
    acuteDihedral a b c =
      Real.arccos
        (Real.sqrt (Real.sinh a * Real.sinh c / (Real.sinh (a + b) * Real.sinh (b + c)))) := by
  rfl

/-- Symmetry of `acuteDihedral` in its outer arguments `a` and `c`. -/
theorem acuteDihedral_comm (a b c : ℝ) : acuteDihedral a b c = acuteDihedral c b a := by
  rw [acuteDihedral_def, acuteDihedral_def]
  congr 2; rw [mul_comm (Real.sinh a), add_comm a b, add_comm b c, mul_comm (Real.sinh (b + a))]

/-- Total cone angle `Θ = 2 * (θ₁ + θ₂ + θ₃)` around the codimension-2 singular face `S`
corresponding to three consecutive angles `(a, b, c)`. -/
def coneAngleS (a b c : ℝ) : ℝ :=
  2 * (acuteDihedral a b c + acuteDihedral b c a + acuteDihedral c a b)

/-- Definitional unfolding of `coneAngleS`. -/
theorem coneAngleS_def (a b c : ℝ) :
    coneAngleS a b c = 2 * (acuteDihedral a b c + acuteDihedral b c a + acuteDihedral c a b) := by
  rfl

/-- For `3 ≤ n`, the adjacent interior dihedral angle
`orthoschemeDihedralAngle φ hφ k (cyclicNext k)` equals
`acuteDihedral (φ (cyclicPrev k)) (φ k) (φ (cyclicNext k))`. -/
theorem orthoschemeDihedralAngle_cyclicNext_eq_acuteDihedral {n : ℕ} (hn : 3 ≤ n)
    (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (k : Fin n) :
    orthoschemeDihedralAngle φ hφ k (cyclicNext k) =
      acuteDihedral (φ (cyclicPrev k)) (φ k) (φ (cyclicNext k)) := by
  rw [acuteDihedral_def, ← cos_orthoschemeDihedralAngle_cyclicNext hn φ hφ k]
  have hmem := orthoschemeDihedralAngle_mem_Icc φ hφ k (cyclicNext k)
  exact (Real.arccos_cos hmem.1 hmem.2).symm

private lemma sum_perm_fin3_acuteDihedral (v : Fin 3 → ℝ) :
    ∑ π : Equiv.Perm (Fin 3), acuteDihedral (v (π 0)) (v (π 1)) (v (π 2)) =
      coneAngleS (v 0) (v 1) (v 2) := by
  let p1 : Equiv.Perm (Fin 3) := 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p6 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p1, p2, p3, p4, p5, p6} := by
    decide
  rw [huniv]
  have h12 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h23 : p2 ∉ ({p3, p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h34 : p3 ∉ ({p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h45 : p4 ∉ ({p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h56 : p5 ∉ ({p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34,
    Finset.sum_insert h45, Finset.sum_insert h56, Finset.sum_singleton]
  have hp1 : (p1 0, p1 1, p1 2) = (0, 1, 2) := by decide
  have hp2 : (p2 0, p2 1, p2 2) = (2, 1, 0) := by decide
  have hp3 : (p3 0, p3 1, p3 2) = (0, 2, 1) := by decide
  have hp4 : (p4 0, p4 1, p4 2) = (1, 2, 0) := by decide
  have hp5 : (p5 0, p5 1, p5 2) = (1, 0, 2) := by decide
  have hp6 : (p6 0, p6 1, p6 2) = (2, 0, 1) := by decide
  simp only [Prod.mk.injEq] at hp1 hp2 hp3 hp4 hp5 hp6
  rw [hp1.1, hp1.2.1, hp1.2.2, hp2.1, hp2.2.1, hp2.2.2, hp3.1, hp3.2.1, hp3.2.2,
    hp4.1, hp4.2.1, hp4.2.2, hp5.1, hp5.2.1, hp5.2.2, hp6.1, hp6.2.1, hp6.2.2,
    coneAngleS_def, acuteDihedral_comm (v 2) (v 1) (v 0),
    acuteDihedral_comm (v 0) (v 2) (v 1), acuteDihedral_comm (v 1) (v 0) (v 2)]
  ring

/-- The sum of the six adjacent interior dihedral angles around the singular codimension-2 face
`S` equals `coneAngleS (φ (cyclicPrev k)) (φ k) (φ (cyclicNext k))`. -/
theorem sum_dihedralAngle_codim2S {n : ℕ} (hn : 4 ≤ n) (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (k : Fin n) :
    ∑ π : Equiv.Perm (Fin 3),
      orthoschemeDihedralAngle (φ ∘ codim2SPerm hn k π) (fun _ ↦ hφ _) k (cyclicNext k) =
        coneAngleS (φ (cyclicPrev k)) (φ k) (φ (cyclicNext k)) := by
  have hterm : ∀ π : Equiv.Perm (Fin 3),
      orthoschemeDihedralAngle (φ ∘ codim2SPerm hn k π) (fun _ ↦ hφ _) k (cyclicNext k) =
        acuteDihedral (φ (codim2SEmb hn k (π 0))) (φ (codim2SEmb hn k (π 1)))
          (φ (codim2SEmb hn k (π 2))) := by
    intro π
    rw [orthoschemeDihedralAngle_cyclicNext_eq_acuteDihedral (by omega)]
    have h0 : codim2SPerm hn k π (cyclicPrev k) = codim2SEmb hn k (π 0) :=
      Equiv.Perm.viaEmbedding_apply π (codim2SEmb hn k) 0
    have h1 : codim2SPerm hn k π k = codim2SEmb hn k (π 1) :=
      Equiv.Perm.viaEmbedding_apply π (codim2SEmb hn k) 1
    have h2 : codim2SPerm hn k π (cyclicNext k) = codim2SEmb hn k (π 2) :=
      Equiv.Perm.viaEmbedding_apply π (codim2SEmb hn k) 2
    simp only [Function.comp_apply, h0, h1, h2]
  simp only [hterm]
  simpa only [Function.comp_apply, codim2SEmb_zero, codim2SEmb_one, codim2SEmb_two] using
    sum_perm_fin3_acuteDihedral (φ ∘ codim2SEmb hn k)

private lemma sinh_triple_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < Real.sinh a ∧ 0 < Real.sinh b ∧ 0 < Real.sinh c ∧
      0 < Real.sinh (a + b) ∧ 0 < Real.sinh (b + c) ∧ 0 < Real.sinh (c + a) ∧
      0 < Real.sinh (a + b + c) :=
  ⟨Real.sinh_pos_iff.mpr ha, Real.sinh_pos_iff.mpr hb, Real.sinh_pos_iff.mpr hc,
    Real.sinh_pos_iff.mpr (add_pos ha hb), Real.sinh_pos_iff.mpr (add_pos hb hc),
    Real.sinh_pos_iff.mpr (add_pos hc ha),
    Real.sinh_pos_iff.mpr (add_pos (add_pos ha hb) hc)⟩

private lemma acuteDihedral_arg_mem_Ioo {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sqrt (Real.sinh a * Real.sinh c / (Real.sinh (a + b) * Real.sinh (b + c))) ∈
      Set.Ioo 0 1 := by
  obtain ⟨hsa, hsb, hsc, hsab, hsbc, _, hsabc⟩ := sinh_triple_pos ha hb hc
  have hdiff := sinh_add_mul_sinh_add_sub_sinh_mul_sinh a b c
  refine ⟨by positivity, ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (mul_pos hsab hsbc)]
  nlinarith [mul_pos hsb hsabc]

/-- For positive `a, b, c`, `acuteDihedral a b c` lies strictly in `(0, π / 2)`. -/
theorem acuteDihedral_mem_Ioo {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    acuteDihedral a b c ∈ Set.Ioo 0 (Real.pi / 2) := by
  have harg := acuteDihedral_arg_mem_Ioo ha hb hc
  rw [acuteDihedral_def, Set.mem_Ioo]
  refine ⟨Real.arccos_pos.mpr harg.2, ?_⟩
  rw [← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by linarith) harg.1 (by linarith [harg.2])

private lemma cos_acuteDihedral {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.cos (acuteDihedral a b c) =
      Real.sqrt (Real.sinh a * Real.sinh c / (Real.sinh (a + b) * Real.sinh (b + c))) := by
  have harg := acuteDihedral_arg_mem_Ioo ha hb hc
  rw [acuteDihedral_def, Real.cos_arccos (by linarith [harg.1]) harg.2.le]

private lemma sin_acuteDihedral {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sin (acuteDihedral a b c) =
      Real.sqrt (Real.sinh b * Real.sinh (a + b + c) /
        (Real.sinh (a + b) * Real.sinh (b + c))) := by
  obtain ⟨hsa, _, hsc, hsab, hsbc, _, _⟩ := sinh_triple_pos ha hb hc
  rw [acuteDihedral_def, Real.sin_arccos, Real.sq_sqrt (by positivity)]
  congr 1
  rw [one_sub_div (mul_pos hsab hsbc).ne', sinh_add_mul_sinh_add_sub_sinh_mul_sinh]

/-- Closed-form cosine identity for the half cone angle `Θ / 2` around the singular codimension-2
face `S`. -/
theorem cos_coneAngleS_div_two {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.cos (coneAngleS a b c / 2) =
      (Real.sinh a * Real.sinh b * Real.sinh c -
        Real.sinh (a + b + c) *
          (Real.sinh a * Real.sinh b + Real.sinh b * Real.sinh c +
            Real.sinh c * Real.sinh a)) /
      (Real.sinh (a + b) * Real.sinh (b + c) * Real.sinh (c + a)) := by
  obtain ⟨hsa, hsb, hsc, hsab, hsbc, hsca, hsabc⟩ := sinh_triple_pos ha hb hc
  have hhalf : coneAngleS a b c / 2 =
      acuteDihedral a b c + acuteDihedral b c a + acuteDihedral c a b := by
    rw [coneAngleS_def]; ring
  rw [hhalf, Real.cos_add, Real.cos_add, Real.sin_add]
  have hc1 := cos_acuteDihedral ha hb hc
  have hc2 := cos_acuteDihedral hb hc ha
  have hc3 := cos_acuteDihedral hc ha hb
  have hs1 := sin_acuteDihedral ha hb hc
  have hs2 := sin_acuteDihedral hb hc ha
  have hs3 := sin_acuteDihedral hc ha hb
  rw [show b + c + a = a + b + c by ring] at hs2
  rw [show c + a + b = a + b + c by ring] at hs3
  have hsqrt3 : ∀ {x y z w : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w → x * y * z = w ^ 2 →
      Real.sqrt x * Real.sqrt y * Real.sqrt z = w := fun hx hy hz hw hxyz ↦ by
    rw [← Real.sqrt_mul hx, ← Real.sqrt_mul (mul_nonneg hx hy), hxyz, Real.sqrt_sq hw]
  have ht1 : Real.cos (acuteDihedral a b c) * Real.cos (acuteDihedral b c a) *
      Real.cos (acuteDihedral c a b) =
      Real.sinh a * Real.sinh b * Real.sinh c /
        (Real.sinh (a + b) * Real.sinh (b + c) * Real.sinh (c + a)) := by
    rw [hc1, hc2, hc3]
    refine hsqrt3 (by positivity) (by positivity) (by positivity) (by positivity) ?_
    field_simp [hsab.ne', hsbc.ne', hsca.ne']
  have ht2 : Real.sin (acuteDihedral a b c) * Real.sin (acuteDihedral b c a) *
      Real.cos (acuteDihedral c a b) =
      Real.sinh (a + b + c) * (Real.sinh b * Real.sinh c) /
        (Real.sinh (a + b) * Real.sinh (b + c) * Real.sinh (c + a)) := by
    rw [hs1, hs2, hc3]
    refine hsqrt3 (by positivity) (by positivity) (by positivity) (by positivity) ?_
    field_simp [hsab.ne', hsbc.ne', hsca.ne']
  have ht3 : Real.sin (acuteDihedral a b c) * Real.cos (acuteDihedral b c a) *
      Real.sin (acuteDihedral c a b) =
      Real.sinh (a + b + c) * (Real.sinh a * Real.sinh b) /
        (Real.sinh (a + b) * Real.sinh (b + c) * Real.sinh (c + a)) := by
    rw [hs1, hc2, hs3]
    refine hsqrt3 (by positivity) (by positivity) (by positivity) (by positivity) ?_
    field_simp [hsab.ne', hsbc.ne', hsca.ne']
  have ht4 : Real.cos (acuteDihedral a b c) * Real.sin (acuteDihedral b c a) *
      Real.sin (acuteDihedral c a b) =
      Real.sinh (a + b + c) * (Real.sinh c * Real.sinh a) /
        (Real.sinh (a + b) * Real.sinh (b + c) * Real.sinh (c + a)) := by
    rw [hc1, hs2, hs3]
    refine hsqrt3 (by positivity) (by positivity) (by positivity) (by positivity) ?_
    field_simp [hsab.ne', hsbc.ne', hsca.ne']
  calc (Real.cos (acuteDihedral a b c) * Real.cos (acuteDihedral b c a) -
          Real.sin (acuteDihedral a b c) * Real.sin (acuteDihedral b c a)) *
        Real.cos (acuteDihedral c a b) -
      (Real.sin (acuteDihedral a b c) * Real.cos (acuteDihedral b c a) +
          Real.cos (acuteDihedral a b c) * Real.sin (acuteDihedral b c a)) *
        Real.sin (acuteDihedral c a b)
      = Real.cos (acuteDihedral a b c) * Real.cos (acuteDihedral b c a) *
          Real.cos (acuteDihedral c a b) -
        Real.sin (acuteDihedral a b c) * Real.sin (acuteDihedral b c a) *
          Real.cos (acuteDihedral c a b) -
        Real.sin (acuteDihedral a b c) * Real.cos (acuteDihedral b c a) *
          Real.sin (acuteDihedral c a b) -
        Real.cos (acuteDihedral a b c) * Real.sin (acuteDihedral b c a) *
          Real.sin (acuteDihedral c a b) := by ring
    _ = (Real.sinh a * Real.sinh b * Real.sinh c -
          Real.sinh (a + b + c) *
            (Real.sinh a * Real.sinh b + Real.sinh b * Real.sinh c +
              Real.sinh c * Real.sinh a)) /
        (Real.sinh (a + b) * Real.sinh (b + c) * Real.sinh (c + a)) := by
        rw [ht1, ht2, ht3, ht4]; ring

private lemma sinh_add_lt_sinh_add_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sinh x + Real.sinh y < Real.sinh (x + y) := by
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hcx : 1 < Real.cosh x := Real.one_lt_cosh.mpr hx.ne'
  have hcy : 1 < Real.cosh y := Real.one_lt_cosh.mpr hy.ne'
  rw [Real.sinh_add]
  nlinarith

/-- For all positive `(a, b, c)`, the singular cone angle `coneAngleS a b c` lies strictly in
`(2 * π, 3 * π)`. -/
theorem coneAngleS_mem_Ioo {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    coneAngleS a b c ∈ Set.Ioo (2 * Real.pi) (3 * Real.pi) := by
  have h1 := acuteDihedral_mem_Ioo ha hb hc
  have h2 := acuteDihedral_mem_Ioo hb hc ha
  have h3 := acuteDihedral_mem_Ioo hc ha hb
  rw [coneAngleS_def, Set.mem_Ioo]
  refine ⟨?_, by linarith [h1.2, h2.2, h3.2]⟩
  obtain ⟨hsa, hsb, hsc, hsab, hsbc, hsca, hsabc⟩ := sinh_triple_pos ha hb hc
  set r := Real.sqrt (Real.sinh c * Real.sinh b / (Real.sinh (c + a) * Real.sinh (a + b)))
  have hr_pos : 0 < r := by positivity
  have hcc : Real.cos (acuteDihedral a b c) * Real.cos (acuteDihedral b c a) =
      Real.sinh a / Real.sinh (b + c) * r := by
    rw [cos_acuteDihedral ha hb hc, cos_acuteDihedral hb hc ha,
      ← Real.sqrt_mul (by positivity)]
    have hfac : Real.sinh a * Real.sinh c / (Real.sinh (a + b) * Real.sinh (b + c)) *
        (Real.sinh b * Real.sinh a / (Real.sinh (b + c) * Real.sinh (c + a))) =
        (Real.sinh a / Real.sinh (b + c)) ^ 2 *
          (Real.sinh c * Real.sinh b / (Real.sinh (c + a) * Real.sinh (a + b))) := by
      field_simp [hsab.ne', hsbc.ne', hsca.ne']
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hss : Real.sin (acuteDihedral a b c) * Real.sin (acuteDihedral b c a) =
      Real.sinh (a + b + c) / Real.sinh (b + c) * r := by
    rw [sin_acuteDihedral ha hb hc, sin_acuteDihedral hb hc ha,
      show b + c + a = a + b + c by ring, ← Real.sqrt_mul (by positivity)]
    have hfac : Real.sinh b * Real.sinh (a + b + c) / (Real.sinh (a + b) * Real.sinh (b + c)) *
        (Real.sinh c * Real.sinh (a + b + c) / (Real.sinh (b + c) * Real.sinh (c + a))) =
        (Real.sinh (a + b + c) / Real.sinh (b + c)) ^ 2 *
          (Real.sinh c * Real.sinh b / (Real.sinh (c + a) * Real.sinh (a + b))) := by
      field_simp [hsab.ne', hsbc.ne', hsca.ne']
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcos_sum : Real.cos (acuteDihedral a b c + acuteDihedral b c a) +
      Real.cos (acuteDihedral c a b) =
      (Real.sinh a + Real.sinh (b + c) - Real.sinh (a + b + c)) / Real.sinh (b + c) * r := by
    rw [Real.cos_add, hcc, hss, cos_acuteDihedral hc ha hb]
    change Real.sinh a / Real.sinh (b + c) * r -
        Real.sinh (a + b + c) / Real.sinh (b + c) * r + r = _
    field_simp [hsbc.ne']; ring
  have hsinh_lt : Real.sinh a + Real.sinh (b + c) < Real.sinh (a + b + c) := by
    rw [show a + b + c = a + (b + c) by ring]
    exact sinh_add_lt_sinh_add_add ha (add_pos hb hc)
  have hneg : Real.cos (acuteDihedral a b c + acuteDihedral b c a) <
      Real.cos (Real.pi - acuteDihedral c a b) := by
    rw [Real.cos_pi_sub]
    have hmul : (Real.sinh a + Real.sinh (b + c) - Real.sinh (a + b + c)) /
        Real.sinh (b + c) * r < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hsinh_lt) hsbc) hr_pos
    linarith
  have hpi_lt : Real.pi - acuteDihedral c a b < acuteDihedral a b c + acuteDihedral b c a := by
    by_contra! hle
    have hcos_le : Real.cos (Real.pi - acuteDihedral c a b) ≤
        Real.cos (acuteDihedral a b c + acuteDihedral b c a) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
        ⟨by linarith [h3.2, Real.pi_pos], by linarith [h3.1]⟩ hle
    linarith
  linarith

/-- Non-orbifold property: for all positive `a, b, c` and every `m : ℕ`, the singular cone angle
`coneAngleS a b c` is never of the orbifold form `2 * π / m`. -/
theorem coneAngleS_ne_two_pi_div_nat {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (m : ℕ) : coneAngleS a b c ≠ 2 * Real.pi / (m : ℝ) := by
  have hgt : 2 * Real.pi < coneAngleS a b c := (coneAngleS_mem_Ioo ha hb hc).1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, div_zero]
    linarith [Real.pi_pos]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hle : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi :=
      div_le_self (by linarith [Real.pi_pos]) hm1
    linarith

end Codim2S

/-! ### 3. Equilateral specialization (`φ_i = φ`) -/

section Equilateral

/-- Right-hand side `-(2 * cosh φ ^ 2 + sinh φ ^ 2) / (2 * cosh φ ^ 3)` of the equilateral
half cone-angle cosine formula. -/
def equilateralCosHalf (φ : ℝ) : ℝ :=
  -(2 * Real.cosh φ ^ 2 + Real.sinh φ ^ 2) / (2 * Real.cosh φ ^ 3)

/-- Definitional unfolding of `equilateralCosHalf`. -/
theorem equilateralCosHalf_def (φ : ℝ) :
    equilateralCosHalf φ = -(2 * Real.cosh φ ^ 2 + Real.sinh φ ^ 2) / (2 * Real.cosh φ ^ 3) := by
  rfl

/-- In the equilateral case `a = b = c = φ > 0`, `cos (coneAngleS φ φ φ / 2)` simplifies to
`equilateralCosHalf φ`. -/
theorem cos_coneAngleS_equilateral_div_two {φ : ℝ} (hφ : 0 < φ) :
    Real.cos (coneAngleS φ φ φ / 2) = equilateralCosHalf φ := by
  rw [cos_coneAngleS_div_two hφ hφ hφ, equilateralCosHalf_def]
  have hs : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  have hc : 0 < Real.cosh φ := Real.cosh_pos φ
  have h2 : Real.sinh (φ + φ) = 2 * Real.sinh φ * Real.cosh φ := by
    rw [Real.sinh_add]; ring
  have h3 : Real.sinh (φ + φ + φ) =
      Real.sinh φ * (3 * Real.cosh φ ^ 2 + Real.sinh φ ^ 2) := by
    rw [Real.sinh_add (φ + φ) φ, Real.sinh_add φ φ, Real.cosh_add φ φ]; ring
  rw [h2, h3]
  have hden : 2 * Real.sinh φ * Real.cosh φ ≠ 0 := by positivity
  have hch : 2 * Real.cosh φ ^ 3 ≠ 0 := by positivity
  field_simp [hden, hch]
  linear_combination -Real.cosh_sq_sub_sinh_sq φ

private lemma equilateralCosHalf_eq_poly (φ : ℝ) :
    equilateralCosHalf φ = ((Real.cosh φ)⁻¹ ^ 3 - 3 * (Real.cosh φ)⁻¹) / 2 := by
  rw [equilateralCosHalf_def]
  have hc : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have hs2 : Real.sinh φ ^ 2 = Real.cosh φ ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq φ]
  rw [hs2]
  field_simp [hc]
  ring

private lemma strictMonoOn_cosh_Ioi : StrictMonoOn Real.cosh (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Real.cosh_eq, Real.cosh_eq]
  have he1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have hsum : 0 < x + y := add_pos hx hy
  have hneg : Real.exp (-(x + y)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hprod : 0 < (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) :=
    mul_pos (sub_pos.mpr he1) (sub_pos.mpr hneg)
  have hdiff : Real.exp y + Real.exp (-y) - (Real.exp x + Real.exp (-x)) =
      (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) := by
    have h1 : Real.exp y * Real.exp (-(x + y)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp x * Real.exp (-(x + y)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  linarith

private lemma strictMonoOn_equilateralCosHalf :
    StrictMonoOn equilateralCosHalf (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [equilateralCosHalf_eq_poly x, equilateralCosHalf_eq_poly y]
  have hcx : 1 < Real.cosh x := Real.one_lt_cosh.mpr (Set.mem_Ioi.mp hx).ne'
  have hcy : 1 < Real.cosh y := Real.one_lt_cosh.mpr (Set.mem_Ioi.mp hy).ne'
  have hlt : Real.cosh x < Real.cosh y := strictMonoOn_cosh_Ioi hx hy hxy
  set u := (Real.cosh x)⁻¹
  set v := (Real.cosh y)⁻¹
  have hu0 : 0 < u := inv_pos.mpr (by linarith)
  have hv0 : 0 < v := inv_pos.mpr (by linarith)
  have hu1 : u < 1 := inv_lt_one_of_one_lt₀ hcx
  have hv1 : v < 1 := inv_lt_one_of_one_lt₀ hcy
  have hvu : v < u := (inv_lt_inv₀ (by linarith) (by linarith)).mpr hlt
  have hquad : v ^ 2 + v * u + u ^ 2 < 3 := by nlinarith
  have hfac : (v ^ 3 - 3 * v) - (u ^ 3 - 3 * u) = (u - v) * (3 - (v ^ 2 + v * u + u ^ 2)) := by
    ring
  nlinarith

/-- `equilateralCosHalf` is a bijection from `(0, ∞)` onto `(-1, 0)`. -/
theorem bijOn_equilateralCosHalf :
    Set.BijOn equilateralCosHalf (Set.Ioi 0) (Set.Ioo (-1) 0) := by
  refine ⟨?_, strictMonoOn_equilateralCosHalf.injOn, ?_⟩
  · intro φ hφ
    rw [equilateralCosHalf_eq_poly φ, Set.mem_Ioo]
    have hc : 1 < Real.cosh φ := Real.one_lt_cosh.mpr (Set.mem_Ioi.mp hφ).ne'
    set u := (Real.cosh φ)⁻¹
    have hu0 : 0 < u := inv_pos.mpr (by linarith)
    have hu1 : u < 1 := inv_lt_one_of_one_lt₀ hc
    constructor
    · have hpos : 0 < (u - 1) ^ 2 * (u + 2) :=
        mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
      linarith
    · have hu3 : u ^ 3 < u := by nlinarith [sq_nonneg u]
      linarith
  · intro y hy
    rcases hy with ⟨hy1, hy0⟩
    have hcont : Continuous equilateralCosHalf := by
      have hne : ∀ φ : ℝ, 2 * Real.cosh φ ^ 3 ≠ 0 := fun φ ↦ by
        have := Real.cosh_pos φ; positivity
      exact (Continuous.neg ((Real.continuous_cosh.pow 2).const_mul 2 |>.add
        (Real.continuous_sinh.pow 2))).div ((Real.continuous_cosh.pow 3).const_mul 2) hne
    set b : ℝ := -3 / y
    have hb_pos : 0 < b := div_pos_of_neg_of_neg (by norm_num) hy0
    have hf0 : equilateralCosHalf 0 = -1 := by
      rw [equilateralCosHalf_def, Real.cosh_zero, Real.sinh_zero]; norm_num
    have hfb : y < equilateralCosHalf b := by
      rw [equilateralCosHalf_eq_poly b]
      have hcb_gt : b < 2 * Real.cosh b := by
        rw [Real.cosh_eq]
        have hexp := Real.add_one_le_exp b
        have hneg : 0 < Real.exp (-b) := Real.exp_pos (-b)
        linarith
      have hcb_pos : 0 < Real.cosh b := Real.cosh_pos b
      have hu_pos : 0 < (Real.cosh b)⁻¹ := inv_pos.mpr hcb_pos
      have hinv : (2 * Real.cosh b)⁻¹ < b⁻¹ := (inv_lt_inv₀ (by linarith) hb_pos).mpr hcb_gt
      have hyb : -3 * b⁻¹ = y := by
        simp only [b, inv_div]; field_simp [hy0.ne]
      have hstep : -3 * (2 * Real.cosh b)⁻¹ = -(3 * (Real.cosh b)⁻¹) / 2 := by
        field_simp [hcb_pos.ne']
      have hcub : 0 < (Real.cosh b)⁻¹ ^ 3 / 2 := by positivity
      linarith [mul_lt_mul_of_neg_left hinv (by norm_num : (-3 : ℝ) < 0)]
    have hmem : y ∈ Set.Icc (equilateralCosHalf 0) (equilateralCosHalf b) := ⟨by linarith, hfb.le⟩
    obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Icc hb_pos.le hcont.continuousOn hmem
    refine ⟨φ, ?_, hφ_eq⟩
    rw [Set.mem_Ioi]
    rcases hφ_mem.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, hf0] at hφ_eq; linarith
    · exact hpos

/-- In the equilateral case `φ_i = φ`, the singular cone angle `φ ↦ coneAngleS φ φ φ` is a
bijection from `(0, ∞)` onto `(2 * π, 3 * π)`. -/
theorem bijOn_coneAngleS_equilateral :
    Set.BijOn (fun φ ↦ coneAngleS φ φ φ) (Set.Ioi 0) (Set.Ioo (2 * Real.pi) (3 * Real.pi)) := by
  have hcos_inj : Set.InjOn (fun Θ ↦ Real.cos (Θ / 2)) (Set.Ioo (2 * Real.pi) (3 * Real.pi)) := by
    intro x hx y hy hxy
    have hx' : 2 * Real.pi - x / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩
    have hy' : 2 * Real.pi - y / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hy.2, Real.pi_pos], by linarith [hy.1]⟩
    have hcos_eq : Real.cos (2 * Real.pi - x / 2) = Real.cos (2 * Real.pi - y / 2) := by
      simpa [Real.cos_two_pi_sub] using hxy
    have heq := Real.strictAntiOn_cos.injOn hx' hy' hcos_eq
    linarith
  refine ⟨fun φ hφ ↦ coneAngleS_mem_Ioo hφ hφ hφ, ?_, ?_⟩
  · intro φ₁ hφ₁ φ₂ hφ₂ hEq
    dsimp only at hEq
    refine bijOn_equilateralCosHalf.injOn hφ₁ hφ₂ ?_
    rw [← cos_coneAngleS_equilateral_div_two hφ₁, ← cos_coneAngleS_equilateral_div_two hφ₂, hEq]
  · intro Θ hΘ
    have hcos_mem : Real.cos (Θ / 2) ∈ Set.Ioo (-1) 0 := by
      have ht : 2 * Real.pi - Θ / 2 ∈ Set.Ioo (Real.pi / 2) Real.pi :=
        ⟨by linarith [hΘ.2], by linarith [hΘ.1]⟩
      rw [← Real.cos_two_pi_sub (Θ / 2), Set.mem_Ioo]
      refine ⟨?_, ?_⟩
      · rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ ht.2
      · rw [← Real.cos_pi_div_two]
        exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩ ht.1
    obtain ⟨φ, hφ, hφ_eq⟩ := bijOn_equilateralCosHalf.surjOn hcos_mem
    refine ⟨φ, hφ, hcos_inj (coneAngleS_mem_Ioo hφ hφ hφ) hΘ ?_⟩
    dsimp only
    rw [cos_coneAngleS_equilateral_div_two hφ, hφ_eq]

/-- In the equilateral case `φ_i = φ`, the adjacent acute dihedral angle `φ ↦ acuteDihedral φ φ φ`
is a bijection from `(0, ∞)` onto `(π / 3, π / 2)`. -/
theorem bijOn_acuteDihedral_equilateral :
    Set.BijOn (fun φ ↦ acuteDihedral φ φ φ) (Set.Ioi 0) (Set.Ioo (Real.pi / 3) (Real.pi / 2)) := by
  have h6 : ∀ φ : ℝ, coneAngleS φ φ φ = 6 * acuteDihedral φ φ φ := fun φ ↦ by
    rw [coneAngleS_def]; ring
  refine ⟨fun φ hφ ↦ ?_, fun φ₁ hφ₁ φ₂ hφ₂ hEq ↦ ?_, fun θ hθ ↦ ?_⟩
  · have h := coneAngleS_mem_Ioo hφ hφ hφ
    rw [h6 φ, Set.mem_Ioo] at h
    exact ⟨by linarith, by linarith⟩
  · dsimp only at hEq
    exact bijOn_coneAngleS_equilateral.injOn hφ₁ hφ₂ (by rw [h6 φ₁, h6 φ₂, hEq])
  · have h6θ : 6 * θ ∈ Set.Ioo (2 * Real.pi) (3 * Real.pi) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    obtain ⟨φ, hφ, hφ_eq⟩ := bijOn_coneAngleS_equilateral.surjOn h6θ
    dsimp only at hφ_eq
    exact ⟨φ, hφ, by rw [h6 φ] at hφ_eq; linarith⟩

/-- Equilateral non-orbifold corollary: for every `φ > 0` and every `m : ℕ`, the equilateral
singular cone angle `coneAngleS φ φ φ` is never of the form `2 * π / m`. -/
theorem coneAngleS_equilateral_ne_two_pi_div_nat {φ : ℝ} (hφ : 0 < φ) (m : ℕ) :
    coneAngleS φ φ φ ≠ 2 * Real.pi / (m : ℝ) :=
  coneAngleS_ne_two_pi_div_nat hφ hφ hφ m

end Equilateral

end

end Papers.arxiv_1111_3511
