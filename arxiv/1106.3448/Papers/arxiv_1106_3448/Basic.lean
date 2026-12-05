module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Krebbers, Bas Spitters, "Type
   classes for efficient exact real arithmetic in Coq", arXiv:1106.3448 (v3),
   https://arxiv.org/abs/1106.3448, DOI: https://doi.org/10.2168/LMCS-9(1:1)2013. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.PseudoOrder
public import PaperLib.NumericalAnalysis.FloatingPoint.DyadicRationals
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Order.Hom.Basic

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructive Indefinite Description, Order Instances, and Explicit Casts

Formalization of Sections 2.3 and 4 of Krebbers and Spitters (*Type classes for efficient exact
real arithmetic in Coq*, `arXiv:1106.3448v3`, LMCS 9(1:1), 2013): bounded linear search for
constructive indefinite description on `ℕ`, canonical `Apartness`, `TrivialApartness`,
`FullPseudoSemiRingOrder`, and `ShiftLSpec` instances on `ℕ`, `ℤ`, `ℚ`, and
`PaperLib.FloatingPoint.DyadicRat`, categorical order uniqueness on `ℕ`, `ℤ`, and `ℚ`,
lambda-guarded relation decision `decideRel`, and explicit `Cast` / `nonNegInject` type casts.

## Main declarations

- `Papers.«arxiv-1106.3448».constructiveIndefiniteDescriptionNat`,
  `Papers.«arxiv-1106.3448».constructiveIndefiniteDescriptionNat_spec`,
  `Papers.«arxiv-1106.3448».constructiveIndefiniteDescriptionNat_least`,
  `Papers.«arxiv-1106.3448».constructiveIndefiniteDescriptionNat_proof_irrel`.
- `Papers.«arxiv-1106.3448».instApartnessNat`, `Papers.«arxiv-1106.3448».instApartnessInt`,
  `Papers.«arxiv-1106.3448».instApartnessRat`, `Papers.«arxiv-1106.3448».instApartnessDyadicRat`
  (with `TrivialApartness` and `FullPseudoSemiRingOrder` instances).
- `Papers.«arxiv-1106.3448».instShiftLRatInt`, `Papers.«arxiv-1106.3448».instShiftLIntNat`,
  `Papers.«arxiv-1106.3448».instShiftLDyadicRatInt` (with `ShiftLSpec` instances).
- `Papers.«arxiv-1106.3448».initialSemiring_map_lt`,
  `Papers.«arxiv-1106.3448».initialSemiring_lt_iff`,
  `Papers.«arxiv-1106.3448».initialSemiring_le_iff`,
  `Papers.«arxiv-1106.3448».initialSemiring_strictMono`,
  `Papers.«arxiv-1106.3448».initialSemiring_orderEmbedding`,
  `Papers.«arxiv-1106.3448».nat_fullPseudoSemiRingOrder_unique`,
  `Papers.«arxiv-1106.3448».int_fullPseudoSemiRingOrder_unique`,
  `Papers.«arxiv-1106.3448».rat_fullPseudoSemiRingOrder_unique`.
- `Papers.«arxiv-1106.3448».decideRel`, `Papers.«arxiv-1106.3448».decideDyadicLe`,
  `Papers.«arxiv-1106.3448».decide_dyadic_le_iff`, `Papers.«arxiv-1106.3448».Cast`,
  `Papers.«arxiv-1106.3448».nonNegInject`.

## Source correspondence

Corresponds to `lmcs.tex` (`arXiv:1106.3448v3`):
- Section 2.3: `constructiveIndefiniteDescriptionNat` and specs.
- Sections 4.1–4.3: order and shift instances, initial-semiring order embedding, and order
  uniqueness on `ℕ`, `ℤ`, and `ℚ`.
- Sections 4.4–4.5: `decideRel`, `Cast`, and `nonNegInject`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1106_3448

open ConstructiveOrder FloatingPoint

/-! ### Section 2.3: Constructive Indefinite Description on `ℕ` -/

section IndefiniteDescription

/-- Bounded linear search from `k` with step budget `fuel`, returning the least `n ≥ k` with
`P n` given that `∀ j < k, ¬ P j` and `∃ m ≤ k + fuel, P m`. -/
private def searchFrom (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ∀ fuel : ℕ, (∀ j : ℕ, j < k → ¬ P j) → (∃ m : ℕ, m ≤ k + fuel ∧ P m) → {n : ℕ // P n}
  | 0, hbelow, hbound =>
    if hk : P k then ⟨k, hk⟩
    else False.elim (by
      rcases hbound with ⟨m, hm, hPm⟩
      rw [Nat.add_zero] at hm
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact hbelow m hlt hPm
      · exact hk hPm)
  | fuel + 1, hbelow, hbound =>
    if hk : P k then ⟨k, hk⟩
    else searchFrom P (k + 1) fuel
      (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hbelow j) (fun h ↦ h ▸ hk))
      (by rcases hbound with ⟨m, hm, hPm⟩; exact ⟨m, by omega, hPm⟩)

private theorem searchFrom_le (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ∀ (fuel : ℕ) (hbelow : ∀ j : ℕ, j < k → ¬ P j) (hbound : ∃ m : ℕ, m ≤ k + fuel ∧ P m)
      {r : ℕ}, P r → (searchFrom P k fuel hbelow hbound).1 ≤ r
  | 0, hbelow, hbound, r, hPr => by
    unfold searchFrom
    split_ifs with hk
    · by_contra hlt; exact hbelow r (Nat.not_le.mp hlt) hPr
    · rcases hbound with ⟨m, hm, hPm⟩
      rw [Nat.add_zero] at hm
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact False.elim (hbelow m hlt hPm)
      · exact False.elim (hk hPm)
  | fuel + 1, hbelow, hbound, r, hPr => by
    unfold searchFrom
    split_ifs with hk
    · by_contra hlt; exact hbelow r (Nat.not_le.mp hlt) hPr
    · exact searchFrom_le P (k + 1) fuel _ _ hPr

/-- Constructive indefinite description on `ℕ` (Markov's principle in type theory): converts
`∃ n : ℕ, P n` for a decidable predicate `P : ℕ → Prop` into `{n : ℕ // P n}` by bounded linear
search starting from `0`. -/
noncomputable def constructiveIndefiniteDescriptionNat (P : ℕ → Prop) [DecidablePred P]
    (hex : ∃ n : ℕ, P n) : {n : ℕ // P n} :=
  searchFrom P 0 (Classical.choose hex)
    (fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj))
    ⟨Classical.choose hex, by simp, Classical.choose_spec hex⟩

/-- The witness returned by `constructiveIndefiniteDescriptionNat` satisfies `P`. -/
theorem constructiveIndefiniteDescriptionNat_spec (P : ℕ → Prop) [DecidablePred P]
    (hex : ∃ n : ℕ, P n) : P (constructiveIndefiniteDescriptionNat P hex).1 :=
  (constructiveIndefiniteDescriptionNat P hex).2

/-- Bounded linear search from `0` returns the least natural number satisfying `P`. -/
theorem constructiveIndefiniteDescriptionNat_least (P : ℕ → Prop) [DecidablePred P]
    (hex : ∃ n : ℕ, P n) {m : ℕ} (hm : P m) :
    (constructiveIndefiniteDescriptionNat P hex).1 ≤ m :=
  searchFrom_le P 0 (Classical.choose hex) _ _ hm

/-- Proof irrelevance of the returned witness: `(constructiveIndefiniteDescriptionNat P hex).1`
is independent of the existential proof `hex`. -/
theorem constructiveIndefiniteDescriptionNat_proof_irrel (P : ℕ → Prop) [DecidablePred P]
    (hex₁ hex₂ : ∃ n : ℕ, P n) :
    (constructiveIndefiniteDescriptionNat P hex₁).1 =
      (constructiveIndefiniteDescriptionNat P hex₂).1 :=
  Nat.le_antisymm
    (constructiveIndefiniteDescriptionNat_least P hex₁
      (constructiveIndefiniteDescriptionNat_spec P hex₂))
    (constructiveIndefiniteDescriptionNat_least P hex₂
      (constructiveIndefiniteDescriptionNat_spec P hex₁))

end IndefiniteDescription

/-! ### Section 4.2: Constructive Order Instances for `ℕ`, `ℤ`, `ℚ`, and `DyadicRat` -/

section OrderInstances

/-- Canonical apartness relation `x ≠ y` on `ℕ`. -/
scoped instance instApartnessNat : Apartness ℕ where apart x y := x ≠ y
@[simp] theorem apart_nat_iff (x y : ℕ) : Apartness.apart x y ↔ x ≠ y := Iff.rfl
/-- Trivial apartness instance on `ℕ`. -/
scoped instance instTrivialApartnessNat : TrivialApartness ℕ where trivial_apart _ _ := Iff.rfl
/-- Canonical full pseudo-semiring order on `ℕ`. -/
scoped instance instFullPseudoSemiRingOrderNat : FullPseudoSemiRingOrder ℕ :=
  FullPseudoSemiRingOrder.ofLinearOrderedSemiring

/-- Canonical apartness relation `x ≠ y` on `ℤ`. -/
scoped instance instApartnessInt : Apartness ℤ where apart x y := x ≠ y
@[simp] theorem apart_int_iff (x y : ℤ) : Apartness.apart x y ↔ x ≠ y := Iff.rfl
/-- Trivial apartness instance on `ℤ`. -/
scoped instance instTrivialApartnessInt : TrivialApartness ℤ where trivial_apart _ _ := Iff.rfl
/-- Canonical full pseudo-semiring order on `ℤ`. -/
scoped instance instFullPseudoSemiRingOrderInt : FullPseudoSemiRingOrder ℤ :=
  FullPseudoSemiRingOrder.ofLinearOrderedSemiring

/-- Canonical apartness relation `x ≠ y` on `ℚ`. -/
scoped instance instApartnessRat : Apartness ℚ where apart x y := x ≠ y
@[simp] theorem apart_rat_iff (x y : ℚ) : Apartness.apart x y ↔ x ≠ y := Iff.rfl
/-- Trivial apartness instance on `ℚ`. -/
scoped instance instTrivialApartnessRat : TrivialApartness ℚ where trivial_apart _ _ := Iff.rfl
/-- Canonical full pseudo-semiring order on `ℚ`. -/
scoped instance instFullPseudoSemiRingOrderRat : FullPseudoSemiRingOrder ℚ :=
  FullPseudoSemiRingOrder.ofLinearOrderedSemiring

/-- Canonical apartness relation `x ≠ y` on `PaperLib.FloatingPoint.DyadicRat`. -/
scoped instance instApartnessDyadicRat : Apartness DyadicRat where apart x y := x ≠ y
@[simp] theorem apart_dyadicRat_iff (x y : DyadicRat) : Apartness.apart x y ↔ x ≠ y := Iff.rfl
/-- Trivial apartness instance on `PaperLib.FloatingPoint.DyadicRat`. -/
scoped instance instTrivialApartnessDyadicRat : TrivialApartness DyadicRat where
  trivial_apart _ _ := Iff.rfl
/-- Canonical full pseudo-semiring order on `PaperLib.FloatingPoint.DyadicRat`. -/
scoped instance instFullPseudoSemiRingOrderDyadicRat : FullPseudoSemiRingOrder DyadicRat :=
  FullPseudoSemiRingOrder.ofLinearOrderedSemiring

end OrderInstances

/-! ### Section 4.3: Shift-Left Instances on `ℚ`, `ℤ`, and `DyadicRat` -/

section ShiftInstances

/-- Left shift `x * 2 ^ n` on `ℚ` by integer exponents `n : ℤ`. -/
scoped instance instShiftLRatInt : ShiftL ℚ ℤ where shiftl x n := x * (2 : ℚ) ^ n
@[simp] theorem shiftl_rat_apply (x : ℚ) (n : ℤ) : ShiftL.shiftl x n = x * (2 : ℚ) ^ n := rfl
/-- Left shift on `ℚ` satisfies `ShiftLSpec ℚ ℤ`. -/
scoped instance instShiftLSpecRatInt : ShiftLSpec ℚ ℤ where
  shiftl_zero x := by simp
  shiftl_one_add x n := by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    simp only [shiftl_rat_apply, zpow_add₀ h2, zpow_one]; ring

/-- Left shift `x * 2 ^ n` on `ℤ` by natural-number exponents `n : ℕ`. -/
scoped instance instShiftLIntNat : ShiftL ℤ ℕ where shiftl x n := x * (2 : ℤ) ^ n
@[simp] theorem shiftl_int_apply (x : ℤ) (n : ℕ) : ShiftL.shiftl x n = x * (2 : ℤ) ^ n := rfl
/-- Left shift on `ℤ` satisfies `ShiftLSpec ℤ ℕ`. -/
scoped instance instShiftLSpecIntNat : ShiftLSpec ℤ ℕ where
  shiftl_zero x := by simp
  shiftl_one_add x n := by simp only [shiftl_int_apply, pow_add, pow_one]; ring

/-- Left shift on `FloatingPoint.DyadicRat` by integer exponents `n : ℤ`. -/
scoped instance instShiftLDyadicRatInt : ShiftL DyadicRat ℤ where shiftl := DyadicRat.shiftl
@[simp] theorem shiftl_dyadicRat_apply (x : DyadicRat) (n : ℤ) :
    ShiftL.shiftl x n = x.shiftl n := rfl
/-- Left shift on `FloatingPoint.DyadicRat` satisfies `ShiftLSpec DyadicRat ℤ`. -/
scoped instance instShiftLSpecDyadicRatInt : ShiftLSpec DyadicRat ℤ where
  shiftl_zero x := DyadicRat.toRat_injective (by simp)
  shiftl_one_add x n := by
    apply DyadicRat.toRat_injective
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have htwo : ((2 : DyadicRat)).toRat = (2 : ℚ) := DyadicRat.toRat_natCast 2
    simp only [shiftl_dyadicRat_apply, DyadicRat.toRat_shiftl, DyadicRat.toRat_mul,
      htwo, zpow_add₀ h2, zpow_one]
    ring

end ShiftInstances

/-! ### Section 4.2: Categorical Uniqueness of Orders on `ℕ`, `ℤ`, and `ℚ` -/

section OrderUniqueness

private theorem zero_le_one_of_fullPseudoSemiRingOrder {α : Type*} [Semiring α]
    [Apartness α] [LE α] [LT α] [FullPseudoSemiRingOrder α] : (0 : α) ≤ 1 := by
  rw [FullPseudoSemiRingOrder.le_iff_not_gt]
  intro h10
  obtain ⟨z, hz⟩ := PseudoSemiRingOrder.exists_add_of_not_lt (PseudoOrder.lt_asymm h10)
  have h1z : (1 : α) + 0 < 1 + z := by rw [add_zero, ← hz]; exact h10
  have hz_pos : (0 : α) < z := PseudoSemiRingOrder.lt_of_add_lt_add_left h1z
  have hzz_pos : (0 : α) < z * z := PseudoSemiRingOrder.mul_pos hz_pos hz_pos
  have hzz_one : z * z = 1 := by
    calc
      z * z = 0 + z * z := (zero_add _).symm
      _ = (1 + z) + z * z := by rw [← hz]
      _ = 1 + (1 + z) * z := by rw [add_mul, one_mul, add_assoc]
      _ = 1 := by rw [← hz, zero_mul, add_zero]
  rw [hzz_one] at hzz_pos
  exact PseudoOrder.lt_asymm h10 hzz_pos

private theorem natCast_nonneg_of_fullPseudoSemiRingOrder {α : Type*} [Semiring α]
    [Apartness α] [LE α] [LT α] [FullPseudoSemiRingOrder α] (n : ℕ) : (0 : α) ≤ (n : α) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, FullPseudoSemiRingOrder.le_iff_not_gt]; exact PseudoOrder.lt_irrefl 0
  | succ k ih =>
    rw [Nat.cast_succ, ← add_zero (0 : α)]
    exact FullPseudoSemiRingOrder.add_le_add ih zero_le_one_of_fullPseudoSemiRingOrder

private theorem natCast_succ_pos_of_fullPseudoSemiRingOrder {α : Type*} [Semiring α]
    [Nontrivial α] [Apartness α] [TrivialApartness α] [LE α] [LT α]
    [FullPseudoSemiRingOrder α] (n : ℕ) : (0 : α) < ((n + 1 : ℕ) : α) := by
  have h1 : (0 : α) < 1 := by
    rcases PseudoOrder.lt_or_gt_of_apart
      ((TrivialApartness.trivial_apart (0 : α) 1).mpr zero_ne_one) with h | h
    · exact h
    · exact False.elim
        ((FullPseudoSemiRingOrder.le_iff_not_gt (0 : α) 1).mp
          zero_le_one_of_fullPseudoSemiRingOrder h)
  have hle : (1 : α) ≤ (n : α) + 1 := by
    simpa [add_comm] using
      FullPseudoSemiRingOrder.add_le_add_left
        (natCast_nonneg_of_fullPseudoSemiRingOrder (α := α) n) 1
  rw [Nat.cast_succ]
  exact FullPseudoSemiRingOrder.lt_of_lt_of_le h1 hle

private theorem order_unique_of_lt_iff {α : Type*} [Semiring α]
    (ap₁ : Apartness α) (le₁ : LE α) (lt₁ : LT α) (ord₁ : @FullPseudoSemiRingOrder α _ ap₁ le₁ lt₁)
    (ap₂ : Apartness α) (le₂ : LE α) (lt₂ : LT α) (ord₂ : @FullPseudoSemiRingOrder α _ ap₂ le₂ lt₂)
    (hlt : ∀ x y : α, lt₁.lt x y ↔ lt₂.lt x y) :
    (∀ x y : α, le₁.le x y ↔ le₂.le x y) ∧ (∀ x y : α, lt₁.lt x y ↔ lt₂.lt x y) := by
  refine ⟨fun x y ↦ ?_, hlt⟩
  rw [@FullPseudoSemiRingOrder.le_iff_not_gt α _ ap₁ le₁ lt₁ ord₁,
    @FullPseudoSemiRingOrder.le_iff_not_gt α _ ap₂ le₂ lt₂ ord₂, hlt]

private theorem ring_lt_iff_zero_lt_sub {α : Type*} [Ring α]
    (ap : Apartness α) (lt : LT α) (ord : @PseudoSemiRingOrder α _ ap lt) (x y : α) :
    lt.lt x y ↔ lt.lt 0 (y - x) := by
  have h := @PseudoSemiRingOrder.add_lt_add_left_iff α _ ap lt ord (-x) x y
  rw [neg_add_cancel, ← sub_eq_neg_add] at h
  exact h.symm

/-- Every semiring homomorphism from a `Nat.cast`-surjective semiring `N₁` to a nontrivial
semiring `N₂` carrying `FullPseudoSemiRingOrder` preserves `<`. -/
theorem initialSemiring_map_lt {N₁ N₂ : Type*} [Semiring N₁] [Semiring N₂] [Nontrivial N₂]
    [Apartness N₁] [LE N₁] [LT N₁] [FullPseudoSemiRingOrder N₁]
    [Apartness N₂] [TrivialApartness N₂] [LE N₂] [LT N₂] [FullPseudoSemiRingOrder N₂]
    (hsurj : Function.Surjective (Nat.cast : ℕ → N₁)) (f : N₁ →+* N₂)
    {x y : N₁} (hxy : x < y) : f x < f y := by
  obtain ⟨z, hz⟩ := PseudoSemiRingOrder.exists_add_of_not_lt
    ((FullPseudoSemiRingOrder.le_iff_not_gt x y).mp (FullPseudoSemiRingOrder.le_of_lt hxy))
  obtain ⟨k, rfl⟩ := hsurj z
  cases k with
  | zero =>
    rw [Nat.cast_zero, add_zero] at hz
    exact False.elim (PseudoOrder.ne_of_lt hxy hz.symm)
  | succ m =>
    have hlt : f x + 0 < f x + ((m + 1 : ℕ) : N₂) :=
      PseudoSemiRingOrder.add_lt_add_left (natCast_succ_pos_of_fullPseudoSemiRingOrder m) (f x)
    rwa [add_zero, ← map_natCast f (m + 1), ← map_add, ← hz] at hlt

/-- Every semiring homomorphism `f : N₁ →+* N₂` from a `Nat.cast`-surjective semiring `N₁` to a
nontrivial semiring `N₂` satisfies `f x < f y ↔ x < y`. -/
theorem initialSemiring_lt_iff {N₁ N₂ : Type*} [Semiring N₁] [Semiring N₂] [Nontrivial N₂]
    [Apartness N₁] [TrivialApartness N₁] [LE N₁] [LT N₁] [FullPseudoSemiRingOrder N₁]
    [Apartness N₂] [TrivialApartness N₂] [LE N₂] [LT N₂] [FullPseudoSemiRingOrder N₂]
    (hsurj : Function.Surjective (Nat.cast : ℕ → N₁)) (f : N₁ →+* N₂) (x y : N₁) :
    f x < f y ↔ x < y := by
  refine ⟨fun h ↦ ?_, initialSemiring_map_lt hsurj f⟩
  rcases PseudoOrder.trichotomous_of_trivialApartness x y with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (PseudoOrder.lt_irrefl (f x) h)
  · exact False.elim (PseudoOrder.lt_asymm h (initialSemiring_map_lt hsurj f hgt))

/-- Every semiring homomorphism `f : N₁ →+* N₂` from a `Nat.cast`-surjective semiring `N₁` to a
nontrivial semiring `N₂` satisfies `f x ≤ f y ↔ x ≤ y`. -/
theorem initialSemiring_le_iff {N₁ N₂ : Type*} [Semiring N₁] [Semiring N₂] [Nontrivial N₂]
    [Apartness N₁] [TrivialApartness N₁] [LE N₁] [LT N₁] [FullPseudoSemiRingOrder N₁]
    [Apartness N₂] [TrivialApartness N₂] [LE N₂] [LT N₂] [FullPseudoSemiRingOrder N₂]
    (hsurj : Function.Surjective (Nat.cast : ℕ → N₁)) (f : N₁ →+* N₂) (x y : N₁) :
    f x ≤ f y ↔ x ≤ y := by
  rw [FullPseudoSemiRingOrder.le_iff_not_gt, FullPseudoSemiRingOrder.le_iff_not_gt,
    initialSemiring_lt_iff hsurj f]

/-- Every semiring homomorphism `f : N₁ →+* N₂` from a `Nat.cast`-surjective semiring `N₁` to a
nontrivial semiring `N₂` carrying `FullPseudoSemiRingOrder` and `TrivialApartness` is injective. -/
theorem initialSemiring_injective {N₁ N₂ : Type*} [Semiring N₁] [Semiring N₂] [Nontrivial N₂]
    [Apartness N₁] [TrivialApartness N₁] [LE N₁] [LT N₁] [FullPseudoSemiRingOrder N₁]
    [Apartness N₂] [TrivialApartness N₂] [LE N₂] [LT N₂] [FullPseudoSemiRingOrder N₂]
    (hsurj : Function.Surjective (Nat.cast : ℕ → N₁)) (f : N₁ →+* N₂) :
    Function.Injective f := by
  intro x y hxy
  rcases PseudoOrder.trichotomous_of_trivialApartness x y with hlt | heq | hgt
  · exact False.elim (PseudoOrder.ne_of_lt (initialSemiring_map_lt hsurj f hlt) hxy)
  · exact heq
  · exact False.elim (PseudoOrder.ne_of_lt (initialSemiring_map_lt hsurj f hgt) hxy.symm)

/-- Strict monotonicity `StrictMono f` for a semiring homomorphism `f : N₁ →+* N₂` from a
`Nat.cast`-surjective semiring `N₁` to a nontrivial semiring `N₂` with compatible `Preorder`s. -/
theorem initialSemiring_strictMono {N₁ N₂ : Type*} [Semiring N₁] [Semiring N₂] [Nontrivial N₂]
    [Apartness N₁] [Preorder N₁] [FullPseudoSemiRingOrder N₁]
    [Apartness N₂] [TrivialApartness N₂] [Preorder N₂] [FullPseudoSemiRingOrder N₂]
    (hsurj : Function.Surjective (Nat.cast : ℕ → N₁)) (f : N₁ →+* N₂) :
    StrictMono f :=
  fun _ _ hxy ↦ initialSemiring_map_lt hsurj f hxy

/-- Bundled `OrderEmbedding` `N₁ ↪o N₂` induced by a semiring homomorphism `f : N₁ →+* N₂` from a
`Nat.cast`-surjective semiring `N₁` to a nontrivial semiring `N₂`. -/
def initialSemiring_orderEmbedding {N₁ N₂ : Type*} [Semiring N₁] [Semiring N₂] [Nontrivial N₂]
    [Apartness N₁] [TrivialApartness N₁] [LE N₁] [LT N₁] [FullPseudoSemiRingOrder N₁]
    [Apartness N₂] [TrivialApartness N₂] [LE N₂] [LT N₂] [FullPseudoSemiRingOrder N₂]
    (hsurj : Function.Surjective (Nat.cast : ℕ → N₁)) (f : N₁ →+* N₂) :
    N₁ ↪o N₂ where
  toFun := f
  inj' := initialSemiring_injective hsurj f
  map_rel_iff' := initialSemiring_le_iff hsurj f _ _

/-- Uniqueness of `FullPseudoSemiRingOrder` on `ℕ`: any two full pseudo-semiring orders on `ℕ`
with trivial apartness induce identical `≤` and `<` relations. -/
theorem nat_fullPseudoSemiRingOrder_unique
    (ap₁ : Apartness ℕ) (tap₁ : @TrivialApartness ℕ ap₁)
    (le₁ : LE ℕ) (lt₁ : LT ℕ) (ord₁ : @FullPseudoSemiRingOrder ℕ _ ap₁ le₁ lt₁)
    (ap₂ : Apartness ℕ) (tap₂ : @TrivialApartness ℕ ap₂)
    (le₂ : LE ℕ) (lt₂ : LT ℕ) (ord₂ : @FullPseudoSemiRingOrder ℕ _ ap₂ le₂ lt₂) :
    (∀ x y : ℕ, le₁.le x y ↔ le₂.le x y) ∧ (∀ x y : ℕ, lt₁.lt x y ↔ lt₂.lt x y) := by
  have hsurj : Function.Surjective (Nat.cast : ℕ → ℕ) := fun n ↦ ⟨n, Nat.cast_id n⟩
  refine order_unique_of_lt_iff ap₁ le₁ lt₁ ord₁ ap₂ le₂ lt₂ ord₂ fun x y ↦ ?_
  simpa using (@initialSemiring_lt_iff ℕ ℕ _ _ _ ap₁ tap₁ le₁ lt₁ ord₁
    ap₂ tap₂ le₂ lt₂ ord₂ hsurj (RingHom.id ℕ) x y).symm

private theorem int_zero_lt_iff_succ
    (ap : Apartness ℤ) (tap : @TrivialApartness ℤ ap)
    (le : LE ℤ) (lt : LT ℤ) (ord : @FullPseudoSemiRingOrder ℤ _ ap le lt) (z : ℤ) :
    lt.lt 0 z ↔ ∃ n : ℕ, z = ((n + 1 : ℕ) : ℤ) := by
  cases z with
  | ofNat m =>
    cases m with
    | zero =>
      exact ⟨fun h ↦ False.elim (@PseudoOrder.lt_irrefl ℤ ap lt ord.toPseudoOrder 0 h),
        fun ⟨n, hn⟩ ↦ absurd hn (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)).symm⟩
    | succ n =>
      exact ⟨fun _ ↦ ⟨n, rfl⟩,
        fun _ ↦ @natCast_succ_pos_of_fullPseudoSemiRingOrder ℤ _ _ ap tap le lt ord n⟩
  | negSucc n =>
    refine ⟨fun h ↦ False.elim ?_, fun ⟨_, hm⟩ ↦ nomatch hm⟩
    have hpos := @natCast_succ_pos_of_fullPseudoSemiRingOrder ℤ _ _ ap tap le lt ord n
    have hadd := @PseudoSemiRingOrder.add_lt_add_left ℤ _ ap lt ord.toPseudoSemiRingOrder
      0 (Int.negSucc n) h ((n + 1 : ℕ) : ℤ)
    have hsum : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [add_zero, hsum] at hadd
    exact @PseudoOrder.lt_asymm ℤ ap lt ord.toPseudoOrder _ _ hpos hadd

/-- Uniqueness of `FullPseudoSemiRingOrder` on `ℤ`: any two full pseudo-semiring orders on `ℤ`
with trivial apartness induce identical `≤` and `<` relations. -/
theorem int_fullPseudoSemiRingOrder_unique
    (ap₁ : Apartness ℤ) (tap₁ : @TrivialApartness ℤ ap₁)
    (le₁ : LE ℤ) (lt₁ : LT ℤ) (ord₁ : @FullPseudoSemiRingOrder ℤ _ ap₁ le₁ lt₁)
    (ap₂ : Apartness ℤ) (tap₂ : @TrivialApartness ℤ ap₂)
    (le₂ : LE ℤ) (lt₂ : LT ℤ) (ord₂ : @FullPseudoSemiRingOrder ℤ _ ap₂ le₂ lt₂) :
    (∀ x y : ℤ, le₁.le x y ↔ le₂.le x y) ∧ (∀ x y : ℤ, lt₁.lt x y ↔ lt₂.lt x y) := by
  refine order_unique_of_lt_iff ap₁ le₁ lt₁ ord₁ ap₂ le₂ lt₂ ord₂ fun x y ↦ ?_
  rw [ring_lt_iff_zero_lt_sub ap₁ lt₁ ord₁.toPseudoSemiRingOrder,
    ring_lt_iff_zero_lt_sub ap₂ lt₂ ord₂.toPseudoSemiRingOrder,
    int_zero_lt_iff_succ ap₁ tap₁ le₁ lt₁ ord₁,
    int_zero_lt_iff_succ ap₂ tap₂ le₂ lt₂ ord₂]

private theorem rat_zero_lt_iff_num_pos
    (ap : Apartness ℚ) (tap : @TrivialApartness ℚ ap)
    (le : LE ℚ) (lt : LT ℚ) (ord : @FullPseudoSemiRingOrder ℚ _ ap le lt) (q : ℚ) :
    lt.lt 0 q ↔ (0 : ℤ) < q.num := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, q.den = d + 1 := ⟨q.den - 1, (Nat.sub_add_cancel q.den_pos).symm⟩
  have hd_pos := @natCast_succ_pos_of_fullPseudoSemiRingOrder ℚ _ _ ap tap le lt ord d
  have hmul_eq : ((d + 1 : ℕ) : ℚ) * q = (q.num : ℚ) := by
    rw [← hd, mul_comm, Rat.mul_den_eq_num]
  have h0_lt_mul : lt.lt 0 q ↔ lt.lt 0 (((d + 1 : ℕ) : ℚ) * q) := by
    refine ⟨fun hq ↦ @PseudoSemiRingOrder.mul_pos ℚ _ ap lt ord.toPseudoSemiRingOrder
      _ _ hd_pos hq, fun hmul ↦ ?_⟩
    rcases @PseudoOrder.trichotomous_of_trivialApartness ℚ ap lt ord.toPseudoOrder tap 0 q with
      hlt | heq | hgt
    · exact hlt
    · rw [← heq, mul_zero] at hmul
      exact False.elim (@PseudoOrder.lt_irrefl ℚ ap lt ord.toPseudoOrder 0 hmul)
    · have hneg : lt.lt 0 (-q) := by
        simpa using @PseudoSemiRingOrder.add_lt_add_left ℚ _ ap lt ord.toPseudoSemiRingOrder
          q 0 hgt (-q)
      have hmul_neg := @PseudoSemiRingOrder.mul_pos ℚ _ ap lt ord.toPseudoSemiRingOrder
        _ _ hd_pos hneg
      have hsum := @PseudoSemiRingOrder.add_lt_add ℚ _ ap lt ord.toPseudoSemiRingOrder
        _ _ _ _ hmul hmul_neg
      have hzero : ((d + 1 : ℕ) : ℚ) * q + ((d + 1 : ℕ) : ℚ) * (-q) = 0 := by ring
      rw [add_zero, hzero] at hsum
      exact False.elim (@PseudoOrder.lt_irrefl ℚ ap lt ord.toPseudoOrder 0 hsum)
  rw [h0_lt_mul, hmul_eq]
  refine ⟨fun hnum ↦ ?_, fun hnum ↦ ?_⟩
  · by_contra hle
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.mpr (Int.not_lt.mp hle))
    have hk_nonneg := @natCast_nonneg_of_fullPseudoSemiRingOrder ℚ _ ap le lt ord k
    have hcast : ((k : ℕ) : ℚ) = -(q.num : ℚ) := by exact_mod_cast hk.symm
    rw [hcast] at hk_nonneg
    have hadd := @PseudoSemiRingOrder.add_lt_add_left ℚ _ ap lt ord.toPseudoSemiRingOrder
      0 (q.num : ℚ) hnum (-(q.num : ℚ))
    rw [add_zero, neg_add_cancel] at hadd
    exact (@FullPseudoSemiRingOrder.le_iff_not_gt ℚ _ ap le lt ord 0 (-(q.num : ℚ))).mp
      hk_nonneg hadd
  · obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (Int.le_sub_one_of_lt hnum)
    have hcast : (q.num : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      have hn : q.num = ((n + 1 : ℕ) : ℤ) := by
        push_cast; rw [← hn', Int.sub_add_cancel]
      exact_mod_cast hn
    rw [hcast]
    exact @natCast_succ_pos_of_fullPseudoSemiRingOrder ℚ _ _ ap tap le lt ord n

/-- Uniqueness of `FullPseudoSemiRingOrder` on `ℚ`: any two full pseudo-semiring orders on `ℚ`
with trivial apartness induce identical `≤` and `<` relations. -/
theorem rat_fullPseudoSemiRingOrder_unique
    (ap₁ : Apartness ℚ) (tap₁ : @TrivialApartness ℚ ap₁)
    (le₁ : LE ℚ) (lt₁ : LT ℚ) (ord₁ : @FullPseudoSemiRingOrder ℚ _ ap₁ le₁ lt₁)
    (ap₂ : Apartness ℚ) (tap₂ : @TrivialApartness ℚ ap₂)
    (le₂ : LE ℚ) (lt₂ : LT ℚ) (ord₂ : @FullPseudoSemiRingOrder ℚ _ ap₂ le₂ lt₂) :
    (∀ x y : ℚ, le₁.le x y ↔ le₂.le x y) ∧ (∀ x y : ℚ, lt₁.lt x y ↔ lt₂.lt x y) := by
  refine order_unique_of_lt_iff ap₁ le₁ lt₁ ord₁ ap₂ le₂ lt₂ ord₂ fun x y ↦ ?_
  rw [ring_lt_iff_zero_lt_sub ap₁ lt₁ ord₁.toPseudoSemiRingOrder,
    ring_lt_iff_zero_lt_sub ap₂ lt₂ ord₂.toPseudoSemiRingOrder,
    rat_zero_lt_iff_num_pos ap₁ tap₁ le₁ lt₁ ord₁,
    rat_zero_lt_iff_num_pos ap₂ tap₂ le₂ lt₂ ord₂]

end OrderUniqueness

/-! ### Section 4.4: Lambda-Guarded Relation Decision (`decideRel`) -/

section DecisionProcedures

/-- Decides a binary relation `R : α → α → Prop` by wrapping `DecidableRel R` behind a function
application, avoiding eager unfolding of the proposition argument during evaluation. -/
def decideRel {α : Type*} (R : α → α → Prop) [DecidableRel R] (x y : α) : Decidable (R x y) :=
  inferInstance

theorem decide_decideRel_eq_true {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (x y : α) : @decide (R x y) (decideRel R x y) = true ↔ R x y :=
  decide_eq_true_iff

theorem decide_decideRel_eq_false {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (x y : α) : @decide (R x y) (decideRel R x y) = false ↔ ¬ R x y := by
  simp

/-- Lambda-guarded decision procedure for `≤` on `FloatingPoint.Dyadic` via `decideRel`. -/
def decideDyadicLe (x y : FloatingPoint.Dyadic) : Decidable (x ≤ y) :=
  decideRel (· ≤ · : FloatingPoint.Dyadic → FloatingPoint.Dyadic → Prop) x y

/-- Deciding `x ≤ y` on `FloatingPoint.Dyadic` via `decideRel` agrees with `x ≤ y`. -/
theorem decide_dyadic_le_iff (x y : FloatingPoint.Dyadic) :
    @decide (x ≤ y)
        (decideRel (· ≤ · : FloatingPoint.Dyadic → FloatingPoint.Dyadic → Prop)
          x y) = true ↔ x ≤ y :=
  decide_decideRel_eq_true
    (· ≤ · : FloatingPoint.Dyadic → FloatingPoint.Dyadic → Prop) x y

end DecisionProcedures

/-! ### Section 4.5: Explicit Type Casts and Non-Negative Cone Injection -/

section ExplicitCasts

/-- Typeclass of explicit non-looping type casts from `α` to `β`. -/
class Cast (α : Type*) (β : Type*) where
  /-- Explicitly cast an element of `α` into `β`. -/
  cast : α → β

/-- Canonical explicit cast from `ℤ` to `ℚ`. -/
scoped instance instCastIntRat : Cast ℤ ℚ where cast := Int.cast
@[simp] theorem cast_int_rat_apply (z : ℤ) : (Cast.cast z : ℚ) = (z : ℚ) := rfl

/-- Canonical explicit cast from `ℤ` to `PaperLib.FloatingPoint.DyadicRat`. -/
scoped instance instCastIntDyadicRat : Cast ℤ DyadicRat where cast := Int.cast
@[simp] theorem cast_int_dyadicRat_apply (z : ℤ) :
    (Cast.cast z : DyadicRat) = (z : DyadicRat) := rfl

/-- Canonical explicit cast from `PaperLib.FloatingPoint.DyadicRat` to `ℚ`. -/
scoped instance instCastDyadicRatRat : Cast DyadicRat ℚ where cast := DyadicRat.toRat
@[simp] theorem cast_dyadicRat_rat_apply (d : DyadicRat) : (Cast.cast d : ℚ) = d.toRat := rfl
theorem cast_dyadicRat_cast_int (z : ℤ) :
    (Cast.cast (Cast.cast z : DyadicRat) : ℚ) = (Cast.cast z : ℚ) :=
  DyadicRat.toRat_intCast z

/-- Canonical explicit injection from the non-negative cone `{x : α // 0 ≤ x}` into `α`. -/
scoped instance instCastNonNeg {α : Type*} [Zero α] [LE α] : Cast {x : α // 0 ≤ x} α where
  cast := Subtype.val

/-- Named injection `nonNegInject` from the non-negative cone `{x : α // 0 ≤ x}` into `α`. -/
@[expose] def nonNegInject {α : Type*} [Zero α] [LE α] (x : {x : α // 0 ≤ x}) : α := Cast.cast x

/-- Unfolded definition of `nonNegInject`. -/
theorem nonNegInject_def {α : Type*} [Zero α] [LE α] :
    (nonNegInject : {x : α // 0 ≤ x} → α) = Cast.cast := rfl

@[simp] theorem cast_nonNeg_apply {α : Type*} [Zero α] [LE α] (x : {x : α // 0 ≤ x}) :
    (Cast.cast x : α) = x.1 := rfl
@[simp] theorem nonNegInject_apply {α : Type*} [Zero α] [LE α] (x : {x : α // 0 ≤ x}) :
    nonNegInject x = x.1 := by rw [nonNegInject_def, cast_nonNeg_apply]

/-- `nonNegInject` is injective. -/
theorem nonNegInject_injective {α : Type*} [Zero α] [LE α] :
    Function.Injective (nonNegInject (α := α)) := Subtype.val_injective

end ExplicitCasts

end Papers.arxiv_1106_3448
