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
public import PaperLib.Topology.MetricSpace.BallCompletion
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1106_3448.Basic
public import Papers.arxiv_1106_3448.CompletionReals

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Constructive Fields, Order Morphisms, `PropHolds`, and Absolute Value

Formalization of Sections 4.1–4.3 of Krebbers and Spitters (*Type classes for efficient exact
real arithmetic in Coq*, `arXiv:1106.3448v3`, LMCS 9(1:1), 2013).

## Main declarations

- Section 4.1 (lines 394–411): `ConstructiveRecip`,
  `ConstructiveField`, `ConstructiveField.neg_strongExtensional`,
  `ConstructiveField.recip_strongExtensional`, `ConstructiveField.recip_congr`, `DecField`,
  `DecField.toConstructiveRecip`, `DecField.toConstructiveField`, `instDecFieldRat`,
  `instConstructiveRecipCReal`, `instConstructiveFieldCReal`.
- Section 4.2 (lines 480–502): `PropHolds`, `OrderPreserving`, `OrderReflecting`,
  `OrderPreserving.mul_left`, positivity `PropHolds` instances, and
  `example_two_pow_add_two_mul_le`.
- Section 4.3 (lines 527–531): `AbsClass`, `absVal`, `absVal_of_nonneg`, `absVal_of_nonpos`,
  `instAbsClassInt`, `instAbsClassRat`, `instAbsClassDyadicRat`, `absAQ`, `cRealAbs`,
  `instAbsClassCReal`.

## Source correspondence

Corresponds to `lmcs.tex` (`arXiv:1106.3448v3`), Sections 4.1–4.3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1106_3448

open ConstructiveOrder FloatingPoint Metric
open scoped Papers.arxiv_1106_3448

universe u

/-! ### Section 4.1: Constructive Fields and Decidable Fields -/

section ConstructiveFields

/-- Typeclass providing a constructive reciprocal on elements equipped with apartness from `0`. -/
class ConstructiveRecip (α : Type*) [Apartness α] [Zero α] where
  /-- Constructive reciprocal of an element apart from `0`. -/
  recip : {x : α // Apartness.apart x 0} → α

/-- Constructive field over a commutative ring with apartness and constructive reciprocal:
a strong setoid in which addition and multiplication are binary strongly extensional, `1` is
apart from `0`, and `x * recip x = 1` for every element apart from `0`. -/
class ConstructiveField (α : Type*) [CommRing α] [Apartness α] [ConstructiveRecip α] : Prop
    extends StrongSetoid α where
  /-- Multiplication is binary strongly extensional. -/
  mul_strongExtensional : StrongExtensional₂ (fun x y : α ↦ x * y)
  /-- Addition is binary strongly extensional. -/
  add_strongExtensional : StrongExtensional₂ (fun x y : α ↦ x + y)
  /-- Multiplicative unit `1` is apart from `0`. -/
  one_apart_zero : Apartness.apart (1 : α) 0
  /-- Every element apart from `0` cancels on the right with its constructive reciprocal. -/
  recip_mul_cancel : ∀ x : {a : α // Apartness.apart a 0}, x.1 * ConstructiveRecip.recip x = 1

/-- Additive negation is strongly extensional in any `ConstructiveField`. -/
theorem ConstructiveField.neg_strongExtensional {α : Type*} [CommRing α] [Apartness α]
    [ConstructiveRecip α] [ConstructiveField α] : StrongExtensional (fun x : α ↦ -x) := by
  rw [strongExtensional_def]
  intro x y h
  have hx : y + (-x + -y) = -x := by ring
  have hy : x + (-x + -y) = -y := by ring
  have h' : Apartness.apart (y + (-x + -y)) (x + (-x + -y)) := by rwa [hx, hy]
  exact StrongSetoid.apart_symm
    ((strongExtensional_def _).mp (ConstructiveField.add_strongExtensional.left (-x + -y)) y x h')

/-- Constructive reciprocal is strongly extensional in any `ConstructiveField`. -/
theorem ConstructiveField.recip_strongExtensional {α : Type*} [CommRing α] [Apartness α]
    [ConstructiveRecip α] [ConstructiveField α] {x y : {a : α // Apartness.apart a 0}}
    (h : Apartness.apart (ConstructiveRecip.recip x) (ConstructiveRecip.recip y)) :
    Apartness.apart x.1 y.1 := by
  have hx : x.1 * (ConstructiveRecip.recip x * ConstructiveRecip.recip y) =
      ConstructiveRecip.recip y := by
    rw [← mul_assoc, ConstructiveField.recip_mul_cancel x, one_mul]
  have hy : y.1 * (ConstructiveRecip.recip x * ConstructiveRecip.recip y) =
      ConstructiveRecip.recip x := by
    rw [mul_left_comm, ConstructiveField.recip_mul_cancel y, mul_one]
  have h' : Apartness.apart
      (y.1 * (ConstructiveRecip.recip x * ConstructiveRecip.recip y))
      (x.1 * (ConstructiveRecip.recip x * ConstructiveRecip.recip y)) := by rwa [hx, hy]
  exact StrongSetoid.apart_symm ((strongExtensional_def _).mp
    (ConstructiveField.mul_strongExtensional.left
      (ConstructiveRecip.recip x * ConstructiveRecip.recip y)) y.1 x.1 h')

/-- Constructive reciprocal respects equality of underlying elements in any `ConstructiveField`. -/
theorem ConstructiveField.recip_congr {α : Type*} [CommRing α] [Apartness α]
    [ConstructiveRecip α] [ConstructiveField α] {x y : {a : α // Apartness.apart a 0}}
    (h : x.1 = y.1) : ConstructiveRecip.recip x = ConstructiveRecip.recip y := by
  calc ConstructiveRecip.recip x
      = ConstructiveRecip.recip x * (y.1 * ConstructiveRecip.recip y) := by
          rw [ConstructiveField.recip_mul_cancel y, mul_one]
    _ = (x.1 * ConstructiveRecip.recip x) * ConstructiveRecip.recip y := by
          rw [← h, mul_left_comm, mul_assoc]
    _ = ConstructiveRecip.recip y := by rw [ConstructiveField.recip_mul_cancel x, one_mul]

/-- The constructive reciprocal of an element apart from `0` is apart from `0`. -/
theorem ConstructiveField.recip_apart_zero {α : Type*} [CommRing α] [Apartness α]
    [ConstructiveRecip α] [ConstructiveField α] (x : {a : α // Apartness.apart a 0}) :
    Apartness.apart (ConstructiveRecip.recip x) 0 := by
  have h10 : Apartness.apart (x.1 * ConstructiveRecip.recip x) (x.1 * 0) := by
    rw [ConstructiveField.recip_mul_cancel x, mul_zero]; exact ConstructiveField.one_apart_zero
  exact (strongExtensional_def _).mp
    (ConstructiveField.mul_strongExtensional.right x.1) (ConstructiveRecip.recip x) 0 h10

/-- Every `ConstructiveField` is nontrivial (`1 ≠ 0`). -/
theorem ConstructiveField.nontrivial {α : Type*} [CommRing α] [Apartness α]
    [ConstructiveRecip α] [ConstructiveField α] : Nontrivial α :=
  ⟨⟨1, 0, StrongSetoid.ne_of_apart ConstructiveField.one_apart_zero⟩⟩

/-- Classical field with decidable equality, trivial apartness, and `(0 : α)⁻¹ = 0`. -/
class DecField (α : Type*) [Field α] [DecidableEq α] [Apartness α] : Prop
    extends TrivialApartness α where
  /-- Total inverse maps `0` to `0`. -/
  inv_zero : (0 : α)⁻¹ = 0

/-- Non-looping constructive reciprocal induced by the total inverse `(·)⁻¹` on a `Field`. -/
@[instance_reducible]
def DecField.toConstructiveRecip {α : Type*} [Field α] [Apartness α] :
    ConstructiveRecip α where
  recip x := x.1⁻¹

@[simp]
theorem DecField.toConstructiveRecip_recip {α : Type*} [Field α] [Apartness α]
    (x : {a : α // Apartness.apart a 0}) :
    @ConstructiveRecip.recip α _ _ DecField.toConstructiveRecip x = x.1⁻¹ := by rfl

private theorem strongExtensional₂_of_trivialApartness {α : Type*} [Apartness α]
    [TrivialApartness α] (f : α → α → α) : StrongExtensional₂ f := by
  rw [strongExtensional₂_def]
  intro x₁ y₁ x₂ y₂ h
  rw [TrivialApartness.trivial_apart] at h
  by_cases hx : x₁ = x₂
  · exact Or.inr ((TrivialApartness.trivial_apart y₁ y₂).mpr fun hy ↦ h (by rw [hx, hy]))
  · exact Or.inl ((TrivialApartness.trivial_apart x₁ x₂).mpr hx)

/-- Every `DecField` satisfies `ConstructiveField` with `DecField.toConstructiveRecip`. Defined as
a `theorem` rather than an `instance` to avoid instance-search loops with `StrongSetoid`. -/
theorem DecField.toConstructiveField {α : Type*} [Field α] [DecidableEq α] [Apartness α]
    [DecField α] : @ConstructiveField α _ _ DecField.toConstructiveRecip := by
  let _ : ConstructiveRecip α := DecField.toConstructiveRecip
  exact
    { toStrongSetoid := StrongSetoid.ofDecidableEq
      mul_strongExtensional := strongExtensional₂_of_trivialApartness (fun x y : α ↦ x * y)
      add_strongExtensional := strongExtensional₂_of_trivialApartness (fun x y : α ↦ x + y)
      one_apart_zero := (TrivialApartness.trivial_apart (1 : α) 0).mpr one_ne_zero
      recip_mul_cancel := fun x ↦ mul_inv_cancel₀ ((TrivialApartness.trivial_apart x.1 0).mp x.2) }

/-- Canonical `DecField` instance on `ℚ`. -/
scoped instance instDecFieldRat : DecField ℚ where
  toTrivialApartness := instTrivialApartnessRat
  inv_zero := Rat.inv_zero

/-- Derived `ConstructiveField` structure on `ℚ` induced by `instDecFieldRat`. -/
theorem rat_constructiveField : @ConstructiveField ℚ _ _ DecField.toConstructiveRecip :=
  DecField.toConstructiveField

/-- Constructive reciprocal on `CReal AQ` via `apartTypeOfApart` and `CompletionReals.recip`. -/
noncomputable scoped instance instConstructiveRecipCReal {AQ : Type u} [CommRing AQ]
    [LinearOrder AQ] [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] :
    ConstructiveRecip (CReal AQ) where
  recip x := recip x.1 (apartTypeOfApart (StrongSetoid.apart_symm x.2))

theorem constructiveRecip_cReal_apply {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]
    (x : {a : CReal AQ // Apartness.apart a 0}) :
    ConstructiveRecip.recip x =
      recip x.1 (apartTypeOfApart (StrongSetoid.apart_symm x.2)) := by rfl

@[simp]
theorem toReal_constructiveRecip {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]
    (x : {a : CReal AQ // Apartness.apart a 0}) :
    toReal (ConstructiveRecip.recip x) = (toReal x.1)⁻¹ := by
  rw [constructiveRecip_cReal_apply, toReal_recip]

/-- Canonical `ConstructiveField` instance on `CReal AQ`. -/
noncomputable scoped instance instConstructiveFieldCReal {AQ : Type u} [CommRing AQ]
    [LinearOrder AQ] [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] :
    ConstructiveField (CReal AQ) where
  toStrongSetoid := instPseudoOrderCReal.toStrongSetoid
  mul_strongExtensional := instPseudoRingOrderCReal.mul_strongExtensional
  add_strongExtensional :=
    @PseudoSemiRingOrder.add_strongExtensional (CReal AQ) _ _ _
      PseudoRingOrder.toPseudoSemiRingOrder
  one_apart_zero := by
    refine PseudoOrder.apart_of_gt ?_
    rw [lt_iff_toReal_lt, toReal_zero, toReal_one]
    exact zero_lt_one
  recip_mul_cancel x := mul_recip x.1 (apartTypeOfApart (StrongSetoid.apart_symm x.2))

/-- `CReal AQ` is nontrivial (`1 ≠ 0`). -/
scoped instance instNontrivialCReal {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] :
    Nontrivial (CReal AQ) :=
  ConstructiveField.nontrivial

/-- `CReal AQ` forms a `FullPseudoSemiRingOrder`. -/
noncomputable scoped instance instFullPseudoSemiRingOrderCReal {AQ : Type u} [CommRing AQ]
    [LinearOrder AQ] [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] :
    FullPseudoSemiRingOrder (CReal AQ) where
  toPseudoSemiRingOrder := PseudoRingOrder.toPseudoSemiRingOrder
  le_iff_not_gt x y := by rw [le_iff_toReal_le, lt_iff_toReal_lt, not_lt]

end ConstructiveFields

/-! ### Section 4.2: Order-Preserving/Reflecting Morphisms and `PropHolds` Automation -/

section OrderMorphismsAndPropHolds

/-- Typeclass caching a proof of a proposition `P : Prop` for automated typeclass search. -/
class PropHolds (P : Prop) : Prop where
  /-- Proof witness for `P`. -/
  prop_holds : P

/-- Predicate class asserting that `f : α → β` preserves `≤`. -/
class OrderPreserving {α β : Type*} [LE α] [LE β] (f : α → β) : Prop where
  /-- Preservation of `≤` under `f`. -/
  map_le : ∀ {x y : α}, x ≤ y → f x ≤ f y

/-- Predicate class asserting that `f : α → β` reflects `≤`. -/
class OrderReflecting {α β : Type*} [LE α] [LE β] (f : α → β) : Prop where
  /-- Reflection of `≤` along `f`. -/
  le_of_map_le : ∀ {x y : α}, f x ≤ f y → x ≤ y

open scoped OrderPreserving OrderReflecting

/-- Composition of order-preserving maps is order-preserving. -/
theorem OrderPreserving.comp {α β γ : Type*} [LE α] [LE β] [LE γ] {g : β → γ} {f : α → β}
    [hg : OrderPreserving g] [hf : OrderPreserving f] :
    OrderPreserving (fun x : α ↦ g (f x)) where
  map_le h := hg.map_le (hf.map_le h)

/-- Composition of order-reflecting maps is order-reflecting. -/
theorem OrderReflecting.comp {α β γ : Type*} [LE α] [LE β] [LE γ] {g : β → γ} {f : α → β}
    [hg : OrderReflecting g] [hf : OrderReflecting f] :
    OrderReflecting (fun x : α ↦ g (f x)) where
  le_of_map_le h := hf.le_of_map_le (hg.le_of_map_le h)

/-- Left addition by `z : α` is order-preserving in a `FullPseudoSemiRingOrder`. -/
scoped instance OrderPreserving.add_left {α : Type*} [Semiring α] [Apartness α] [LE α] [LT α]
    [FullPseudoSemiRingOrder α] (z : α) : OrderPreserving (fun x : α ↦ z + x) where
  map_le h := FullPseudoSemiRingOrder.add_le_add_left h z

/-- Left addition by `z : α` is order-reflecting in a `FullPseudoSemiRingOrder`. -/
scoped instance OrderReflecting.add_left {α : Type*} [Semiring α] [Apartness α] [LE α] [LT α]
    [FullPseudoSemiRingOrder α] (z : α) : OrderReflecting (fun x : α ↦ z + x) where
  le_of_map_le {x y} h := by
    rw [FullPseudoSemiRingOrder.le_iff_not_gt] at h ⊢
    exact fun hyx ↦ h (PseudoSemiRingOrder.add_lt_add_left hyx z)

/-- Left multiplication by a positive element `z` is order-preserving in any
`FullPseudoSemiRingOrder`. -/
scoped instance OrderPreserving.mul_left {α : Type*} [Semiring α] [Apartness α] [LE α] [LT α]
    [FullPseudoSemiRingOrder α] (z : α) [hz : PropHolds ((0 : α) < z)] :
    OrderPreserving (fun x : α ↦ z * x) where
  map_le {x y} hxy := by
    have hnot : ¬ y < x := (FullPseudoSemiRingOrder.le_iff_not_gt x y).mp hxy
    obtain ⟨d, hd⟩ := PseudoSemiRingOrder.exists_add_of_not_lt hnot
    have hd_nonneg : (0 : α) ≤ d := by
      rw [FullPseudoSemiRingOrder.le_iff_not_gt]
      intro hd_neg
      have hlt : x + d < x + 0 := PseudoSemiRingOrder.add_lt_add_left hd_neg x
      rw [← hd, add_zero] at hlt; exact hnot hlt
    have hzd : (0 : α) ≤ z * d :=
      FullPseudoSemiRingOrder.mul_nonneg (FullPseudoSemiRingOrder.le_of_lt hz.prop_holds)
        hd_nonneg
    simpa only [hd, mul_add, add_zero] using FullPseudoSemiRingOrder.add_le_add_left hzd (z * x)

/-- Left multiplication by a positive element `z` is order-reflecting in any
`FullPseudoSemiRingOrder`. -/
scoped instance OrderReflecting.mul_left {α : Type*} [Semiring α] [Apartness α] [LE α] [LT α]
    [FullPseudoSemiRingOrder α] (z : α) [hz : PropHolds ((0 : α) < z)] :
    OrderReflecting (fun x : α ↦ z * x) where
  le_of_map_le {x y} hxy := by
    rw [FullPseudoSemiRingOrder.le_iff_not_gt] at hxy ⊢
    intro hyx
    obtain ⟨d, hd⟩ := PseudoSemiRingOrder.exists_add_of_not_lt (PseudoOrder.lt_asymm hyx)
    have hd_pos : (0 : α) < d :=
      PseudoSemiRingOrder.lt_of_add_lt_add_left (z := y) (by rwa [add_zero, ← hd])
    have hlt := PseudoSemiRingOrder.add_lt_add_left
      (PseudoSemiRingOrder.mul_pos hz.prop_holds hd_pos) (z * y)
    rw [add_zero, ← mul_add, ← hd] at hlt; exact hxy hlt

private theorem zero_lt_one_of_pseudoSemiRingOrder {α : Type*} [Semiring α] [Apartness α]
    [LT α] [PseudoSemiRingOrder α] [Nontrivial α] : (0 : α) < 1 := by
  have hnot : ¬ (1 : α) < 0 := by
    intro h10
    obtain ⟨z, hz⟩ := PseudoSemiRingOrder.exists_add_of_not_lt (PseudoOrder.lt_asymm h10)
    have hz_pos : (0 : α) < z :=
      PseudoSemiRingOrder.lt_of_add_lt_add_left (by rw [add_zero, ← hz]; exact h10)
    have hzz_pos : (0 : α) < z * z := PseudoSemiRingOrder.mul_pos hz_pos hz_pos
    have hzz_one : z * z = 1 := by
      calc z * z = (1 + z) + z * z := by rw [← hz, zero_add]
        _ = 1 + (1 + z) * z := by rw [add_mul, one_mul, add_assoc]
        _ = 1 := by rw [← hz, zero_mul, add_zero]
    exact PseudoOrder.lt_asymm h10 (hzz_one ▸ hzz_pos)
  have hap : Apartness.apart (0 : α) 1 := by
    by_contra hnot_ap; exact zero_ne_one ((StrongSetoid.tight_apart (0 : α) 1).mp hnot_ap)
  exact (PseudoOrder.lt_or_gt_of_apart hap).elim id (fun h10 ↦ False.elim (hnot h10))

/-- `0 < (2 : α)` holds automatically in any nontrivial `PseudoSemiRingOrder`. -/
scoped instance instPropHoldsZeroLtTwo {α : Type*} [Semiring α] [Apartness α] [LT α]
    [PseudoSemiRingOrder α] [Nontrivial α] : PropHolds ((0 : α) < 2) where
  prop_holds := by
    have h1 : (0 : α) < 1 := zero_lt_one_of_pseudoSemiRingOrder
    simpa only [zero_add, one_add_one_eq_two] using PseudoSemiRingOrder.add_lt_add h1 h1

/-- `0 < x + y` holds automatically whenever `0 < x` and `0 < y` in a `PseudoSemiRingOrder`. -/
scoped instance instPropHoldsZeroLtAdd {α : Type*} [Semiring α] [Apartness α] [LT α]
    [PseudoSemiRingOrder α] (x y : α)
    [hx : PropHolds ((0 : α) < x)] [hy : PropHolds ((0 : α) < y)] :
    PropHolds ((0 : α) < x + y) where
  prop_holds := by
    simpa only [zero_add] using PseudoSemiRingOrder.add_lt_add hx.prop_holds hy.prop_holds

/-- `0 < x ^ n` holds automatically whenever `0 < x` in a `PseudoSemiRingOrder`. -/
scoped instance instPropHoldsZeroLtPow {α : Type*} [Semiring α] [Apartness α] [LT α]
    [PseudoSemiRingOrder α] (n : ℕ) (x : α) [hx : PropHolds ((0 : α) < x)] :
    PropHolds ((0 : α) < x ^ n) where
  prop_holds := by
    have _ : Nontrivial α := ⟨⟨0, x, PseudoOrder.ne_of_lt hx.prop_holds⟩⟩
    have h01 : (0 : α) < 1 := zero_lt_one_of_pseudoSemiRingOrder
    induction n with
    | zero => simpa only [pow_zero] using h01
    | succ k ih => rw [pow_succ]; exact PseudoSemiRingOrder.mul_pos ih hx.prop_holds

/-- Automated monotonicity example from Section 4.2: in any nontrivial `FullPseudoSemiRingOrder`,
`x ≤ y → (2 ^ n + 2) * x ≤ (2 ^ n + 2) * y`, proved via `OrderPreserving` and `PropHolds`. -/
theorem example_two_pow_add_two_mul_le {α : Type*} [Semiring α] [Apartness α] [LE α] [LT α]
    [FullPseudoSemiRingOrder α] [Nontrivial α] (n : ℕ) {x y : α} (hxy : x ≤ y) :
    (2 ^ n + 2) * x ≤ (2 ^ n + 2) * y :=
  OrderPreserving.map_le (f := fun t : α ↦ (2 ^ n + 2) * t) hxy

end OrderMorphismsAndPropHolds

/-! ### Section 4.3: Absolute Value via Sigma Types (`AbsClass`) -/

section AbsClassSection

/-- Specification of absolute value via a sigma type bundling the computed value with its
equations on the non-negative and non-positive cones. -/
class AbsClass (α : Type*) [Zero α] [LE α] [Neg α] where
  /-- Returns a value agreeing with `x` when `0 ≤ x` and `-x` when `x ≤ 0`. -/
  absSig (x : α) : {y : α // (0 ≤ x → y = x) ∧ (x ≤ 0 → y = -x)}

/-- Absolute value extracted from an `AbsClass α` instance. -/
def absVal {α : Type*} [Zero α] [LE α] [Neg α] [AbsClass α] (x : α) : α :=
  (AbsClass.absSig x).1

/-- Unfolding lemma for `absVal`. -/
theorem absVal_def {α : Type*} [Zero α] [LE α] [Neg α] [AbsClass α] (x : α) :
    absVal x = (AbsClass.absSig x).1 := by rfl

/-- Specification conjunction for `absVal`. -/
theorem absVal_spec {α : Type*} [Zero α] [LE α] [Neg α] [AbsClass α] (x : α) :
    (0 ≤ x → absVal x = x) ∧ (x ≤ 0 → absVal x = -x) :=
  (AbsClass.absSig x).2

@[simp] theorem absVal_of_nonneg {α : Type*} [Zero α] [LE α] [Neg α] [AbsClass α] {x : α}
    (hx : 0 ≤ x) : absVal x = x := (AbsClass.absSig x).2.1 hx

@[simp] theorem absVal_of_nonpos {α : Type*} [Zero α] [LE α] [Neg α] [AbsClass α] {x : α}
    (hx : x ≤ 0) : absVal x = -x := (AbsClass.absSig x).2.2 hx

/-- Canonical `AbsClass` instance on `ℤ`. -/
scoped instance instAbsClassInt : AbsClass ℤ where
  absSig x := ⟨|x|, fun hx ↦ abs_of_nonneg hx, fun hx ↦ abs_of_nonpos hx⟩

@[simp] theorem absVal_int_eq (x : ℤ) : absVal x = |x| := by rfl

/-- Canonical `AbsClass` instance on `ℚ`. -/
scoped instance instAbsClassRat : AbsClass ℚ where
  absSig x := ⟨|x|, fun hx ↦ abs_of_nonneg hx, fun hx ↦ abs_of_nonpos hx⟩

@[simp] theorem absVal_rat_eq (x : ℚ) : absVal x = |x| := by rfl

/-- Canonical `AbsClass` instance on `PaperLib.FloatingPoint.DyadicRat`. -/
scoped instance instAbsClassDyadicRat : AbsClass DyadicRat where
  absSig x :=
    ⟨if 0 ≤ x.toRat then x else -x,
      fun hx ↦ by
        have hq : 0 ≤ x.toRat := by
          have hx' := DyadicRat.toRat_le_iff.mpr hx; rwa [DyadicRat.toRat_zero] at hx'
        exact ite_eq_left_iff.mpr fun h ↦ absurd hq h,
      fun hx ↦ by
        have hq : x.toRat ≤ 0 := by
          have hx' := DyadicRat.toRat_le_iff.mpr hx; rwa [DyadicRat.toRat_zero] at hx'
        by_cases h0 : 0 ≤ x.toRat
        · have hz : x = 0 := DyadicRat.toRat_injective (by
            rw [DyadicRat.toRat_zero]; exact le_antisymm hq h0)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, hz, neg_zero]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h h0⟩

@[simp] theorem toRat_absVal_dyadicRat (x : DyadicRat) : (absVal x).toRat = |x.toRat| := by
  rw [absVal_def]; change (if 0 ≤ x.toRat then x else -x).toRat = |x.toRat|
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · rw [DyadicRat.toRat_neg, abs_of_neg (lt_of_not_ge h)]

/-- Rational absolute value `a ↦ if 0 ≤ a then a else -a` on `AQ`. -/
def absAQ {AQ : Type u} [LinearOrder AQ] [Zero AQ] [Neg AQ] (a : AQ) : AQ :=
  if 0 ≤ a then a else -a

/-- `toQ (absAQ a)` equals `|toQ a|`. -/
theorem toQ_absAQ {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
    [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] (a : AQ) :
    AppRationals.toQ (absAQ a) = |AppRationals.toQ a| := by
  dsimp [absAQ]
  split_ifs with h
  · have hq : 0 ≤ AppRationals.toQ a := by
      have h' := (AppRationals.toQ_le_iff (AQ := AQ)).mpr h
      simpa using h'
    exact (abs_of_nonneg hq).symm
  · have hq : AppRationals.toQ a < 0 := by
      have h' := (AppRationals.toQ_lt_iff (AQ := AQ)).mpr (lt_of_not_ge h)
      simpa using h'
    rw [map_neg, abs_of_neg hq]

/-- `absAQ : AQ → AQ` is uniformly continuous with modulus `id`. -/
theorem uniformContinuousWith_absAQ {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] :
    UniformContinuousWith (_root_.id : ℚ → ℚ) (absAQ (AQ := AQ)) where
  μ_pos _ hε := hε
  modulus {_ a₁ a₂} _ h := by
    rw [ball_appRationals_iff] at h ⊢
    rw [toQ_absAQ, toQ_absAQ]
    exact le_trans (abs_abs_sub_abs_le_abs_sub _ _) h

/-- Constructive absolute value on `CReal AQ` via `BallCompletion.map absAQ`. -/
noncomputable def cRealAbs {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]
    (x : CReal AQ) : CReal AQ :=
  BallCompletion.map absAQ uniformContinuousWith_absAQ x

@[simp] theorem toReal_cRealAbs {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] (x : CReal AQ) :
    toReal (cRealAbs x) = |toReal x| := by
  rw [cRealAbs]
  exact toReal_map_of_continuousAt uniformContinuousWith_absAQ abs x
    Real.uniformContinuous_abs.continuous.continuousAt
    fun a ↦ by rw [toQ_absAQ, Rat.cast_abs]

/-- Canonical `AbsClass` instance on `CReal AQ` constructed via `BallCompletion.map`. -/
noncomputable scoped instance instAbsClassCReal {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] :
    AbsClass (CReal AQ) where
  absSig x :=
    ⟨cRealAbs x,
      fun hx ↦ by
        have hxr : 0 ≤ toReal x := by simpa only [le_iff_toReal_le, toReal_zero] using hx
        exact toReal_injective (by rw [toReal_cRealAbs, abs_of_nonneg hxr]),
      fun hx ↦ by
        have hxr : toReal x ≤ 0 := by simpa only [le_iff_toReal_le, toReal_zero] using hx
        exact toReal_injective (by rw [toReal_cRealAbs, toReal_neg, abs_of_nonpos hxr])⟩

@[simp] theorem toReal_absVal_cReal {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] (x : CReal AQ) :
    toReal (absVal x) = |toReal x| := by
  rw [absVal_def]
  exact toReal_cRealAbs x

end AbsClassSection

end Papers.arxiv_1106_3448
