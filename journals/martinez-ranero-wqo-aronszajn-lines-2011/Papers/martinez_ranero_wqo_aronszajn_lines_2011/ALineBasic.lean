/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Order.LinearOrder.BakerGame.SigmaWellOrdered
public import PaperLib.Topology.Order.SuslinLine.Defs
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Embedding
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.SetTheory.Cardinal.Arithmetic
import PaperLib.Order.LinearOrder.Laver.Hausdorff

/-!
# Aronszajn lines: basic ZFC facts

An *Aronszajn line* (`Order.IsAronszajnLine`) is an uncountable linear order containing no
copy of `ω₁`, no copy of `ω₁*` and no uncountable suborder of real type. This module proves the
basic ZFC facts about this class:

* closure under uncountable suborders, bi-embeddability and reversal;
* Aronszajn lines are not scattered, not even σ-scattered; hence `ℚ`, and so every countable
  linear order, embeds into every Aronszajn line;
* every Aronszajn line has cardinality exactly `ℵ₁`;
* the class of orders that are Aronszajn lines or countable (equivalently: orders with no `ω₁`,
  no `ω₁*` and no uncountable real type) is closed under suborders, ordered sums `⊕ₗ`,
  lexicographic products `×ₗ` and countable unions.

The cardinality bound is proved by a closing-off argument along `ω₁`: for a countable set `S`,
two points not separated by `S` are equivalent; a set of representatives of the classes is
pairwise separated by points of `S`, so it embeds into `ℝ` and is countable. Iterating along
`ω₁`, a point outside every stage produces a copy of `ω₁` or of `ω₁*`.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `isAronszajnLine_iff_forall_countable`: the four-clause characterization with "every
  real-type suborder is countable", and `ω₁` taken in any universe.
- `IsAronszajnLine.of_orderEmbedding`, `IsAronszajnLine.of_equi`: closure properties.
- `IsAronszajnLine.not_isScattered`, `IsAronszajnLine.not_isSigmaScattered`,
  `IsAronszajnLine.nonempty_orderEmbedding_of_countable`.
- `IsAronszajnLine.mk_eq_aleph_one`: `#A = ℵ₁` (used without proof in [MR], proof of
  Theorem 4.3).
- `isAronszajnLine_or_countable_iff` and its closure lemmas `isAronszajnLine_or_countable_lex`,
  `isAronszajnLine_or_countable_sumLex`, `isAronszajnLine_or_countable_of_cover`.

The lemmas about `Order.IsAronszajnLine` live in the paper-local namespace
`IsAronszajnLine` (not in `Order.IsAronszajnLine`), so they are applied as
`IsAronszajnLine.of_orderEmbedding hA f hu` rather than with dot notation.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Section 1 (definition of A-lines).
- S. Todorčević, *Trees and linearly ordered sets*, in: K. Kunen and J. E. Vaughan (eds.),
  Handbook of Set-Theoretic Topology, North-Holland, Amsterdam, 1984, 235–293,
  DOI: 10.1016/B978-0-444-86580-9.50009-4.
- J. T. Moore, *A five element basis for the uncountable linear orders*, Ann. of Math. (2) 163
  (2006), 669–688, DOI: 10.4007/annals.2006.163.669.
-/

public section

universe u v w

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal OrderDual PaperLib.Order PaperLib.Order.Laver

/-! ## `ω₁` as a linear order -/

/-- `ω₁` is uncountable. -/
theorem not_countable_omega1 : ¬ Countable (Cardinal.aleph.{u} 1).ord.ToType := by
  rw [← Cardinal.mk_le_aleph0_iff, mk_toType, Cardinal.card_ord, not_le]
  exact aleph0_lt_aleph_one

/-- Initial segments of `ω₁` are countable. -/
theorem countable_Iio_omega1 (a : (Cardinal.aleph.{u} 1).ord.ToType) : (Set.Iio a).Countable := by
  have h1 : (Set.Iio a : Set (Cardinal.aleph.{u} 1).ord.ToType) =
      ToType.mk '' Set.Iio (ToType.mk.symm a) := by
    ext x; simp only [Set.mem_Iio, Set.mem_image]
    constructor
    · intro hx; exact ⟨ToType.mk.symm x, by simpa using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      have := ToType.mk.lt_iff_lt.mpr hy
      simpa using this
  rw [h1]
  refine Set.Countable.image ?_ _
  have hlt : ((ToType.mk.symm a : Set.Iio (Cardinal.aleph.{u} 1).ord) : Ordinal.{u}) < ω₁ :=
    lt_of_lt_of_eq (ToType.mk.symm a).2 (Cardinal.ord_aleph 1)
  have hc := countable_Iio_of_lt_omega_one hlt
  have : (Set.Iio (ToType.mk.symm a)) = (Subtype.val ⁻¹' Set.Iio
      ((ToType.mk.symm a : Set.Iio (Cardinal.aleph.{u} 1).ord) : Ordinal.{u})) := by
    ext x; simp
  rw [this]
  exact hc.preimage Subtype.val_injective

/-- Every uncountable well-ordered type contains a copy of `ω₁` (in any universe). -/
theorem nonempty_omega1_orderEmbedding_of_wellFoundedLT (W : Type v) [LinearOrder W]
    [WellFoundedLT W] (h : ¬ Countable W) :
    Nonempty ((Cardinal.aleph.{u} 1).ord.ToType ↪o W) := by
  have hle : Ordinal.lift.{v} (typeLT (Cardinal.aleph.{u} 1).ord.ToType) ≤
      Ordinal.lift.{u} (typeLT W) := by
    rw [type_toType, lift_ord, Cardinal.ord_le, ← Ordinal.lift_card, card_type,
      lift_aleph, Ordinal.lift_one, aleph_one_le_iff, lt_iff_not_ge, Cardinal.lift_le_aleph0,
      Cardinal.mk_le_aleph0_iff]
    exact h
  obtain ⟨f⟩ := lift_type_le.{u, v, 0}.mp hle
  exact ⟨InitialSeg.toOrderEmbedding f⟩

/-- Every uncountable subset of `ω₁` contains a copy of `ω₁`. -/
theorem nonempty_omega1_orderEmbedding_of_not_countable
    (P : Set (Cardinal.aleph.{u} 1).ord.ToType) (h : ¬ P.Countable) :
    Nonempty ((Cardinal.aleph.{u} 1).ord.ToType ↪o P) :=
  nonempty_omega1_orderEmbedding_of_wellFoundedLT P (by rwa [← Set.countable_coe_iff] at h)

/-- An uncountable subset of `ω₁` is cofinal. -/
theorem exists_gt_of_not_countable_omega1 (P : Set (Cardinal.aleph.{u} 1).ord.ToType)
    (h : ¬ P.Countable) (a : (Cardinal.aleph.{u} 1).ord.ToType) : ∃ p ∈ P, a < p := by
  by_contra hc
  push Not at hc
  apply h
  refine ((countable_Iio_omega1 a).union (Set.countable_singleton a)).mono ?_
  intro p hp
  rcases (hc p hp).lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

/-- Countable pigeonhole: an uncountable type covered by countably many sets has an uncountable
piece. -/
theorem exists_not_countable_of_forall_exists_mem {X : Type v} {ι : Type w} [Countable ι]
    (hX : ¬ Countable X) (S : ι → Set X) (hS : ∀ x, ∃ i, x ∈ S i) : ∃ i, ¬ (S i).Countable := by
  by_contra hcon
  push Not at hcon
  apply hX
  have : (Set.univ : Set X) = ⋃ i, S i := by
    ext a; simpa using hS a
  exact Set.countable_univ_iff.mp (this ▸ Set.countable_iUnion hcon)

/-- `ω₁` in two universes: one embeds into an order iff the other does. -/
private theorem emb_omega1_iff {X : Type w} [LinearOrder X] :
    Emb (Cardinal.aleph.{u} 1).ord.ToType X ↔ Emb (Cardinal.aleph.{v} 1).ord.ToType X := by
  have h := Ordinal.isEmpty_omega1_embedding_iff.{u, w} (X := X)
  have h' := Ordinal.isEmpty_omega1_embedding_iff.{v, w} (X := X)
  simp only [Emb, ← not_isEmpty_iff]
  rw [← h, ← h']

/-- `ω₁*` in two universes: one embeds into an order iff the other does. -/
private theorem emb_omega1_dual_iff {X : Type w} [LinearOrder X] :
    Emb (Cardinal.aleph.{u} 1).ord.ToTypeᵒᵈ X ↔ Emb (Cardinal.aleph.{v} 1).ord.ToTypeᵒᵈ X := by
  have h := Ordinal.isEmpty_omega1_dual_embedding_iff.{u, w} (X := X)
  have h' := Ordinal.isEmpty_omega1_dual_embedding_iff.{v, w} (X := X)
  simp only [Emb, ← not_isEmpty_iff]
  rw [← h, ← h']

/-! ## The four-clause characterization -/

section Char

variable {A : Type u} [LinearOrder A]

/-- Real types: `∀ S : Set ℝ` uncountable, `S` does not embed, iff every real-type suborder is
countable. -/
private theorem real_iff :
    (∀ S : Set ℝ, Uncountable S → IsEmpty (S ↪o A)) ↔
      ∀ S : Set A, Nonempty (S ↪o ℝ) → S.Countable := by
  rw [Order.isEmpty_real_subset_embedding_iff]
  refine ⟨fun h S ⟨f⟩ ↦ ?_, fun h S hS ↦ ⟨fun f ↦ ?_⟩⟩
  · by_contra hc
    rw [← Set.countable_coe_iff, not_countable_iff] at hc
    exact (h S hc).false f
  · exact (not_countable_iff.mpr hS) (Set.countable_coe_iff.mpr (h S ⟨f⟩))

/-- **Characterization of Aronszajn lines**: `A` is an Aronszajn line iff it is uncountable, has
no copy of `ω₁` and none of `ω₁*` (with `ω₁` taken in any universe `v`), and every suborder of
`A` that embeds into `ℝ` is countable. -/
theorem isAronszajnLine_iff_forall_countable :
    Order.IsAronszajnLine A ↔
      Uncountable A ∧ IsEmpty ((Cardinal.aleph.{v} 1).ord.ToType ↪o A) ∧
        IsEmpty ((Cardinal.aleph.{v} 1).ord.ToTypeᵒᵈ ↪o A) ∧
        ∀ S : Set A, Nonempty (S ↪o ℝ) → S.Countable := by
  rw [Order.isAronszajnLine_iff_omega1_univ.{u, v}, real_iff]

end Char

/-! ## Orders with no `ω₁`, no `ω₁*` and no uncountable real type -/

/-- The internal form of "Aronszajn line or countable": no `ω₁`, no `ω₁*`, no uncountable real
type. -/
private structure NoBad (A : Type u) [LinearOrder A] : Prop where
  not_emb_omega1 : ¬ Emb (Cardinal.aleph.{0} 1).ord.ToType A
  not_emb_omega1_dual : ¬ Emb (Cardinal.aleph.{0} 1).ord.ToTypeᵒᵈ A
  countable_of_emb_real : ∀ S : Set A, Emb S ℝ → S.Countable

namespace NoBad

variable {A : Type u} [LinearOrder A] {B : Type v} [LinearOrder B]

private theorem countable_of_emb_real_of_emb (hB : ∀ S : Set B, Emb S ℝ → S.Countable)
    (f : A ↪o B) (S : Set A) (hS : Emb S ℝ) : S.Countable := by
  let h : S ↪o B := (OrderEmbedding.subtype (· ∈ S)).trans f
  have hr : (Set.range h).Countable := hB _ (Emb.ofIso h.orderIso.symm |>.trans hS)
  rw [← Set.countable_coe_iff] at hr ⊢
  exact Function.Injective.countable (f := h.orderIso) h.orderIso.injective

private theorem iff_isAronszajnLine_or_countable :
    NoBad A ↔ Order.IsAronszajnLine A ∨ Countable A := by
  constructor
  · intro h
    by_cases hc : Countable A
    · exact Or.inr hc
    · refine Or.inl (isAronszajnLine_iff_forall_countable.{u, 0}.mpr
        ⟨not_countable_iff.mp hc, not_nonempty_iff.mp h.not_emb_omega1,
          not_nonempty_iff.mp h.not_emb_omega1_dual, h.countable_of_emb_real⟩)
  · rintro (h | h)
    · obtain ⟨-, h1, h2, h3⟩ := isAronszajnLine_iff_forall_countable.{u, 0}.mp h
      exact ⟨not_nonempty_iff.mpr h1, not_nonempty_iff.mpr h2, h3⟩
    · refine ⟨fun ⟨f⟩ ↦ not_countable_omega1 (Function.Injective.countable f.injective),
        fun ⟨f⟩ ↦ not_countable_omega1 (Function.Injective.countable
          (f := fun a ↦ f (toDual a)) (f.injective.comp toDual.injective)),
        fun S _ ↦ Set.to_countable S⟩

private theorem of_emb (hB : NoBad B) (h : Emb A B) : NoBad A := by
  obtain ⟨f⟩ := h
  exact ⟨fun h' ↦ hB.not_emb_omega1 (h'.trans ⟨f⟩),
    fun h' ↦ hB.not_emb_omega1_dual (h'.trans ⟨f⟩),
    countable_of_emb_real_of_emb hB.countable_of_emb_real f⟩

private theorem of_countable [Countable A] : NoBad A :=
  iff_isAronszajnLine_or_countable.mpr (Or.inr ‹_›)

private theorem dual (h : NoBad A) : NoBad Aᵒᵈ := by
  refine ⟨fun h' ↦ h.not_emb_omega1_dual (emb_dual_right.mp h'),
    fun h' ↦ h.not_emb_omega1 (emb_dual_iff.mp h'), fun S hS ↦ ?_⟩
  obtain ⟨g⟩ := hS
  let T : Set A := {a | toDual a ∈ S}
  have hT : T.Countable := by
    refine h.countable_of_emb_real T (Emb.ofStrictMono
      (fun a : T ↦ -(g ⟨toDual a.1, a.2⟩)) fun a a' haa' ↦ ?_)
    have : (⟨toDual a'.1, a'.2⟩ : S) < ⟨toDual a.1, a.2⟩ := by
      change toDual a'.1 < toDual a.1
      exact toDual_lt_toDual.mpr haa'
    exact neg_lt_neg (g.lt_iff_lt.mpr this)
  exact (hT.image toDual).mono (fun x (hx : x ∈ S) ↦ (⟨ofDual x, hx, rfl⟩ : x ∈ toDual '' T))

/-- `NoBad` is closed under countable covers. -/
private theorem of_cover {L : Type u} [LinearOrder L] {ι : Type w} [Countable ι] (S : ι → Set L)
    (hcov : ∀ x, ∃ n, x ∈ S n) (h : ∀ n, NoBad (S n)) : NoBad L := by
  have hω : ∀ (W : Type) [LinearOrder W], (∀ n, ¬ Emb W (S n)) → ¬ Countable W →
      (∀ P : Set W, ¬ P.Countable → Emb W P) → ¬ Emb W L := by
    intro W _ hn hW hP ⟨f⟩
    obtain ⟨n, hn'⟩ := exists_not_countable_of_forall_exists_mem hW (fun n ↦ f ⁻¹' S n)
      (fun a ↦ hcov (f a))
    exact hn n ((hP _ hn').trans (Emb.ofStrictMono (fun a : f ⁻¹' S n ↦ (⟨f a, a.2⟩ : S n))
      fun a b hab ↦ f.lt_iff_lt.mpr hab))
  refine ⟨hω _ (fun n ↦ (h n).not_emb_omega1) not_countable_omega1
      (fun P hP ↦ nonempty_omega1_orderEmbedding_of_not_countable P hP), ?_, ?_⟩
  · refine hω _ (fun n ↦ (h n).not_emb_omega1_dual)
      (fun hc ↦ not_countable_omega1.{0} hc) (fun P hP ↦ ?_)
    have : Emb (Cardinal.aleph.{0} 1).ord.ToType (ofDual ⁻¹' P :
        Set (Cardinal.aleph.{0} 1).ord.ToType) :=
      nonempty_omega1_orderEmbedding_of_not_countable _
        (fun hc ↦ hP ((hc.image toDual).mono fun x (hx : x ∈ P) ↦
          (⟨ofDual x, hx, rfl⟩ : x ∈ toDual '' (ofDual ⁻¹' P))))
    exact this.dual.trans (Emb.ofStrictMono (fun a ↦ ⟨toDual (ofDual a).1, (ofDual a).2⟩)
      fun a b hab ↦ hab)
  · intro T ⟨g⟩
    have hc : ∀ n, ({y : S n | (y : L) ∈ T} : Set (S n)).Countable := fun n ↦
      (h n).countable_of_emb_real _ (Emb.ofStrictMono (fun y ↦ g ⟨y.1.1, y.2⟩)
        fun a b hab ↦ g.lt_iff_lt.mpr hab)
    refine (Set.countable_iUnion fun n ↦ (hc n).image Subtype.val).mono fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := hcov x
    exact Set.mem_iUnion.mpr ⟨n, ⟨x, hn⟩, hx, rfl⟩

/-- `NoBad` is closed under `⊕ₗ`. -/
private theorem sum (hA : NoBad A) (hB : NoBad B) : NoBad (A ⊕ₗ B) := by
  let S : Bool → Set (A ⊕ₗ B) := fun b ↦ match b with
    | true => Set.range (fun a : A ↦ toLex (Sum.inl a))
    | false => Set.range (fun b : B ↦ toLex (Sum.inr b))
  refine of_cover S (fun x ↦ ?_) (fun b ↦ ?_)
  · rcases x with a | b
    · exact ⟨true, a, rfl⟩
    · exact ⟨false, b, rfl⟩
  · cases b
    · change NoBad (Set.range (fun b : B ↦ (toLex (Sum.inr b) : A ⊕ₗ B)))
      refine hB.of_emb (Emb.ofStrictMono (fun y ↦ (Classical.choose y.2)) fun y y' hyy' ↦ ?_)
      have h1 := Classical.choose_spec y.2
      have h2 := Classical.choose_spec y'.2
      have : (y : A ⊕ₗ B) < y' := hyy'
      rw [← h1, ← h2] at this
      simpa using this
    · change NoBad (Set.range (fun a : A ↦ (toLex (Sum.inl a) : A ⊕ₗ B)))
      refine hA.of_emb (Emb.ofStrictMono (fun y ↦ (Classical.choose y.2)) fun y y' hyy' ↦ ?_)
      have h1 := Classical.choose_spec y.2
      have h2 := Classical.choose_spec y'.2
      have : (y : A ⊕ₗ B) < y' := hyy'
      rw [← h1, ← h2] at this
      simpa using this

/-- No `ω₁` in a lexicographic product of orders without `ω₁`. -/
private theorem not_emb_omega1_lex (hA : ¬ Emb (Cardinal.aleph.{0} 1).ord.ToType A)
    (hB : ¬ Emb (Cardinal.aleph.{0} 1).ord.ToType B) :
    ¬ Emb (Cardinal.aleph.{0} 1).ord.ToType (A ×ₗ B) := by
  rintro ⟨f⟩
  let π : (Cardinal.aleph.{0} 1).ord.ToType → A := fun a ↦ (ofLex (f a)).1
  have hπ : Monotone π := fun a b hab ↦ by
    rcases hab.lt_or_eq with h | rfl
    · have := f.lt_iff_lt.mpr h
      obtain ⟨p, q⟩ := f a; obtain ⟨p', q'⟩ := f b
      rcases Prod.Lex.toLex_lt_toLex.mp this with h' | ⟨h', -⟩
      · exact h'.le
      · exact h'.le
    · exact le_rfl
  let T : Set (Cardinal.aleph.{0} 1).ord.ToType := {a | ∀ b < a, π b < π a}
  by_cases hT : T.Countable
  · have hcov : ∀ a, ∃ t ∈ T, π a = π t := by
      intro a
      let F : Set (Cardinal.aleph.{0} 1).ord.ToType := {b | π b = π a}
      have hF : F.Nonempty := ⟨a, rfl⟩
      refine ⟨WellFounded.min wellFounded_lt F hF, fun b hb ↦ ?_,
        (WellFounded.min_mem _ F hF).symm⟩
      have hle := hπ hb.le
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have : b ∈ F := heq.trans (WellFounded.min_mem _ F hF)
      exact WellFounded.not_lt_min _ F this hb
    have : ∃ t ∈ T, ¬ ({b | π b = π t} : Set (Cardinal.aleph.{0} 1).ord.ToType).Countable := by
      by_contra hc
      push Not at hc
      apply not_countable_omega1.{0}
      rw [← Set.countable_univ_iff]
      refine (hT.biUnion hc).mono fun a _ ↦ ?_
      obtain ⟨t, ht, hat⟩ := hcov a
      exact Set.mem_biUnion ht hat
    obtain ⟨t, -, ht⟩ := this
    apply hB
    refine Emb.trans (nonempty_omega1_orderEmbedding_of_not_countable _ ht) (Emb.ofStrictMono
      (fun b ↦ (ofLex (f b.1)).2) fun b b' hbb' ↦ ?_)
    have h1 := f.lt_iff_lt.mpr (show b.1 < b'.1 from hbb')
    have e : π b.1 = π b'.1 := b.2.trans b'.2.symm
    revert h1 e
    simp only [π]
    generalize f b.1 = p; generalize f b'.1 = p'
    obtain ⟨p1, p2⟩ := p; obtain ⟨p1', p2'⟩ := p'
    intro h1 e
    rcases Prod.Lex.toLex_lt_toLex.mp h1 with h' | ⟨-, h'⟩
    · exact absurd e h'.ne
    · exact h'
  · apply hA
    exact Emb.trans (nonempty_omega1_orderEmbedding_of_not_countable T hT)
      (Emb.ofStrictMono (fun a ↦ π a.1) fun a b hab ↦ b.2 a.1 hab)

/-- No uncountable real type in a lexicographic product of orders without one. -/
private theorem countable_of_emb_real_lex (hA : ∀ S : Set A, Emb S ℝ → S.Countable)
    (hB : ∀ S : Set B, Emb S ℝ → S.Countable) (S : Set (A ×ₗ B)) (hS : Emb S ℝ) :
    S.Countable := by
  obtain ⟨g⟩ := hS
  let π : A ×ₗ B → A := fun p ↦ (ofLex p).1
  let X : Set A := π '' S
  have hs : ∀ x : X, ∃ p ∈ S, π p = x := fun x ↦ x.2
  choose s hsS hsπ using hs
  have hX : X.Countable := hA X (Emb.ofStrictMono (fun x ↦ g ⟨s x, hsS x⟩) fun x x' hxx' ↦ by
    apply g.lt_iff_lt.mpr
    change s x < s x'
    have h1 := hsπ x; have h2 := hsπ x'
    revert h1 h2
    simp only [π]
    generalize s x = p; generalize s x' = p'
    obtain ⟨p1, p2⟩ := p; obtain ⟨p1', p2'⟩ := p'
    intro h1 h2
    have e1 : p1 = x := h1
    have e2 : p1' = x' := h2
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by rw [e1, e2]; exact hxx')))
  have hT : ∀ x : A, ({b : B | toLex (x, b) ∈ S} : Set B).Countable := fun x ↦
    hB _ (Emb.ofStrictMono (fun b ↦ g ⟨toLex (x, b.1), b.2⟩) fun b b' hbb' ↦
      g.lt_iff_lt.mpr (show toLex (x, b.1) < toLex (x, b'.1) from
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hbb'⟩)))
  refine (hX.biUnion fun x _ ↦ (hT x).image fun b ↦ toLex (x, b)).mono fun p hp ↦ ?_
  obtain ⟨p1, p2⟩ := p
  exact Set.mem_biUnion (x := p1) ⟨toLex (p1, p2), hp, rfl⟩ ⟨p2, hp, rfl⟩

/-- `NoBad` is closed under lexicographic products. -/
private theorem lex (hA : NoBad A) (hB : NoBad B) : NoBad (A ×ₗ B) := by
  refine ⟨not_emb_omega1_lex hA.not_emb_omega1 hB.not_emb_omega1, fun h ↦ ?_,
    countable_of_emb_real_lex hA.countable_of_emb_real hB.countable_of_emb_real⟩
  have h' : Emb (Cardinal.aleph.{0} 1).ord.ToType (Aᵒᵈ ×ₗ Bᵒᵈ) :=
    (emb_dual_right.mpr h).trans emb_lex_dual
  exact not_emb_omega1_lex hA.dual.not_emb_omega1 hB.dual.not_emb_omega1 h'

end NoBad

/-! ## The class "Aronszajn line or countable" -/

section OrCountable

variable {A : Type u} [LinearOrder A] {B : Type v} [LinearOrder B]

/-- A linear order is an Aronszajn line or countable iff it contains no copy of `ω₁` and none of
`ω₁*` (with `ω₁` in any universe `w`), and every real-type suborder is countable. -/
theorem isAronszajnLine_or_countable_iff :
    Order.IsAronszajnLine A ∨ Countable A ↔
      IsEmpty ((Cardinal.aleph.{w} 1).ord.ToType ↪o A) ∧
        IsEmpty ((Cardinal.aleph.{w} 1).ord.ToTypeᵒᵈ ↪o A) ∧
        ∀ S : Set A, Nonempty (S ↪o ℝ) → S.Countable := by
  rw [← NoBad.iff_isAronszajnLine_or_countable]
  refine ⟨fun h ↦ ⟨?_, ?_, h.3⟩, fun h ↦ ⟨?_, ?_, h.2.2⟩⟩
  · exact not_nonempty_iff.mp fun h' ↦ h.1 (emb_omega1_iff.{w, 0}.mp h')
  · exact not_nonempty_iff.mp fun h' ↦ h.2 (emb_omega1_dual_iff.{w, 0}.mp h')
  · exact fun h' ↦ (not_nonempty_iff.mpr h.1) (emb_omega1_iff.{0, w}.mp h')
  · exact fun h' ↦ (not_nonempty_iff.mpr h.2.1) (emb_omega1_dual_iff.{0, w}.mp h')

/-- The class "Aronszajn line or countable" is closed under order embeddings. -/
theorem isAronszajnLine_or_countable_of_orderEmbedding
    (hB : Order.IsAronszajnLine B ∨ Countable B) (f : A ↪o B) :
    Order.IsAronszajnLine A ∨ Countable A :=
  NoBad.iff_isAronszajnLine_or_countable.mp
    ((NoBad.iff_isAronszajnLine_or_countable.mpr hB).of_emb ⟨f⟩)

/-- The class "Aronszajn line or countable" is closed under reversal. -/
theorem isAronszajnLine_or_countable_orderDual
    (hA : Order.IsAronszajnLine A ∨ Countable A) :
    Order.IsAronszajnLine Aᵒᵈ ∨ Countable Aᵒᵈ :=
  NoBad.iff_isAronszajnLine_or_countable.mp
    (NoBad.iff_isAronszajnLine_or_countable.mpr hA).dual

/-- The class "Aronszajn line or countable" is closed under ordered sums `⊕ₗ`. -/
theorem isAronszajnLine_or_countable_sumLex
    (hA : Order.IsAronszajnLine A ∨ Countable A)
    (hB : Order.IsAronszajnLine B ∨ Countable B) :
    Order.IsAronszajnLine (A ⊕ₗ B) ∨ Countable (A ⊕ₗ B) :=
  NoBad.iff_isAronszajnLine_or_countable.mp
    ((NoBad.iff_isAronszajnLine_or_countable.mpr hA).sum
      (NoBad.iff_isAronszajnLine_or_countable.mpr hB))

/-- The class "Aronszajn line or countable" is closed under lexicographic products `×ₗ`. -/
theorem isAronszajnLine_or_countable_lex
    (hA : Order.IsAronszajnLine A ∨ Countable A)
    (hB : Order.IsAronszajnLine B ∨ Countable B) :
    Order.IsAronszajnLine (A ×ₗ B) ∨ Countable (A ×ₗ B) :=
  NoBad.iff_isAronszajnLine_or_countable.mp
    ((NoBad.iff_isAronszajnLine_or_countable.mpr hA).lex
      (NoBad.iff_isAronszajnLine_or_countable.mpr hB))

/-- The class "Aronszajn line or countable" is closed under countable unions. -/
theorem isAronszajnLine_or_countable_of_cover {ι : Type w} [Countable ι] (S : ι → Set A)
    (hcov : ∀ x, ∃ i, x ∈ S i) (h : ∀ i, Order.IsAronszajnLine (S i) ∨ Countable (S i)) :
    Order.IsAronszajnLine A ∨ Countable A :=
  NoBad.iff_isAronszajnLine_or_countable.mp
    (NoBad.of_cover S hcov fun i ↦ NoBad.iff_isAronszajnLine_or_countable.mpr (h i))

end OrCountable

/-! ## Closure properties of Aronszajn lines -/

/-- A countable linear order is not an Aronszajn line. -/
theorem not_isAronszajnLine_of_countable (A : Type u) [LinearOrder A] [Countable A] :
    ¬ Order.IsAronszajnLine A := fun h ↦
  not_countable_iff.mpr h.uncountable ‹_›

variable {A : Type u} [LinearOrder A] {B : Type v} [LinearOrder B]

/-- Every suborder of an Aronszajn line that embeds into `ℝ` is countable. -/
theorem IsAronszajnLine.countable_of_orderEmbedding_real
    (hA : Order.IsAronszajnLine A) (S : Set A) (hS : Nonempty (S ↪o ℝ)) :
    S.Countable :=
  (isAronszajnLine_iff_forall_countable.{u, 0}.mp hA).2.2.2 S hS

/-- An uncountable linear order that order-embeds into an Aronszajn line is an Aronszajn
line. -/
theorem IsAronszajnLine.of_orderEmbedding (hB : Order.IsAronszajnLine B)
    (f : A ↪o B) (hA : Uncountable A) : Order.IsAronszajnLine A :=
  (isAronszajnLine_or_countable_of_orderEmbedding (Or.inl hB) f).resolve_right
    (not_countable_iff.mpr hA)

/-- An uncountable subset of an Aronszajn line is an Aronszajn line. -/
theorem IsAronszajnLine.subtype (hA : Order.IsAronszajnLine A) (S : Set A)
    (hS : ¬ S.Countable) : Order.IsAronszajnLine S :=
  IsAronszajnLine.of_orderEmbedding hA (OrderEmbedding.subtype _)
    (not_countable_iff.mp (by rwa [Set.countable_coe_iff]))

/-- A linear order bi-embeddable with an Aronszajn line is an Aronszajn line. -/
theorem IsAronszajnLine.of_equi (hB : Order.IsAronszajnLine B)
    (h : Equi A B) : Order.IsAronszajnLine A := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := h
  refine IsAronszajnLine.of_orderEmbedding hB f (not_countable_iff.mp fun hA ↦ ?_)
  exact not_countable_iff.mpr hB.uncountable (Function.Injective.countable g.injective)

/-- The reverse of an Aronszajn line is an Aronszajn line. -/
theorem IsAronszajnLine.orderDual (hA : Order.IsAronszajnLine A) :
    Order.IsAronszajnLine Aᵒᵈ :=
  Order.isAronszajnLine_orderDual_iff.mpr hA

/-! ## Aronszajn lines are not σ-scattered -/

/-- A scattered order (in Hausdorff's class `HS`) with no copy of `ω₁` and none of `ω₁*` is
countable. -/
private theorem countable_of_HS {L : LinOrd.{u}} (h : HS L) :
    ¬ Emb (Cardinal.aleph.{u} 1).ord.ToType L →
      ¬ Emb (Cardinal.aleph.{u} 1).ord.ToTypeᵒᵈ L → Countable L := by
  induction h with
  | sub S hS => intro _ _; infer_instance
  | iso e _ ih =>
    intro h1 h2
    have := ih (fun h ↦ h1 (h.trans (Emb.ofIso e))) (fun h ↦ h2 (h.trans (Emb.ofIso e)))
    exact Function.Injective.countable (f := e.symm) e.symm.injective
  | wsum W A _ ih =>
    intro h1 h2
    have hA : ∀ w, Countable (A w) := fun w ↦
      ih w (fun h ↦ h1 (emb_to_sigma (A := fun w ↦ A w) h))
        (fun h ↦ h2 (emb_to_sigma (A := fun w ↦ A w) h))
    let W' : Set W := {w | Nonempty (A w)}
    have hW' : Countable W' := by
      by_contra hc
      apply h1
      refine Emb.trans (nonempty_omega1_orderEmbedding_of_wellFoundedLT W' hc) (Emb.ofStrictMono
        (fun w : W' ↦ toLex (⟨w.1, Classical.choice w.2⟩ : Σ w, A w)) fun w w' hww' ↦ ?_)
      exact Sigma.Lex.left _ _ hww'
    let φ : (Σₗ w, A w) → Σ w : W', (A w.1 : Type u) := fun x ↦
      Sigma.mk (β := fun w : W' ↦ (A w.1 : Type u))
        (⟨(ofLex x).1, Nonempty.intro (ofLex x).2⟩ : W') (ofLex x).2
    have : Function.Injective φ := by
      intro x y hxy
      simp only [φ, Sigma.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h1' : (ofLex x).1 = (ofLex y).1 := congrArg Subtype.val h1
      apply ofLex.injective
      exact Sigma.ext h1' (by simpa using h2)
    exact Function.Injective.countable this
  | rsum W A _ ih =>
    intro h1 h2
    have hA : ∀ w, Countable (A w) := fun w ↦
      ih w (fun h ↦ h1 (emb_to_sigma (A := fun w ↦ A w) h))
        (fun h ↦ h2 (emb_to_sigma (A := fun w ↦ A w) h))
    let W' : Set W := {w | Nonempty (A w)}
    have hW' : Countable W' := by
      by_contra hc
      apply h2
      have : Emb (Cardinal.aleph.{u} 1).ord.ToType W'ᵒᵈ :=
        nonempty_omega1_orderEmbedding_of_wellFoundedLT W'ᵒᵈ hc
      refine (emb_dual_right.mp this).trans (Emb.ofStrictMono
        (fun w : W' ↦ toLex (⟨w.1, Classical.choice w.2⟩ : Σ w, A w)) fun w w' hww' ↦ ?_)
      exact Sigma.Lex.left _ _ hww'
    let φ : (Σₗ w, A w) → Σ w : W', (A w.1 : Type u) := fun x ↦
      Sigma.mk (β := fun w : W' ↦ (A w.1 : Type u))
        (⟨(ofLex x).1, Nonempty.intro (ofLex x).2⟩ : W') (ofLex x).2
    have : Function.Injective φ := by
      intro x y hxy
      simp only [φ, Sigma.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h1' : (ofLex x).1 = (ofLex y).1 := congrArg Subtype.val h1
      apply ofLex.injective
      exact Sigma.ext h1' (by simpa using h2)
    exact Function.Injective.countable this

/-- A scattered linear order with no copy of `ω₁` and none of `ω₁*` is countable. -/
private theorem countable_of_isScattered {L : Type u} [LinearOrder L] (hL : IsScattered L)
    (h1 : ¬ Emb (Cardinal.aleph.{u} 1).ord.ToType L)
    (h2 : ¬ Emb (Cardinal.aleph.{u} 1).ord.ToTypeᵒᵈ L) : Countable L :=
  countable_of_HS (L := LinOrd.of L) (hausdorff L hL) h1 h2

/-- **Aronszajn lines are not σ-scattered.** -/
theorem IsAronszajnLine.not_isSigmaScattered
    (hA : Order.IsAronszajnLine A) : ¬ IsSigmaScattered A := by
  rintro ⟨S, hS, hsc⟩
  obtain ⟨-, h1, h2, -⟩ := isAronszajnLine_iff_forall_countable.{u, u}.mp hA
  have hc : ∀ n, (S n).Countable := fun n ↦ by
    rw [← Set.countable_coe_iff]
    exact countable_of_isScattered (hsc n)
      (fun ⟨f⟩ ↦ h1.false (f.trans (OrderEmbedding.subtype _)))
      (fun ⟨f⟩ ↦ h2.false (f.trans (OrderEmbedding.subtype _)))
  exact not_countable_iff.mpr hA.uncountable
    (Set.countable_univ_iff.mp (hS ▸ Set.countable_iUnion hc))

/-- **Aronszajn lines are not scattered.** -/
theorem IsAronszajnLine.not_isScattered (hA : Order.IsAronszajnLine A) :
    ¬ IsScattered A := fun hs ↦
  IsAronszajnLine.not_isSigmaScattered hA ⟨fun _ ↦ Set.univ, Set.iUnion_const _, fun _ ↦
    @instIsScatteredSubtype A _ hs _⟩

/-- `ℚ` order-embeds into every Aronszajn line. -/
theorem IsAronszajnLine.nonempty_rat_orderEmbedding
    (hA : Order.IsAronszajnLine A) : Nonempty (ℚ ↪o A) := by
  by_contra h
  exact IsAronszajnLine.not_isScattered hA (isScattered_iff.mpr (not_nonempty_iff.mp h))

/-- Every countable linear order embeds into every Aronszajn line. -/
theorem IsAronszajnLine.nonempty_orderEmbedding_of_countable
    (hA : Order.IsAronszajnLine A) (L : Type v) [LinearOrder L] [Countable L] :
    Nonempty (L ↪o A) :=
  Emb.trans (β := ℚ) ⟨(Order.embedding_from_countable_to_dense L ℚ).some⟩
    (IsAronszajnLine.nonempty_rat_orderEmbedding hA)

/-! ## Aronszajn lines have cardinality `ℵ₁` -/

section Card

variable {L : Type u} [LinearOrder L]

/-- `x` and `y` are separated by `S`: some point of `S` lies in the closed interval between
them. -/
private def Sep (S : Set L) (x y : L) : Prop := ∃ d ∈ S, (x ≤ d ∨ y ≤ d) ∧ (d ≤ x ∨ d ≤ y)

private theorem not_sep_trans {S : Set L} {x y z : L} (h₁ : ¬ Sep S x y) (h₂ : ¬ Sep S y z) :
    ¬ Sep S x z := by
  rintro ⟨d, hd, h, h'⟩
  rcases le_total d y with hdy | hdy
  · rcases h with h | h
    · exact h₁ ⟨d, hd, Or.inl h, Or.inr hdy⟩
    · exact h₂ ⟨d, hd, Or.inr h, Or.inl hdy⟩
  · rcases h' with h' | h'
    · exact h₁ ⟨d, hd, Or.inr hdy, Or.inl h'⟩
    · exact h₂ ⟨d, hd, Or.inl hdy, Or.inr h'⟩

private theorem not_sep_symm {S : Set L} {x y : L} (h : ¬ Sep S x y) : ¬ Sep S y x := by
  rintro ⟨d, hd, h1, h2⟩; exact h ⟨d, hd, h1.symm, h2.symm⟩

private theorem not_sep_refl {S : Set L} {x : L} (hx : x ∉ S) : ¬ Sep S x x := by
  rintro ⟨d, hd, h1, h2⟩
  have : d = x := le_antisymm (h2.elim id id) (h1.elim id id)
  exact hx (this ▸ hd)

/-- The equivalence "not separated by `S`" on `L ∖ S`. -/
private def sepSetoid (S : Set L) : Setoid {x : L // x ∉ S} where
  r x y := ¬ Sep S x.1 y.1
  iseqv := ⟨fun x ↦ not_sep_refl x.2, not_sep_symm, not_sep_trans⟩

/-- A set pairwise separated by points of a countable set embeds into `ℝ`. -/
private theorem emb_real_of_separated (S : Set L) (hS : S.Countable) (R : Set L)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, r < r' → ∃ d ∈ S, r < d ∧ d < r') : Emb R ℝ := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injective.mp hS
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hw : Summable w := summable_geometric_two
  let T : L → Set ℕ := fun r ↦ {n | ∃ d : S, e d = n ∧ (d : L) < r}
  let φ : L → ℝ := fun r ↦ ∑' n, (T r).indicator w n
  have hsum : ∀ r, Summable ((T r).indicator w) := fun r ↦ hw.indicator _
  refine Emb.ofStrictMono (fun r : R ↦ φ r) fun r r' hrr' ↦ ?_
  obtain ⟨d, hd, h1, h2⟩ := hsep r.1 r.2 r'.1 r'.2 hrr'
  refine Summable.tsum_lt_tsum (i := e ⟨d, hd⟩) (fun n ↦ ?_) ?_ (hsum _) (hsum _)
  · by_cases hn : n ∈ T r
    · have hn' : n ∈ T r' := by
        obtain ⟨d', hd'1, hd'2⟩ := hn
        exact ⟨d', hd'1, hd'2.trans (lt_trans h1 h2)⟩
      rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn']
    · rw [Set.indicator_of_notMem hn]
      exact Set.indicator_nonneg (fun n _ ↦ by positivity) n
  · have hn : e ⟨d, hd⟩ ∉ T r := by
      rintro ⟨d', hd'1, hd'2⟩
      have := he hd'1
      subst this
      exact lt_asymm h1 hd'2
    have hn' : e ⟨d, hd⟩ ∈ T r' := ⟨⟨d, hd⟩, rfl, h2⟩
    rw [Set.indicator_of_notMem hn, Set.indicator_of_mem hn']
    positivity

/-- If `L` has no uncountable real type, then for countable `S` there is a countable set of
representatives of the classes of `L ∖ S` modulo "not separated by `S`". -/
private theorem exists_reps (hreal : ∀ S : Set L, Emb S ℝ → S.Countable) {S : Set L}
    (hS : S.Countable) :
    ∃ R : Set L, R.Countable ∧ ∀ x, x ∉ S → ∃ r ∈ R, r ∉ S ∧ ¬ Sep S x r := by
  let rep : Quotient (sepSetoid S) → L := fun q ↦ q.out.1
  refine ⟨Set.range rep, hreal _ (emb_real_of_separated S hS _ ?_), fun x hx ↦ ?_⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ hlt
    have hne : q ≠ q' := by rintro rfl; exact lt_irrefl _ hlt
    have hsep : Sep S (rep q) (rep q') := by
      by_contra hc
      apply hne
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound hc
    obtain ⟨d, hd, h1, h2⟩ := hsep
    have hq : rep q ∉ S := q.out.2
    have hq' : rep q' ∉ S := q'.out.2
    refine ⟨d, hd, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact lt_of_le_of_ne h1 (fun h ↦ hq (h ▸ hd))
      · exact absurd (lt_of_lt_of_le hlt h1) (fun h ↦ by
          rcases h2 with h2 | h2
          · exact absurd (lt_of_lt_of_le hlt (le_trans h1 h2)) (lt_irrefl _)
          · exact absurd (h1.antisymm h2 ▸ hd) hq')
    · rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · exact absurd (le_antisymm h2 h1 ▸ hd) hq
        · exact absurd (lt_of_lt_of_le hlt (le_trans h1 h2)) (lt_irrefl _)
      · exact lt_of_le_of_ne h2 (fun h ↦ hq' (h ▸ hd))
  · refine ⟨rep ⟦⟨x, hx⟩⟧, ⟨_, rfl⟩, (Quotient.out ⟦(⟨x, hx⟩ : {x // x ∉ S})⟧).2, ?_⟩
    have := Quotient.mk_out (s := sepSetoid S) (⟨x, hx⟩ : {x // x ∉ S})
    exact not_sep_symm this

variable (hreal : ∀ S : Set L, Emb S ℝ → S.Countable)

open Classical in
/-- One closing-off step: add representatives of `L ∖ S` modulo `S`. -/
private noncomputable def closeStep (S : Set L) : Set L :=
  S ∪ if h : S.Countable then (exists_reps hreal h).choose else ∅

private theorem subset_closeStep (S : Set L) : S ⊆ closeStep hreal S := Set.subset_union_left

private theorem closeStep_countable {S : Set L} (hS : S.Countable) :
    (closeStep hreal S).Countable := by
  unfold closeStep
  simp only [hS, ↓reduceDIte]
  exact hS.union (exists_reps hreal hS).choose_spec.1

private theorem exists_rep_mem_closeStep {S : Set L} (hS : S.Countable) {x : L} (hx : x ∉ S) :
    ∃ r ∈ closeStep hreal S, r ∉ S ∧ ¬ Sep S x r := by
  obtain ⟨r, hr, h⟩ := (exists_reps hreal hS).choose_spec.2 x hx
  refine ⟨r, ?_, h⟩
  unfold closeStep
  simp only [hS, ↓reduceDIte]
  exact Or.inr hr

/-- The closing-off sequence `D a = ⋃_{b < a} closeStep (D b)` along `ω₁`. -/
private noncomputable def closeSeq : (Cardinal.aleph.{u} 1).ord.ToType → Set L :=
  (wellFounded_lt (α := (Cardinal.aleph.{u} 1).ord.ToType)).fix fun a IH ↦
    ⋃ b : Set.Iio a, closeStep hreal (IH b.1 b.2)

private theorem closeSeq_eq (a : (Cardinal.aleph.{u} 1).ord.ToType) :
    closeSeq hreal a = ⋃ b : Set.Iio a, closeStep hreal (closeSeq hreal b.1) :=
  (wellFounded_lt (α := (Cardinal.aleph.{u} 1).ord.ToType)).fix_eq _ a

private theorem closeSeq_countable (a : (Cardinal.aleph.{u} 1).ord.ToType) :
    (closeSeq hreal a).Countable := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rw [closeSeq_eq]
    have : Countable (Set.Iio a) := (countable_Iio_omega1 a).to_subtype
    exact Set.countable_iUnion fun b ↦ closeStep_countable hreal (ih b.1 b.2)

private theorem closeStep_subset_closeSeq {a b : (Cardinal.aleph.{u} 1).ord.ToType} (h : a < b) :
    closeStep hreal (closeSeq hreal a) ⊆ closeSeq hreal b := by
  rw [closeSeq_eq hreal b]
  exact Set.subset_iUnion_of_subset ⟨a, h⟩ subset_rfl

private theorem omega1_exists_gt (a : (Cardinal.aleph.{u} 1).ord.ToType) : ∃ b, a < b := by
  obtain ⟨p, -, hp⟩ := exists_gt_of_not_countable_omega1 Set.univ
    (fun h ↦ not_countable_omega1 (Set.countable_univ_iff.mp h)) a
  exact ⟨p, hp⟩

variable (h1 : ¬ Emb (Cardinal.aleph.{u} 1).ord.ToType L)
  (h2 : ¬ Emb (Cardinal.aleph.{u} 1).ord.ToTypeᵒᵈ L)
include hreal h1 h2

private theorem exists_mem_closeSeq (x : L) : ∃ a, x ∈ closeSeq hreal a := by
  by_contra hx
  push Not at hx
  have hr : ∀ a, ∃ r ∈ closeStep hreal (closeSeq hreal a), r ∉ closeSeq hreal a ∧
      ¬ Sep (closeSeq hreal a) x r := fun a ↦
    exists_rep_mem_closeStep hreal (closeSeq_countable hreal a) (hx a)
  choose r hrmem hrnot hrsep using hr
  have hrx : ∀ a, r a ≠ x := by
    intro a h
    obtain ⟨b, hb⟩ := omega1_exists_gt a
    exact hx b (h ▸ closeStep_subset_closeSeq hreal hb (hrmem a))
  have key : ∀ a b, a < b →
      ¬ ((x ≤ r a ∨ r b ≤ r a) ∧ (r a ≤ x ∨ r a ≤ r b)) := fun a b hab h ↦
    hrsep b ⟨r a, closeStep_subset_closeSeq hreal hab (hrmem a), h⟩
  let P : Set (Cardinal.aleph.{u} 1).ord.ToType := {a | r a < x}
  let Q : Set (Cardinal.aleph.{u} 1).ord.ToType := {a | x < r a}
  by_cases hP : P.Countable
  · have hQ : ¬ Q.Countable := by
      intro hQ
      apply not_countable_omega1.{u}
      rw [← Set.countable_univ_iff]
      refine (hP.union hQ).mono fun a _ ↦ ?_
      rcases lt_or_gt_of_ne (hrx a) with h | h
      · exact Or.inl h
      · exact Or.inr h
    apply h2
    refine (Emb.dual (nonempty_omega1_orderEmbedding_of_not_countable Q hQ)).trans
      (Emb.ofStrictMono (fun a : Qᵒᵈ ↦ r (ofDual a).1) fun a b hab ↦ ?_)
    have hab' : (ofDual b).1 < (ofDual a).1 := hab
    have := key _ _ hab'
    have hb : x < r (ofDual b).1 := (ofDual b).2
    by_contra hc
    exact this ⟨Or.inl hb.le, Or.inr (not_lt.mp hc)⟩
  · apply h1
    refine Emb.trans (nonempty_omega1_orderEmbedding_of_not_countable P hP)
      (Emb.ofStrictMono (fun a : P ↦ r a.1) fun a b hab ↦ ?_)
    have := key a.1 b.1 hab
    have ha : r a.1 < x := a.2
    by_contra hc
    exact this ⟨Or.inr (not_lt.mp hc), Or.inl ha.le⟩

/-- A linear order with no uncountable real type, no `ω₁` and no `ω₁*` has size at most
`ℵ₁`. -/
private theorem mk_le_aleph_one_of : #L ≤ ℵ₁ := by
  choose a ha using exists_mem_closeSeq hreal h1 h2
  have hinj : ∀ b, ∃ g : L → ℕ, Set.InjOn g (closeSeq hreal b) := fun b ↦
    Set.countable_iff_exists_injOn.mp (closeSeq_countable hreal b)
  choose g hg using hinj
  have : Function.Injective (fun x : L ↦ (a x, g (a x) x)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hab, hgg⟩ := hxy
    rw [hab] at hgg
    exact hg (a y) (hab ▸ ha x) (ha y) hgg
  refine (Cardinal.mk_le_of_injective this).trans ?_
  simp only [Cardinal.mk_prod, mk_toType, Cardinal.card_ord, Cardinal.mk_nat,
    Cardinal.lift_aleph0, Cardinal.lift_uzero]
  rw [Cardinal.mul_eq_left (aleph0_le_aleph 1) (aleph0_le_aleph 1) aleph0_ne_zero]

end Card

/-- A linear order which is an Aronszajn line or countable has cardinality at most `ℵ₁`. -/
theorem mk_le_aleph_one_of_isAronszajnLine_or_countable {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A ∨ Countable A) : #A ≤ ℵ₁ := by
  obtain ⟨h1, h2, h3⟩ := isAronszajnLine_or_countable_iff.{u, u}.mp hA
  exact mk_le_aleph_one_of h3 (not_nonempty_iff.mpr h1) (not_nonempty_iff.mpr h2)

/-- **Aronszajn lines have cardinality `ℵ₁`** (ZFC). -/
theorem IsAronszajnLine.mk_eq_aleph_one {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) : #A = ℵ₁ := by
  refine le_antisymm (mk_le_aleph_one_of_isAronszajnLine_or_countable (Or.inl hA)) ?_
  rw [aleph_one_le_iff, lt_iff_not_ge, Cardinal.mk_le_aleph0_iff]
  exact not_countable_iff.mpr hA.uncountable

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
