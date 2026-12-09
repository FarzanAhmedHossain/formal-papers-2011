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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.ALineBasic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Rat.Encodable

/-!
# Countryman lines

A *Countryman line* is an uncountable linear order `C` whose square `C × C`, with the
coordinatewise (product) order, is a countable union of chains. Countryman lines were
introduced by Countryman (who asked whether they exist); the first construction in ZFC is due
to Shelah, and a canonical one, via walks on ordinals, to Todorčević.

This module proves the basic ZFC facts about Countryman lines:

* Countryman lines are closed under reversal and under uncountable suborders;
* every Countryman line is an Aronszajn line: along a copy of `ω₁`, each row of `C²` has a
  cofinal colour class, and two cofinal classes of one colour in different rows produce two
  incomparable points of one chain; and in a chain of `ℝ²` the columns with at least two points
  are separated by rationals;
* a Countryman line `C` and its reverse `C*` are *far*: no uncountable linear order embeds into
  both, so in particular `C ⋠ C*` and `C* ⋠ C`;
* the lexicographic square `C ×ₗ C` of a Countryman line is Countryman, and so is the dense
  line `C ×ₗ ℚ`;
* `ℚ`, `ℝ` and `ω₁` are not Countryman.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `IsCountryman`: the predicate ([MR], Section 1: "C-line").
- `IsCountryman.isAronszajnLine`: Countryman lines are Aronszajn lines ([MR], Section 1, "It
  can be seen that every C-line is Aronszajn").
- `IsCountryman.orderDual`, `IsCountryman.of_orderEmbedding`, `IsCountryman.subtype`:
  closure properties.
- `IsCountryman.countable_of_orderEmbedding_of_orderEmbedding_orderDual`: `C` and `C*` are
  far ([MR], Section 1).
- `IsCountryman.lexSquare`, `IsCountryman.lexProd_rat`.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Section 1.

- S. Todorčević, *Partitioning pairs of countable ordinals*, Acta Math. 159 (1987), 261–294,
  DOI: 10.1007/BF02392561.
- S. Shelah, *Decomposing uncountable squares to countably many chains*, J. Combin. Theory
  Ser. A 21 (1976), 110–114, DOI: 10.1016/0097-3165(76)90053-4.
- J. T. Moore, *A five element basis for the uncountable linear orders*, Ann. of Math. (2) 163
  (2006), 669–688, DOI: 10.4007/annals.2006.163.669.
-/

public section

universe u v w

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal OrderDual PaperLib.Order.Laver

/-- A **Countryman line**: an uncountable linear order whose square, with the coordinatewise
order, is covered by countably many chains. -/
@[expose] def IsCountryman (C : Type u) [LinearOrder C] : Prop :=
  Uncountable C ∧ ∃ K : ℕ → Set (C × C), (∀ p, ∃ n, p ∈ K n) ∧ ∀ n, IsChain (· ≤ ·) (K n)

/-- Unfolding characterization of `IsCountryman`. -/
theorem isCountryman_iff {C : Type u} [LinearOrder C] :
    IsCountryman C ↔ Uncountable C ∧
      ∃ K : ℕ → Set (C × C), (∀ p, ∃ n, p ∈ K n) ∧ ∀ n, IsChain (· ≤ ·) (K n) :=
  Iff.rfl

/-- Countable pigeonhole: a map from an uncountable type to `ℕ` identifies two distinct
points. -/
private theorem exists_ne_eq_of_not_countable {X : Type v} (hX : ¬ Countable X) (c : X → ℕ) :
    ∃ x y, x ≠ y ∧ c x = c y := by
  by_contra h
  push Not at h
  exact hX (Function.Injective.countable (f := c) fun x y hxy ↦ by
    by_contra hne; exact h x y hne hxy)

/-- A countable linear order is not Countryman. -/
theorem not_isCountryman_of_countable (C : Type u) [LinearOrder C] [Countable C] :
    ¬ IsCountryman C := fun h ↦ not_countable_iff.mpr h.1 ‹_›

namespace IsCountryman

variable {C : Type u} [LinearOrder C]

/-- A Countryman line is uncountable. -/
theorem uncountable (hC : IsCountryman C) : Uncountable C := hC.1

/-- The square of a Countryman line is covered by countably many chains. -/
theorem exists_isChain (hC : IsCountryman C) :
    ∃ K : ℕ → Set (C × C), (∀ p, ∃ n, p ∈ K n) ∧ ∀ n, IsChain (· ≤ ·) (K n) := hC.2

private theorem not_countable (hC : IsCountryman C) : ¬ Countable C :=
  not_countable_iff.mpr hC.1

/-- The reverse of a Countryman line is Countryman. -/
theorem orderDual (hC : IsCountryman C) : IsCountryman Cᵒᵈ := by
  obtain ⟨hu, K, hcov, hch⟩ := hC
  refine ⟨not_countable_iff.mp fun h ↦ not_countable_iff.mpr hu h,
    fun n ↦ {p | (ofDual p.1, ofDual p.2) ∈ K n}, fun p ↦ hcov (ofDual p.1, ofDual p.2),
    fun n p hp q hq hpq ↦ ?_⟩
  have hne : (ofDual p.1, ofDual p.2) ≠ (ofDual q.1, ofDual q.2) := by
    intro h; apply hpq; simp only [Prod.mk.injEq] at h
    exact Prod.ext (ofDual.injective h.1) (ofDual.injective h.2)
  rcases hch n hp hq hne with h | h
  · right; exact ⟨h.1, h.2⟩
  · left; exact ⟨h.1, h.2⟩

/-- An uncountable linear order that order-embeds into a Countryman line is Countryman. -/
theorem of_orderEmbedding {D : Type v} [LinearOrder D] (hC : IsCountryman C) (f : D ↪o C)
    (hD : Uncountable D) : IsCountryman D := by
  obtain ⟨-, K, hcov, hch⟩ := hC
  refine ⟨hD, fun n ↦ {p | (f p.1, f p.2) ∈ K n}, fun p ↦ hcov (f p.1, f p.2),
    fun n p hp q hq hpq ↦ ?_⟩
  have hne : (f p.1, f p.2) ≠ (f q.1, f q.2) := by
    intro h; apply hpq; simp only [Prod.mk.injEq] at h
    exact Prod.ext (f.injective h.1) (f.injective h.2)
  rcases hch n hp hq hne with h | h
  · left; exact ⟨f.le_iff_le.mp h.1, f.le_iff_le.mp h.2⟩
  · right; exact ⟨f.le_iff_le.mp h.1, f.le_iff_le.mp h.2⟩

/-- An uncountable subset of a Countryman line is Countryman. -/
theorem subtype (hC : IsCountryman C) (S : Set C) (hS : ¬ S.Countable) : IsCountryman S :=
  hC.of_orderEmbedding (OrderEmbedding.subtype _)
    (not_countable_iff.mp (by rwa [Set.countable_coe_iff]))

/-- A linear order bi-embeddable with a Countryman line is Countryman. -/
theorem of_equi {D : Type v} [LinearOrder D] (hC : IsCountryman C) (h : Equi D C) :
    IsCountryman D := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := h
  exact hC.of_orderEmbedding f
    (not_countable_iff.mp fun hD ↦ hC.not_countable (Function.Injective.countable g.injective))

/-- A Countryman line contains no `ω₁`-like order (uncountable, with countable initial
segments). -/
private theorem not_emb_of_omega1Like (hC : IsCountryman C) {W : Type v} [LinearOrder W]
    (hW : ¬ Countable W) (hI : ∀ w : W, (Set.Iio w).Countable) : ¬ Emb W C := by
  rintro ⟨f⟩
  obtain ⟨-, K, hcov, hch⟩ := hC
  let S : ℕ → W → Set W := fun n b ↦ {a | (f a, f b) ∈ K n}
  have hex : ∀ b, ∃ n, ¬ (S n b).Countable := fun b ↦
    exists_not_countable_of_forall_exists_mem hW (fun n ↦ S n b) (fun a ↦ hcov (f a, f b))
  choose N hN using hex
  apply hW
  refine Function.Injective.countable (f := N) ?_
  intro b b' hbb'
  by_contra hne
  wlog hlt : b < b' generalizing b b'
  · exact this hbb'.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨a', ha'⟩ : (S (N b') b').Nonempty := by
    by_contra he
    exact hN b' (Set.not_nonempty_iff_eq_empty.mp he ▸ Set.countable_empty)
  obtain ⟨s, hs, has⟩ : ∃ s ∈ S (N b) b, a' < s := by
    by_contra hc
    push Not at hc
    apply hN b
    refine ((hI a').union (Set.countable_singleton a')).mono fun p hp ↦ ?_
    rcases (hc p hp).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  have hp : (f s, f b) ∈ K (N b) := hs
  have hq : (f a', f b') ∈ K (N b) := hbb' ▸ ha'
  have hne' : (f s, f b) ≠ (f a', f b') := by
    intro h; simp only [Prod.mk.injEq] at h; exact hne (f.injective h.2)
  rcases hch (N b) hp hq hne' with h | h
  · exact absurd (f.lt_iff_lt.mpr has) (not_lt.mpr h.1)
  · exact absurd (f.lt_iff_lt.mpr hlt) (not_lt.mpr h.2)

/-- `ω₁` (in any universe) does not embed into a Countryman line. -/
theorem isEmpty_omega1_orderEmbedding (hC : IsCountryman C) :
    IsEmpty ((Cardinal.aleph.{v} 1).ord.ToType ↪o C) :=
  not_nonempty_iff.mp <| hC.not_emb_of_omega1Like not_countable_omega1 countable_Iio_omega1

/-- `ω₁*` (in any universe) does not embed into a Countryman line. -/
theorem isEmpty_omega1_orderDual_orderEmbedding (hC : IsCountryman C) :
    IsEmpty ((Cardinal.aleph.{v} 1).ord.ToTypeᵒᵈ ↪o C) := by
  refine not_nonempty_iff.mp fun h ↦ ?_
  have h' : Emb (Cardinal.aleph.{v} 1).ord.ToType Cᵒᵈ := emb_dual_left.mp h
  exact (hC.orderDual.isEmpty_omega1_orderEmbedding.{u, v}).false h'.some

/-- A Countryman line does not embed into `ℝ`. -/
theorem isEmpty_orderEmbedding_real (hC : IsCountryman C) : IsEmpty (C ↪o ℝ) := by
  refine ⟨fun g ↦ ?_⟩
  obtain ⟨hu, K, hcov, hch⟩ := hC
  have hu' : ¬ Countable C := not_countable_iff.mpr hu
  -- the "fat" columns of the `n`-th chain
  let E : ℕ → Set C := fun n ↦ {x | ∃ y₁ y₂, y₁ < y₂ ∧ (x, y₁) ∈ K n ∧ (x, y₂) ∈ K n}
  have hE : ∀ n, (E n).Countable := by
    intro n
    have hx : ∀ x : E n, ∃ y₁ y₂, y₁ < y₂ ∧ (x.1, y₁) ∈ K n ∧ (x.1, y₂) ∈ K n := fun x ↦ x.2
    choose y₁ y₂ hy hy₁ hy₂ using hx
    have hq : ∀ x : E n, ∃ q : ℚ, g (y₁ x) < q ∧ (q : ℝ) < g (y₂ x) := fun x ↦
      exists_rat_btwn (g.lt_iff_lt.mpr (hy x))
    choose q hq₁ hq₂ using hq
    have hmono : ∀ x x' : E n, x.1 < x'.1 → q x < q x' := by
      intro x x' hxx'
      have hne : (x.1, y₂ x) ≠ (x'.1, y₁ x') := by
        intro h; simp only [Prod.mk.injEq] at h; exact hxx'.ne h.1
      rcases hch n (hy₂ x) (hy₁ x') hne with h | h
      · have h1 : g (y₂ x) ≤ g (y₁ x') := g.le_iff_le.mpr h.2
        have : (q x : ℝ) < q x' := ((hq₂ x).trans_le h1).trans (hq₁ x')
        exact_mod_cast this
      · exact absurd h.1 (not_le.mpr hxx')
    rw [← Set.countable_coe_iff]
    refine Function.Injective.countable (f := q) fun x x' hxx' ↦ ?_
    rcases lt_trichotomy x.1 x'.1 with h | h | h
    · exact absurd hxx' (hmono x x' h).ne
    · exact Subtype.ext h
    · exact absurd hxx' (hmono x' x h).ne'
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ n, E n := by
    by_contra h
    push Not at h
    exact hu' (Set.countable_univ_iff.mp ((Set.countable_iUnion hE).mono fun y _ ↦ h y))
  apply hu'
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion (fun n ↦ Set.Subsingleton.countable
    (s := {y | (x, y) ∈ K n}) ?_)).mono (fun y _ ↦ Set.mem_iUnion.mpr (hcov (x, y)))
  intro y₁ h₁ y₂ h₂
  by_contra hne
  apply hx
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.mem_iUnion.mpr ⟨n, y₁, y₂, h, h₁, h₂⟩
  · exact Set.mem_iUnion.mpr ⟨n, y₂, y₁, h, h₂, h₁⟩

/-- Every real-type suborder of a Countryman line is countable. -/
theorem countable_of_orderEmbedding_real (hC : IsCountryman C) (S : Set C)
    (hS : Nonempty (S ↪o ℝ)) : S.Countable := by
  by_contra h
  exact (hC.subtype S h).isEmpty_orderEmbedding_real.false hS.some

/-- **Every Countryman line is an Aronszajn line** (ZFC). -/
theorem isAronszajnLine (hC : IsCountryman C) : Order.IsAronszajnLine C :=
  isAronszajnLine_iff_forall_countable.{u, 0}.mpr ⟨hC.uncountable,
    hC.isEmpty_omega1_orderEmbedding, hC.isEmpty_omega1_orderDual_orderEmbedding,
    hC.countable_of_orderEmbedding_real⟩

/-- Every Countryman line has cardinality `ℵ₁`. -/
theorem mk_eq_aleph_one (hC : IsCountryman C) : #C = ℵ₁ :=
  IsAronszajnLine.mk_eq_aleph_one hC.isAronszajnLine

/-- Every countable linear order embeds into every Countryman line. -/
theorem nonempty_orderEmbedding_of_countable (hC : IsCountryman C) (L : Type v) [LinearOrder L]
    [Countable L] : Nonempty (L ↪o C) :=
  IsAronszajnLine.nonempty_orderEmbedding_of_countable hC.isAronszajnLine L

/-- **`C` and `C*` are far**: a linear order that embeds both into a Countryman line `C` and
into its reverse `C*` is countable. -/
theorem countable_of_orderEmbedding_of_orderEmbedding_orderDual (hC : IsCountryman C)
    {X : Type v} [LinearOrder X] (f : X ↪o C) (g : X ↪o Cᵒᵈ) : Countable X := by
  by_contra hX
  obtain ⟨-, K, hcov, hch⟩ := hC
  have hc : ∀ x : X, ∃ n, (f x, ofDual (g x)) ∈ K n := fun x ↦ hcov _
  choose c hc using hc
  obtain ⟨x, y, hne, hxy⟩ := exists_ne_eq_of_not_countable hX c
  wlog hlt : x < y generalizing x y
  · exact this y x hne.symm hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h1 : f x < f y := f.lt_iff_lt.mpr hlt
  have h2 : ofDual (g y) < ofDual (g x) := g.lt_iff_lt.mpr hlt
  have hne' : (f x, ofDual (g x)) ≠ (f y, ofDual (g y)) := by
    intro h; simp only [Prod.mk.injEq] at h; exact h1.ne h.1
  have hy := hc y
  rw [← hxy] at hy
  rcases hch (c x) (hc x) hy hne' with h | h
  · exact absurd h.2 (not_le.mpr h2)
  · exact absurd h.1 (not_le.mpr h1)

/-- A Countryman line does not embed into its reverse: `C ⋠ C*`. -/
theorem isEmpty_orderEmbedding_orderDual (hC : IsCountryman C) : IsEmpty (C ↪o Cᵒᵈ) :=
  ⟨fun g ↦ hC.not_countable (hC.countable_of_orderEmbedding_of_orderEmbedding_orderDual
    ((OrderIso.refl C).toOrderEmbedding) g)⟩

/-- The reverse of a Countryman line does not embed into it: `C* ⋠ C`. -/
theorem isEmpty_orderDual_orderEmbedding (hC : IsCountryman C) : IsEmpty (Cᵒᵈ ↪o C) :=
  not_nonempty_iff.mp fun h ↦ hC.isEmpty_orderEmbedding_orderDual.false
    (emb_dual_left.mp h).some

/-- No uncountable suborder of a Countryman line `C` embeds into `C*`. -/
theorem isEmpty_subtype_orderEmbedding_orderDual (hC : IsCountryman C) (S : Set C)
    (hS : ¬ S.Countable) : IsEmpty (S ↪o Cᵒᵈ) :=
  ⟨fun g ↦ hS (Set.countable_coe_iff.mp
    (hC.countable_of_orderEmbedding_of_orderEmbedding_orderDual (OrderEmbedding.subtype _) g))⟩

/-! ### The lexicographic square -/

/-- Two points of `X × X` are comparable in the coordinatewise order. -/
private def Cmp {X : Type u} [LinearOrder X] (x y x' y' : X) : Prop :=
  (x ≤ x' ∧ y ≤ y') ∨ (x' ≤ x ∧ y' ≤ y)

private theorem lexSquare_key {a b c d a' b' c' d' : C}
    (h2 : Cmp b d b' d') (h3 : Cmp a d a' d') (h4 : Cmp b c b' c')
    (ha : a ≤ a') (hc : c ≤ c') :
    (toLex (a, b) ≤ toLex (a', b') ∧ toLex (c, d) ≤ toLex (c', d')) ∨
      (toLex (a', b') ≤ toLex (a, b) ∧ toLex (c', d') ≤ toLex (c, d)) := by
  simp only [Prod.Lex.toLex_le_toLex]
  rcases ha.lt_or_eq with ha | rfl <;> rcases hc.lt_or_eq with hc | rfl
  · exact Or.inl ⟨Or.inl ha, Or.inl hc⟩
  · rcases h3 with h | h
    · exact Or.inl ⟨Or.inl ha, Or.inr ⟨rfl, h.2⟩⟩
    · exact absurd h.1 (not_le.mpr ha)
  · rcases h4 with h | h
    · exact Or.inl ⟨Or.inr ⟨rfl, h.1⟩, Or.inl hc⟩
    · exact absurd h.2 (not_le.mpr hc)
  · rcases h2 with h | h
    · exact Or.inl ⟨Or.inr ⟨rfl, h.1⟩, Or.inr ⟨rfl, h.2⟩⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, h.1⟩, Or.inr ⟨rfl, h.2⟩⟩

/-- **The lexicographic square of a Countryman line is Countryman** (ZFC).

Colour a pair `((a, b), (c, d))` by the indices of chains containing `(a, c)`, `(b, d)`,
`(a, d)` and `(b, c)`; two pairs of one colour are comparable. -/
theorem lexSquare (hC : IsCountryman C) : IsCountryman (C ×ₗ C) := by
  obtain ⟨hu, K, hcov, hch⟩ := hC
  have cmp : ∀ n (x y x' y' : C), (x, y) ∈ K n → (x', y') ∈ K n → Cmp x y x' y' := by
    intro n x y x' y' h h'
    by_cases he : (x, y) = (x', y')
    · simp only [Prod.mk.injEq] at he
      exact Or.inl ⟨he.1.le, he.2.le⟩
    · exact hch n h h' he
  refine ⟨not_countable_iff.mp fun h ↦ not_countable_iff.mpr hu ?_, ?_⟩
  · exact Function.Injective.countable (f := fun c : C ↦ (toLex (c, c) : C ×ₗ C))
      (fun x y hxy ↦ by simpa using congrArg (fun p ↦ (ofLex p).1) hxy)
  let e : ℕ ≃ ℕ × ℕ × ℕ × ℕ := (Denumerable.eqv _).symm
  let P : ℕ × ℕ × ℕ × ℕ → Set ((C ×ₗ C) × (C ×ₗ C)) := fun m ↦
    {p | ((ofLex p.1).1, (ofLex p.2).1) ∈ K m.1 ∧ ((ofLex p.1).2, (ofLex p.2).2) ∈ K m.2.1 ∧
      ((ofLex p.1).1, (ofLex p.2).2) ∈ K m.2.2.1 ∧ ((ofLex p.1).2, (ofLex p.2).1) ∈ K m.2.2.2}
  refine ⟨fun k ↦ P (e k), fun p ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨n1, h1⟩ := hcov ((ofLex p.1).1, (ofLex p.2).1)
    obtain ⟨n2, h2⟩ := hcov ((ofLex p.1).2, (ofLex p.2).2)
    obtain ⟨n3, h3⟩ := hcov ((ofLex p.1).1, (ofLex p.2).2)
    obtain ⟨n4, h4⟩ := hcov ((ofLex p.1).2, (ofLex p.2).1)
    exact ⟨e.symm (n1, n2, n3, n4), by
      simp only [Equiv.apply_symm_apply]; exact ⟨h1, h2, h3, h4⟩⟩
  · rintro ⟨p₁, p₂⟩ ⟨h1, h2, h3, h4⟩ ⟨q₁, q₂⟩ ⟨h1', h2', h3', h4'⟩ -
    obtain ⟨a, b⟩ := p₁; obtain ⟨c, d⟩ := p₂; obtain ⟨a', b'⟩ := q₁; obtain ⟨c', d'⟩ := q₂
    change (a, c) ∈ K _ at h1; change (b, d) ∈ K _ at h2
    change (a, d) ∈ K _ at h3; change (b, c) ∈ K _ at h4
    change (a', c') ∈ K _ at h1'; change (b', d') ∈ K _ at h2'
    change (a', d') ∈ K _ at h3'; change (b', c') ∈ K _ at h4'
    change (toLex (a, b) ≤ toLex (a', b') ∧ toLex (c, d) ≤ toLex (c', d')) ∨
      (toLex (a', b') ≤ toLex (a, b) ∧ toLex (c', d') ≤ toLex (c, d))
    rcases cmp _ _ _ _ _ h1 h1' with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · exact lexSquare_key (cmp _ _ _ _ _ h2 h2') (cmp _ _ _ _ _ h3 h3')
        (cmp _ _ _ _ _ h4 h4') ha hc
    · have sw : ∀ {n x y x' y'}, (x, y) ∈ K n → (x', y') ∈ K n → Cmp x' y' x y :=
        fun hx hy ↦ (cmp _ _ _ _ _ hy hx)
      exact (lexSquare_key (sw h2 h2') (sw h3 h3') (sw h4 h4') ha hc).symm

/-- **`C ×ₗ ℚ` is Countryman** for every Countryman line `C`. It is moreover densely ordered
without end points (Mathlib instances), and `C` embeds into it via `c ↦ (c, 0)`. -/
theorem lexProd_rat (hC : IsCountryman C) : IsCountryman (C ×ₗ ℚ) := by
  obtain ⟨f⟩ := hC.nonempty_orderEmbedding_of_countable ℚ
  obtain ⟨g⟩ : Emb (C ×ₗ ℚ) (C ×ₗ C) := emb_lex (emb_refl C) ⟨f⟩
  obtain ⟨h⟩ : Emb C (C ×ₗ ℚ) := emb_lex_left
  exact hC.lexSquare.of_orderEmbedding g
    (not_countable_iff.mp fun hc ↦ hC.not_countable (Function.Injective.countable h.injective))

end IsCountryman

/-! ### Negative examples -/

/-- `ℚ` is not Countryman. -/
theorem not_isCountryman_rat : ¬ IsCountryman ℚ := not_isCountryman_of_countable ℚ

/-- `ℝ` is not Countryman. -/
theorem not_isCountryman_real : ¬ IsCountryman ℝ := fun h ↦
  h.isEmpty_orderEmbedding_real.false (OrderIso.refl ℝ).toOrderEmbedding

/-- `ω₁` is not Countryman. -/
theorem not_isCountryman_omega1 : ¬ IsCountryman (Cardinal.aleph.{u} 1).ord.ToType := fun h ↦
  h.isEmpty_omega1_orderEmbedding.{u, u}.false (OrderIso.refl _).toOrderEmbedding

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
