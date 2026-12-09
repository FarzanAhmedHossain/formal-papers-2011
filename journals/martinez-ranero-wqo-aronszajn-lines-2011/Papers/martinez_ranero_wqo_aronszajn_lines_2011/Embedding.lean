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

public import Mathlib.Order.Prod.Lex.Basic
public import PaperLib.Order.LinearOrder.Laver.Embeddability

/-!
# Embeddability and bi-embeddability of linear orders

[MR] writes `A ⪯ B` when there is a strictly increasing map `A → B`, i.e. an order embedding
`A ↪o B`, and `A ≡ B` when `A ⪯ B` and `B ⪯ A`. PaperLib provides the quasi-order
`PaperLib.Order.Laver.Emb` (`A ⪯ B`) with composition, reversal, and functoriality of ordered
sums `⊕ₗ` and indexed lexicographic sums `Σₗ`. This module adds the paper-local API used in the
rest of the formalization:

* bi-embeddability `Equi A B` (`A ≡ B`) and its closure properties;
* embeddings of the summands into an ordered sum, and monotonicity of `⊕ₗ`;
* monotonicity of indexed sums in the blocks and along embeddings of the index set;
* monotonicity of lexicographic products `×ₗ`, the factor embeddings, reversal of `×ₗ`, and
  the comparison `Σₗ (_ : I), B ≡ I ×ₗ B`.

## Main declarations

- `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Equi`: bi-embeddability `A ≡ B`.
- `Papers.martinez_ranero_wqo_aronszajn_lines_2011.emb_sumLex`,
  `Papers.martinez_ranero_wqo_aronszajn_lines_2011.emb_sigma_map`,
  `Papers.martinez_ranero_wqo_aronszajn_lines_2011.emb_lex`: monotonicity of `⊕ₗ`, `Σₗ`, `×ₗ`.
- `Papers.martinez_ranero_wqo_aronszajn_lines_2011.equi_sigma_const`: constant indexed sums are
  lexicographic products.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Section 2 (notation `⪯`, `≡`).
-/

public section

universe u v w x

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Sum OrderDual PaperLib.Order.Laver

/-! ## Embeddability -/

section Emb

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

/-- Embeddability is reflexive. -/
theorem emb_refl (α : Type u) [LinearOrder α] : Emb α α :=
  ⟨(OrderIso.refl α).toOrderEmbedding⟩

/-- A nonempty order embeds only into a nonempty order. -/
theorem nonempty_of_emb (h : Emb α β) [Nonempty α] : Nonempty β :=
  let ⟨f⟩ := h; ⟨f (Classical.arbitrary α)⟩

end Emb

/-! ## Bi-embeddability -/

/-- `α` and `β` are bi-embeddable (`α ≡ β` in [MR]): each order-embeds into the other. -/
@[expose] def Equi (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Prop :=
  Emb α β ∧ Emb β α

namespace Equi

variable {α : Type u} {β : Type v} {γ : Type w}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Bi-embeddability is reflexive. -/
@[refl] theorem refl (α : Type u) [LinearOrder α] : Equi α α :=
  ⟨emb_refl α, emb_refl α⟩

/-- Bi-embeddability is symmetric. -/
theorem symm (h : Equi α β) : Equi β α := ⟨h.2, h.1⟩

/-- Bi-embeddability is transitive. -/
theorem trans (h₁ : Equi α β) (h₂ : Equi β γ) : Equi α γ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Isomorphic orders are bi-embeddable. -/
theorem ofIso (e : α ≃o β) : Equi α β := ⟨Emb.ofIso e, Emb.ofIso e.symm⟩

/-- Embeddability out of bi-embeddable orders agrees. -/
theorem emb_left (h : Equi α β) : Emb α γ ↔ Emb β γ :=
  ⟨fun h' ↦ h.2.trans h', fun h' ↦ h.1.trans h'⟩

/-- Embeddability into bi-embeddable orders agrees. -/
theorem emb_right (h : Equi β γ) : Emb α β ↔ Emb α γ :=
  ⟨fun h' ↦ h'.trans h.1, fun h' ↦ h'.trans h.2⟩

/-- Bi-embeddability is preserved by reversing both orders. -/
theorem dual (h : Equi α β) : Equi αᵒᵈ βᵒᵈ := ⟨h.1.dual, h.2.dual⟩

end Equi

/-- Bi-embeddability is invariant under reversing both orders. -/
theorem equi_dual_iff {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β] :
    Equi αᵒᵈ βᵒᵈ ↔ Equi α β :=
  ⟨fun h ↦ h.dual, fun h ↦ h.dual⟩

/-! ## Ordered sums -/

section Sum

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- Left summand inclusion `α ↪o α ⊕ₗ β`. -/
def inlEmb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : α ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (fun a ↦ toLex (inl a)) Lex.inl_strictMono

/-- The left summand embeds into an ordered sum. -/
theorem emb_sum_left : Emb α (α ⊕ₗ β) := ⟨inlEmb α β⟩

/-- The right summand embeds into an ordered sum. -/
theorem emb_sum_right : Emb β (α ⊕ₗ β) := ⟨inrEmb α β⟩

/-- Monotonicity of `⊕ₗ` in both summands. -/
theorem emb_sumLex (h₁ : Emb α γ) (h₂ : Emb β δ) : Emb (α ⊕ₗ β) (γ ⊕ₗ δ) :=
  let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨sumLexMapEmb f g⟩

/-- Bi-embeddability is compatible with `⊕ₗ`. -/
theorem equi_sumLex (h₁ : Equi α γ) (h₂ : Equi β δ) : Equi (α ⊕ₗ β) (γ ⊕ₗ δ) :=
  ⟨emb_sumLex h₁.1 h₂.1, emb_sumLex h₁.2 h₂.2⟩

/-- Reversal of an ordered sum: `(α ⊕ₗ β)ᵒᵈ ≡ βᵒᵈ ⊕ₗ αᵒᵈ` (an order isomorphism). -/
theorem equi_sum_dual : Equi (α ⊕ₗ β)ᵒᵈ (βᵒᵈ ⊕ₗ αᵒᵈ) :=
  Equi.ofIso (OrderIso.sumLexDualAntidistrib α β)

end Sum

/-! ## Indexed lexicographic sums -/

section Sigma

variable {I : Type u} {J : Type v} [LinearOrder I] [LinearOrder J]
variable {A : I → Type w} [∀ i, LinearOrder (A i)]

/-- An order embedding into one block embeds into the indexed sum. -/
theorem emb_to_sigma {α : Type x} [LinearOrder α] {i : I} (h : Emb α (A i)) :
    Emb α (Σₗ i, A i) := h.trans (emb_block i)

/-- Restricting an indexed sum along an embedding of index sets. -/
theorem emb_sigma_reindex (f : J ↪o I) : Emb (Σₗ j, A (f j)) (Σₗ i, A i) :=
  ⟨sigmaLexMapEmb f fun j ↦ (OrderIso.refl (A (f j))).toOrderEmbedding⟩

/-- Blockwise monotonicity of indexed sums. -/
theorem emb_sigma {B : I → Type x} [∀ i, LinearOrder (B i)] (h : ∀ i, Emb (A i) (B i)) :
    Emb (Σₗ i, A i) (Σₗ i, B i) :=
  ⟨sigmaLexMapEmb (OrderIso.refl I).toOrderEmbedding fun i ↦ (h i).some⟩

/-- Monotonicity of indexed sums: an embedding of index sets together with blockwise
embeddings. -/
theorem emb_sigma_map {B : J → Type x} [∀ j, LinearOrder (B j)] (f : I ↪o J)
    (h : ∀ i, Emb (A i) (B (f i))) : Emb (Σₗ i, A i) (Σₗ j, B j) :=
  ⟨sigmaLexMapEmb f fun i ↦ (h i).some⟩

end Sigma

/-! ## Lexicographic products -/

section Lex

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- Monotonicity of `×ₗ` in both factors. -/
theorem emb_lex (h₁ : Emb α γ) (h₂ : Emb β δ) : Emb (α ×ₗ β) (γ ×ₗ δ) := by
  obtain ⟨f⟩ := h₁; obtain ⟨g⟩ := h₂
  refine Emb.ofStrictMono (fun p ↦ toLex (f (ofLex p).1, g (ofLex p).2)) fun p q hpq ↦ ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a, b) < toLex (a', b') at hpq
  rw [Prod.Lex.toLex_lt_toLex] at hpq
  change toLex (f a, g b) < toLex (f a', g b')
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl (f.lt_iff_lt.mpr h)
  · exact Or.inr ⟨rfl, g.lt_iff_lt.mpr h⟩

/-- Bi-embeddability is compatible with `×ₗ`. -/
theorem equi_lex (h₁ : Equi α γ) (h₂ : Equi β δ) : Equi (α ×ₗ β) (γ ×ₗ δ) :=
  ⟨emb_lex h₁.1 h₂.1, emb_lex h₁.2 h₂.2⟩

/-- The first factor embeds into a lexicographic product with a nonempty second factor. -/
theorem emb_lex_left [Nonempty β] : Emb α (α ×ₗ β) := by
  obtain ⟨b⟩ := ‹Nonempty β›
  refine Emb.ofStrictMono (fun a ↦ toLex (a, b)) fun a a' h ↦ ?_
  rw [Prod.Lex.toLex_lt_toLex]; exact Or.inl h

/-- The second factor embeds into a lexicographic product with a nonempty first factor. -/
theorem emb_lex_right [Nonempty α] : Emb β (α ×ₗ β) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine Emb.ofStrictMono (fun b ↦ toLex (a, b)) fun b b' h ↦ ?_
  rw [Prod.Lex.toLex_lt_toLex]; exact Or.inr ⟨rfl, h⟩

/-- Reversal of a lexicographic product, one direction: `(α ×ₗ β)ᵒᵈ ⪯ αᵒᵈ ×ₗ βᵒᵈ`. -/
theorem emb_lex_dual : Emb (α ×ₗ β)ᵒᵈ (αᵒᵈ ×ₗ βᵒᵈ) := by
  refine Emb.ofStrictMono
    (fun p ↦ toLex (toDual (ofLex (ofDual p)).1, toDual (ofLex (ofDual p)).2))
    fun p q hpq ↦ ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a', b') < toLex (a, b) at hpq
  rw [Prod.Lex.toLex_lt_toLex] at hpq
  change toLex (toDual a, toDual b) < toLex (toDual a', toDual b')
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

/-- Reversal of a lexicographic product, other direction: `αᵒᵈ ×ₗ βᵒᵈ ⪯ (α ×ₗ β)ᵒᵈ`. -/
theorem emb_dual_lex : Emb (αᵒᵈ ×ₗ βᵒᵈ) (α ×ₗ β)ᵒᵈ := by
  refine Emb.ofStrictMono
    (fun p ↦ toDual (toLex (ofDual (ofLex p).1, ofDual (ofLex p).2))) fun p q hpq ↦ ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a, b) < toLex (a', b') at hpq
  rw [Prod.Lex.toLex_lt_toLex] at hpq
  change toLex (ofDual a', ofDual b') < toLex (ofDual a, ofDual b)
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

/-- Reversal of a lexicographic product: `(α ×ₗ β)ᵒᵈ ≡ αᵒᵈ ×ₗ βᵒᵈ`. -/
theorem equi_lex_dual : Equi (α ×ₗ β)ᵒᵈ (αᵒᵈ ×ₗ βᵒᵈ) := ⟨emb_lex_dual, emb_dual_lex⟩

end Lex

section SigmaLex

variable {I : Type u} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
  {B : Type w} [LinearOrder B]

/-- If every block embeds into `B`, then `Σₗ i, A i` embeds into `I ×ₗ B`. -/
theorem emb_sigma_lex (h : ∀ i, Emb (A i) B) : Emb (Σₗ i, A i) (I ×ₗ B) := by
  have g := fun i ↦ (h i).some
  refine Emb.ofStrictMono (fun p ↦ toLex ((ofLex p).1, g (ofLex p).1 (ofLex p).2)) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, (g _).lt_iff_lt.mpr h⟩)

/-- If `B` embeds into every block, then `I ×ₗ B` embeds into `Σₗ i, A i`. -/
theorem emb_lex_sigma (h : ∀ i, Emb B (A i)) : Emb (I ×ₗ B) (Σₗ i, A i) := by
  have g := fun i ↦ (h i).some
  refine Emb.ofStrictMono
    (fun p ↦ toLex (⟨(ofLex p).1, g (ofLex p).1 (ofLex p).2⟩ : Σ i, A i)) fun p q hpq ↦ ?_
  obtain ⟨i, b⟩ := p; obtain ⟨i', b'⟩ := q
  change toLex (i, b) < toLex (i', b') at hpq
  rcases Prod.Lex.toLex_lt_toLex.mp hpq with h | ⟨rfl, h⟩
  · exact Sigma.Lex.left _ _ h
  · exact Sigma.Lex.right _ _ ((g i).lt_iff_lt.mpr h)

/-- An indexed sum with constant blocks is bi-embeddable with the lexicographic product:
`Σₗ (_ : I), B ≡ I ×ₗ B`. -/
theorem equi_sigma_const : Equi (Σₗ (_ : I), B) (I ×ₗ B) :=
  ⟨emb_sigma_lex fun _ ↦ emb_refl B, emb_lex_sigma fun _ ↦ emb_refl B⟩

end SigmaLex

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
