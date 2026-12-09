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

public import Mathlib.Order.PiLex
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman

/-!
# Moore's line `η_C`

For a linear order `C`, let `ζ_C = C* + 1 + C` (`MooreZeta C`), with middle
point `0`. Moore's line `η_C` (`MooreEta C`) is the set of eventually-zero
sequences in `ζ_C^ℕ`, ordered lexicographically. Moore showed that under PFA, for a Countryman
line `C`, `η_C` is a universal Aronszajn line: every Aronszajn line embeds into it.

This module proves the ZFC facts about `η_C`:

* `C` and `C*` embed into `η_C`;
* if `C` is an Aronszajn line (for instance a Countryman line), then so is `η_C`: the sequences
  vanishing from `N` on form a set that embeds into `ζ_C ×ₗ ⋯ ×ₗ ζ_C` (`N` factors), and the
  class "Aronszajn line or countable" is closed under `⊕ₗ`, `×ₗ`, suborders and countable
  unions;
* `η_C` depends on `C` only up to bi-embeddability and reversal: `C ⪯ C'` implies
  `η_C ⪯ η_{C'}`, and `η_C ≡ η_{C*}`. Since `ζ_{C*}` is in general not isomorphic to `ζ_C`,
  the latter uses an interleaving construction: a strictly increasing map
  `ζ_C → ζ_{C'} ×ₗ ζ_{C'}` fixing zero induces `η_C ⪯ η_{C'}`.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `MooreZeta`, `MooreEta`: `D = C* + 1 + C` and `η_C` ([MR], Section 1, after Theorem 1.4).
- `MooreEta.nonempty_orderEmbedding`, `MooreEta.nonempty_orderDual_orderEmbedding`:
  `C, C* ⪯ η_C`.
- `MooreEta.isAronszajnLine`, `IsCountryman.isAronszajnLine_mooreEta`.
- `MooreEta.nonempty_orderEmbedding_of_orderEmbedding`: monotonicity in `C`.
- `MooreEta.equi_orderDual`: `η_C ≡ η_{C*}`.

## References

- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131,
  DOI: 10.4310/MRL.2009.v16.n1.a12.
- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1 (notation `η_C`).
-/

public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open OrderDual PaperLib.Order.Laver

/-- Moore's `ζ_C = C* + 1 + C`. -/
abbrev MooreZeta (C : Type u) : Type u := Cᵒᵈ ⊕ₗ (PUnit.{u + 1} ⊕ₗ C)

/-- The middle point `0` of `ζ_C`. -/
@[expose] def MooreZeta.zero (C : Type u) : MooreZeta C :=
  toLex (Sum.inr (toLex (Sum.inl PUnit.unit)))

/-- **Moore's line `η_C`**: the eventually-zero sequences in `ζ_C^ℕ`, ordered
lexicographically. -/
@[expose] def MooreEta (C : Type u) : Type u :=
  {f : Lex (ℕ → MooreZeta C) // ∃ N, ∀ n, N ≤ n → ofLex f n = MooreZeta.zero C}

/-- The lexicographic linear order on `η_C`. -/
noncomputable instance (C : Type u) [LinearOrder C] : LinearOrder (MooreEta C) :=
  inferInstanceAs (LinearOrder
    {f : Lex (ℕ → MooreZeta C) // ∃ N, ∀ n, N ≤ n → ofLex f n = MooreZeta.zero C})

namespace MooreEta

section Basic

variable {C : Type u} [LinearOrder C]

/-- The order of `η_C`: `f < g` iff they agree below some `i` and `f i < g i`. -/
theorem lt_iff {f g : MooreEta C} :
    f < g ↔ ∃ i, (∀ j < i, ofLex f.1 j = ofLex g.1 j) ∧ ofLex f.1 i < ofLex g.1 i := Iff.rfl

/-- The sequences of `η_C` vanishing from `N` on. -/
private def level (C : Type u) (N : ℕ) : Set (MooreEta C) :=
  {f | ∀ n, N ≤ n → ofLex f.1 n = MooreZeta.zero C}

/-- Shift of an element of `η_C`. -/
private def shift (f : MooreEta C) : MooreEta C :=
  ⟨toLex fun n ↦ ofLex f.1 (n + 1), by
    obtain ⟨N, hN⟩ := f.2
    exact ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩⟩

private theorem level_succ_emb (N : ℕ) :
    Emb (level C (N + 1)) (MooreZeta C ×ₗ level C N) := by
  refine Emb.ofStrictMono (fun f ↦ toLex (ofLex f.1.1 0, ⟨shift f.1, fun n hn ↦
    f.2 (n + 1) (by omega)⟩)) fun f g hfg ↦ ?_
  obtain ⟨i, hi, hlt⟩ := lt_iff.mp (show f.1 < g.1 from hfg)
  rcases i with _ | k
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
  · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hi 0 (Nat.succ_pos _), ?_⟩)
    change shift f.1 < shift g.1
    exact lt_iff.mpr ⟨k, fun j hj ↦ hi (j + 1) (by omega), hlt⟩

/-- A strictly increasing map into `ζ_C` yields an embedding into `η_C`, via
`x ↦ (φ x, 0, 0, …)`. -/
private theorem emb_of_zeta {X : Type v} [LinearOrder X] (φ : X ↪o MooreZeta C) :
    Emb X (MooreEta C) := by
  refine Emb.ofStrictMono (fun x ↦ (⟨toLex (Function.update (fun _ ↦ MooreZeta.zero C) 0
    (φ x)), ⟨1, fun n hn ↦ by
      simp [Function.update, show n ≠ 0 by omega]⟩⟩ : MooreEta C)) fun x x' hxx' ↦ ?_
  refine lt_iff.mpr ⟨0, fun j hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
  simpa only [ofLex_toLex, Function.update_self] using φ.lt_iff_lt.mpr hxx'

/-- `C` order-embeds into `η_C`, via `c ↦ (c, 0, 0, …)`. -/
theorem nonempty_orderEmbedding : Nonempty (C ↪o MooreEta C) :=
  emb_of_zeta ((inrEmb PUnit.{u + 1} C).trans (inrEmb Cᵒᵈ _))

/-- `C*` order-embeds into `η_C`, via `c ↦ (c, 0, 0, …)`. -/
theorem nonempty_orderDual_orderEmbedding : Nonempty (Cᵒᵈ ↪o MooreEta C) :=
  emb_of_zeta (inlEmb Cᵒᵈ _)

/-- If `C` is an Aronszajn line or countable, then so is `η_C`. -/
theorem isAronszajnLine_or_countable
    (hC : Order.IsAronszajnLine C ∨ Countable C) :
    Order.IsAronszajnLine (MooreEta C) ∨ Countable (MooreEta C) := by
  have hZ : Order.IsAronszajnLine (MooreZeta C) ∨ Countable (MooreZeta C) :=
    isAronszajnLine_or_countable_sumLex (isAronszajnLine_or_countable_orderDual hC)
      (isAronszajnLine_or_countable_sumLex (Or.inr inferInstance) hC)
  have hL : ∀ N, Order.IsAronszajnLine (level C N) ∨ Countable (level C N) := by
    intro N
    induction N with
    | zero =>
      have : Subsingleton (level C 0) := ⟨fun f g ↦ by
        apply Subtype.ext; apply Subtype.ext
        funext n
        exact (f.2 n (Nat.zero_le n)).trans (g.2 n (Nat.zero_le n)).symm⟩
      exact Or.inr inferInstance
    | succ N ih =>
      exact isAronszajnLine_or_countable_of_orderEmbedding
        (isAronszajnLine_or_countable_lex hZ ih) (level_succ_emb N).some
  exact isAronszajnLine_or_countable_of_cover (level C) (fun f ↦ f.2) hL

/-- **`η_C` is an Aronszajn line** whenever `C` is (ZFC). -/
theorem isAronszajnLine (hC : Order.IsAronszajnLine C) :
    Order.IsAronszajnLine (MooreEta C) := by
  refine (isAronszajnLine_or_countable (Or.inl hC)).resolve_right fun h ↦ ?_
  obtain ⟨g⟩ := nonempty_orderEmbedding (C := C)
  exact not_countable_iff.mpr hC.uncountable (Function.Injective.countable g.injective)

end Basic

/-! ### Dependence on `C` -/

section Pair

variable {C : Type u} {C' : Type v} [LinearOrder C] [LinearOrder C']

/-- Interleaving: a strictly increasing `φ : ζ_C → ζ_{C'} ×ₗ ζ_{C'}` fixing zero yields
`η_C ⪯ η_{C'}`. -/
private theorem emb_of_pair (φ : MooreZeta C → MooreZeta C' ×ₗ MooreZeta C') (hφ : StrictMono φ)
    (h0 : φ (MooreZeta.zero C) = toLex (MooreZeta.zero C', MooreZeta.zero C')) :
    Emb (MooreEta C) (MooreEta C') := by
  let F : MooreEta C → MooreEta C' := fun f ↦
    ⟨toLex fun m ↦ if m % 2 = 0 then (ofLex (φ (ofLex f.1 (m / 2)))).1
      else (ofLex (φ (ofLex f.1 (m / 2)))).2, by
      obtain ⟨N, hN⟩ := f.2
      refine ⟨2 * N, fun m hm ↦ ?_⟩
      have : ofLex f.1 (m / 2) = MooreZeta.zero C := hN _ (by omega)
      simp only [ofLex_toLex, this, h0]
      split_ifs <;> rfl⟩
  refine Emb.ofStrictMono F fun f g hfg ↦ ?_
  obtain ⟨i, hi, hlt⟩ := lt_iff.mp hfg
  have hp := (Prod.Lex.toLex_lt_toLex (x := ofLex (φ (ofLex f.1 i)))
    (y := ofLex (φ (ofLex g.1 i)))).mp (hφ hlt)
  have heq : ∀ m, m / 2 < i → ofLex (F f).1 m = ofLex (F g).1 m := by
    intro m hm
    simp only [F, ofLex_toLex, hi _ hm]
  rcases hp with h1 | ⟨h1, h2⟩
  · refine lt_iff.mpr ⟨2 * i, fun j hj ↦ heq j (by omega), ?_⟩
    simp only [F, ofLex_toLex, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega,
      ite_true]
    exact h1
  · refine lt_iff.mpr ⟨2 * i + 1, fun j hj ↦ ?_, ?_⟩
    · rcases Nat.lt_or_ge (j / 2) i with hj' | hj'
      · exact heq j hj'
      · have : j = 2 * i := by omega
        subst this
        simp only [F, ofLex_toLex, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega,
          ite_true]
        exact h1
    · simp only [F, ofLex_toLex, show (2 * i + 1) % 2 = 1 by omega,
        show (2 * i + 1) / 2 = i by omega]
      exact h2

/-- Block construction: given `l < 0 < r` in `ζ_{C'}` and embeddings of the blocks `C*`, `C`
of `ζ_C` into `ζ_{C'}`, we get `η_C ⪯ η_{C'}`. -/
private theorem emb_of_blocks (l r : MooreZeta C') (hl : l < MooreZeta.zero C')
    (hr : MooreZeta.zero C' < r) (g₁ : Cᵒᵈ ↪o MooreZeta C') (g₂ : C ↪o MooreZeta C') :
    Emb (MooreEta C) (MooreEta C') := by
  let φ : MooreZeta C → MooreZeta C' ×ₗ MooreZeta C' := fun x ↦
    match ofLex x with
    | Sum.inl a => toLex (l, g₁ a)
    | Sum.inr y => match ofLex y with
      | Sum.inl _ => toLex (MooreZeta.zero C', MooreZeta.zero C')
      | Sum.inr c => toLex (r, g₂ c)
  refine emb_of_pair φ ?_ rfl
  intro x y hxy
  have hlr : l < r := hl.trans hr
  rcases x with a | ⟨_ | c⟩ <;> rcases y with a' | ⟨_ | c'⟩
  all_goals first
    | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl)
    | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlr)
    | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)
    | exact Prod.Lex.toLex_lt_toLex.mpr
        (Or.inr ⟨rfl, g₁.lt_iff_lt.mpr (Sum.Lex.inl_lt_inl_iff.mp hxy)⟩)
    | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, g₂.lt_iff_lt.mpr
        (Sum.Lex.inr_lt_inr_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy))⟩)
    | exact absurd (Sum.Lex.inr_lt_inr_iff.mp hxy) (lt_irrefl _)
    | exact absurd hxy Sum.Lex.not_inr_lt_inl
    | exact absurd (Sum.Lex.inr_lt_inr_iff.mp hxy) Sum.Lex.not_inr_lt_inl

/-- `ζ_{C'}` has points on both sides of zero when `C'` is nonempty. -/
private theorem zeta_exists_lt_gt [Nonempty C'] :
    ∃ l r : MooreZeta C', l < MooreZeta.zero C' ∧ MooreZeta.zero C' < r := by
  obtain ⟨c⟩ := ‹Nonempty C'›
  exact ⟨toLex (Sum.inl (toDual c)), toLex (Sum.inr (toLex (Sum.inr c))),
    Sum.Lex.inl_lt_inr _ _, Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)⟩

/-- **Monotonicity**: if `C` order-embeds into a nonempty `C'`, then `η_C` order-embeds into
`η_{C'}`. -/
theorem nonempty_orderEmbedding_of_orderEmbedding [Nonempty C'] (f : C ↪o C') :
    Nonempty (MooreEta C ↪o MooreEta C') := by
  obtain ⟨l, r, hl, hr⟩ := zeta_exists_lt_gt (C' := C')
  exact emb_of_blocks l r hl hr (f.dual.trans (inlEmb _ _))
    ((f.trans (inrEmb PUnit.{v + 1} C')).trans (inrEmb C'ᵒᵈ _))

end Pair

section Dual

variable {C : Type u} [LinearOrder C]

/-- `η_{C*} ⪯ η_C` for nonempty `C`. -/
private theorem dual_emb [Nonempty C] : Emb (MooreEta Cᵒᵈ) (MooreEta C) := by
  obtain ⟨l, r, hl, hr⟩ := zeta_exists_lt_gt (C' := C)
  exact emb_of_blocks l r hl hr
    (((OrderIso.dualDual C).symm.toOrderEmbedding.trans (inrEmb PUnit.{u + 1} C)).trans
      (inrEmb Cᵒᵈ _))
    (inlEmb _ _)

/-- `η_C ⪯ η_{C*}` for nonempty `C`. -/
private theorem emb_dual [Nonempty C] : Emb (MooreEta C) (MooreEta Cᵒᵈ) := by
  obtain ⟨l, r, hl, hr⟩ := zeta_exists_lt_gt (C' := Cᵒᵈ)
  exact emb_of_blocks l r hl hr
    ((inrEmb PUnit.{u + 1} Cᵒᵈ).trans (inrEmb Cᵒᵈᵒᵈ _))
    ((OrderIso.dualDual C).toOrderEmbedding.trans (inlEmb _ _))

/-- `η_C ≡ η_{C*}` for nonempty `C`. -/
theorem equi_orderDual [Nonempty C] : Equi (MooreEta C) (MooreEta Cᵒᵈ) :=
  ⟨emb_dual, dual_emb⟩

end Dual

variable {C : Type u} {C' : Type v} [LinearOrder C] [LinearOrder C']

/-- `C ≡ C'` implies `η_C ≡ η_{C'}` (for nonempty orders). -/
theorem equi_of_equi [Nonempty C] [Nonempty C'] (h : Equi C C') :
    Equi (MooreEta C) (MooreEta C') :=
  ⟨nonempty_orderEmbedding_of_orderEmbedding h.1.some,
    nonempty_orderEmbedding_of_orderEmbedding h.2.some⟩

/-- `C ≡ C'*` implies `η_C ≡ η_{C'}` (for nonempty orders). -/
theorem equi_of_equi_orderDual [Nonempty C] [Nonempty C'] (h : Equi C C'ᵒᵈ) :
    Equi (MooreEta C) (MooreEta C') :=
  (equi_of_equi h).trans equi_orderDual.symm

end MooreEta

/-- **`η_C` is an Aronszajn line for every Countryman line `C`** (ZFC). -/
theorem IsCountryman.isAronszajnLine_mooreEta {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) : Order.IsAronszajnLine (MooreEta C) :=
  MooreEta.isAronszajnLine hC.isAronszajnLine

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
