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


public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.BQOTools
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.InH
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Lemma47
public import PaperLib.Order.LinearOrder.Laver.Theorem

/-!
# Every level `𝒜^α` (`α < ω₂`) is bqo; so is `⋃_{α<ω₂} 𝒜^α`

This is [MR] Theorem 4.8 for the fragmented part, relative to the abstract hypotheses `HypC C`
(`Setup.lean`; derived from `MA(ℵ₁)` and the cited minimality theorem). The forcing-axiom
hypotheses enter only in `Theorem48.lean`.

## [MR]'s proof and the repairs

[MR] proves by induction on `α` that `𝒜^α` is bqo, using two applications of the
Galvin–Prikry theorem and Laver's theorem on `Q`-types ([MR] Theorem 2.8). Here:

* **Level `α` from the levels below** (`lvl_bqo_step`). By Lemma 4.7(3) in the form `decomp`,
  every `A ∈ 𝒜^α` is `≡ D^+_α`, `≡ D^-_α`, or `≡` a **countable** sum `∑_{l∈L} G_l` of lines of
  `Low C α` (rank `< α` or at most one point). We code `A` by an element of
  `Bool ⊕ {countable Low-labelled orders}` (`LevelCode`): the sign `b` in the first two cases,
  the labelled order `(L, l ↦ G_l)` in the third. Laver's theorem
  (`PaperLib.Order.isBetterQuasiOrder_labelled_sigmaScattered`, applied to the bqo of labels
  `Low C α`) shows that the countable, hence σ-scattered, labelled orders are bqo;
  `PaperLib.Order.BQO.IsBQO.sum` with the finite bqo `Bool` replaces [MR]'s first use of
  Galvin–Prikry. The code reflects embeddability, so `𝒜^α` is bqo. Unlike [MR] (which treats
  successor and limit `α` separately and appeals to "`(𝒜^β)^C` of `Q`-types"), one argument
  covers all `α`, including `α = 0` (where `Low C 0` consists of the orders with at most one
  point).
* **The union of the levels below `α`** (`low_bqo`) and **the union of all levels**
  (`inH_bqo`): the rank lemma `isBQO_of_rank` (`BQOTools.lean`) replaces [MR]'s second use of
  Galvin–Prikry; its hypothesis "`rank A < rank B ⇒ A ⪯ B`" is `emb_of_rank_lt` (a consequence
  of the strengthened Lemma 4.7). [MR] states this step only for limit `α`, and its case "`i = 2`
  gives the desired conclusion" silently uses exactly this rank comparison.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `EmbQ`: lines with a property, quasi-ordered by embeddability.
- `lvl_bqo`: every level `𝒜^α`, `α < ω₂`, is bqo.
- `inH_bqo`: `⋃_{α<ω₂} 𝒜^α` is bqo.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorem 4.8.
- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal PaperLib.Order.Laver PaperLib.Order.BQO

variable {C : Type u} [LinearOrder C]

/-- Lines with the property `P`, quasi-ordered by embeddability. -/
@[expose] def EmbQ (P : LinOrd.{u} → Prop) : Type (u + 1) := {X : LinOrd.{u} // P X}

/-- Embeddability as a preorder on `EmbQ P`. -/
instance instPreorderEmbQ (P : LinOrd.{u} → Prop) : Preorder (EmbQ P) where
  le X Y := Emb X.1 Y.1
  le_refl X := emb_refl _
  le_trans _ _ _ := Emb.trans

/-- **Laver's theorem** in the `IsBQO` form: if `Q` is bqo, the σ-scattered `Q`-labelled orders
are bqo under labelled embeddability. -/
private theorem isBQO_labelled_sigmaScattered {Q : Type*} [Preorder Q]
    (hQ : BetterQuasiOrderedLE Q) :
    IsBQO (fun Φ Ψ : {Φ : QLO.{u} Q // PaperLib.Order.IsSigmaScattered Φ.carrier} ↦
      Φ.1 ≤ Ψ.1) := by
  have : IsTrans {Φ : QLO.{u} Q // PaperLib.Order.IsSigmaScattered Φ.carrier}
      (fun Φ Ψ ↦ Φ.1 ≤ Ψ.1) := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₁ h₂⟩
  rw [isBQO_iff_isBetterQuasiOrder]
  exact PaperLib.Order.isBetterQuasiOrder_labelled_sigmaScattered
    ((betterQuasiOrderedLE_iff_isBetterQuasiOrder Q).1 hQ)

/-- Codes for the countable sums in the third alternative of Lemma 4.7(3): σ-scattered (in
practice countable) orders labelled by lines of `Low C α`. -/
abbrev CSCode (C : Type u) [LinearOrder C] (α : Ordinal.{u}) : Type (u + 1) :=
  {Φ : QLO.{u} (EmbQ (Low C α)) // PaperLib.Order.IsSigmaScattered Φ.carrier}

/-- The line coded by a `CSCode`: `∑_{l} (label of l)`. -/
abbrev CSCode.sum {α : Ordinal.{u}} (Φ : CSCode C α) : Type u :=
  Σₗ l : Φ.1.carrier, ((Φ.1.lab l).1 : Type u)

/-- Codes reflect embeddability: a labelled embedding gives an embedding of the sums. -/
private theorem CSCode.emb_of_le {α : Ordinal.{u}} {Φ Ψ : CSCode C α} (h : Φ ≤ Ψ) :
    Emb Φ.sum Ψ.sum := by
  obtain ⟨f, hf⟩ := h
  exact emb_sigma_map f hf

/-- The codes of the lines of `𝒜^α`. -/
private abbrev LevelCode (C : Type u) [LinearOrder C] (α : Ordinal.{u}) : Type (u + 1) :=
  Bool ⊕ CSCode C α

/-- `s` is a code for `A`: `A ≡ D^b_α` for `s = inl b`, `A ≡ ∑ Φ` for `s = inr Φ`. -/
private def IsCode {α : Ordinal.{u}} (A : LinOrd.{u}) : LevelCode C α → Prop
  | Sum.inl b => Equi A (DD C α b)
  | Sum.inr Φ => Equi A Φ.sum

/-- The codes `Bool ⊕ CSCode` are bqo if the labels are. -/
private theorem levelCode_bqo {α : Ordinal.{u}} (hlow : BetterQuasiOrderedLE (EmbQ (Low C α))) :
    IsBQO (Sum.LiftRel (fun a b : Bool ↦ a = b) (fun Φ Ψ : CSCode C α ↦ Φ ≤ Ψ)) := by
  have : Std.Refl (fun a b : Bool ↦ a = b) := ⟨fun _ ↦ rfl⟩
  exact IsBQO.sum (isBQO_of_finite _) (isBQO_labelled_sigmaScattered hlow)

/-- **Inductive step of [MR] Thm 4.8** (all `α` at once): if `Low C α` (lines of rank `< α`,
and orders with at most one point) is bqo, then `𝒜^α` is bqo. -/
private theorem lvl_bqo_step (hC : HypC C) {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁)
    (hlow : BetterQuasiOrderedLE (EmbQ (Low C α))) :
    BetterQuasiOrderedLE (EmbQ (Lvl C α)) := by
  have key : ∀ A : EmbQ (Lvl C α), ∃ s : LevelCode C α, IsCode A.1 s := by
    intro A
    rcases decomp hC hα A.2 with ⟨b, hb⟩ | ⟨L, hL, G, hG, -, hAG⟩
    · exact ⟨Sum.inl b, hb⟩
    · exact ⟨Sum.inr ⟨⟨L, fun l ↦ ⟨G l, hG l⟩⟩,
        @PaperLib.Order.isSigmaScattered_of_countable _ _ hL⟩, hAG⟩
  choose σ hσ using key
  refine IsBQO.of_reflect σ (fun A B h ↦ ?_) (levelCode_bqo hlow)
  have hA := hσ A
  have hB := hσ B
  revert hA hB h
  generalize σ A = s
  generalize σ B = t
  intro h hA hB
  cases h with
  | @inl a b hab =>
    subst hab
    exact (hA : Equi A.1 (DD C α a)).1.trans (hB : Equi B.1 (DD C α a)).2
  | @inr Φ Ψ hΦΨ =>
    exact (hA : Equi A.1 Φ.sum).1.trans ((CSCode.emb_of_le hΦΨ).trans (hB : Equi B.1 Ψ.sum).2)

/-- Orders with at most one point are bqo (code: nonempty or not). -/
private theorem bqo_le_punit {P : LinOrd.{u} → Prop} (hP : ∀ X, P X → Emb X PUnit.{u + 1}) :
    BetterQuasiOrderedLE (EmbQ P) := by
  classical
  refine IsBQO.of_reflect (fun X : EmbQ P ↦ decide (Nonempty X.1))
    (fun X Y h ↦ ?_) (bqo_of_wellFoundedLT Bool)
  by_cases hX : Nonempty X.1
  · have hY : Nonempty Y.1 := by
      by_contra hY
      simp only [hX, hY, decide_true, decide_false] at h
      exact absurd h (by decide)
    obtain ⟨y⟩ := hY
    refine Emb.ofStrictMono (fun _ ↦ y) fun a b hab ↦ ?_
    exact absurd (eq_of_emb_punit (hP _ X.2) a b) hab.ne
  · have : IsEmpty X.1 := not_nonempty_iff.mp hX
    exact Emb.of_isEmpty

/-- **The lines of rank `< α`** (and orders with at most one point) **are bqo**, if every level
`𝒜^ξ`, `ξ < α`, is bqo. Rank lemma plus `emb_of_rank_lt`. -/
private theorem low_bqo (hC : HypC C) {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁)
    (IH : ∀ ξ < α, BetterQuasiOrderedLE (EmbQ (Lvl C ξ))) :
    BetterQuasiOrderedLE (EmbQ (Low C α)) := by
  have : Nonempty C := hC.base.nonempty
  have hcard : ∀ X : EmbQ (Low C α), (rank C X.1).card ≤ ℵ₁ := fun X ↦
    (Ordinal.card_le_card (rank_le X.2.lvl)).trans hα
  refine isBQO_of_rank (fun X : EmbQ (Low C α) ↦ rank C X.1) (fun X Y hXY ↦ ?_)
    (fun o ↦ ?_)
  · exact emb_of_rank_lt hC Y.2.lvl X.2.lvl (hcard Y) hXY
  · by_cases ho : o < α
    · refine IsBQO.of_reflect (fun x : {x : EmbQ (Low C α) // rank C x.1 = o} ↦
        (⟨x.1.1, Eq.mp (congrArg (fun o ↦ Lvl C o x.1.1) x.2) (lvl_rank x.1.2.lvl)⟩ :
          EmbQ (Lvl C o))) (fun _ _ h ↦ h) (IH o ho)
    · have hP : ∀ x : {x : EmbQ (Low C α) // rank C x.1 = o}, Emb x.1.1 PUnit.{u + 1} := by
        intro x
        rcases x.1.2 with h | ⟨ξ, hξ, hl⟩
        · exact h
        · exact absurd ((rank_le hl).trans_lt hξ) (by rw [x.2]; exact ho)
      exact IsBQO.of_reflect (fun x : {x : EmbQ (Low C α) // rank C x.1 = o} ↦
        (⟨x.1.1, hP x⟩ : EmbQ (fun X ↦ Emb X PUnit.{u + 1}))) (fun _ _ h ↦ h)
        (bqo_le_punit fun _ h ↦ h)

/-- **Every level `𝒜^α`, `α < ω₂`, is bqo under embeddability** ([MR] Thm 4.8, induction
statement, for the repaired hierarchy). Depends only on `HypC C`. -/
theorem lvl_bqo (hC : HypC C) :
    ∀ α : Ordinal.{u}, α.card ≤ ℵ₁ → BetterQuasiOrderedLE (EmbQ (Lvl C α)) := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro hα
    exact lvl_bqo_step hC hα (low_bqo hC hα fun ξ hξ ↦ ih ξ hξ (card_le_of_lt hξ hα))

/-- **`⋃_{α<ω₂} 𝒜^α` is bqo under embeddability** (rank lemma, `emb_of_rank_lt` and
`lvl_bqo`). Depends only on `HypC C`. -/
theorem inH_bqo (hC : HypC C) : BetterQuasiOrderedLE (EmbQ (InH C)) := by
  have hcard : ∀ X : EmbQ (InH C), (rank C X.1).card ≤ ℵ₁ := fun X ↦
    let ⟨_, hα, hl⟩ := X.2
    (Ordinal.card_le_card (rank_le hl)).trans hα
  have hlvl : ∀ X : EmbQ (InH C), Lvl C (rank C X.1) X.1 := fun X ↦
    let ⟨_, _, hl⟩ := X.2
    lvl_rank hl
  refine isBQO_of_rank (fun X : EmbQ (InH C) ↦ rank C X.1) (fun X Y hXY ↦ ?_)
    (fun o ↦ ?_)
  · exact emb_of_rank_lt hC (hlvl Y) (hlvl X) (hcard Y) hXY
  · by_cases ho : o.card ≤ ℵ₁
    · exact IsBQO.of_reflect (fun x : {x : EmbQ (InH C) // rank C x.1 = o} ↦
        (⟨x.1.1, Eq.mp (congrArg (fun o ↦ Lvl C o x.1.1) x.2) (hlvl x.1)⟩ :
          EmbQ (Lvl C o))) (fun _ _ h ↦ h) (lvl_bqo hC o ho)
    · have : IsEmpty {x : EmbQ (InH C) // rank C x.1 = o} :=
        ⟨fun x ↦ ho (x.2 ▸ hcard x.1)⟩
      exact isBQO_of_isEmpty _

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
