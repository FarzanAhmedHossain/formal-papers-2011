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

public import Mathlib.SetTheory.Ordinal.Basic
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.SumTools

/-!
# The hierarchy `𝒜^α` of [MR] Definition 4.4, repaired

## The paper's definition and its gap

[MR] Def 4.4: `𝒜^0` is the class of Countryman lines, and for `α > 0`, `𝒜^α` is the class of
linear orders *bi-embeddable* (`≡`) with a sum `∑_{i∈I} A_i` with `I ⪯ C` or `I ⪯ C*` and
`A_i ∈ ⋃_{ξ<α} 𝒜^ξ`. The paper then uses, without proof (remark after Def 4.6, and the
successor and limit steps of Thm 4.8), that `A ⪯ B ∈ 𝒜^α` implies `A ∈ 𝒜^α` ("`A ⪯ B` implies
`rank(A) ≤ rank(B)`"). With the literal definition, `𝒜^α` is not closed under suborders: for
example, nonempty countable suborders lie in no level (all members of `𝒜^0` are uncountable),
and the proofs of Lemma 4.7(3) and Theorem 4.8 decompose lines into sums `∑_{i∈I} (A_i ∩ S)`
whose pieces may be countable. The remark after Def 4.6 (for `A, B ∈ 𝒜_F`) is thus used without
proof; its literal truth is not settled here.

## The repair

`Lvl C α A` is the **downward closure** of the paper's sums, with the level-0 class enlarged to
all suborders of `C` and of `C*` (this contains all Countryman lines under `PFA`, all countable
orders and the empty order):

* `A ∈ 𝒜^α` if `A ⪯ C` or `A ⪯ C*` (constructor `base`, available at every level), or
* `A ⪯ ∑_{i∈I} F_i` with `I ⪯ C` or `I ⪯ C*` and `F_i ∈ 𝒜^{ξ_i}`, `ξ_i < α` (constructor
  `sum`).

Consequences: `𝒜^α` is closed under `⪯` (downwards) and hence under `≡` (`Lvl.of_emb`,
`Lvl.of_equi`); `𝒜^α ⊆ 𝒜^β` for `α ≤ β` (`Lvl.mono`); the rank
`rank A = min {α | A ∈ 𝒜^α}` is monotone under embeddability (`rank_mono`). The paper's classes
(`OrigLvl`) are contained in ours (`OrigLvl.lvl`, assuming that every Countryman line is `⪯ C`
or `⪯ C*`, which holds under `PFA`; see `origLvl_lvl` in `Setup.lean`). The converse inclusion
is neither needed nor proved: Theorem 4.5 is easier for the larger classes, and Theorem 4.8 is
proved for the larger classes.

Auxiliary notions:

* `Low C α X`: `X` has rank `< α`, or `X` has at most one point (needed for `α = 0`);
* `CS C α A`: `A` embeds into a **countable** sum of lines of `Low C α` (the third alternative
  of [MR] Lemma 4.7(3)).

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `Lvl`, `OrigLvl`, `Low`, `CS`, `rank`.
- `Lvl.of_emb`, `Lvl.mono`, `rank_mono`, `OrigLvl.lvl`, `OrigLvl.mono`.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Definitions 4.4 and 4.6.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal OrderDual PaperLib.Order.Laver

variable (C : Type u) [LinearOrder C]

/-- **The repaired hierarchy `𝒜^α`** (see the module docstring). `Lvl C α A` means
`A ∈ 𝒜^α`. -/
inductive Lvl : Ordinal.{u} → LinOrd.{u} → Prop
  /-- Suborders of `C` and of `C*` lie in every level. -/
  | base {α : Ordinal.{u}} {A : LinOrd.{u}} (h : Emb A C ∨ Emb A Cᵒᵈ) : Lvl α A
  /-- Suborders of `C`- or `C*`-indexed sums of lines of lower levels. -/
  | sum {α : Ordinal.{u}} {A : LinOrd.{u}} (I : Type u) [LinearOrder I]
      (hI : Emb I C ∨ Emb I Cᵒᵈ) (F : I → LinOrd.{u}) (ξ : I → Ordinal.{u})
      (hξ : ∀ i, ξ i < α) (hF : ∀ i, Lvl (ξ i) (F i)) (hA : Emb A (Σₗ i, F i)) : Lvl α A

/-- [MR] Def 4.4, **literally**: `𝒜^0` = Countryman lines; `𝒜^α` (`α > 0`) = lines `≡` to a
`C`- or `C*`-indexed sum of lines of lower levels. Only used to compare with `Lvl`. -/
inductive OrigLvl : Ordinal.{u} → LinOrd.{u} → Prop
  /-- Countryman lines form the level `0`. -/
  | zero {A : LinOrd.{u}} (h : IsCountryman A) : OrigLvl 0 A
  /-- Lines bi-embeddable with a `C`- or `C*`-indexed sum of lines of lower levels. -/
  | sum {α : Ordinal.{u}} {A : LinOrd.{u}} (hα : α ≠ 0) (I : Type u) [LinearOrder I]
      (hI : Emb I C ∨ Emb I Cᵒᵈ) (F : I → LinOrd.{u}) (ξ : I → Ordinal.{u})
      (hξ : ∀ i, ξ i < α) (hF : ∀ i, OrigLvl (ξ i) (F i)) (hA : Equi A (Σₗ i, F i)) :
      OrigLvl α A

/-- `X` is of rank `< α` in the repaired hierarchy, or has at most one point. -/
@[expose] def Low (α : Ordinal.{u}) (X : LinOrd.{u}) : Prop :=
  Emb X PUnit.{u + 1} ∨ ∃ ξ < α, Lvl C ξ X

/-- `A` embeds into a countable sum of lines of `Low C α` (the third alternative of
[MR] Lemma 4.7(3): "a countable sum of linear orders which embed into both `D^+_α` and
`D^-_α`"). -/
@[expose] def CS (α : Ordinal.{u}) (A : LinOrd.{u}) : Prop :=
  ∃ L : LinOrd.{u}, Countable L ∧ ∃ F : L → LinOrd.{u}, (∀ l, Low C α (F l)) ∧
    Emb A (Σₗ l, F l)

/-- The rank of `A` in the repaired hierarchy ([MR] Def 4.6): the least `α` with `A ∈ 𝒜^α`
(junk value `0` if there is none). -/
noncomputable def rank (A : LinOrd.{u}) : Ordinal.{u} := sInf {α | Lvl C α A}

variable {C}

namespace Lvl

/-- **Downward closure** (the property [MR] uses without proof after Def 4.6). -/
theorem of_emb {α : Ordinal.{u}} {A B : LinOrd.{u}} (h : Lvl C α A) (hBA : Emb B A) :
    Lvl C α B := by
  cases h with
  | base h => exact base (h.imp hBA.trans hBA.trans)
  | sum I hI F ξ hξ hF hA => exact sum I hI F ξ hξ hF (hBA.trans hA)

/-- Closure under bi-embeddability. -/
theorem of_equi {α : Ordinal.{u}} {A B : LinOrd.{u}} (h : Lvl C α A) (hAB : Equi A B) :
    Lvl C α B :=
  h.of_emb hAB.2

/-- **Monotonicity in `α`**: `𝒜^α ⊆ 𝒜^β` for `α ≤ β` (unproved in [MR]). -/
theorem mono {α β : Ordinal.{u}} {A : LinOrd.{u}} (h : Lvl C α A) (hαβ : α ≤ β) :
    Lvl C β A := by
  cases h with
  | base h => exact base h
  | sum I hI F ξ hξ hF hA => exact sum I hI F ξ (fun i ↦ (hξ i).trans_le hαβ) hF hA

/-- The level `0` consists exactly of the suborders of `C` and of `C*`. -/
theorem zero_iff {A : LinOrd.{u}} : Lvl C 0 A ↔ Emb A C ∨ Emb A Cᵒᵈ := by
  refine ⟨fun h ↦ ?_, base⟩
  cases h with
  | base h => exact h
  | sum I hI F ξ hξ hF hA =>
    have : IsEmpty I := ⟨fun i ↦ not_lt_bot (hξ i)⟩
    have : IsEmpty (Σₗ i, F i) := ⟨fun x ↦ isEmptyElim (ofLex x).1⟩
    have : IsEmpty A := ⟨fun a ↦ isEmptyElim (hA.some a)⟩
    exact Or.inl Emb.of_isEmpty

end Lvl

/-! ### `Low` and `CS` -/

namespace Low

/-- `Low` is closed under embeddings. -/
theorem of_emb {α : Ordinal.{u}} {X Y : LinOrd.{u}} (h : Low C α X) (hYX : Emb Y X) :
    Low C α Y :=
  h.imp hYX.trans fun ⟨ξ, hξ, hX⟩ ↦ ⟨ξ, hξ, hX.of_emb hYX⟩

/-- `Low` is monotone in `α`. -/
theorem mono {α β : Ordinal.{u}} {X : LinOrd.{u}} (h : Low C α X) (hαβ : α ≤ β) :
    Low C β X :=
  h.imp id fun ⟨ξ, hξ, hX⟩ ↦ ⟨ξ, hξ.trans_le hαβ, hX⟩

/-- A line of level `ξ < α` is `Low C α`. -/
theorem of_lvl {α ξ : Ordinal.{u}} {X : LinOrd.{u}} (h : Lvl C ξ X) (hξ : ξ < α) : Low C α X :=
  Or.inr ⟨ξ, hξ, h⟩

/-- For `α > 0`, `Low C α X` just means `X ∈ 𝒜^ξ` for some `ξ < α`. -/
theorem exists_lvl [Nonempty C] {α : Ordinal.{u}} {X : LinOrd.{u}} (h : Low C α X)
    (hα : 0 < α) : ∃ ξ < α, Lvl C ξ X := by
  rcases h with h | h
  · obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨0, hα, Lvl.base (Or.inl (h.trans (Emb.ofStrictMono (fun _ ↦ c)
      fun a b hab ↦ absurd hab (by simp))))⟩
  · exact h

/-- Every `Low C α` line lies in `𝒜^α`. -/
theorem lvl [Nonempty C] {α : Ordinal.{u}} {X : LinOrd.{u}} (h : Low C α X) :
    Lvl C α X := by
  rcases h with h | ⟨ξ, hξ, h⟩
  · obtain ⟨c⟩ := ‹Nonempty C›
    exact Lvl.base (Or.inl (h.trans (Emb.ofStrictMono (fun _ ↦ c)
      fun a b hab ↦ absurd hab (by simp))))
  · exact h.mono hξ.le

end Low

namespace CS

/-- `CS` is closed under embeddings. -/
theorem of_emb {α : Ordinal.{u}} {A B : LinOrd.{u}} (h : CS C α A) (hBA : Emb B A) :
    CS C α B :=
  let ⟨L, hL, F, hF, hA⟩ := h
  ⟨L, hL, F, hF, hBA.trans hA⟩

/-- `CS` is monotone in `α`. -/
theorem mono {α β : Ordinal.{u}} {A : LinOrd.{u}} (h : CS C α A) (hαβ : α ≤ β) : CS C β A :=
  let ⟨L, hL, F, hF, hA⟩ := h
  ⟨L, hL, F, fun l ↦ (hF l).mono hαβ, hA⟩

/-- A `Low` line is (trivially) a countable sum of `Low` lines. -/
theorem of_low {α : Ordinal.{u}} {X : LinOrd.{u}} (h : Low C α X) : CS C α X :=
  ⟨LinOrd.of PUnit.{u + 1}, inferInstanceAs (Countable PUnit), fun _ ↦ X, fun _ ↦ h,
    emb_block (A := fun _ : PUnit.{u + 1} ↦ (X : Type u)) PUnit.unit⟩

end CS

/-! ### Building elements of the hierarchy -/

/-- A `C`- or `C*`-indexed sum of `Low C α` lines is in `𝒜^α`. -/
theorem Lvl.of_sum_low [Nonempty C] {α : Ordinal.{u}} {A : LinOrd.{u}} (I : Type u)
    [LinearOrder I] (hI : Emb I C ∨ Emb I Cᵒᵈ) (F : I → LinOrd.{u})
    (hF : ∀ i, Low C α (F i)) (hA : Emb A (Σₗ i, F i)) : Lvl C α A := by
  rcases eq_zero_or_pos α with rfl | hα
  · -- all summands have at most one point
    have h1 : Emb (Σₗ i, F i) I := by
      refine (emb_sigma_lex (B := PUnit.{u + 1}) fun i ↦ ?_).trans emb_lex_punit
      rcases hF i with h | ⟨ξ, hξ, -⟩
      · exact h
      · exact absurd hξ not_lt_bot
    exact Lvl.base (hI.imp (hA.trans h1).trans (hA.trans h1).trans)
  · choose ξ hξ hF' using fun i ↦ (hF i).exists_lvl hα
    exact Lvl.sum I hI F ξ hξ hF' hA

/-! ### The rank -/

/-- The rank is at most any level containing the line. -/
theorem rank_le {α : Ordinal.{u}} {A : LinOrd.{u}} (h : Lvl C α A) : rank C A ≤ α :=
  csInf_le' h

/-- A line in some level lies in the level of its rank. -/
theorem lvl_rank {α : Ordinal.{u}} {A : LinOrd.{u}} (h : Lvl C α A) : Lvl C (rank C A) A :=
  csInf_mem (s := {α | Lvl C α A}) ⟨α, h⟩

/-- A line is in no level below its rank. -/
theorem not_lvl_of_lt_rank {ξ : Ordinal.{u}} {A : LinOrd.{u}} (h : ξ < rank C A) :
    ¬ Lvl C ξ A :=
  fun h' ↦ absurd (rank_le h') (not_le.mpr h)

/-- **Rank is monotone under embeddability** ([MR] remark after Def 4.6, used without proof
there for the literal Def 4.4; proved here for the repaired hierarchy). -/
theorem rank_mono {α : Ordinal.{u}} {A B : LinOrd.{u}} (hAB : Emb A B) (hB : Lvl C α B) :
    rank C A ≤ rank C B :=
  rank_le ((lvl_rank hB).of_emb hAB)

/-- Bi-embeddable lines in the hierarchy have the same rank. -/
theorem rank_eq_of_equi {α : Ordinal.{u}} {A B : LinOrd.{u}} (hAB : Equi A B) (hB : Lvl C α B) :
    rank C A = rank C B :=
  le_antisymm (rank_mono hAB.1 hB) (rank_mono hAB.2 (hB.of_emb hAB.1))

/-- `X` is not `Low C (rank X)`, unless it has at most one point. -/
theorem not_low_rank {X : LinOrd.{u}}
    (h1 : ¬ Emb X PUnit.{u + 1}) : ¬ Low C (rank C X) X := by
  rintro (h | ⟨ξ, hξ, h⟩)
  · exact h1 h
  · exact not_lvl_of_lt_rank hξ h

/-- `α < ω₂` in the form used throughout: `α.card ≤ ℵ₁`. -/
theorem card_le_aleph_one_iff_lt_omega2 {α : Ordinal.{u}} : α.card ≤ ℵ₁ ↔ α < ω_ 2 := by
  rw [← ord_aleph, Cardinal.lt_ord, show (2 : Ordinal) = 1 + 1 from one_add_one_eq_two.symm,
    ← succ_aleph, Order.lt_succ_iff]

/-! ### Comparison with the paper's literal definition -/

/-- **The paper's classes are contained in the repaired ones**, given that every Countryman
line in `Type u` is `⪯ C` or `⪯ C*` (true under `PFA`, see `origLvl_lvl`). -/
theorem OrigLvl.lvl
    (hC : ∀ (D : Type u) [LinearOrder D], IsCountryman D → Emb D C ∨ Emb D Cᵒᵈ)
    {α : Ordinal.{u}} {A : LinOrd.{u}} (h : OrigLvl C α A) : Lvl C α A := by
  induction h with
  | zero hA => exact Lvl.base (hC _ hA)
  | sum _ I hI F ξ hξ _ hA ih => exact Lvl.sum I hI F ξ hξ ih hA.1

/-- Monotonicity of the paper's literal hierarchy (stated without proof in [MR] after
Thm 4.5: "if `α < β`, then `𝒜^α ⊆ 𝒜^β`"). -/
theorem OrigLvl.mono [Nonempty C] {α β : Ordinal.{u}} {A : LinOrd.{u}} (h : OrigLvl C α A)
    (hαβ : α ≤ β) : OrigLvl C β A := by
  rcases hαβ.lt_or_eq with hlt | rfl
  · obtain ⟨c⟩ := ‹Nonempty C›
    refine OrigLvl.sum (ne_of_gt (lt_of_le_of_lt bot_le hlt)) PUnit.{u + 1}
      (Or.inl (Emb.ofStrictMono (fun _ ↦ c) fun a b hab ↦ absurd hab (by simp)))
      (fun _ ↦ A) (fun _ ↦ α) (fun _ ↦ hlt) (fun _ ↦ h) ⟨?_, ?_⟩
    · exact emb_block (A := fun _ : PUnit.{u + 1} ↦ (A : Type u)) PUnit.unit
    · exact Emb.ofStrictMono (fun x ↦ (ofLex x).2) fun x y hxy ↦ by
        obtain ⟨⟨⟩, a⟩ := x; obtain ⟨⟨⟩, b⟩ := y
        rcases hxy with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact absurd h (lt_irrefl _)
        · exact h
  · exact h

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
