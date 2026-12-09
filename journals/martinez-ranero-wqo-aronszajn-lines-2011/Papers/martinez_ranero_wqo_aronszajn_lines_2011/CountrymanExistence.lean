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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Mathlib.Order.PiLex
import Mathlib.Data.Set.Card
import Mathlib.Order.PartialSups

/-!
# Existence of Countryman lines (ZFC)

[MR] works with a fixed Countryman line `C` ("C-line"), whose existence in ZFC is due to
Shelah. This module proves that existence, following Todorčević's construction from a
*coherent finite-to-one sequence*.

Let `W` be a well-ordered type all of whose initial segments are countable (for example `ω₁`).

* **The sequence.** By well-founded recursion we build maps `e α : W → ℕ` (only the values below
  `α` matter) that are
  - *finite-to-one*: `{ξ < α | e α ξ ≤ n}` is finite for every `n`;
  - *coherent*: for `β ≤ α`, `e β` and `e α` differ at only finitely many `ξ < β`.

  For every `α` (with `Iio α` nonempty) we fix a monotone `ladder α : ℕ → W` below `α` that
  is cofinal in `α` (the partial maxima of an enumeration of `Iio α`), and on `ξ < ladder α k` with
  `k` least we put `e α ξ = max (e (ladder α k) ξ) k`. (On the at most one `ξ < α` above the whole
  ladder, the predecessor of `α`, we put `0`.)
* **The line.** Order `W` by comparing the sequences `e α` (extended by `⊥` from `α` on)
  lexicographically, i.e. `e α <_lex e β` iff `e α` is a proper initial segment of `e β` or the
  first disagreement has the smaller value on the left. If `W` is uncountable this is a
  Countryman line. To an ordered pair `α < β` we attach a bound `n` on all values at the finitely
  many points where `e α` and `e β` disagree and on `e β α`, and the finite *signature*
  `{(rank of ξ in F, e α ξ, e β ξ) | ξ ∈ F}` where `F = {ξ < α | e α ξ ≤ n}`. Two pairs with the
  same bound and the same signature are comparable in the coordinatewise order of the square:
  their first disagreement (or the end of the shorter sequence) occurs at the same place, and
  the signature decides it the same way in both coordinates.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `IsCoherentFiniteToOne`: the two properties of a sequence `e : W → W → ℕ`.
- `cohSeq`, `isCoherentFiniteToOne_cohSeq`: a coherent finite-to-one sequence on every
  well-order with countable initial segments.
- `CohLine W e`: `W` ordered lexicographically by `e`.
- `isCountryman_cohLine`: if `W` is uncountable and `e` is coherent and finite-to-one, then
  `CohLine W e` is Countryman.
- `CountrymanLine`, `isCountryman_countrymanLine`, `exists_isCountryman`: a Countryman line in
  every universe (Shelah's theorem).
- `exists_isAronszajnLine`: there is an Aronszajn line.
- `DenseCountrymanLine`, `isCountryman_denseCountrymanLine`,
  `exists_isCountryman_denselyOrdered`: a densely ordered Countryman line (`CountrymanLine ×ₗ ℚ`).

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Section 1.
- S. Shelah, *Decomposing uncountable squares to countably many chains*, J. Combin. Theory
  Ser. A 21 (1976), 110–114, DOI: 10.1016/0097-3165(76)90053-4.
- S. Todorčević, *Partitioning pairs of countable ordinals*, Acta Math. 159 (1987), 261–294,
  DOI: 10.1007/BF02392561.
- S. Todorčević, *Coherent sequences*, in: Handbook of Set Theory, Springer, 2010, 215–296,
  DOI: 10.1007/978-1-4020-5764-9_4.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Set

/-! ## Coherent finite-to-one sequences -/

/-- A sequence `e : W → W → ℕ` (where `e α` is read as a map on `Iio α`) is **coherent and
finite-to-one** if every `e α` takes each value only finitely often below `α`, and for `β ≤ α`
the maps `e β` and `e α` differ at only finitely many points below `β`. -/
def IsCoherentFiniteToOne {W : Type u} [LinearOrder W] (e : W → W → ℕ) : Prop :=
  (∀ α n, {ξ | ξ < α ∧ e α ξ ≤ n}.Finite) ∧
    ∀ β α, β ≤ α → {ξ | ξ < β ∧ e β ξ ≠ e α ξ}.Finite

section Construction

variable {W : Type u} [LinearOrder W]

/-- A monotone sequence below `α`, cofinal in `α` when `Iio α` is countable. -/
private theorem exists_ladder (α : W) :
    ∃ c : ℕ → W, Monotone c ∧ ((Iio α).Nonempty → ∀ k, c k < α) ∧
      ((Iio α).Countable → ∀ β < α, ∃ k, β ≤ c k) := by
  by_cases hne : (Iio α).Nonempty
  · by_cases hc : (Iio α).Countable
    · obtain ⟨f, hf⟩ := hc.exists_eq_range hne
      have hf' : ∀ k, f k < α := fun k ↦ by
        have : f k ∈ Iio α := hf ▸ mem_range_self k
        exact this
      refine ⟨partialSups f, (partialSups f).monotone, fun _ k ↦ ?_, fun _ β hβ ↦ ?_⟩
      · rw [partialSups_apply, Finset.sup'_lt_iff]
        exact fun j _ ↦ hf' j
      · have : β ∈ range f := hf ▸ hβ
        obtain ⟨k, rfl⟩ := this
        exact ⟨k, le_partialSups f k⟩
    · exact ⟨fun _ ↦ hne.some, monotone_const, fun _ _ ↦ hne.some_mem, fun h ↦ (hc h).elim⟩
  · refine ⟨fun _ ↦ α, monotone_const, fun h ↦ (hne h).elim, fun _ β hβ ↦ (hne ⟨β, hβ⟩).elim⟩

/-- The chosen ladder below `α`. -/
private noncomputable def ladder (α : W) : ℕ → W := Classical.choose (exists_ladder α)

private theorem ladder_mono (α : W) : Monotone (ladder α) :=
  (Classical.choose_spec (exists_ladder α)).1

private theorem ladder_lt {α : W} (h : (Iio α).Nonempty) (k : ℕ) : ladder α k < α :=
  (Classical.choose_spec (exists_ladder α)).2.1 h k

private theorem exists_le_ladder {α : W} (h : (Iio α).Countable) {β : W} (hβ : β < α) :
    ∃ k, β ≤ ladder α k :=
  (Classical.choose_spec (exists_ladder α)).2.2 h β hβ

variable [WellFoundedLT W]

open scoped Classical in
/-- **Todorčević's coherent finite-to-one sequence** on a well-order `W`, by well-founded
recursion: for `ξ < ladder α k` with `k` least, `cohSeq α ξ = max (cohSeq (ladder α k) ξ) k`;
all other values are `0`. When all initial segments of `W` are countable it is coherent and
finite-to-one (`isCoherentFiniteToOne_cohSeq`). -/
noncomputable def cohSeq : W → W → ℕ :=
  WellFoundedLT.fix fun α IH ξ ↦
    if h : ∃ k, ξ < ladder α k then
      if hk : ladder α (Nat.find h) < α then max (IH _ hk ξ) (Nat.find h) else 0
    else 0

open scoped Classical in
private theorem cohSeq_unfold (α ξ : W) : cohSeq α ξ =
    if h : ∃ k, ξ < ladder α k then
      if ladder α (Nat.find h) < α then max (cohSeq (ladder α (Nat.find h)) ξ) (Nat.find h)
      else 0
    else 0 := by
  unfold cohSeq
  exact congrFun (WellFoundedLT.fix_eq (motive := fun _ : W ↦ W → ℕ) _ α) ξ

/-- Below a rung of the ladder, `cohSeq α` is computed from an earlier (or the same) rung. -/
private theorem cohSeq_eq_of_lt {α ξ : W} (hne : (Iio α).Nonempty) {k : ℕ}
    (h : ξ < ladder α k) :
    ∃ j ≤ k, ξ < ladder α j ∧ cohSeq α ξ = max (cohSeq (ladder α j) ξ) j := by
  classical
  have hex : ∃ k, ξ < ladder α k := ⟨k, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, ?_⟩
  rw [cohSeq_unfold, dite_eq_left_of_eq_true (eq_true hex),
    ite_eq_left_of_eq_true _ _ (eq_true (ladder_lt hne _))]

/-- The two properties of `cohSeq`, by well-founded induction. -/
private theorem cohSeq_props (hW : ∀ α : W, (Iio α).Countable) (α : W) :
    (∀ n, {ξ | ξ < α ∧ cohSeq α ξ ≤ n}.Finite) ∧
      ∀ β ≤ α, {ξ | ξ < β ∧ cohSeq β ξ ≠ cohSeq α ξ}.Finite := by
  induction α using WellFoundedLT.induction with
  | _ α IH =>
  by_cases hne : (Iio α).Nonempty
  swap
  · refine ⟨fun n ↦ (finite_empty).subset fun ξ hξ ↦ hne ⟨ξ, hξ.1⟩,
      fun β hβ ↦ (finite_empty).subset fun ξ hξ ↦ hne ⟨ξ, hξ.1.trans_le hβ⟩⟩
  -- Below each rung, `cohSeq α` agrees with the rung's sequence up to finitely many points.
  have hrung : ∀ k, {ξ | ξ < ladder α k ∧ cohSeq α ξ ≠ cohSeq (ladder α k) ξ}.Finite := by
    intro k
    refine (finite_iUnion fun j : Fin (k + 1) ↦
      ((IH (ladder α k) (ladder_lt hne k)).2 (ladder α j)
        (ladder_mono α (Nat.lt_succ_iff.mp j.2))).union
        ((IH (ladder α j) (ladder_lt hne j)).1 k)).subset ?_
    rintro ξ ⟨hξ, hne'⟩
    obtain ⟨j, hjk, hj, heq⟩ := cohSeq_eq_of_lt hne hξ
    refine mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hjk⟩, ?_⟩
    by_cases hc : cohSeq (ladder α j) ξ = cohSeq (ladder α k) ξ
    · refine Or.inr ⟨hj, ?_⟩
      rcases le_total (cohSeq (ladder α j) ξ) j with h | h
      · change cohSeq (ladder α j) ξ ≤ k
        omega
      · rw [max_eq_left h] at heq; exact absurd (heq.trans hc) hne'
    · exact Or.inl ⟨hj, hc⟩
  refine ⟨fun n ↦ ?_, fun β hβ ↦ ?_⟩
  · have hsub : ({ξ | ξ < α ∧ ∀ k, ladder α k ≤ ξ} : Set W).Subsingleton := by
      rintro x ⟨hx, hxL⟩ y ⟨hy, hyL⟩
      by_contra hxy
      rcases lt_or_gt_of_ne hxy with h | h
      · obtain ⟨k, hk⟩ := exists_le_ladder (hW α) hy
        exact absurd (hxL k) (not_le.mpr (h.trans_le hk))
      · obtain ⟨k, hk⟩ := exists_le_ladder (hW α) hx
        exact absurd (hyL k) (not_le.mpr (h.trans_le hk))
    refine (hsub.finite.union (finite_iUnion fun j : Fin (n + 1) ↦
      (IH (ladder α j) (ladder_lt hne j)).1 n)).subset ?_
    rintro ξ ⟨hξ, hle⟩
    by_cases hc : ∃ k, ξ < ladder α k
    · obtain ⟨k, hk⟩ := hc
      obtain ⟨j, -, hj, heq⟩ := cohSeq_eq_of_lt hne hk
      have h1 := le_max_left (cohSeq (ladder α j) ξ) j
      have h2 := le_max_right (cohSeq (ladder α j) ξ) j
      refine Or.inr (mem_iUnion.mpr ⟨⟨j, by omega⟩, hj, show cohSeq (ladder α j) ξ ≤ n by omega⟩)
    · push Not at hc
      exact Or.inl ⟨hξ, hc⟩
  · rcases hβ.lt_or_eq with hβ | rfl
    · obtain ⟨k, hk⟩ := exists_le_ladder (hW α) hβ
      refine (((IH (ladder α k) (ladder_lt hne k)).2 β hk).union (hrung k)).subset ?_
      rintro ξ ⟨hξ, hne'⟩
      by_cases hc : cohSeq β ξ = cohSeq (ladder α k) ξ
      · exact Or.inr ⟨hξ.trans_le hk, fun h ↦ hne' (hc.trans h.symm)⟩
      · exact Or.inl ⟨hξ, hc⟩
    · exact (finite_empty).subset fun ξ hξ ↦ hξ.2 rfl

/-- **Todorčević**: on a well-order all of whose initial segments are countable (e.g. `ω₁`),
`cohSeq` is coherent and finite-to-one. -/
theorem isCoherentFiniteToOne_cohSeq (hW : ∀ α : W, (Iio α).Countable) :
    IsCoherentFiniteToOne (cohSeq (W := W)) :=
  ⟨fun α ↦ (cohSeq_props hW α).1, fun β α hβ ↦ (cohSeq_props hW α).2 β hβ⟩

end Construction

/-! ## The lexicographic line of a coherent sequence -/

section Line

variable {W : Type u} [LinearOrder W]

/-- The sequence `e α`, extended by `⊥` from `α` on, as an element of the lexicographically
ordered function space: a proper initial segment is below its extensions. -/
noncomputable def cohKey (e : W → W → ℕ) (α : W) : Lex (W → WithBot ℕ) :=
  toLex fun ξ ↦ if ξ < α then (e α ξ : WithBot ℕ) else ⊥

private theorem cohKey_of_lt (e : W → W → ℕ) {α ξ : W} (h : ξ < α) :
    cohKey e α ξ = (e α ξ : WithBot ℕ) := ite_eq_left_of_eq_true _ _ (eq_true h)

private theorem cohKey_of_not_lt (e : W → W → ℕ) {α ξ : W} (h : ¬ ξ < α) :
    cohKey e α ξ = ⊥ := ite_eq_right_of_eq_false _ _ (eq_false h)

/-- Distinct points have distinct keys. -/
theorem cohKey_injective (e : W → W → ℕ) : Function.Injective (cohKey e) := by
  have key : ∀ a b : W, a < b → cohKey e a ≠ cohKey e b := fun a b hab h ↦ by
    have := congrArg (fun x : Lex (W → WithBot ℕ) ↦ ofLex x a) h
    simp only [Pi.ofLex_apply, cohKey_of_not_lt e (lt_irrefl a), cohKey_of_lt e hab] at this
    exact WithBot.bot_ne_coe this
  intro a b h
  by_contra hab
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt h
  · exact key b a hlt h.symm

/-! ### The signature of a pair -/

variable (e : W → W → ℕ)

/-- The finite set `{ξ < a | e a ξ ≤ n}`. -/
private def lowSet (n : ℕ) (a : W) : Set W := {ξ | ξ < a ∧ e a ξ ≤ n}

/-- The position of `ξ` in `lowSet e n a`. -/
private noncomputable def rk (n : ℕ) (a ξ : W) : ℕ := (lowSet e n a ∩ Iio ξ).ncard

/-- The signature of the pair `(a, b)` at level `n`. -/
private noncomputable def sig (n : ℕ) (a b : W) : Set (ℕ × ℕ × ℕ) :=
  (fun ξ ↦ (rk e n a ξ, e a ξ, e b ξ)) '' lowSet e n a

/-- `n` bounds the disagreement of `e a` and `e b` (for `a < b`) and the value `e b a`. -/
private def Valid (n : ℕ) (a b : W) : Prop :=
  a < b ∧ (∀ ξ < a, e a ξ ≠ e b ξ → e a ξ ≤ n ∧ e b ξ ≤ n) ∧ e b a ≤ n

variable {e}

private theorem rk_injOn {n : ℕ} {a : W} (hfin : (lowSet e n a).Finite) :
    InjOn (rk e n a) (lowSet e n a) := by
  have key : ∀ x ∈ lowSet e n a, ∀ y, x < y → rk e n a x < rk e n a y := by
    intro x hx y hxy
    refine ncard_lt_ncard ?_ (hfin.subset inter_subset_left)
    refine (ssubset_iff_of_subset (s := lowSet e n a ∩ Iio x) (t := lowSet e n a ∩ Iio y)
      fun z hz ↦ ⟨hz.1, lt_trans hz.2 hxy⟩).mpr ⟨x, ⟨hx, hxy⟩, ?_⟩
    exact fun h ↦ lt_irrefl x h.2
  intro x hx y hy hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (key x hx y h).ne hxy
  · exact (key y hy x h).ne hxy.symm

private theorem rk_lt_ncard {n : ℕ} {a x : W} (hfin : (lowSet e n a).Finite)
    (hx : x ∈ lowSet e n a) : rk e n a x < (lowSet e n a).ncard := by
  refine ncard_lt_ncard ((ssubset_iff_of_subset inter_subset_left).mpr ⟨x, hx, ?_⟩) hfin
  exact fun h ↦ lt_irrefl x h.2

/-- Agreement below `ξ` gives the same rank at `ξ`. -/
private theorem lowSet_inter_eq {n : ℕ} {a a' ξ : W}
    (h : ∀ j < ξ, j < a ∧ j < a' ∧ e a j = e a' j) :
    lowSet e n a ∩ Iio ξ = lowSet e n a' ∩ Iio ξ := by
  ext j
  simp only [lowSet, mem_inter_iff, mem_ofPred_eq, mem_Iio]
  constructor
  · rintro ⟨⟨-, hle⟩, hj⟩
    obtain ⟨-, ha', heq⟩ := h j hj
    exact ⟨⟨ha', heq ▸ hle⟩, hj⟩
  · rintro ⟨⟨-, hle⟩, hj⟩
    obtain ⟨ha, -, heq⟩ := h j hj
    exact ⟨⟨ha, heq ▸ hle⟩, hj⟩

/-- Reading the signature at a common point of equal rank. -/
private theorem sig_lookup {n : ℕ} {a b a' b' ξ : W} (hfin : (lowSet e n a').Finite)
    (hs : sig e n a b = sig e n a' b') (hξ : ξ ∈ lowSet e n a) (hξ' : ξ ∈ lowSet e n a')
    (hr : rk e n a ξ = rk e n a' ξ) : e a ξ = e a' ξ ∧ e b ξ = e b' ξ := by
  have hmem : (rk e n a ξ, e a ξ, e b ξ) ∈ sig e n a' b' := hs ▸ ⟨ξ, hξ, rfl⟩
  obtain ⟨η, hη, heq⟩ := hmem
  simp only [Prod.mk.injEq] at heq
  obtain rfl : η = ξ := rk_injOn hfin hη hξ' (heq.1.trans hr)
  exact ⟨heq.2.1.symm, heq.2.2.symm⟩

/-- Outside the low set, `e b` agrees with `e a`. -/
private theorem eq_of_not_le {n : ℕ} {a b j : W} (hv : Valid e n a b) (hj : j < a)
    (hn : ¬ e a j ≤ n) : e b j = e a j := by
  by_contra h
  exact hn (hv.2.1 j hj (Ne.symm h)).1

/-- If the first coordinates agree below `ζ`, so do the second coordinates. -/
private theorem agree_snd {n : ℕ} {a b a' b' ζ : W} (hfin : (lowSet e n a').Finite)
    (hv : Valid e n a b) (hv' : Valid e n a' b') (hs : sig e n a b = sig e n a' b')
    (h : ∀ j < ζ, j < a ∧ j < a' ∧ e a j = e a' j) : ∀ j < ζ, e b j = e b' j := by
  intro j hj
  obtain ⟨ha, ha', heq⟩ := h j hj
  by_cases hn : e a j ≤ n
  · have hr : rk e n a j = rk e n a' j := by
      unfold rk
      rw [lowSet_inter_eq fun i hi ↦ h i (hi.trans hj)]
    exact (sig_lookup hfin hs ⟨ha, hn⟩ ⟨ha', heq ▸ hn⟩ hr).2
  · rw [eq_of_not_le hv ha hn, eq_of_not_le hv' ha' (heq ▸ hn), heq]

/-- **Main claim**: two pairs with the same bound and signature move in the same direction. -/
private theorem key_lt_of_key_lt {n : ℕ} {a b a' b' : W} (hfin : (lowSet e n a).Finite)
    (hfin' : (lowSet e n a').Finite) (hv : Valid e n a b) (hv' : Valid e n a' b')
    (hs : sig e n a b = sig e n a' b') (hlt : cohKey e a < cohKey e a') :
    cohKey e b < cohKey e b' := by
  obtain ⟨i, hi, hilt⟩ := hlt
  have hia' : i < a' := by
    by_contra h
    rw [cohKey_of_not_lt e h] at hilt
    exact not_lt_bot hilt
  -- Agreement of the first coordinates below `i`, where `i ≤ a`.
  have hagree : ∀ j < i, j < a → j < a ∧ j < a' ∧ e a j = e a' j := by
    intro j hj hja
    have := hi j hj
    rw [cohKey_of_lt e hja, cohKey_of_lt e (hj.trans hia')] at this
    exact ⟨hja, hj.trans hia', WithBot.coe_injective this⟩
  -- A witness for `cohKey e b < cohKey e b'` at `i`.
  have witness : (∀ j < i, e b j = e b' j) → i < b → i < b' → e b i < e b' i →
      cohKey e b < cohKey e b' := by
    intro hbj hib hib' hbi
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · rw [cohKey_of_lt e (hj.trans hib), cohKey_of_lt e (hj.trans hib'), hbj j hj]
    · rw [cohKey_of_lt e hib, cohKey_of_lt e hib']
      exact WithBot.coe_lt_coe.mpr hbi
  by_cases hia : i < a
  · -- The first disagreement `i` lies below both `a` and `a'`.
    have hag : ∀ j < i, j < a ∧ j < a' ∧ e a j = e a' j := fun j hj ↦ hagree j hj (hj.trans hia)
    rw [cohKey_of_lt e hia, cohKey_of_lt e hia'] at hilt
    have hlt' : e a i < e a' i := WithBot.coe_lt_coe.mp hilt
    refine witness (agree_snd hfin' hv hv' hs hag) (hia.trans hv.1) (hia'.trans hv'.1) ?_
    have hn' : ¬ e a' i ≤ n := by
      intro hn'
      have hr : rk e n a i = rk e n a' i := by unfold rk; rw [lowSet_inter_eq hag]
      exact hlt'.ne (sig_lookup hfin' hs ⟨hia, hlt'.le.trans hn'⟩ ⟨hia', hn'⟩ hr).1
    rw [eq_of_not_le hv' hia' hn']
    by_cases hb : e a i = e b i
    · exact hb ▸ hlt'
    · exact ((hv.2.1 i hia hb).2).trans_lt (not_le.mp hn')
  · -- `e a` is a proper initial segment of `e a'`, so `i = a`.
    have hia_eq : i = a := by
      refine le_antisymm (not_lt.mp fun hai ↦ ?_) (not_lt.mp hia)
      have := hi a hai
      rw [cohKey_of_not_lt e (lt_irrefl a), cohKey_of_lt e (hai.trans hia')] at this
      exact WithBot.bot_ne_coe this
    subst hia_eq
    have hag : ∀ j < i, j < i ∧ j < a' ∧ e i j = e a' j := fun j hj ↦ hagree j hj hj
    refine witness (agree_snd hfin' hv hv' hs hag) hv.1 (hia'.trans hv'.1) ?_
    have hn' : ¬ e a' i ≤ n := by
      intro hn'
      have hmem : (rk e n a' i, e a' i, e b' i) ∈ sig e n i b := hs ▸ ⟨i, ⟨hia', hn'⟩, rfl⟩
      obtain ⟨η, hη, heq⟩ := hmem
      simp only [Prod.mk.injEq] at heq
      have hr : rk e n a' i = (lowSet e n i).ncard := by
        unfold rk
        rw [← lowSet_inter_eq hag,
          inter_eq_left.mpr fun j (hj : j ∈ lowSet e n i) ↦ (hj.1 : j ∈ Iio i)]
      exact (rk_lt_ncard hfin hη).ne (heq.1.trans hr)
    rw [eq_of_not_le hv' hia' hn']
    exact hv.2.2.trans_lt (not_le.mp hn')

/-! ### The line -/

/-- **The line of a sequence** `e : W → W → ℕ`: the points of `W`, ordered by comparing the
sequences `e α` lexicographically (`cohKey`). For coherent finite-to-one `e` on an uncountable
`W` this is Todorčević's Countryman line (`isCountryman_cohLine`). -/
@[expose] def CohLine (W : Type u) (_e : W → W → ℕ) : Type u := W

variable [WellFoundedLT W]

/-- The lexicographic order on `CohLine W e`. -/
noncomputable instance (e : W → W → ℕ) : LinearOrder (CohLine W e) :=
  LinearOrder.lift' (fun x : CohLine W e ↦ cohKey e (show W from x)) (cohKey_injective e)

/-- The underlying point of `W`. -/
def CohLine.toW {e : W → W → ℕ} (x : CohLine W e) : W := x

/-! ### The cover of the square -/

/-- The pairs `(x, y)` with `x < y` in `W` having bound `n` and signature `S`. -/
private def piece (e : W → W → ℕ) (n : ℕ) (S : Finset (ℕ × ℕ × ℕ)) :
    Set (CohLine W e × CohLine W e) :=
  {p | Valid e n p.1.toW p.2.toW ∧ sig e n p.1.toW p.2.toW = ↑S}

private theorem isChain_piece (hfto : ∀ α n, {ξ | ξ < α ∧ e α ξ ≤ n}.Finite) (n : ℕ)
    (S : Finset (ℕ × ℕ × ℕ)) : IsChain (· ≤ ·) (piece e n S) := by
  have dir : ∀ p ∈ piece e n S, ∀ q ∈ piece e n S, p.1 < q.1 → p.2 < q.2 :=
    fun p hp q hq h ↦ key_lt_of_key_lt (hfto _ n) (hfto _ n) hp.1 hq.1 (hp.2.trans hq.2.symm) h
  rintro p hp q hq -
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl ⟨h.le, (dir p hp q hq h).le⟩
  · rcases le_total p.2 q.2 with h' | h'
    · exact Or.inl ⟨h.le, h'⟩
    · exact Or.inr ⟨h.ge, h'⟩
  · exact Or.inr ⟨h.le, (dir q hq p hp h).le⟩

omit [WellFoundedLT W] in
/-- Every pair `a < b` has a bound and a (finite) signature. -/
private theorem exists_piece (hcf : IsCoherentFiniteToOne e) {a b : W} (hab : a < b) :
    ∃ (n : ℕ) (S : Finset (ℕ × ℕ × ℕ)), Valid e n a b ∧ sig e n a b = ↑S := by
  obtain ⟨m, hm⟩ := ((hcf.2 a b hab.le).image fun ξ ↦ max (e a ξ) (e b ξ)).bddAbove
  have hF : (sig e (max m (e b a)) a b).Finite := (hcf.1 a _).image _
  refine ⟨max m (e b a), hF.toFinset, ⟨hab, fun ξ hξ hne ↦ ?_,
    le_max_right _ _⟩, hF.coe_toFinset.symm⟩
  have := hm ⟨ξ, ⟨hξ, hne⟩, rfl⟩
  simp only at this
  omega

/-- A linear order whose square is covered by countably many chains indexed by a countable
type is Countryman, provided it is uncountable. -/
private theorem isCountryman_of_cover {C : Type u} [LinearOrder C] [Uncountable C] {ι : Type}
    [Countable ι] [Nonempty ι] (K : ι → Set (C × C)) (hcov : ∀ p, ∃ i, p ∈ K i)
    (hch : ∀ i, IsChain (· ≤ ·) (K i)) : IsCountryman C := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  refine ⟨‹_›, fun k ↦ K (f k), fun p ↦ ?_, fun k ↦ hch (f k)⟩
  obtain ⟨i, hi⟩ := hcov p
  obtain ⟨k, rfl⟩ := hf i
  exact ⟨k, hi⟩

/-- **Todorčević's theorem**: if `W` is an uncountable well-order and `e` is coherent and
finite-to-one, then the lexicographically ordered line `CohLine W e` is Countryman. -/
theorem isCountryman_cohLine [Uncountable W] (hcf : IsCoherentFiniteToOne e) :
    IsCountryman (CohLine W e) := by
  have : Uncountable (CohLine W e) := ‹Uncountable W›
  let K : Option (Bool × ℕ × Finset (ℕ × ℕ × ℕ)) → Set (CohLine W e × CohLine W e)
    | none => {p | p.1 = p.2}
    | some (true, n, S) => piece e n S
    | some (false, n, S) => {p | (p.2, p.1) ∈ piece e n S}
  refine isCountryman_of_cover K (fun p ↦ ?_) fun i ↦ ?_
  · rcases lt_trichotomy p.1.toW p.2.toW with h | h | h
    · obtain ⟨n, S, hv, hs⟩ := exists_piece hcf h
      exact ⟨some (true, n, S), hv, hs⟩
    · exact ⟨none, h⟩
    · obtain ⟨n, S, hv, hs⟩ := exists_piece hcf h
      exact ⟨some (false, n, S), hv, hs⟩
  · rcases i with _ | ⟨_ | _, n, S⟩
    · rintro p (hp : p.1 = p.2) q (hq : q.1 = q.2) -
      rcases le_total p.1 q.1 with h | h
      · exact Or.inl ⟨h, hp ▸ hq ▸ h⟩
      · exact Or.inr ⟨h, hp ▸ hq ▸ h⟩
    · intro p hp q hq hpq
      have hne : (p.2, p.1) ≠ (q.2, q.1) := fun h ↦ hpq (by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      rcases isChain_piece hcf.1 n S hp hq hne with h | h
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩
    · exact isChain_piece hcf.1 n S

end Line

/-! ## A Countryman line in every universe -/

/-- **A Countryman line** (in universe `u`): `ω₁` ordered lexicographically by Todorčević's
coherent finite-to-one sequence `cohSeq`. -/
@[expose] def CountrymanLine : Type u :=
  CohLine (Cardinal.aleph.{u} 1).ord.ToType cohSeq

/-- The lexicographic order on `CountrymanLine`. -/
noncomputable instance : LinearOrder CountrymanLine.{u} :=
  inferInstanceAs (LinearOrder (CohLine (Cardinal.aleph.{u} 1).ord.ToType cohSeq))

/-- `CountrymanLine` is Countryman. -/
theorem isCountryman_countrymanLine : IsCountryman CountrymanLine.{u} := by
  have : Uncountable (Cardinal.aleph.{u} 1).ord.ToType := not_countable_iff.mp not_countable_omega1
  exact isCountryman_cohLine (isCoherentFiniteToOne_cohSeq countable_Iio_omega1)

/-- **Shelah's theorem** (ZFC): there is a Countryman line, in every universe. -/
theorem exists_isCountryman : ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C :=
  ⟨CountrymanLine, inferInstance, isCountryman_countrymanLine⟩

/-- There is an **Aronszajn line**: every Countryman line is one. -/
theorem exists_isAronszajnLine : ∃ (A : Type u) (_ : LinearOrder A), Order.IsAronszajnLine A :=
  ⟨CountrymanLine, inferInstance, isCountryman_countrymanLine.isAronszajnLine⟩

/-! ## A densely ordered Countryman line -/

/-- **A densely ordered Countryman line** (in universe `u`): `CountrymanLine ×ₗ ℚ`. The §4
proofs of [MR] use only the density of their fixed `ℵ₁`-dense line `C`, so this line can be
used in their place. -/
@[expose] def DenseCountrymanLine : Type u :=
  CountrymanLine.{u} ×ₗ ℚ

/-- The lexicographic order on `DenseCountrymanLine`. -/
noncomputable instance : LinearOrder DenseCountrymanLine.{u} :=
  inferInstanceAs (LinearOrder (CountrymanLine.{u} ×ₗ ℚ))

/-- `DenseCountrymanLine` is densely ordered. -/
instance : DenselyOrdered DenseCountrymanLine.{u} :=
  inferInstanceAs (DenselyOrdered (CountrymanLine.{u} ×ₗ ℚ))

/-- `DenseCountrymanLine` has no maximal element. -/
instance : NoMaxOrder DenseCountrymanLine.{u} :=
  inferInstanceAs (NoMaxOrder (CountrymanLine.{u} ×ₗ ℚ))

/-- `DenseCountrymanLine` has no minimal element. -/
instance : NoMinOrder DenseCountrymanLine.{u} :=
  inferInstanceAs (NoMinOrder (CountrymanLine.{u} ×ₗ ℚ))

/-- `DenseCountrymanLine` is Countryman (`IsCountryman.lexProd_rat`). -/
theorem isCountryman_denseCountrymanLine : IsCountryman DenseCountrymanLine.{u} :=
  isCountryman_countrymanLine.lexProd_rat

/-- There is a **densely ordered Countryman line**, in every universe. -/
theorem exists_isCountryman_denselyOrdered :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧ DenselyOrdered C :=
  ⟨DenseCountrymanLine, inferInstance, isCountryman_denseCountrymanLine, inferInstance⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
