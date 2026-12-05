module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Neeman, "A law of large numbers for
   weighted plurality", arXiv:1106.5423 (v1), https://arxiv.org/abs/1106.5423v1. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Core Definitions, Neutrality, Weighted Plurality, and Voter Effect

Core definitions and foundational properties from Joe Neeman, *A law of large numbers for
weighted plurality* (`arXiv:1106.5423v1`):

1. **Neutrality**: `IsNeutral` for social choice functions `(ι → α) → α`, binary equivalence with
   anti-symmetry on `Fin 2`, and Example 2.2 comparing odd simple majority, even coordinate
   tie-breaking, fixed tie-breaking, and smallest-index winning tie-breaking.
2. **Weighted plurality**: `voteWeight`, `IsWeightedPluralityWith`, and `IsWeightedPlurality`
   (Definition 2.3), neutrality when weights avoid ties, and canonical neutral weighted
   plurality tie-breaking (`pluralityTieBreak`).
3. **Voter effect**: `voterEffectTerm`, `voterEffect`, `voterAbsEffect`, and `voterPosEffect`
   (Definition 2.4), together with the binary (`Fin 2`) reduction formula.

## Main declarations

- `Papers.arxiv_1106_5423.IsNeutral`
- `Papers.arxiv_1106_5423.voteWeight`, `Papers.arxiv_1106_5423.IsWeightedPluralityWith`,
  `Papers.arxiv_1106_5423.IsWeightedPlurality`,
  `Papers.arxiv_1106_5423.pluralityTieBreak`
- `Papers.arxiv_1106_5423.simpleMajority`, `Papers.arxiv_1106_5423.evenMajorityFirst`,
  `Papers.arxiv_1106_5423.evenMajorityFixed`, `Papers.arxiv_1106_5423.unweightedPlurality`,
  `Papers.arxiv_1106_5423.isMaxCount_of_isWeightedPluralityWith_const`
- `Papers.arxiv_1106_5423.indicatorVote`, `Papers.arxiv_1106_5423.indicatorOutcome`,
  `Papers.arxiv_1106_5423.voterEffectTerm`, `Papers.arxiv_1106_5423.voterEffect`,
  `Papers.arxiv_1106_5423.voterAbsEffect`, `Papers.arxiv_1106_5423.voterPosEffect`

## Source correspondence

From `plurality.tex` (`arXiv:1106.5423v1`):
- Section 2, Definition 2.1 (`plurality.tex:63-68`): `IsNeutral`.
- Section 2, binary remark (`plurality.tex:70-72`): `isNeutral_fin_two_iff`.
- Section 2, Example 2.2 (`plurality.tex:74-94`): `simpleMajority`,
  `isNeutral_simpleMajority`, `evenMajorityFirst`, `isNeutral_evenMajorityFirst`,
  `evenMajorityFixed`, `not_isNeutral_evenMajorityFixed`, `unweightedPlurality`,
  `isNeutral_unweightedPlurality`, `isMaxCount_of_isWeightedPluralityWith_const`,
  `unweightedPlurality_isMaxCount`, `firstCoord_neutral_not_maxCount`.
- Section 2.1, Definition 2.3 (`plurality.tex:101-120`): `voteWeight`,
  `IsWeightedPluralityWith`, `IsWeightedPlurality`, `isNeutral_of_no_ties`,
  `pluralityTieBreak`, `pluralityTieBreak_isWeightedPluralityWith`.
- Section 2.2, Definition 2.4 (`plurality.tex:132-149`): `voterEffectTerm`, `voterEffect`,
  `voterEffect_fin_two_eq`.

## Formalization notes

None in the core definitions; the repaired absolute and positive-part voter effects
(`voterAbsEffect`, `voterPosEffect`) are provided alongside `voterEffect` for use in the
repaired LLN in `CovarianceBound.lean`.
-/

public section

namespace Papers.arxiv_1106_5423

open scoped BigOperators ProbabilityTheory

/-! ### Neutrality -/

section Neutral

variable {ι α : Type*}

/-- A voting rule `f : (ι → α) → α` is *neutral* if it commutes with every permutation of the
alternatives `α`, i.e. `f (σ ∘ x) = σ (f x)` for all `σ : Equiv.Perm α` and `x : ι → α`. -/
def IsNeutral (f : (ι → α) → α) : Prop :=
  ∀ (σ : Equiv.Perm α) (x : ι → α), f (σ ∘ x) = σ (f x)

lemma isNeutral_def (f : (ι → α) → α) :
    IsNeutral f = ∀ (σ : Equiv.Perm α) (x : ι → α), f (σ ∘ x) = σ (f x) := by
  rfl

@[simp, grind =]
lemma isNeutral_iff {f : (ι → α) → α} :
    IsNeutral f ↔ ∀ (σ : Equiv.Perm α) (x : ι → α), f (σ ∘ x) = σ (f x) := by
  rfl

/-- Applying a neutral rule `f` to `σ ∘ x` yields `σ (f x)`. -/
lemma IsNeutral.apply_comp {f : (ι → α) → α} (hf : IsNeutral f) (σ : Equiv.Perm α)
    (x : ι → α) : f (σ ∘ x) = σ (f x) :=
  hf σ x

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega

private lemma fin_two_swap_comp {ι : Type*} (x : ι → Fin 2) :
    (fun i ↦ 1 - x i) = (Equiv.swap (0 : Fin 2) 1) ∘ x := by
  ext i
  rcases fin_two_cases (x i) with h | h <;> simp [h]

/-- On a two-alternative space `Fin 2`, neutrality is equivalent to anti-symmetry under swapping
`0` and `1` (`x ↦ 1 - x`). -/
theorem isNeutral_fin_two_iff (f : (ι → Fin 2) → Fin 2) :
    IsNeutral f ↔ ∀ x : ι → Fin 2, f (fun i ↦ 1 - x i) = 1 - f x := by
  constructor
  · intro hf x
    rw [fin_two_swap_comp, hf.apply_comp (Equiv.swap 0 1) x]
    rcases fin_two_cases (f x) with h | h <;> simp [h]
  · intro hanti σ x
    have hσ : σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
      rcases fin_two_cases (σ 0) with h0 | h0
      · left
        refine Equiv.ext fun a ↦ ?_
        rcases fin_two_cases a with rfl | rfl
        · simpa using h0
        · rcases fin_two_cases (σ 1) with h1 | h1
          · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
          · simpa using h1
      · right
        refine Equiv.ext fun a ↦ ?_
        rcases fin_two_cases a with rfl | rfl
        · simpa using h0
        · rcases fin_two_cases (σ 1) with h1 | h1
          · simpa using h1
          · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rcases hσ with rfl | rfl
    · simp
    · rw [← fin_two_swap_comp, hanti x]
      rcases fin_two_cases (f x) with h | h <;> simp [h]

end Neutral

/-! ### Weighted Plurality Functions -/

section WeightedPlurality

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Total weight assigned to alternative `a` under vote profile `x` and voter weights `w`. -/
def voteWeight (w : ι → ℝ) (x : ι → α) (a : α) : ℝ :=
  ∑ i with x i = a, w i

lemma voteWeight_def (w : ι → ℝ) (x : ι → α) (a : α) :
    voteWeight w x a = ∑ i with x i = a, w i := by
  rfl

@[simp, grind =]
lemma voteWeight_apply (w : ι → ℝ) (x : ι → α) (a : α) :
    voteWeight w x a = ∑ i with x i = a, w i := by
  rfl

/-- Total vote weight for alternative `a` is nonnegative whenever all voter weights are
nonnegative. -/
lemma voteWeight_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → α) (a : α) :
    0 ≤ voteWeight w x a := by
  rw [voteWeight_apply]
  exact Finset.sum_nonneg fun i _ ↦ hw i

/-- Vote weights across all alternatives sum to `∑ i, w i`. -/
lemma sum_voteWeight [Fintype α] (w : ι → ℝ) (x : ι → α) :
    ∑ a : α, voteWeight w x a = ∑ i : ι, w i := by
  classical
  simp only [voteWeight_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Permuting alternatives by `σ` shifts `voteWeight` covariantly:
`voteWeight w (σ ∘ x) (σ a) = voteWeight w x a`. -/
lemma voteWeight_comp_perm (w : ι → ℝ) (σ : Equiv.Perm α) (x : ι → α) (a : α) :
    voteWeight w (σ ∘ x) (σ a) = voteWeight w x a := by
  simp only [voteWeight_apply]
  refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

/-- A voting rule `f : (ι → α) → α` is a *weighted plurality function with weights `w`* if
`w i ≥ 0`, `∑ i, w i = 1`, and `f x = a` implies `voteWeight w x b ≤ voteWeight w x a` for all
`b`. -/
def IsWeightedPluralityWith (w : ι → ℝ) (f : (ι → α) → α) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    ∀ (x : ι → α) (a b : α), f x = a → voteWeight w x b ≤ voteWeight w x a

lemma isWeightedPluralityWith_def (w : ι → ℝ) (f : (ι → α) → α) :
    IsWeightedPluralityWith w f =
      ((∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        ∀ (x : ι → α) (a b : α), f x = a → voteWeight w x b ≤ voteWeight w x a) := by
  rfl

@[simp, grind =]
lemma isWeightedPluralityWith_iff {w : ι → ℝ} {f : (ι → α) → α} :
    IsWeightedPluralityWith w f ↔
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        ∀ (x : ι → α) (a b : α), f x = a → voteWeight w x b ≤ voteWeight w x a := by
  rfl

/-- Voter weights in `IsWeightedPluralityWith w f` are nonnegative. -/
lemma IsWeightedPluralityWith.nonneg {w : ι → ℝ} {f : (ι → α) → α}
    (hf : IsWeightedPluralityWith w f) (i : ι) : 0 ≤ w i :=
  (isWeightedPluralityWith_iff.mp hf).1 i

/-- Voter weights in `IsWeightedPluralityWith w f` sum to `1`. -/
lemma IsWeightedPluralityWith.sum_eq_one {w : ι → ℝ} {f : (ι → α) → α}
    (hf : IsWeightedPluralityWith w f) : ∑ i, w i = 1 :=
  (isWeightedPluralityWith_iff.mp hf).2.1

/-- Winner maximality for `IsWeightedPluralityWith w f`. -/
lemma IsWeightedPluralityWith.le_of_eq {w : ι → ℝ} {f : (ι → α) → α}
    (hf : IsWeightedPluralityWith w f) {x : ι → α} {a : α} (hfx : f x = a) (b : α) :
    voteWeight w x b ≤ voteWeight w x a :=
  (isWeightedPluralityWith_iff.mp hf).2.2 x a b hfx

/-- Winner maximality in direct `f x` form. -/
lemma IsWeightedPluralityWith.le_winner {w : ι → ℝ} {f : (ι → α) → α}
    (hf : IsWeightedPluralityWith w f) (x : ι → α) (b : α) :
    voteWeight w x b ≤ voteWeight w x (f x) :=
  hf.le_of_eq rfl b

/-- Any weighted plurality rule has a nonempty voter index type. -/
lemma IsWeightedPluralityWith.nonempty {w : ι → ℝ} {f : (ι → α) → α}
    (hf : IsWeightedPluralityWith w f) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hs := hf.sum_eq_one
  simp at hs

/-- A voting rule `f : (ι → α) → α` is a *weighted plurality function* if it admits weights
`w : ι → ℝ` satisfying `IsWeightedPluralityWith w f`. -/
def IsWeightedPlurality (f : (ι → α) → α) : Prop :=
  ∃ w : ι → ℝ, IsWeightedPluralityWith w f

lemma isWeightedPlurality_def (f : (ι → α) → α) :
    IsWeightedPlurality f = ∃ w : ι → ℝ, IsWeightedPluralityWith w f := by
  rfl

@[simp, grind =]
lemma isWeightedPlurality_iff {f : (ι → α) → α} :
    IsWeightedPlurality f ↔ ∃ w : ι → ℝ, IsWeightedPluralityWith w f := by
  rfl

/-- Witness constructor for `IsWeightedPlurality`. -/
lemma IsWeightedPluralityWith.isWeightedPlurality {w : ι → ℝ} {f : (ι → α) → α}
    (hf : IsWeightedPluralityWith w f) : IsWeightedPlurality f :=
  isWeightedPlurality_iff.mpr ⟨w, hf⟩

/-- Any weighted plurality rule has a nonempty voter index type. -/
lemma IsWeightedPlurality.nonempty {f : (ι → α) → α} (hf : IsWeightedPlurality f) :
    Nonempty ι := by
  obtain ⟨w, hw⟩ := isWeightedPlurality_iff.mp hf
  exact hw.nonempty

/-- If weights `w` permit no ties for the maximum vote weight, then any weighted plurality
function with weights `w` is neutral. -/
theorem isNeutral_of_no_ties {w : ι → ℝ} {f : (ι → α) → α}
    (hf : IsWeightedPluralityWith w f)
    (htie : ∀ (x : ι → α) (a b : α), a ≠ b →
      (∀ c : α, voteWeight w x c ≤ voteWeight w x a) →
      voteWeight w x b ≠ voteWeight w x a) :
    IsNeutral f := by
  intro σ x
  by_contra hne
  have h1 : voteWeight w (σ ∘ x) (σ (f x)) ≤ voteWeight w (σ ∘ x) (f (σ ∘ x)) :=
    hf.le_winner (σ ∘ x) (σ (f x))
  have h2 : voteWeight w x (σ.symm (f (σ ∘ x))) ≤ voteWeight w x (f x) :=
    hf.le_winner x (σ.symm (f (σ ∘ x)))
  rw [voteWeight_comp_perm] at h1
  rw [← voteWeight_comp_perm w σ x (σ.symm (f (σ ∘ x))), Equiv.apply_symm_apply] at h2
  have heq : voteWeight w (σ ∘ x) (σ (f x)) = voteWeight w (σ ∘ x) (f (σ ∘ x)) := by
    rw [voteWeight_comp_perm]
    exact le_antisymm (by simpa only [voteWeight_comp_perm] using h1) h2
  exact htie (σ ∘ x) (f (σ ∘ x)) (σ (f x)) hne (hf.le_winner (σ ∘ x)) heq

end WeightedPlurality

/-! ### Canonical Neutral Tie-Breaking and Example 2.2 -/

section TieBreakingAndExamples

private noncomputable def pluralityWinners {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (x : Fin n → α) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ b : α, voteWeight w x b ≤ voteWeight w x (x i)

private lemma mem_pluralityWinners {n : ℕ} {α : Type*} [DecidableEq α]
    {w : Fin n → ℝ} {x : Fin n → α} {i : Fin n} :
    i ∈ pluralityWinners w x ↔ ∀ b : α, voteWeight w x b ≤ voteWeight w x (x i) := by
  classical
  simp [pluralityWinners]

private lemma pluralityWinners_comp_perm {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (σ : Equiv.Perm α) (x : Fin n → α) :
    pluralityWinners w (σ ∘ x) = pluralityWinners w x := by
  ext i
  simp only [mem_pluralityWinners, Function.comp_apply]
  constructor
  · intro h b
    have hb := h (σ b)
    rwa [voteWeight_comp_perm, voteWeight_comp_perm] at hb
  · intro h b
    have hb := h (σ.symm b)
    have hb' : voteWeight w (σ ∘ x) (σ (σ.symm b)) ≤ voteWeight w (σ ∘ x) (σ (x i)) := by
      rw [voteWeight_comp_perm, voteWeight_comp_perm]
      exact hb
    simpa only [Equiv.apply_symm_apply] using hb'

/-- Canonical neutral tie-breaking plurality rule for weights `w : Fin n → ℝ` when `0 < n`:
returns `x i` for the smallest `i : Fin n` such that `x i` maximizes `voteWeight w x` (falling
back to `x 0` if no coordinate maximizes `voteWeight`, which cannot happen for nonnegative weights
summing to `1`). -/
noncomputable def pluralityTieBreak {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (x : Fin n → α) : α :=
  let winners := pluralityWinners w x
  if h : winners.Nonempty then x (winners.min' h) else x 0

/-- For any profile `x`, `pluralityTieBreak w x` equals the vote of some voter `i`. -/
theorem pluralityTieBreak_exists_coord {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (x : Fin n → α) : ∃ i : Fin n, pluralityTieBreak w x = x i := by
  dsimp only [pluralityTieBreak]
  split_ifs with h
  · exact ⟨(pluralityWinners w x).min' h, rfl⟩
  · exact ⟨0, rfl⟩

/-- For any weights `w : Fin n → ℝ`, `pluralityTieBreak w` is neutral. -/
theorem isNeutral_pluralityTieBreak {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) : IsNeutral (pluralityTieBreak w : (Fin n → α) → α) := by
  intro σ x
  dsimp only [pluralityTieBreak]
  rw [pluralityWinners_comp_perm]
  split_ifs with h
  · rfl
  · rfl

private lemma exists_max_voteWeight_coord {n : ℕ} [NeZero n] {α : Type*}
    [Finite α] [DecidableEq α] {w : Fin n → ℝ} (hw1 : ∑ i, w i = 1) (x : Fin n → α) :
    ∃ i : Fin n, ∀ b : α, voteWeight w x b ≤ voteWeight w x (x i) := by
  have : Fintype α := Fintype.ofFinite α
  have hne_a : (Finset.univ : Finset α).Nonempty := ⟨x 0, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset α) (voteWeight w x) hne_a
  have hpos : 0 < voteWeight w x a := by
    by_contra! hle
    have hzero : ∀ b : α, voteWeight w x b ≤ 0 := fun b ↦ (ha b (Finset.mem_univ b)).trans hle
    have hsum : ∑ b : α, voteWeight w x b ≤ 0 := Finset.sum_nonpos fun b _ ↦ hzero b
    rw [sum_voteWeight, hw1] at hsum
    linarith
  have hex : ∃ i : Fin n, x i = a := by
    by_contra! hno
    have hwt : voteWeight w x a = 0 := by
      rw [voteWeight_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact absurd hi (hno i)
    linarith
  obtain ⟨i, rfl⟩ := hex
  exact ⟨i, fun b ↦ ha b (Finset.mem_univ b)⟩

/-- Whenever `w i ≥ 0` and `∑ i, w i = 1`, `pluralityTieBreak w x` achieves maximum vote weight
among all alternatives. -/
theorem pluralityTieBreak_isWeightedPluralityWith {n : ℕ} [NeZero n] {α : Type*}
    [Finite α] [DecidableEq α] {w : Fin n → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    IsWeightedPluralityWith w (pluralityTieBreak w : (Fin n → α) → α) := by
  refine isWeightedPluralityWith_iff.mpr ⟨hw0, hw1, fun x a b hfx ↦ ?_⟩
  have hne : (pluralityWinners w x).Nonempty := by
    obtain ⟨i, hi⟩ := exists_max_voteWeight_coord hw1 x
    exact ⟨i, mem_pluralityWinners.mpr hi⟩
  have hmem := mem_pluralityWinners.mp (Finset.min'_mem (pluralityWinners w x) hne)
  have hfx' : x ((pluralityWinners w x).min' hne) = a := by
    dsimp only [pluralityTieBreak] at hfx
    simpa [hne] using hfx
  rw [← hfx']
  exact hmem b

/-- Simple majority for `k = 2`: returns `1` if strictly more voters choose `1` than `0`,
and `0` otherwise. -/
def simpleMajority {n : ℕ} (x : Fin n → Fin 2) : Fin 2 :=
  if (Finset.univ.filter fun i ↦ x i = 0).card < (Finset.univ.filter fun i ↦ x i = 1).card then 1
  else 0

lemma simpleMajority_def {n : ℕ} (x : Fin n → Fin 2) :
    simpleMajority x =
      if (Finset.univ.filter fun i ↦ x i = 0).card < (Finset.univ.filter fun i ↦ x i = 1).card
      then 1 else 0 := by
  rfl

private lemma card_filter_zero_add_one {n : ℕ} (x : Fin n → Fin 2) :
    (Finset.univ.filter fun i ↦ x i = 0).card + (Finset.univ.filter fun i ↦ x i = 1).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ x i = 0)
      (Finset.univ.filter fun i ↦ x i = 1) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  have hunion : (Finset.univ.filter fun i ↦ x i = 0) ∪ (Finset.univ.filter fun i ↦ x i = 1) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin_two_cases (x i)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

private lemma card_filter_one_sub_zero {n : ℕ} (x : Fin n → Fin 2) :
    (Finset.univ.filter fun i ↦ 1 - x i = 0).card = (Finset.univ.filter fun i ↦ x i = 1).card := by
  congr 1; ext i
  rcases fin_two_cases (x i) with h | h <;> simp [h]

private lemma card_filter_one_sub_one {n : ℕ} (x : Fin n → Fin 2) :
    (Finset.univ.filter fun i ↦ 1 - x i = 1).card = (Finset.univ.filter fun i ↦ x i = 0).card := by
  congr 1; ext i
  rcases fin_two_cases (x i) with h | h <;> simp [h]

/-- When `n` is odd, `simpleMajority` is neutral. -/
theorem isNeutral_simpleMajority {n : ℕ} (hn : Odd n) :
    IsNeutral (simpleMajority (n := n)) := by
  rw [isNeutral_fin_two_iff]
  intro x
  simp only [simpleMajority_def, card_filter_one_sub_zero, card_filter_one_sub_one]
  have hne : (Finset.univ.filter fun i ↦ x i = 0).card ≠
      (Finset.univ.filter fun i ↦ x i = 1).card := by
    intro heq
    have hsum := card_filter_zero_add_one x
    rw [heq, ← two_mul] at hsum
    obtain ⟨m, hm⟩ := hn
    omega
  split_ifs with hlt1 hlt2 <;> first | rfl | omega

/-- For `n > 0` (in particular even `n > 0`), breaking ties by `x 0` yields a neutral binary
majority function. -/
def evenMajorityFirst {n : ℕ} [NeZero n] (x : Fin n → Fin 2) : Fin 2 :=
  if (Finset.univ.filter fun i ↦ x i = 0).card = (Finset.univ.filter fun i ↦ x i = 1).card then x 0
  else simpleMajority x

lemma evenMajorityFirst_def {n : ℕ} [NeZero n] (x : Fin n → Fin 2) :
    evenMajorityFirst x =
      if (Finset.univ.filter fun i ↦ x i = 0).card = (Finset.univ.filter fun i ↦ x i = 1).card
      then x 0 else simpleMajority x := by
  rfl

/-- `evenMajorityFirst` is neutral for every `n > 0`. -/
theorem isNeutral_evenMajorityFirst {n : ℕ} [NeZero n] :
    IsNeutral (evenMajorityFirst (n := n)) := by
  rw [isNeutral_fin_two_iff]
  intro x
  simp only [evenMajorityFirst_def, simpleMajority_def,
    card_filter_one_sub_zero, card_filter_one_sub_one]
  split_ifs with hA hB hC hD <;> first | rfl | omega

/-- Breaking binary ties constantly in favor of `1`. -/
def evenMajorityFixed {n : ℕ} (x : Fin n → Fin 2) : Fin 2 :=
  if (Finset.univ.filter fun i ↦ x i = 0).card = (Finset.univ.filter fun i ↦ x i = 1).card then 1
  else simpleMajority x

lemma evenMajorityFixed_def {n : ℕ} (x : Fin n → Fin 2) :
    evenMajorityFixed x =
      if (Finset.univ.filter fun i ↦ x i = 0).card = (Finset.univ.filter fun i ↦ x i = 1).card
      then 1 else simpleMajority x := by
  rfl

/-- For any even `n`, `evenMajorityFixed` fails neutrality on a tied configuration. -/
theorem not_isNeutral_evenMajorityFixed {n : ℕ} (hn : Even n) :
    ¬ IsNeutral (evenMajorityFixed (n := n)) := by
  rw [isNeutral_fin_two_iff]
  push Not
  obtain ⟨m, hm⟩ := hn
  let x : Fin n → Fin 2 := fun i ↦ if i.1 < m then 0 else 1
  refine ⟨x, ?_⟩
  have hc0 : (Finset.univ.filter fun i : Fin n ↦ x i = 0).card = m := by
    have hset : (Finset.univ.filter fun i : Fin n ↦ x i = 0) =
        Finset.univ.filter fun i : Fin n ↦ i.1 < m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
      split_ifs <;> simp_all
    rw [hset]
    have hmap : (Finset.univ.filter fun i : Fin n ↦ i.1 < m) =
        Finset.image (fun j : Fin m ↦ ⟨j.1, by omega⟩) Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hmap, Finset.card_image_of_injective _ (fun a b hab ↦
      Fin.ext (by simpa using congrArg Fin.val hab)), Finset.card_fin]
  have hc1 : (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = m := by
    have hsum := card_filter_zero_add_one x
    omega
  simp [evenMajorityFixed_def, card_filter_one_sub_zero, hc0, hc1]

/-- Unweighted plurality with smallest-index tied-winner tie-breaking. -/
noncomputable def unweightedPlurality {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    (x : Fin n → α) : α :=
  pluralityTieBreak (fun _ ↦ (1 : ℝ) / n) x

lemma unweightedPlurality_def {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    (x : Fin n → α) :
    unweightedPlurality x = pluralityTieBreak (fun _ ↦ (1 : ℝ) / n) x := by
  rfl

/-- `unweightedPlurality` is neutral. -/
theorem isNeutral_unweightedPlurality {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α] :
    IsNeutral (unweightedPlurality (n := n) (α := α)) := by
  intro σ x
  simp only [unweightedPlurality_def]
  exact isNeutral_pluralityTieBreak (fun _ ↦ (1 : ℝ) / n) σ x

/-- `unweightedPlurality` is a weighted plurality function with equal weights `1 / n`. -/
theorem isWeightedPluralityWith_unweightedPlurality {n : ℕ} [NeZero n] {α : Type*}
    [Finite α] [DecidableEq α] :
    IsWeightedPluralityWith (fun _ : Fin n ↦ (1 : ℝ) / n)
      (unweightedPlurality (n := n) (α := α)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := pluralityTieBreak_isWeightedPluralityWith (n := n) (α := α)
    (w := fun _ : Fin n ↦ (1 : ℝ) / n) (fun _ ↦ by positivity) (by simp [hn])
  have hfun : (unweightedPlurality (n := n) (α := α)) =
      pluralityTieBreak (fun _ ↦ (1 : ℝ) / n) :=
    funext unweightedPlurality_def
  rwa [hfun]

/-- Any unweighted plurality rule (`w = 1 / n`) outputs an alternative maximizing vote count. -/
theorem isMaxCount_of_isWeightedPluralityWith_const {n : ℕ} [NeZero n] {α : Type*}
    [DecidableEq α] {f : (Fin n → α) → α}
    (hf : IsWeightedPluralityWith (fun _ : Fin n ↦ (1 : ℝ) / n) f) (x : Fin n → α) (b : α) :
    (Finset.univ.filter fun i : Fin n ↦ x i = b).card ≤
      (Finset.univ.filter fun i : Fin n ↦ x i = f x).card := by
  have hwt := hf.le_winner x b
  simp only [voteWeight_apply, Finset.sum_const, nsmul_eq_mul] at hwt
  have hnpos : (0 : ℝ) < (1 : ℝ) / n := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    positivity
  exact Nat.cast_le.mp (le_of_mul_le_mul_right hwt hnpos)

/-- `unweightedPlurality` always outputs one of the tied winning alternatives (maximizing vote
count). -/
theorem unweightedPlurality_isMaxCount {n : ℕ} [NeZero n] {α : Type*} [Finite α] [DecidableEq α]
    (x : Fin n → α) (b : α) :
    (Finset.univ.filter fun i : Fin n ↦ x i = b).card ≤
      (Finset.univ.filter fun i : Fin n ↦ x i = unweightedPlurality x).card :=
  isMaxCount_of_isWeightedPluralityWith_const isWeightedPluralityWith_unweightedPlurality x b

/-- Setting `f x = x 0` is neutral, yet for `k = 3, n = 5` it does not always pick a tied
winning alternative. -/
theorem firstCoord_neutral_not_maxCount :
    IsNeutral (fun x : Fin 5 → Fin 3 ↦ x 0) ∧
      ∃ (x : Fin 5 → Fin 3) (b : Fin 3),
        (Finset.univ.filter fun i : Fin 5 ↦ x i = x 0).card <
          (Finset.univ.filter fun i : Fin 5 ↦ x i = b).card := by
  refine ⟨fun σ x ↦ rfl, ![2, 0, 0, 1, 1], 0, ?_⟩
  decide

end TieBreakingAndExamples

/-! ### Voter Effect and Indicator Random Variables -/

section VoterEffect

variable {ι α : Type*}

/-- Indicator random variable `1_{x i = j}`. -/
def indicatorVote [DecidableEq α] (i : ι) (j : α) (x : ι → α) : ℝ :=
  if x i = j then 1 else 0

lemma indicatorVote_def [DecidableEq α] (i : ι) (j : α) (x : ι → α) :
    indicatorVote i j x = if x i = j then 1 else 0 := by
  rfl

@[simp, grind =]
lemma indicatorVote_apply [DecidableEq α] (i : ι) (j : α) (x : ι → α) :
    indicatorVote i j x = if x i = j then 1 else 0 := by
  rfl

/-- Indicator random variable `1_{f x = j}`. -/
def indicatorOutcome [DecidableEq α] (f : (ι → α) → α) (j : α) (x : ι → α) : ℝ :=
  if f x = j then 1 else 0

lemma indicatorOutcome_def [DecidableEq α] (f : (ι → α) → α) (j : α) (x : ι → α) :
    indicatorOutcome f j x = if f x = j then 1 else 0 := by
  rfl

@[simp, grind =]
lemma indicatorOutcome_apply [DecidableEq α] (f : (ι → α) → α) (j : α) (x : ι → α) :
    indicatorOutcome f j x = if f x = j then 1 else 0 := by
  rfl

/-- Single-alternative term `P(f(X) = j | X_i = j) - P(f(X) = j | X_i ≠ j)` in the definition
of voter `i`'s effect. -/
noncomputable def voterEffectTerm [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) (j : α) : ℝ :=
  (P.toMeasure[{x | f x = j} | {x | x i = j}]).toReal -
    (P.toMeasure[{x | f x = j} | {x | x i ≠ j}]).toReal

lemma voterEffectTerm_def [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) (j : α) :
    voterEffectTerm f P i j =
      (P.toMeasure[{x | f x = j} | {x | x i = j}]).toReal -
        (P.toMeasure[{x | f x = j} | {x | x i ≠ j}]).toReal := by
  rfl

/-- Effect `e_i(f, P)` of voter `i` on `f` under distribution `P`:
`∑ j : α, (P(f(X) = j | X_i = j) - P(f(X) = j | X_i ≠ j))`. -/
noncomputable def voterEffect [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) : ℝ :=
  ∑ j : α, voterEffectTerm f P i j

lemma voterEffect_def [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) :
    voterEffect f P i = ∑ j : α, voterEffectTerm f P i j := by
  rfl

/-- Absolute voter effect `∑ j : α, |P(f(X) = j | X_i = j) - P(f(X) = j | X_i ≠ j)|`. -/
noncomputable def voterAbsEffect [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) : ℝ :=
  ∑ j : α, |voterEffectTerm f P i j|

lemma voterAbsEffect_def [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) :
    voterAbsEffect f P i = ∑ j : α, |voterEffectTerm f P i j| := by
  rfl

/-- Positive-part voter effect
`∑ j : α, max (P(f(X) = j | X_i = j) - P(f(X) = j | X_i ≠ j)) 0`. -/
noncomputable def voterPosEffect [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) : ℝ :=
  ∑ j : α, max (voterEffectTerm f P i j) 0

lemma voterPosEffect_def [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) :
    voterPosEffect f P i = ∑ j : α, max (voterEffectTerm f P i j) 0 := by
  rfl

lemma voterEffect_le_voterPosEffect [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) :
    voterEffect f P i ≤ voterPosEffect f P i := by
  rw [voterEffect_def, voterPosEffect_def]
  exact Finset.sum_le_sum fun _ _ ↦ le_max_left _ _

lemma voterPosEffect_le_voterAbsEffect [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) :
    voterPosEffect f P i ≤ voterAbsEffect f P i := by
  rw [voterPosEffect_def, voterAbsEffect_def]
  exact Finset.sum_le_sum fun _ _ ↦ max_le (le_abs_self _) (abs_nonneg _)

lemma voterEffect_le_voterAbsEffect [Fintype α] [MeasurableSpace α]
    (f : (ι → α) → α) (P : PMF (ι → α)) (i : ι) :
    voterEffect f P i ≤ voterAbsEffect f P i :=
  (voterEffect_le_voterPosEffect f P i).trans (voterPosEffect_le_voterAbsEffect f P i)

/-- For `k = 2` (`Fin 2`), when `0 < P(X_i = 1) < 1`, `e_i(f, P)` reduces to
`2 * (P(f(X) = 1 | X_i = 1) - P(f(X) = 1 | X_i = 0))`. -/
theorem voterEffect_fin_two_eq [Finite ι]
    (f : (ι → Fin 2) → Fin 2) (P : PMF (ι → Fin 2)) (i : ι)
    (h1 : P.toMeasure {x | x i = 1} ≠ 0) (h0 : P.toMeasure {x | x i = 0} ≠ 0) :
    voterEffect f P i =
      2 * ((P.toMeasure[{x | f x = 1} | {x | x i = 1}]).toReal -
        (P.toMeasure[{x | f x = 1} | {x | x i = 0}]).toReal) := by
  have hne0 : {x : ι → Fin 2 | x i ≠ 0} = {x | x i = 1} := by
    ext x; rcases fin_two_cases (x i) with h | h <;> simp [h]
  have hne1 : {x : ι → Fin 2 | x i ≠ 1} = {x | x i = 0} := by
    ext x; rcases fin_two_cases (x i) with h | h <;> simp [h]
  have hf0 : {x : ι → Fin 2 | f x = 0} = ({x | f x = 1})ᶜ := by
    ext x; rcases fin_two_cases (f x) with h | h <;> simp [h]
  have hprob0 : MeasureTheory.IsProbabilityMeasure P.toMeasure[|{x | x i = 0}] :=
    ProbabilityTheory.cond_isProbabilityMeasure h0
  have hprob1 : MeasureTheory.IsProbabilityMeasure P.toMeasure[|{x | x i = 1}] :=
    ProbabilityTheory.cond_isProbabilityMeasure h1
  have hm : MeasurableSet {x : ι → Fin 2 | f x = 1} := (Set.toFinite _).measurableSet
  have hc0 : (P.toMeasure[{x | f x = 0} | {x | x i = 0}]).toReal =
      1 - (P.toMeasure[{x | f x = 1} | {x | x i = 0}]).toReal := by
    rw [hf0, MeasureTheory.prob_compl_eq_one_sub hm,
      ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one (by simp), ENNReal.toReal_one]
  have hc1 : (P.toMeasure[{x | f x = 0} | {x | x i = 1}]).toReal =
      1 - (P.toMeasure[{x | f x = 1} | {x | x i = 1}]).toReal := by
    rw [hf0, MeasureTheory.prob_compl_eq_one_sub hm,
      ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one (by simp), ENNReal.toReal_one]
  rw [voterEffect_def, Fin.sum_univ_two, voterEffectTerm_def, voterEffectTerm_def,
    hne0, hne1, hc0, hc1]
  ring

end VoterEffect

end Papers.arxiv_1106_5423
