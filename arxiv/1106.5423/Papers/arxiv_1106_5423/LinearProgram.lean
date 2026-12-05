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

public import Papers.arxiv_1106_5423.Defs
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Optimization.LinearProgramming.StrongDuality
import PaperLib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FinCases

/-!
# Linear Programming Characterization and Converse to the Plurality LLN

Linear programming duality and the converse direction (`Theorem 2.6(b)`) from Joe Neeman, *A law of
large numbers for weighted plurality* (`arXiv:1106.5423v1`):

1. **Fairness / neutrality reduction (Proposition 2.7)**: under neutrality, weighted plurality
   reduces to checking `voteWeight w x b ≤ voteWeight w x a` whenever `f x = a` for a single
   fixed pair of distinct alternatives `a ≠ b`, together with `0 ≤ w i` and `∑ i, w i = 1`.
2. **Standard-form primal and exact dual LPs**: explicit matrix formulation `(lpMatrix, lpRhs,
   lpCost)`, equivalence with `IsPrimalLPVarsFeasible` and repaired `IsDualLPVarsFeasible`,
   neutral surjectivity (`IsNeutral.surjective`), and primal/dual feasibility.
3. **Primal-to-plurality and dual-to-distribution maps (Propositions 2.8 and 2.9)**: nonnegative
   primal LP objective yields `IsWeightedPlurality f`, while a strictly negative dual LP objective
   yields `P : PMF (ι → α)` supported on `{x | f x = a}` with `P(X_i = a) < P(X_i = b)` for all
   `i`.
4. **LP strong duality and repaired Theorem 2.6(b)**: unconditional strong LP duality shows every
   neutral non-weighted-plurality rule admits such a distribution `P`, with
   `voterPosEffect f P i = 0`, `voterEffect f P i ≤ 0`, `voterEffect f P i = 0` and
   `voterAbsEffect f P i = 0` whenever `P(X_i = a) ≠ 0`, and zero outcome-vote covariance.
5. **Dual LP counterexamples**: omitting `-1 ≤ ∑ q_x` makes the un-repaired dual LP
   unbounded below on neutral `antiMajority` (`Fin 3 → Fin 2`), and `-q_x / ∑ q_y ≤ 0`.

## Main declarations

- `Papers.arxiv_1106_5423.voteWeight_le_of_isNeutral`,
  `Papers.arxiv_1106_5423.isWeightedPluralityWith_iff_of_isNeutral`,
  `Papers.arxiv_1106_5423.isWeightedPlurality_iff_of_isNeutral`.
- `Papers.arxiv_1106_5423.WinnerProfile`, `Papers.arxiv_1106_5423.lpMatrix`,
  `Papers.arxiv_1106_5423.lpRhs`, `Papers.arxiv_1106_5423.lpCost`,
  `Papers.arxiv_1106_5423.isPrimalFeasible_lp_iff`,
  `Papers.arxiv_1106_5423.isDualFeasible_lp_iff`.
- `Papers.arxiv_1106_5423.isWeightedPlurality_of_primalLP_nonneg`,
  `Papers.arxiv_1106_5423.exists_dist_of_dualLP_neg`,
  `Papers.arxiv_1106_5423.lp_strong_duality`,
  `Papers.arxiv_1106_5423.exists_dist_of_isNeutral_not_isWeightedPlurality`.
- `Papers.arxiv_1106_5423.IsRawDualLPVarsFeasible`, `Papers.arxiv_1106_5423.antiMajority`,
  `Papers.arxiv_1106_5423.raw_dualLP_unbounded_below_example`,
  `Papers.arxiv_1106_5423.raw_dualLP_neg_sign_formula_nonpos`.

## Source correspondence

From `plurality.tex` (`arXiv:1106.5423v1`):
- Section 2.3, Proposition 2.7 (`plurality.tex:306-313`):
  `voteWeight_le_of_isNeutral`, `isWeightedPluralityWith_iff_of_isNeutral`,
  `isWeightedPlurality_iff_of_isNeutral`.
- Section 2.3, Primal and Dual LPs (`plurality.tex:315-359`): `lpMatrix`, `lpRhs`, `lpCost`,
  `IsPrimalLPVarsFeasible`, `IsDualLPVarsFeasible`, `isPrimalFeasible_lp_iff`,
  `isDualFeasible_lp_iff`, `exists_primalLP_feasible`, `exists_dualLP_feasible`.
- Section 2.3, Propositions 2.8 and 2.9 (`plurality.tex:332-384`):
  `isWeightedPlurality_of_primalLP_nonneg`, `exists_dist_of_dualLP_neg`.
- Section 2.3 and Section 2, Theorem 2.6(b) (`plurality.tex:206-219, 386-389`):
  `lp_strong_duality`, `exists_dist_of_isNeutral_not_isWeightedPlurality`.

## Formalization notes

1. Proposition 2.7 omits `w_i ≥ 0`, `∑ w_i = 1`, and distinct alternatives.
2. The dual LP omits `-1 ≤ ∑ q_x` coming from `t_- ≥ 0`, making it unbounded below on neutral
   non-weighted-plurality rules (`raw_dualLP_unbounded_below_example`).
3. Proposition 2.9 writes `p_x = -q_x / ∑ q_x ≤ 0` (`raw_dualLP_neg_sign_formula_nonpos`); the
   valid normalization is `p_x = q_x / ∑ q_x`.
4. Theorem 2.6(b) omits `IsNeutral f`, and `e_i(f, P) = 0` requires `P(X_i = a) ≠ 0`, whereas
   `voterPosEffect = 0`, `voterEffect ≤ 0`, and zero covariance hold unconditionally.
-/

public section

namespace Papers.arxiv_1106_5423

open scoped BigOperators Matrix ProbabilityTheory

/-! ### Neutrality Reduction for Weighted Plurality -/

section FairCharacterization

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Under neutrality, verifying `voteWeight w x b ≤ voteWeight w x a` whenever `f x = a` for a
single pair of distinct alternatives `a ≠ b` implies the inequality for all `a', b' : α`. -/
theorem voteWeight_le_of_isNeutral {f : (ι → α) → α} {w : ι → ℝ} {a b : α}
    (hf : IsNeutral f) (hab : a ≠ b)
    (h : ∀ x : ι → α, f x = a → voteWeight w x b ≤ voteWeight w x a)
    (x : ι → α) (a' b' : α) (hx : f x = a') :
    voteWeight w x b' ≤ voteWeight w x a' := by
  rcases eq_or_ne a' b' with rfl | ha'b'
  · exact le_rfl
  · let τ₁ : Equiv.Perm α := Equiv.swap a a'
    let σ : Equiv.Perm α := τ₁.trans (Equiv.swap b (τ₁ b'))
    have hτ₁a' : τ₁ a' = a := Equiv.swap_apply_right a a'
    have hτ₁ne : τ₁ b' ≠ a := by
      rw [← hτ₁a']
      exact τ₁.injective.ne ha'b'.symm
    have hσa' : σ a' = a := by
      change Equiv.swap b (τ₁ b') (τ₁ a') = a
      rw [hτ₁a']
      exact Equiv.swap_apply_of_ne_of_ne hab hτ₁ne.symm
    have hσb' : σ b' = b := by
      change Equiv.swap b (τ₁ b') (τ₁ b') = b
      exact Equiv.swap_apply_right b (τ₁ b')
    have hle := h (σ ∘ x) (by rw [hf.apply_comp, hx, hσa'])
    rwa [← hσb', ← hσa', voteWeight_comp_perm, voteWeight_comp_perm] at hle

/-- Neutral characterization for fixed weights `w` and distinct alternatives `a ≠ b`:
`IsWeightedPluralityWith w f` holds iff `w ≥ 0`, `∑ w = 1`, and `f x = a` implies
`voteWeight w x b ≤ voteWeight w x a`. -/
theorem isWeightedPluralityWith_iff_of_isNeutral {f : (ι → α) → α} {w : ι → ℝ} {a b : α}
    (hf : IsNeutral f) (hab : a ≠ b) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    IsWeightedPluralityWith w f ↔
      ∀ x : ι → α, f x = a → voteWeight w x b ≤ voteWeight w x a := by
  rw [isWeightedPluralityWith_iff]
  exact ⟨fun h x hx ↦ h.2.2 x a b hx,
    fun h ↦ ⟨hw0, hw1, fun x a' b' hx ↦ voteWeight_le_of_isNeutral hf hab h x a' b' hx⟩⟩

/-- Existential neutral characterization: for a neutral rule `f` and distinct `a ≠ b`, `f` is
a weighted plurality iff there exist weights `w ≥ 0` summing to `1` with
`voteWeight w x b ≤ voteWeight w x a` whenever `f x = a`. -/
theorem isWeightedPlurality_iff_of_isNeutral {f : (ι → α) → α} {a b : α}
    (hf : IsNeutral f) (hab : a ≠ b) :
    IsWeightedPlurality f ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        ∀ x : ι → α, f x = a → voteWeight w x b ≤ voteWeight w x a := by
  rw [isWeightedPlurality_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.nonneg, hw.sum_eq_one,
      (isWeightedPluralityWith_iff_of_isNeutral hf hab hw.nonneg hw.sum_eq_one).mp hw⟩,
    fun ⟨w, hw0, hw1, h⟩ ↦ ⟨w, (isWeightedPluralityWith_iff_of_isNeutral hf hab hw0 hw1).mpr h⟩⟩

end FairCharacterization

/-! ### Standard-Form Primal and Repaired Dual Linear Programs -/

section LinearProgramFormulation

/-- Profiles `x : ι → α` on which `f` outputs `a`. -/
@[expose] def WinnerProfile {ι α : Type*} (f : (ι → α) → α) (a : α) : Type _ :=
  {x : ι → α // f x = a}

lemma winnerProfile_def {ι α : Type*} (f : (ι → α) → α) (a : α) :
    WinnerProfile f a = {x : ι → α // f x = a} := by rfl

/-- Finite type instance for `WinnerProfile f a` without requiring `DecidableEq ι`. -/
noncomputable scoped instance instFintypeWinnerProfile {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (f : (ι → α) → α) (a : α) : Fintype (WinnerProfile f a) := by
  classical
  exact Subtype.fintype fun x : ι → α ↦ f x = a

/-- Row index type of the standard-form LP: the normalization row `inl ()` and one row `inr x`
per profile `x` with `f x = a`. -/
abbrev RowIdx (ι α : Type*) (f : (ι → α) → α) (a : α) : Type _ :=
  Unit ⊕ WinnerProfile f a

/-- Column index type of the standard-form LP: `inl true` (`t_+`), `inl false` (`t_-`),
`inr (inl i)` (`w_i`), and `inr (inr x)` (`g_x`). -/
abbrev ColIdx (ι α : Type*) (f : (ι → α) → α) (a : α) : Type _ :=
  Bool ⊕ ι ⊕ WinnerProfile f a

/-- Constraint matrix of the standard-form LP checking whether a neutral function `f` is a
weighted plurality, relative to fixed alternatives `a, b : α`. -/
noncomputable def lpMatrix {ι α : Type*} [DecidableEq α]
    (f : (ι → α) → α) (a b : α) : Matrix (RowIdx ι α f a) (ColIdx ι α f a) ℝ :=
  let _ := Classical.decEq (WinnerProfile f a)
  Matrix.of fun r c ↦ match r, c with
    | .inl (), .inl _ => 0
    | .inl (), .inr (.inl _) => 1
    | .inl (), .inr (.inr _) => 0
    | .inr _, .inl true => -1
    | .inr _, .inl false => 1
    | .inr x, .inr (.inl i) =>
        (if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)
    | .inr x, .inr (.inr x') => if x = x' then (-1 : ℝ) else 0

lemma lpMatrix_def {ι α : Type*} [DecidableEq α] (f : (ι → α) → α) (a b : α) :
    lpMatrix f a b =
      let _ := Classical.decEq (WinnerProfile f a)
      Matrix.of fun r c ↦ match r, c with
        | .inl (), .inl _ => 0
        | .inl (), .inr (.inl _) => 1
        | .inl (), .inr (.inr _) => 0
        | .inr _, .inl true => -1
        | .inr _, .inl false => 1
        | .inr x, .inr (.inl i) =>
            (if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)
        | .inr x, .inr (.inr x') => if x = x' then (-1 : ℝ) else 0 := by rfl

@[simp, grind =] lemma lpMatrix_inl_inl {ι α : Type*} [DecidableEq α] (f : (ι → α) → α)
    (a b : α) (u : Unit) (c : Bool) : lpMatrix f a b (.inl u) (.inl c) = 0 := by cases u; rfl
@[simp, grind =] lemma lpMatrix_inl_inr_inl {ι α : Type*} [DecidableEq α] (f : (ι → α) → α)
    (a b : α) (u : Unit) (i : ι) : lpMatrix f a b (.inl u) (.inr (.inl i)) = 1 := by
  cases u; rfl
@[simp, grind =] lemma lpMatrix_inl_inr_inr {ι α : Type*} [DecidableEq α] (f : (ι → α) → α)
    (a b : α) (u : Unit) (x : WinnerProfile f a) :
    lpMatrix f a b (.inl u) (.inr (.inr x)) = 0 := by cases u; rfl
@[simp, grind =] lemma lpMatrix_inr_inl_true {ι α : Type*} [DecidableEq α] (f : (ι → α) → α)
    (a b : α) (x : WinnerProfile f a) : lpMatrix f a b (.inr x) (.inl true) = -1 := by rfl
@[simp, grind =] lemma lpMatrix_inr_inl_false {ι α : Type*} [DecidableEq α] (f : (ι → α) → α)
    (a b : α) (x : WinnerProfile f a) : lpMatrix f a b (.inr x) (.inl false) = 1 := by rfl
@[simp, grind =] lemma lpMatrix_inr_inr_inl {ι α : Type*} [DecidableEq α] (f : (ι → α) → α)
    (a b : α) (x : WinnerProfile f a) (i : ι) :
    lpMatrix f a b (.inr x) (.inr (.inl i)) =
      (if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0) := by rfl
@[simp, grind =] lemma lpMatrix_inr_inr_inr {ι α : Type*} [DecidableEq α] (f : (ι → α) → α)
    (a b : α) (x x' : WinnerProfile f a) :
    lpMatrix f a b (.inr x) (.inr (.inr x')) =
      @ite ℝ (x = x') (Classical.propDecidable (x = x')) (-1) 0 := by
  simp only [lpMatrix, Matrix.of_apply]

/-- Right-hand side vector of the standard-form LP: `1` on row `inl ()` and `0` on `inr x`. -/
def lpRhs {ι α : Type*} (f : (ι → α) → α) (a : α) : RowIdx ι α f a → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

lemma lpRhs_def {ι α : Type*} (f : (ι → α) → α) (a : α) :
    lpRhs f a = Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ : WinnerProfile f a ↦ 0) := by rfl

@[simp, grind =] lemma lpRhs_inl {ι α : Type*} (f : (ι → α) → α) (a : α) (u : Unit) :
    lpRhs f a (.inl u) = 1 := by rfl
@[simp, grind =] lemma lpRhs_inr {ι α : Type*} (f : (ι → α) → α) (a : α)
    (x : WinnerProfile f a) : lpRhs f a (.inr x) = 0 := by rfl

/-- Objective cost vector of the standard-form LP minimizing `t_- - t_+ = -(t_+ - t_-)`. -/
def lpCost {ι α : Type*} (f : (ι → α) → α) (a : α) : ColIdx ι α f a → ℝ :=
  Sum.elim (fun b ↦ if b then (-1 : ℝ) else 1) (fun _ ↦ 0)

lemma lpCost_def {ι α : Type*} (f : (ι → α) → α) (a : α) :
    lpCost f a = Sum.elim (fun b : Bool ↦ if b then (-1 : ℝ) else 1)
      (fun _ : ι ⊕ WinnerProfile f a ↦ 0) := by rfl

@[simp, grind =] lemma lpCost_inl_true {ι α : Type*} (f : (ι → α) → α) (a : α) :
    lpCost f a (.inl true) = -1 := by rfl
@[simp, grind =] lemma lpCost_inl_false {ι α : Type*} (f : (ι → α) → α) (a : α) :
    lpCost f a (.inl false) = 1 := by rfl
@[simp, grind =] lemma lpCost_inr {ι α : Type*} (f : (ι → α) → α) (a : α)
    (k : ι ⊕ WinnerProfile f a) : lpCost f a (.inr k) = 0 := by rfl

/-- Primal objective value `lpCost f a ⬝ᵥ y` equals `-(t_+ - t_-) = t_- - t_+`. -/
lemma lpCost_dotProduct {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : (ι → α) → α) (a : α) (y : ColIdx ι α f a → ℝ) :
    lpCost f a ⬝ᵥ y = y (.inl false) - y (.inl true) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, lpCost_inl_true,
    lpCost_inl_false, lpCost_inr, zero_mul, Finset.sum_const_zero, add_zero]
  ring

/-- Dual objective value `lpRhs f a ⬝ᵥ z` equals `z (.inl ())`. -/
lemma lpRhs_dotProduct {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : (ι → α) → α) (a : α) (z : RowIdx ι α f a → ℝ) :
    lpRhs f a ⬝ᵥ z = z (.inl ()) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Explicit variable primal feasibility predicate for the plurality LP `(f, a, b)`. -/
def IsPrimalLPVarsFeasible {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : (ι → α) → α) (a b : α) (tPos tNeg : ℝ) (w : ι → ℝ)
    (g : WinnerProfile f a → ℝ) : Prop :=
  0 ≤ tPos ∧ 0 ≤ tNeg ∧ (∀ i, 0 ≤ w i) ∧ (∀ x, 0 ≤ g x) ∧ (∑ i, w i = 1) ∧
    ∀ x : WinnerProfile f a, voteWeight w x.1 a - voteWeight w x.1 b - g x - (tPos - tNeg) = 0

lemma isPrimalLPVarsFeasible_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : (ι → α) → α) (a b : α) (tPos tNeg : ℝ) (w : ι → ℝ) (g : WinnerProfile f a → ℝ) :
    IsPrimalLPVarsFeasible f a b tPos tNeg w g = (0 ≤ tPos ∧ 0 ≤ tNeg ∧ (∀ i, 0 ≤ w i) ∧
      (∀ x, 0 ≤ g x) ∧ (∑ i, w i = 1) ∧ ∀ x : WinnerProfile f a,
        voteWeight w x.1 a - voteWeight w x.1 b - g x - (tPos - tNeg) = 0) := by rfl

lemma isPrimalLPVarsFeasible_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {f : (ι → α) → α} {a b : α} {tPos tNeg : ℝ} {w : ι → ℝ} {g : WinnerProfile f a → ℝ} :
    IsPrimalLPVarsFeasible f a b tPos tNeg w g ↔ 0 ≤ tPos ∧ 0 ≤ tNeg ∧ (∀ i, 0 ≤ w i) ∧
      (∀ x, 0 ≤ g x) ∧ (∑ i, w i = 1) ∧ ∀ x : WinnerProfile f a,
        voteWeight w x.1 a - voteWeight w x.1 b - g x - (tPos - tNeg) = 0 := by rfl

/-- Exact dual variable feasibility predicate for the plurality LP `(f, a, b)`, requiring the
normalization equality `∑ x, q x = -1`. -/
def IsDualLPVarsFeasible {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : (ι → α) → α) (a b : α) (aVal : ℝ) (q : WinnerProfile f a → ℝ) : Prop :=
  (∑ x : WinnerProfile f a, q x = -1) ∧
    (∀ i : ι, 0 ≤ ∑ x : WinnerProfile f a,
      ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x + aVal) ∧
    (∀ x : WinnerProfile f a, q x ≤ 0)

lemma isDualLPVarsFeasible_def {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : (ι → α) → α) (a b : α) (aVal : ℝ) (q : WinnerProfile f a → ℝ) :
    IsDualLPVarsFeasible f a b aVal q = ((∑ x : WinnerProfile f a, q x = -1) ∧
      (∀ i : ι, 0 ≤ ∑ x : WinnerProfile f a,
        ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x + aVal) ∧
      (∀ x : WinnerProfile f a, q x ≤ 0)) := by rfl

lemma isDualLPVarsFeasible_iff {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {f : (ι → α) → α} {a b : α} {aVal : ℝ} {q : WinnerProfile f a → ℝ} :
    IsDualLPVarsFeasible f a b aVal q ↔ (∑ x : WinnerProfile f a, q x = -1) ∧
      (∀ i : ι, 0 ≤ ∑ x : WinnerProfile f a,
        ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x + aVal) ∧
      (∀ x : WinnerProfile f a, q x ≤ 0) := by rfl

private lemma sum_indicator_sub_mul_eq_voteWeight {ι α : Type*} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (x : ι → α) (a b : α) :
    ∑ i : ι, ((if x i = a then (1 : ℝ) else 0) - (if x i = b then (1 : ℝ) else 0)) * w i =
      voteWeight w x a - voteWeight w x b := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    voteWeight_apply]

/-- Standard-form primal feasibility for `(lpMatrix f a b, lpRhs f a)` is equivalent to
`IsPrimalLPVarsFeasible`. -/
theorem isPrimalFeasible_lp_iff {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {f : (ι → α) → α} {a b : α} (y : ColIdx ι α f a → ℝ) :
    LinearProgramming.IsPrimalFeasible (lpMatrix f a b) (lpRhs f a) y ↔
      IsPrimalLPVarsFeasible f a b (y (.inl true)) (y (.inl false))
        (fun i ↦ y (.inr (.inl i))) (fun x ↦ y (.inr (.inr x))) := by
  classical
  rw [LinearProgramming.isPrimalFeasible_iff, isPrimalLPVarsFeasible_iff]
  have hrow_inl : ((lpMatrix f a b *ᵥ y) (.inl ()) = lpRhs f a (.inl ())) ↔
      ∑ i : ι, y (.inr (.inl i)) = 1 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hrow_inr : (∀ x : WinnerProfile f a, (lpMatrix f a b *ᵥ y) (.inr x) = lpRhs f a (.inr x)) ↔
      ∀ x : WinnerProfile f a, voteWeight (fun i ↦ y (.inr (.inl i))) x.1 a -
        voteWeight (fun i ↦ y (.inr (.inl i))) x.1 b - y (.inr (.inr x)) -
        (y (.inl true) - y (.inl false)) = 0 := by
    refine forall_congr' fun x ↦ ?_
    have hmul : (lpMatrix f a b *ᵥ y) (.inr x) =
        voteWeight (fun i ↦ y (.inr (.inl i))) x.1 a -
          voteWeight (fun i ↦ y (.inr (.inl i))) x.1 b - y (.inr (.inr x)) -
          (y (.inl true) - y (.inl false)) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool,
        lpMatrix_inr_inl_true, lpMatrix_inr_inl_false, lpMatrix_inr_inr_inl,
        lpMatrix_inr_inr_inr, ite_mul, neg_mul, one_mul, zero_mul]
      have hite : ∑ x' : WinnerProfile f a,
          (@ite ℝ (x = x') (Classical.propDecidable (x = x')) (-y (.inr (.inr x'))) 0) =
          -y (.inr (.inr x)) := by rw [Finset.sum_ite_eq]; simp
      rw [hite, sum_indicator_sub_mul_eq_voteWeight]; ring
    rw [hmul, lpRhs_inr]
  refine ⟨fun ⟨hAx, hy0⟩ ↦ ⟨hy0 (.inl true), hy0 (.inl false), fun i ↦ hy0 (.inr (.inl i)),
      fun x ↦ hy0 (.inr (.inr x)), hrow_inl.mp (congrFun hAx (.inl ())),
      hrow_inr.mp fun x ↦ congrFun hAx (.inr x)⟩,
    fun ⟨htp, htn, hw0, hg0, hsum, hdiff⟩ ↦ ⟨funext ?_, ?_⟩⟩
  · rintro (_ | x); exacts [hrow_inl.mpr hsum, hrow_inr.mpr hdiff x]
  · rintro ((_ | _) | i | x); exacts [htn, htp, hw0 i, hg0 x]

/-- Standard-form dual feasibility for `(lpMatrix f a b, lpCost f a)` is equivalent to
`IsDualLPVarsFeasible` under `aVal = -z (.inl ())`, `q x = -z (.inr x)`. -/
theorem isDualFeasible_lp_iff {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {f : (ι → α) → α} {a b : α} (z : RowIdx ι α f a → ℝ) :
    LinearProgramming.IsDualFeasible (lpMatrix f a b) (lpCost f a) z ↔
      IsDualLPVarsFeasible f a b (-z (.inl ())) (fun x ↦ -z (.inr x)) := by
  classical
  rw [LinearProgramming.isDualFeasible_iff, isDualLPVarsFeasible_iff]
  have htrue : (((lpMatrix f a b)ᵀ *ᵥ z) (.inl true) ≤ lpCost f a (.inl true)) ↔
      ∑ x : WinnerProfile f a, (-z (.inr x)) ≤ -1 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  have hfalse : (((lpMatrix f a b)ᵀ *ᵥ z) (.inl false) ≤ lpCost f a (.inl false)) ↔
      -1 ≤ ∑ x : WinnerProfile f a, (-z (.inr x)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, lpMatrix_inl_inl, lpMatrix_inr_inl_false, zero_mul, one_mul, zero_add,
      lpCost_inl_false, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  have hi : (∀ i : ι, ((lpMatrix f a b)ᵀ *ᵥ z) (.inr (.inl i)) ≤ lpCost f a (.inr (.inl i))) ↔
      ∀ i : ι, 0 ≤ ∑ x : WinnerProfile f a, ((if x.1 i = a then (1 : ℝ) else 0) -
        (if x.1 i = b then (1 : ℝ) else 0)) * (-z (.inr x)) + (-z (.inl ())) := by
    refine forall_congr' fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, lpMatrix_inl_inr_inl, lpMatrix_inr_inr_inl, one_mul, lpCost_inr,
      mul_neg, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  have hx : (∀ x : WinnerProfile f a,
      ((lpMatrix f a b)ᵀ *ᵥ z) (.inr (.inr x)) ≤ lpCost f a (.inr (.inr x))) ↔
      ∀ x : WinnerProfile f a, -z (.inr x) ≤ 0 := by
    refine forall_congr' fun x ↦ ?_
    have hmul : ((lpMatrix f a b)ᵀ *ᵥ z) (.inr (.inr x)) = -z (.inr x) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, lpMatrix_inl_inr_inr, lpMatrix_inr_inr_inr, zero_mul, zero_add]
      rw [Finset.sum_eq_single x (fun x' _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ x) h)]
      simp
    rw [hmul, lpCost_inr]
  refine ⟨fun hz ↦ ⟨le_antisymm (htrue.mp (hz (.inl true))) (hfalse.mp (hz (.inl false))),
      hi.mp fun i ↦ hz (.inr (.inl i)), hx.mp fun x ↦ hz (.inr (.inr x))⟩, ?_⟩
  rintro ⟨hsum, hci, hq0⟩ ((_ | _) | i | x)
  exacts [hfalse.mpr hsum.ge, htrue.mpr hsum.le, hi.mpr hci i, hx.mpr hq0 x]

/-- Every neutral voting rule `(ι → α) → α` is surjective. -/
theorem IsNeutral.surjective {ι α : Type*} {f : (ι → α) → α} (hf : IsNeutral f) :
    Function.Surjective f := by
  classical
  intro a
  let x₀ : ι → α := fun _ ↦ a
  let σ : Equiv.Perm α := Equiv.swap (f x₀) a
  refine ⟨σ ∘ x₀, ?_⟩
  rw [hf.apply_comp, Equiv.swap_apply_left]

/-- For a neutral rule `f` and any alternative `a`, `WinnerProfile f a` is nonempty. -/
theorem nonempty_winnerProfile_of_isNeutral {ι α : Type*} {f : (ι → α) → α}
    (hf : IsNeutral f) (a : α) : Nonempty (WinnerProfile f a) := by
  obtain ⟨x, hx⟩ := hf.surjective a
  exact ⟨⟨x, hx⟩⟩

/-- Existence of an explicit variable primal feasible point when `ι` is nonempty. -/
theorem exists_primalLPVars_feasible {ι α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
    (f : (ι → α) → α) (a b : α) :
    ∃ (tPos tNeg : ℝ) (w : ι → ℝ) (g : WinnerProfile f a → ℝ),
      IsPrimalLPVarsFeasible f a b tPos tNeg w g := by
  let w : ι → ℝ := fun _ ↦ (1 : ℝ) / Fintype.card ι
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw0 : ∀ i, 0 ≤ w i := fun _ ↦ by positivity
  have hw1 : ∑ i : ι, w i = 1 := by simp [w, hn]
  let g : WinnerProfile f a → ℝ := fun x ↦ voteWeight w x.1 a - voteWeight w x.1 b + 1
  refine ⟨0, 1, w, g, le_rfl, zero_le_one, hw0, fun x ↦ ?_, hw1, fun x ↦ ?_⟩
  · have hwa : 0 ≤ voteWeight w x.1 a := voteWeight_nonneg hw0 x.1 a
    have hwb : voteWeight w x.1 b ≤ 1 := by
      rw [← hw1, voteWeight_apply]
      exact Finset.sum_le_univ_sum_of_nonneg hw0
    linarith
  · simp [g]

/-- Existence of a standard-form primal feasible vector when `ι` is nonempty. -/
theorem exists_primalLP_feasible {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
    (f : (ι → α) → α) (a b : α) :
    ∃ y : ColIdx ι α f a → ℝ,
      LinearProgramming.IsPrimalFeasible (lpMatrix f a b) (lpRhs f a) y := by
  obtain ⟨tPos, tNeg, w, g, h⟩ := exists_primalLPVars_feasible f a b
  let y : ColIdx ι α f a → ℝ := Sum.elim (fun c ↦ if c then tPos else tNeg) (Sum.elim w g)
  exact ⟨y, (isPrimalFeasible_lp_iff y).mpr (by simpa [y] using h)⟩

/-- Existence of a dual variable feasible point whenever `WinnerProfile f a` is nonempty. -/
theorem exists_dualLPVars_feasible {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {f : (ι → α) → α} {a b : α} (hne : Nonempty (WinnerProfile f a)) :
    ∃ (aVal : ℝ) (q : WinnerProfile f a → ℝ), IsDualLPVarsFeasible f a b aVal q := by
  classical
  obtain ⟨x₀⟩ := hne
  let q : WinnerProfile f a → ℝ := fun x ↦ if x = x₀ then -1 else 0
  refine ⟨1, q, by simp [q], fun i ↦ ?_, fun x ↦ by dsimp only [q]; split_ifs <;> linarith⟩
  have hsum : ∑ x : WinnerProfile f a,
      ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x =
      -((if x₀.1 i = a then (1 : ℝ) else 0) - (if x₀.1 i = b then (1 : ℝ) else 0)) := by
    rw [Finset.sum_eq_single x₀ (fun x _ hne ↦ by simp [q, hne])
      (fun h ↦ absurd (Finset.mem_univ x₀) h)]
    simp [q]
  rw [hsum]
  split_ifs <;> linarith

/-- Existence of a standard-form dual feasible vector whenever `WinnerProfile f a` is nonempty. -/
theorem exists_dualLP_feasible {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {f : (ι → α) → α} {a b : α} (hne : Nonempty (WinnerProfile f a)) :
    ∃ z : RowIdx ι α f a → ℝ,
      LinearProgramming.IsDualFeasible (lpMatrix f a b) (lpCost f a) z := by
  obtain ⟨aVal, q, h⟩ := exists_dualLPVars_feasible (f := f) (a := a) (b := b) hne
  let z : RowIdx ι α f a → ℝ := Sum.elim (fun _ ↦ -aVal) (fun x ↦ -q x)
  exact ⟨z, (isDualFeasible_lp_iff z).mpr (by simpa [z] using h)⟩

/-- Existence of a standard-form dual feasible vector for any neutral rule `f`. -/
theorem exists_dualLP_feasible_of_isNeutral {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {f : (ι → α) → α} (hf : IsNeutral f) (a b : α) :
    ∃ z : RowIdx ι α f a → ℝ,
      LinearProgramming.IsDualFeasible (lpMatrix f a b) (lpCost f a) z :=
  exists_dualLP_feasible (nonempty_winnerProfile_of_isNeutral hf a)

end LinearProgramFormulation

/-! ### Primal Nonnegativity Implies Weighted Plurality -/

section PrimalToWeightedPlurality

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- If `f` is neutral, `a ≠ b`, and `(tPos, tNeg, w, g)` is primal feasible with `0 ≤ tPos - tNeg`,
then `f` is a weighted plurality function. -/
theorem isWeightedPlurality_of_primalLPVars_nonneg {f : (ι → α) → α} {a b : α}
    (hf : IsNeutral f) (hab : a ≠ b) {tPos tNeg : ℝ} {w : ι → ℝ} {g : WinnerProfile f a → ℝ}
    (hfeas : IsPrimalLPVarsFeasible f a b tPos tNeg w g) (ht : 0 ≤ tPos - tNeg) :
    IsWeightedPlurality f := by
  obtain ⟨_, _, hw0, hg0, hw1, hdiff⟩ := (isPrimalLPVarsFeasible_iff).mp hfeas
  refine (isWeightedPlurality_iff_of_isNeutral hf hab).mpr ⟨w, hw0, hw1, fun x hx ↦ ?_⟩
  linarith [hdiff ⟨x, hx⟩, hg0 ⟨x, hx⟩]

/-- If `f` is neutral, `a ≠ b`, and `y` is primal feasible for `(lpMatrix f a b, lpRhs f a)`
with `lpCost f a ⬝ᵥ y ≤ 0`, then `f` is a weighted plurality function. -/
theorem isWeightedPlurality_of_primalLP_nonneg [Fintype α] {f : (ι → α) → α} {a b : α}
    (hf : IsNeutral f) (hab : a ≠ b) {y : ColIdx ι α f a → ℝ}
    (hy : LinearProgramming.IsPrimalFeasible (lpMatrix f a b) (lpRhs f a) y)
    (hcost : lpCost f a ⬝ᵥ y ≤ 0) :
    IsWeightedPlurality f := by
  rw [lpCost_dotProduct] at hcost
  exact isWeightedPlurality_of_primalLPVars_nonneg hf hab ((isPrimalFeasible_lp_iff y).mp hy)
    (by linarith)

end PrimalToWeightedPlurality

/-! ### Negative Dual Objective Yields Bias Distribution -/

section DualToDistribution

private lemma sum_winnerProfile_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (f : (ι → α) → α) (a : α) (h : WinnerProfile f a → ℝ) :
    ∑ x : WinnerProfile f a, h x =
      ∑ x ∈ Finset.univ.filter (fun x : ι → α ↦ f x = a),
        if hx : f x = a then h ⟨x, hx⟩ else 0 := by
  refine Finset.sum_nbij (fun x ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x _ y _ hxy ↦ Subtype.ext hxy)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ ?_)
  simp only [x.2, ↓reduceDIte]
  exact congrArg h (Subtype.eta x x.2).symm

private lemma sum_ite_winnerProfile_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (f : (ι → α) → α) (a : α) (h : WinnerProfile f a → ℝ) :
    ∑ x : WinnerProfile f a, h x =
      ∑ x : ι → α, if hx : f x = a then h ⟨x, hx⟩ else 0 := by
  rw [sum_winnerProfile_eq, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- Given dual variables `(aVal, q)` satisfying `∑ q_x ≤ -1`, `q_x ≤ 0`, the dual constraint with
`aVal`, and `aVal < 0`, normalizing via `p x = q x / ∑ y, q y` defines a probability distribution
`P : PMF (ι → α)` supported on `{x | f x = a}` such that `(P.toMeasure {x | x i = a}).toReal <
(P.toMeasure {x | x i = b}).toReal` for every `i`. -/
theorem exists_dist_of_dualLP_neg {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : (ι → α) → α} {a b : α} {aVal : ℝ} {q : WinnerProfile f a → ℝ}
    (hqsum : ∑ x : WinnerProfile f a, q x ≤ -1)
    (hqi : ∀ i : ι,
      0 ≤ ∑ x : WinnerProfile f a,
        ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x +
          aVal)
    (hqle : ∀ x : WinnerProfile f a, q x ≤ 0)
    (ha : aVal < 0) :
    ∃ P : PMF (ι → α),
      (∀ x, P x ≠ 0 → f x = a) ∧
        P.toMeasure {x | f x = a} = 1 ∧
        ∀ i : ι, (P.toMeasure {x | x i = a}).toReal < (P.toMeasure {x | x i = b}).toReal := by
  classical
  let S : ℝ := ∑ x : WinnerProfile f a, q x
  have hS_neg : S < 0 := lt_of_le_of_lt hqsum (by norm_num)
  have hS_ne : S ≠ 0 := hS_neg.ne
  let p : (ι → α) → ℝ := fun x ↦ if hx : f x = a then q ⟨x, hx⟩ / S else 0
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp only [p]
      split_ifs with hx
      · exact div_nonneg_of_nonpos (hqle ⟨x, hx⟩) hS_neg.le
      · exact le_rfl
    · rw [← sum_ite_winnerProfile_eq f a (fun x ↦ q x / S), ← Finset.sum_div]
      exact div_self hS_ne
  let P : PMF (ι → α) := hp.toPMF
  refine ⟨P, ?_, ?_, fun i ↦ ?_⟩
  · intro x hx
    by_contra hfx
    exact hx (by rw [hp.toPMF_apply x]; simp [p, hfx])
  · rw [PMF.toMeasure_apply_fintype]
    have hsum_eq : ∑ x : ι → α, ({x : ι → α | f x = a}).indicator P x = ∑ x : ι → α, P x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : f x = a
      · simp [Set.indicator_of_mem, hx]
      · simp only [Set.indicator_of_notMem, Set.mem_ofPred_eq, hx, not_false_eq_true]
        rw [hp.toPMF_apply x]; simp [p, hx]
    rw [hsum_eq]; exact hp.sum_ofReal
  · have hmeas_eq : ∀ c : α, (P.toMeasure {x | x i = c}).toReal =
        (∑ x : WinnerProfile f a, (if x.1 i = c then (1 : ℝ) else 0) * q x) / S := fun c ↦ by
      rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ ↦ by
        by_cases hx : x i = c <;> simp [Set.indicator, hx, P.apply_ne_top x])]
      have hsub : ∑ x : ι → α, (({x : ι → α | x i = c}).indicator P x).toReal =
          ∑ x : ι → α, if x i = c then p x else 0 := Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : x i = c
        · simp only [hx, ↓reduceIte, Set.indicator_of_mem (show x ∈ {x : ι → α | x i = c} from hx)]
          exact hp.toReal_toPMF_apply x
        · simp [Set.indicator_of_notMem, hx]
      have hsum_q : (∑ x : ι → α, if x i = c then p x else 0) =
          (∑ x : WinnerProfile f a, (if x.1 i = c then (1 : ℝ) else 0) * q x) / S := by
        rw [Finset.sum_div, sum_ite_winnerProfile_eq f a]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [p]
        by_cases hx : f x = a <;> by_cases hxi : x i = c <;> simp [hx, hxi]
      rw [hsub, hsum_q]
    rw [hmeas_eq a, hmeas_eq b, ← sub_pos]
    have hdiff : (∑ x : WinnerProfile f a, (if x.1 i = b then (1 : ℝ) else 0) * q x) / S -
        (∑ x : WinnerProfile f a, (if x.1 i = a then (1 : ℝ) else 0) * q x) / S =
        (∑ x : WinnerProfile f a,
          ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x) /
          (-S) := by simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    exact div_pos (by linarith [hqi i]) (neg_pos.mpr hS_neg)

/-- Any dual feasible vector `z` with `0 < lpRhs f a ⬝ᵥ z` yields a probability distribution
`P : PMF (ι → α)` supported on `{x | f x = a}` with `P(X_i = a) < P(X_i = b)` for all `i`. -/
theorem exists_dist_of_isDualFeasible_pos {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : (ι → α) → α} {a b : α} {z : RowIdx ι α f a → ℝ}
    (hz : LinearProgramming.IsDualFeasible (lpMatrix f a b) (lpCost f a) z)
    (hpos : 0 < lpRhs f a ⬝ᵥ z) :
    ∃ P : PMF (ι → α),
      (∀ x, P x ≠ 0 → f x = a) ∧
        P.toMeasure {x | f x = a} = 1 ∧
        ∀ i : ι, (P.toMeasure {x | x i = a}).toReal < (P.toMeasure {x | x i = b}).toReal := by
  obtain ⟨hsum, hci, hq0⟩ := (isDualFeasible_lp_iff z).mp hz
  rw [lpRhs_dotProduct] at hpos
  exact exists_dist_of_dualLP_neg hsum.le hci hq0 (neg_lt_zero.mpr hpos)

end DualToDistribution

/-! ### Strong LP Duality and Converse Theorem -/

section StrongDualityAndConverse

/-- Unconditional LP strong duality for the plurality linear program `(lpMatrix, lpRhs, lpCost)`
when `ι` is nonempty and `f` is neutral. -/
theorem lp_strong_duality {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
    {f : (ι → α) → α} (hf : IsNeutral f) (a b : α) :
    ∃ (y : ColIdx ι α f a → ℝ) (z : RowIdx ι α f a → ℝ),
      LinearProgramming.IsPrimalOptimal (lpMatrix f a b) (lpRhs f a) (lpCost f a) y ∧
        LinearProgramming.IsDualOptimal (lpMatrix f a b) (lpRhs f a) (lpCost f a) z ∧
        lpCost f a ⬝ᵥ y = lpRhs f a ⬝ᵥ z :=
  LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    (exists_primalLP_feasible f a b) (exists_dualLP_feasible_of_isNeutral hf a b)

private lemma toMeasure_eq_zero_of_support_subset {ι α : Type*} [Finite ι] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {f : (ι → α) → α} {a : α}
    {P : PMF (ι → α)} (hP : ∀ x, P x ≠ 0 → f x = a) {s : Set (ι → α)}
    (hs : ∀ x ∈ s, f x ≠ a) : P.toMeasure s = 0 := by
  have : Fintype (ι → α) := Fintype.ofFinite _
  rw [PMF.toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hxs : x ∈ s
  · have hPx : P x = 0 := by_contra fun hne ↦ hs x hxs (hP x hne)
    simp [hxs, hPx]
  · simp [hxs]

private lemma toMeasure_inter_winner_eq {ι α : Type*} [Finite ι] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {f : (ι → α) → α} {a : α}
    {P : PMF (ι → α)} (hP : ∀ x, P x ≠ 0 → f x = a) (s : Set (ι → α)) :
    P.toMeasure (s ∩ {x | f x = a}) = P.toMeasure s := by
  have : Fintype (ι → α) := Fintype.ofFinite _
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxs : x ∈ s
  · by_cases hfa : f x = a
    · simp [hxs, hfa]
    · have hPx : P x = 0 := by_contra fun hne ↦ hfa (hP x hne)
      simp [hxs, hfa, hPx]
  · simp [hxs]

private lemma voterEffect_properties_of_support_winner {ι α : Type*} [Finite ι] [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : (ι → α) → α} {a b : α} (hab : a ≠ b) {P : PMF (ι → α)}
    (hP : ∀ x, P x ≠ 0 → f x = a)
    (hbias : ∀ i : ι, (P.toMeasure {x | x i = a}).toReal < (P.toMeasure {x | x i = b}).toReal)
    (i : ι) :
    voterPosEffect f P i = 0 ∧ voterEffect f P i ≤ 0 ∧
      (P.toMeasure {x | x i = a} ≠ 0 → voterEffect f P i = 0 ∧ voterAbsEffect f P i = 0) ∧
      ∀ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] = 0 := by
  classical
  have : Fintype (ι → α) := Fintype.ofFinite _
  have hm_eq : ∀ c : α, MeasurableSet {x : ι → α | x i = c} :=
    fun c ↦ (Set.toFinite _).measurableSet
  have hm_ne : MeasurableSet {x : ι → α | x i ≠ a} := (Set.toFinite _).measurableSet
  have hne_ne : P.toMeasure {x | x i ≠ a} ≠ 0 := fun h0 ↦ by
    have h0b : P.toMeasure {x | x i = b} = 0 := MeasureTheory.measure_mono_null
      (show {x : ι → α | x i = b} ⊆ {x | x i ≠ a} from fun _ hx hxa ↦ hab (hxa ▸ hx)) h0
    have hpos := lt_of_le_of_lt ENNReal.toReal_nonneg (hbias i)
    simp [h0b] at hpos
  have hcond_eq : ∀ {s : Set (ι → α)}, MeasurableSet s → P.toMeasure s ≠ 0 →
      P.toMeasure[{x | f x = a} | s] = 1 := fun hms hs0 ↦ by
    rw [ProbabilityTheory.cond_apply hms, toMeasure_inter_winner_eq hP _]
    exact ENNReal.inv_mul_cancel hs0 (MeasureTheory.measure_ne_top P.toMeasure _)
  have hterm_ne : ∀ {j : α}, j ≠ a → voterEffectTerm f P i j = 0 := fun {j} hj ↦ by
    have hmj : MeasurableSet {x : ι → α | x i ≠ j} := (Set.toFinite _).measurableSet
    have h1 : P.toMeasure ({x | x i = j} ∩ {x | f x = j}) = 0 :=
      toMeasure_eq_zero_of_support_subset hP fun x hx hfa ↦ hj (hx.2 ▸ hfa)
    have h2 : P.toMeasure ({x | x i ≠ j} ∩ {x | f x = j}) = 0 :=
      toMeasure_eq_zero_of_support_subset hP fun x hx hfa ↦ hj (hx.2 ▸ hfa)
    rw [voterEffectTerm_def, ProbabilityTheory.cond_apply (hm_eq j),
      ProbabilityTheory.cond_apply hmj, h1, h2, mul_zero, mul_zero, ENNReal.toReal_zero, sub_self]
  have hterm_a_ne : (P.toMeasure[{x | f x = a} | {x | x i ≠ a}]).toReal = 1 := by
    rw [hcond_eq hm_ne hne_ne, ENNReal.toReal_one]
  have hterm_a_le : voterEffectTerm f P i a ≤ 0 := by
    rw [voterEffectTerm_def, hterm_a_ne]
    by_cases h0 : P.toMeasure {x | x i = a} = 0
    · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]; norm_num
    · rw [hcond_eq (hm_eq a) h0, ENNReal.toReal_one]; norm_num
  have hposEffect : voterPosEffect f P i = 0 := by
    rw [voterPosEffect_def]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rcases eq_or_ne j a with rfl | hj
      · exact max_eq_right hterm_a_le
      · simp [hterm_ne hj]
  have heffect_le : voterEffect f P i ≤ 0 := by
    rw [voterEffect_def]
    exact Finset.sum_nonpos fun j _ ↦ by
      rcases eq_or_ne j a with rfl | hj <;> [exact hterm_a_le; exact (hterm_ne hj).le]
  have hnz_eq : P.toMeasure {x | x i = a} ≠ 0 →
      voterEffect f P i = 0 ∧ voterAbsEffect f P i = 0 := fun h0 ↦ by
    have hterm_all : ∀ j : α, voterEffectTerm f P i j = 0 := fun j ↦ by
      rcases eq_or_ne j a with rfl | hj
      · rw [voterEffectTerm_def, hcond_eq (hm_eq j) h0, ENNReal.toReal_one, hterm_a_ne, sub_self]
      · exact hterm_ne hj
    exact ⟨by simp [voterEffect_def, hterm_all], by simp [voterAbsEffect_def, hterm_all]⟩
  have hcov : ∀ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] = 0 := fun j ↦ by
    rw [ProbabilityTheory.covariance_eq_sub
      MeasureTheory.MemLp.of_discrete MeasureTheory.MemLp.of_discrete]
    have hint : ∀ g : (ι → α) → ℝ, P.toMeasure[g] = ∑ x : ι → α, (P x).toReal * g x := fun g ↦ by
      rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton P x (Set.toFinite _).measurableSet, smul_eq_mul]
    have hsum_out : ∀ c : (ι → α) → ℝ,
        ∑ x : ι → α, (P x).toReal * (indicatorOutcome f j x * c x) =
          if j = a then ∑ x : ι → α, (P x).toReal * c x else 0 := fun c ↦ by
      split_ifs with hja
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hPx : P x = 0 <;> simp [hPx, indicatorOutcome_apply, hja, hP]
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hPx : P x = 0 <;> simp [hPx, indicatorOutcome_apply, hP, Ne.symm hja]
    rw [hint (indicatorOutcome f j * indicatorVote i j), hint (indicatorOutcome f j),
      hint (indicatorVote i j)]
    simp only [Pi.mul_apply]
    have hone : ∑ x : ι → α, (P x).toReal = 1 := by
      simpa [PMF.toProbDist_apply] using P.isProbDist_toProbDist.sum_eq_one
    have h1 := hsum_out (fun _ ↦ 1)
    simp only [mul_one, hone] at h1
    rw [h1, hsum_out (indicatorVote i j)]
    split_ifs <;> simp
  exact ⟨hposEffect, heffect_le, hnz_eq, hcov⟩

/-- For any neutral voting rule `f : (ι → α) → α` that is not a weighted plurality and distinct
`a ≠ b : α`, there exists a distribution `P : PMF (ι → α)` supported on `{x | f x = a}` such that
every voter strictly prefers `b` to `a`, `voterPosEffect f P i = 0`, `voterEffect f P i ≤ 0` (with
`voterEffect = 0` and `voterAbsEffect = 0` whenever `P(X_i = a) ≠ 0`), and every outcome-vote
covariance vanishes. -/
theorem exists_dist_of_isNeutral_not_isWeightedPlurality
    {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : (ι → α) → α} {a b : α} (hf : IsNeutral f) (hnwp : ¬ IsWeightedPlurality f)
    (hab : a ≠ b) :
    ∃ P : PMF (ι → α),
      (∀ x, P x ≠ 0 → f x = a) ∧
        P.toMeasure {x | f x = a} = 1 ∧
        (∀ i : ι, (P.toMeasure {x | x i = a}).toReal < (P.toMeasure {x | x i = b}).toReal) ∧
        (∀ i : ι,
          voterPosEffect f P i = 0 ∧
            voterEffect f P i ≤ 0 ∧
            (P.toMeasure {x | x i = a} ≠ 0 →
              voterEffect f P i = 0 ∧ voterAbsEffect f P i = 0) ∧
            ∀ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] = 0) := by
  classical
  obtain ⟨y, z, hy, hz, heq⟩ := lp_strong_duality hf a b
  have hcost_pos : 0 < lpCost f a ⬝ᵥ y := by
    by_contra! hle
    exact hnwp (isWeightedPlurality_of_primalLP_nonneg hf hab hy.isPrimalFeasible hle)
  obtain ⟨P, hsupp, hone, hbias⟩ :=
    exists_dist_of_isDualFeasible_pos hz.isDualFeasible (heq ▸ hcost_pos)
  exact ⟨P, hsupp, hone, hbias, fun i ↦ voterEffect_properties_of_support_winner hab hsupp hbias i⟩

end StrongDualityAndConverse

/-! ### Counterexamples for the Un-Repaired Dual LP -/

section DualErrataCounterexamples

/-- Un-repaired dual LP feasibility predicate requiring only `∑ x, q x ≤ -1` (omitting
`-1 ≤ ∑ x, q x`) and splitting the dual multiplier as `aPos - aNeg` with `aPos, aNeg ≤ 0`. -/
def IsRawDualLPVarsFeasible {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : (ι → α) → α) (a b : α) (aPos aNeg : ℝ) (q : WinnerProfile f a → ℝ) : Prop :=
  (∑ x : WinnerProfile f a, q x ≤ -1) ∧
    (∀ i : ι, 0 ≤ ∑ x : WinnerProfile f a,
      ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x +
        (aPos - aNeg)) ∧
    (∀ x : WinnerProfile f a, q x ≤ 0) ∧ aPos ≤ 0 ∧ aNeg ≤ 0

lemma isRawDualLPVarsFeasible_def {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : (ι → α) → α) (a b : α) (aPos aNeg : ℝ) (q : WinnerProfile f a → ℝ) :
    IsRawDualLPVarsFeasible f a b aPos aNeg q = ((∑ x : WinnerProfile f a, q x ≤ -1) ∧
      (∀ i : ι, 0 ≤ ∑ x : WinnerProfile f a,
        ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x +
          (aPos - aNeg)) ∧
      (∀ x : WinnerProfile f a, q x ≤ 0) ∧ aPos ≤ 0 ∧ aNeg ≤ 0) := by rfl

lemma isRawDualLPVarsFeasible_iff {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {f : (ι → α) → α} {a b : α} {aPos aNeg : ℝ} {q : WinnerProfile f a → ℝ} :
    IsRawDualLPVarsFeasible f a b aPos aNeg q ↔ (∑ x : WinnerProfile f a, q x ≤ -1) ∧
      (∀ i : ι, 0 ≤ ∑ x : WinnerProfile f a,
        ((if x.1 i = a then (1 : ℝ) else 0) - (if x.1 i = b then (1 : ℝ) else 0)) * q x +
          (aPos - aNeg)) ∧
      (∀ x : WinnerProfile f a, q x ≤ 0) ∧ aPos ≤ 0 ∧ aNeg ≤ 0 := by rfl

/-- Binary anti-majority on `Fin n → Fin 2`: outputs `1` iff strictly fewer voters choose `1` than
`0`. -/
def antiMajority {n : ℕ} (x : Fin n → Fin 2) : Fin 2 :=
  if (Finset.univ.filter fun i ↦ x i = 1).card < (Finset.univ.filter fun i ↦ x i = 0).card then 1
  else 0

lemma antiMajority_def {n : ℕ} (x : Fin n → Fin 2) :
    antiMajority x =
      if (Finset.univ.filter fun i ↦ x i = 1).card < (Finset.univ.filter fun i ↦ x i = 0).card
      then 1 else 0 := by rfl

private lemma fin_two_cases_lp (a : Fin 2) : a = 0 ∨ a = 1 := by omega

/-- Binary anti-majority on three voters is neutral. -/
theorem isNeutral_antiMajority_three : IsNeutral (antiMajority (n := 3)) := by
  rw [isNeutral_fin_two_iff]
  intro x
  have hc0 : (Finset.univ.filter fun i : Fin 3 ↦ 1 - x i = 0).card =
      (Finset.univ.filter fun i : Fin 3 ↦ x i = 1).card := by
    congr 1; ext i; rcases fin_two_cases_lp (x i) with h | h <;> simp [h]
  have hc1 : (Finset.univ.filter fun i : Fin 3 ↦ 1 - x i = 1).card =
      (Finset.univ.filter fun i : Fin 3 ↦ x i = 0).card := by
    congr 1; ext i; rcases fin_two_cases_lp (x i) with h | h <;> simp [h]
  have hsum : (Finset.univ.filter fun i : Fin 3 ↦ x i = 0).card +
      (Finset.univ.filter fun i : Fin 3 ↦ x i = 1).card = 3 := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 3 ↦ x i = 0)
        (Finset.univ.filter fun i : Fin 3 ↦ x i = 1) :=
      Finset.disjoint_filter.mpr fun i _ h0 h1 ↦ absurd (h0.symm.trans h1) (by decide)
    have hunion : (Finset.univ.filter fun i : Fin 3 ↦ x i = 0) ∪
        (Finset.univ.filter fun i : Fin 3 ↦ x i = 1) = Finset.univ :=
      Finset.ext fun i ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fin_two_cases_lp (x i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  simp only [antiMajority_def, hc0, hc1]
  split_ifs with h1 h2 <;> first | rfl | omega

/-- Binary anti-majority on three voters is not a weighted plurality function. -/
theorem not_isWeightedPlurality_antiMajority_three :
    ¬ IsWeightedPlurality (antiMajority (n := 3)) := by
  rw [isWeightedPlurality_iff]
  rintro ⟨w, hw⟩
  have h0 := hw.le_of_eq (x := ![1, 0, 0]) (a := 1) (by rw [antiMajority_def]; decide) 0
  have h1 := hw.le_of_eq (x := ![0, 1, 0]) (a := 1) (by rw [antiMajority_def]; decide) 0
  have h2 := hw.le_of_eq (x := ![0, 0, 1]) (a := 1) (by rw [antiMajority_def]; decide) 0
  simp only [voteWeight_apply, Finset.sum_filter, Fin.sum_univ_three] at h0 h1 h2
  norm_num at h0 h1 h2
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.sum_eq_one
  linarith

private def fin3Fin2Equiv : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv p := by ext <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl

/-- Counterexample showing that omitting `-1 ≤ ∑ q_x` makes the un-repaired dual LP unbounded
below for the neutral non-weighted-plurality rule `antiMajority` on `Fin 3 → Fin 2`. -/
theorem raw_dualLP_unbounded_below_example :
    IsNeutral (antiMajority (n := 3)) ∧
      ¬ IsWeightedPlurality (antiMajority (n := 3)) ∧
      ∀ M : ℝ, ∃ (aPos aNeg : ℝ) (q : WinnerProfile (antiMajority (n := 3)) (1 : Fin 2) → ℝ),
        IsRawDualLPVarsFeasible (antiMajority (n := 3)) (1 : Fin 2) (0 : Fin 2) aPos aNeg q ∧
          aPos - aNeg ≤ M := by
  refine ⟨isNeutral_antiMajority_three, not_isWeightedPlurality_antiMajority_three, fun M ↦ ?_⟩
  let t : ℝ := max (1 : ℝ) (-3 * M)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htM : -t / 3 ≤ M := by
    have : -3 * M ≤ t := le_max_right (1 : ℝ) (-3 * M)
    linarith
  let q : WinnerProfile (antiMajority (n := 3)) (1 : Fin 2) → ℝ :=
    fun x ↦ if (Finset.univ.filter fun i : Fin 3 ↦ x.1 i = 1).card = 1 then -t / 3 else 0
  refine ⟨-t / 3, 0, q, (isRawDualLPVarsFeasible_iff).mpr ⟨?_, fun i ↦ ?_, fun x ↦ ?_,
    by linarith, le_rfl⟩, by linarith⟩
  · have hsum : ∑ x : WinnerProfile (antiMajority (n := 3)) (1 : Fin 2), q x = -t := by
      rw [sum_ite_winnerProfile_eq (antiMajority (n := 3)) (1 : Fin 2), ← fin3Fin2Equiv.sum_comp]
      simp only [fin3Fin2Equiv, Equiv.coe_fn_mk, q, Fintype.sum_prod_type, Fin.sum_univ_two,
        antiMajority_def, Finset.card_filter, Fin.sum_univ_three]
      norm_num; ring
    linarith
  · have hsum_i : ∑ x : WinnerProfile (antiMajority (n := 3)) (1 : Fin 2),
        ((if x.1 i = 1 then (1 : ℝ) else 0) - (if x.1 i = 0 then (1 : ℝ) else 0)) * q x =
        t / 3 := by
      rw [sum_ite_winnerProfile_eq (antiMajority (n := 3)) (1 : Fin 2), ← fin3Fin2Equiv.sum_comp]
      fin_cases i <;>
        · simp only [fin3Fin2Equiv, Equiv.coe_fn_mk, q, Fintype.sum_prod_type, Fin.sum_univ_two,
            antiMajority_def, Finset.card_filter, Fin.sum_univ_three]
          norm_num; ring
    rw [hsum_i]; linarith
  · dsimp only [q]; split_ifs <;> linarith

/-- Whenever `q y ≤ 0` and `∑ y, q y ≤ -1`, the negated quotient `-q x / ∑ y, q y` is
nonpositive, whereas `q x / ∑ y, q y ≥ 0`. -/
theorem raw_dualLP_neg_sign_formula_nonpos {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ y, q y ≤ 0) (hsum : ∑ y, q y ≤ -1) (x : ι) :
    -q x / (∑ y, q y) ≤ 0 :=
  div_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (hq x)) (hsum.trans (by norm_num))

end DualErrataCounterexamples

end Papers.arxiv_1106_5423
