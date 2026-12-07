module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Neeman, "A law of large numbers for
   weighted plurality", arXiv:1106.5423 (v2), https://arxiv.org/abs/1106.5423v2. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1106_5423.Defs
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Covariance Bounds and Law of Large Numbers for Weighted Plurality

This module formalizes the voter-outcome covariance estimates and Theorem 2.6(a) from Joe Neeman,
*A law of large numbers for weighted plurality* (`arXiv:1106.5423v2`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Expectation and covariance identities**: Bridges expectations of `indicatorVote` and
   `indicatorOutcome` to `P.toMeasure`, establishes the exact identity
   `cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] = p * (1 - p) * voterEffectTerm`,
   and proves the unconditional `4 * cov ≤` bounds in terms of `voterPosEffect`, `voterAbsEffect`,
   nonnegative `voterEffectTerm`, and (on `Fin 2`) signed `voterEffect`.
2. **Weighted plurality covariance lower bound**: For a weighted plurality function `f` with
   weights `w`, nonempty alternative set `A`, and `w`-weighted preference gap `δ`, proves
   `δ * P(f ∉ A) ≤ ∑ i, w i * ∑ j, cov[1_{f = j}, 1_{X_i = j}]`.
3. **Repaired Law of Large Numbers (Theorem 2.6(a))**: Proves the concentration bound
   `1 - ε ≤ P(f ∈ A)` for `τ = 4 * δ * ε` under `voterPosEffect`, `voterAbsEffect`, nonnegative
   `voterEffectTerm`, positive marginals with nonnegative covariances, unconditional `Fin 2`
   `voterEffect`, and the single-preferred-alternative specialization.

## Main declarations

- `Papers.arxiv_1106_5423.integral_indicatorVote`,
  `Papers.arxiv_1106_5423.integral_indicatorOutcome`,
  `Papers.arxiv_1106_5423.integral_indicatorOutcome_mul_indicatorVote`
- `Papers.arxiv_1106_5423.covariance_indicatorOutcome_indicatorVote_eq`,
  `Papers.arxiv_1106_5423.voterEffectTerm_eq_covariance_div`
- `Papers.arxiv_1106_5423.four_mul_cov_le_max_voterEffectTerm`,
  `Papers.arxiv_1106_5423.four_mul_abs_cov_le_abs_voterEffectTerm`,
  `Papers.arxiv_1106_5423.four_mul_sum_cov_le_voterPosEffect`,
  `Papers.arxiv_1106_5423.four_mul_sum_cov_le_voterAbsEffect`,
  `Papers.arxiv_1106_5423.four_mul_sum_cov_le_voterEffect_of_nonneg`,
  `Papers.arxiv_1106_5423.four_mul_sum_cov_le_voterEffect_of_nonneg_cov`,
  `Papers.arxiv_1106_5423.four_mul_sum_cov_fin_two_le`
- `Papers.arxiv_1106_5423.plurality_covariance_lower_bound`
- `Papers.arxiv_1106_5423.weightedPlurality_lln_posEffect`,
  `Papers.arxiv_1106_5423.weightedPlurality_lln_absEffect`,
  `Papers.arxiv_1106_5423.weightedPlurality_lln_of_nonneg_effectTerm`,
  `Papers.arxiv_1106_5423.weightedPlurality_lln_of_nonneg_cov`,
  `Papers.arxiv_1106_5423.weightedPlurality_lln_fin_two`,
  `Papers.arxiv_1106_5423.weightedPlurality_lln_single_preferred`,
  `Papers.arxiv_1106_5423.weightedPlurality_lln_posEffect_exists`,
  `Papers.arxiv_1106_5423.weightedPlurality_lln_absEffect_exists`,
  `Papers.arxiv_1106_5423.weightedPlurality_lln_fin_two_exists`

## Source correspondence

From `plurality.tex` (`arXiv:1106.5423v2`):
- Section 2.2 covariance identity and `4 * cov ≤` bound (`plurality.tex:150-160`).
- Proof of Theorem 2.6(a), covariance lower bound (Eqs. (1)–(2), `plurality.tex:234-273`).
- Theorem 2.6(a) (`plurality.tex:196-205, 227-230, 274-283`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_1106_5423/README.md` for the sign-cancellation
counterexample to the unguarded multi-alternative inequality
`e_i(f, P) ≥ 4 ∑_j Cov(1_{f=j}, 1_{X_i=j})` (`plurality.tex:159`) when `k ≥ 3` and the repaired
`voterPosEffect` / `voterAbsEffect` / `Fin 2` formulations.
-/

public section

namespace Papers.arxiv_1106_5423

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### Expectation and Covariance Identities -/

section IndicatorHelpers

variable {ι α : Type*} [DecidableEq α]

private lemma indicatorVote_eq_setIndicator (i : ι) (j : α) :
    indicatorVote i j = Set.indicator {x : ι → α | x i = j} (1 : (ι → α) → ℝ) := by
  ext x
  simp [indicatorVote_apply, Set.indicator_apply]

private lemma indicatorOutcome_eq_setIndicator (f : (ι → α) → α) (j : α) :
    indicatorOutcome f j = Set.indicator {x : ι → α | f x = j} (1 : (ι → α) → ℝ) := by
  ext x
  simp [indicatorOutcome_apply, Set.indicator_apply]

private lemma indicatorOutcome_mul_indicatorVote_eq_setIndicator
    (f : (ι → α) → α) (i : ι) (j : α) :
    (fun x ↦ indicatorOutcome f j x * indicatorVote i j x) =
      Set.indicator ({x : ι → α | f x = j} ∩ {x | x i = j}) (1 : (ι → α) → ℝ) := by
  ext x
  simp only [indicatorOutcome_apply, indicatorVote_apply, Set.indicator_apply, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> simp_all

end IndicatorHelpers

section MeasureHelpers

variable {ι α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma measurableSet_vote_eq (i : ι) (j : α) :
    MeasurableSet {x : ι → α | x i = j} :=
  (measurableSet_singleton j).preimage (measurable_pi_apply i)

private lemma measurableSet_vote_ne (i : ι) (j : α) :
    MeasurableSet {x : ι → α | x i ≠ j} :=
  (measurableSet_vote_eq i j).compl

private lemma toReal_vote_eq_add_ne (P : PMF (ι → α)) (i : ι) (j : α) :
    (P.toMeasure {x | x i = j}).toReal + (P.toMeasure {x | x i ≠ j}).toReal = 1 := by
  have hc : {x : ι → α | x i ≠ j} = ({x : ι → α | x i = j})ᶜ := rfl
  rw [hc, prob_compl_eq_one_sub (measurableSet_vote_eq i j),
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  ring

private lemma toReal_outcome_eq_split_vote (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι) (j : α) :
    (P.toMeasure {x | f x = j}).toReal =
      (P.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal +
        (P.toMeasure ({x | f x = j} ∩ {x | x i ≠ j})).toReal := by
  have hm := measurableSet_vote_eq i j
  have hdiff : {x : ι → α | f x = j} \ {x | x i = j} =
      {x | f x = j} ∩ {x | x i ≠ j} := rfl
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hdiff,
    measure_inter_add_sdiff {x : ι → α | f x = j} hm]

private lemma four_mul_prob_mul_compl_le_one (P : PMF (ι → α)) (i : ι) (j : α) :
    4 * ((P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal) ≤ 1 := by
  have hsum := toReal_vote_eq_add_ne P i j
  nlinarith [sq_nonneg ((P.toMeasure {x | x i = j}).toReal - (P.toMeasure {x | x i ≠ j}).toReal)]

omit [MeasurableSingletonClass α] in
private lemma four_mul_prob_mul_compl_nonneg (P : PMF (ι → α)) (i : ι) (j : α) :
    0 ≤ 4 * ((P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal) :=
  mul_nonneg (by norm_num) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

end MeasureHelpers

section VoteIndicator

variable {ι α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma memLp_indicatorVote (P : PMF (ι → α)) (i : ι) (j : α) :
    MemLp (indicatorVote i j) 2 P.toMeasure := by
  rw [indicatorVote_eq_setIndicator]
  exact (memLp_const 1).indicator (measurableSet_vote_eq i j).nullMeasurableSet

/-- The expectation of `indicatorVote i j` under `P.toMeasure` equals
`(P.toMeasure {x | x i = j}).toReal`. -/
theorem integral_indicatorVote (P : PMF (ι → α)) (i : ι) (j : α) :
    ∫ x, indicatorVote i j x ∂P.toMeasure = (P.toMeasure {x | x i = j}).toReal := by
  rw [indicatorVote_eq_setIndicator, integral_indicator_one (measurableSet_vote_eq i j),
    measureReal_def]

end VoteIndicator

section SingleTermCovariance

variable {ι α : Type*} [Finite ι] [Finite α] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

omit [DecidableEq α] in
private lemma measurableSet_outcome_eq (f : (ι → α) → α) (j : α) :
    MeasurableSet {x : ι → α | f x = j} :=
  (Set.toFinite _).measurableSet

private lemma memLp_indicatorOutcome (P : PMF (ι → α)) (f : (ι → α) → α) (j : α) :
    MemLp (indicatorOutcome f j) 2 P.toMeasure := by
  rw [indicatorOutcome_eq_setIndicator]
  exact (memLp_const 1).indicator (measurableSet_outcome_eq f j).nullMeasurableSet

/-- The expectation of `indicatorOutcome f j` under `P.toMeasure` equals
`(P.toMeasure {x | f x = j}).toReal`. -/
theorem integral_indicatorOutcome (P : PMF (ι → α)) (f : (ι → α) → α) (j : α) :
    ∫ x, indicatorOutcome f j x ∂P.toMeasure = (P.toMeasure {x | f x = j}).toReal := by
  rw [indicatorOutcome_eq_setIndicator, integral_indicator_one (measurableSet_outcome_eq f j),
    measureReal_def]

/-- The expectation of `indicatorOutcome f j * indicatorVote i j` under `P.toMeasure` equals
`(P.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal`. -/
theorem integral_indicatorOutcome_mul_indicatorVote (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι) (j : α) :
    ∫ x, indicatorOutcome f j x * indicatorVote i j x ∂P.toMeasure =
      (P.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal := by
  rw [indicatorOutcome_mul_indicatorVote_eq_setIndicator,
    integral_indicator_one ((measurableSet_outcome_eq f j).inter (measurableSet_vote_eq i j)),
    measureReal_def]

/-- Exact unconditional product identity relating `cov[indicatorOutcome f j, indicatorVote i j]`
to `voterEffectTerm f P i j`. -/
theorem covariance_indicatorOutcome_indicatorVote_eq (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι) (j : α) :
    cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] =
      (P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal *
        voterEffectTerm f P i j := by
  have hcov : cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] =
      ∫ x, indicatorOutcome f j x * indicatorVote i j x ∂P.toMeasure -
        (∫ x, indicatorOutcome f j x ∂P.toMeasure) *
          (∫ x, indicatorVote i j x ∂P.toMeasure) := by
    rw [covariance_eq_sub (memLp_indicatorOutcome P f j) (memLp_indicatorVote P i j)]
    rfl
  rw [hcov, integral_indicatorOutcome_mul_indicatorVote, integral_indicatorOutcome,
    integral_indicatorVote]
  have hmul1 :
      (P.toMeasure[{x | f x = j} | {x | x i = j}]).toReal *
          (P.toMeasure {x | x i = j}).toReal =
        (P.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal := by
    rw [← ENNReal.toReal_mul, cond_mul_eq_inter (measurableSet_vote_eq i j), Set.inter_comm]
  have hmul2 :
      (P.toMeasure[{x | f x = j} | {x | x i ≠ j}]).toReal *
          (P.toMeasure {x | x i ≠ j}).toReal =
        (P.toMeasure ({x | f x = j} ∩ {x | x i ≠ j})).toReal := by
    rw [← ENNReal.toReal_mul, cond_mul_eq_inter (measurableSet_vote_ne i j), Set.inter_comm]
  have h1 : (P.toMeasure {x | x i = j}).toReal + (P.toMeasure {x | x i ≠ j}).toReal = 1 :=
    toReal_vote_eq_add_ne P i j
  have h2 := toReal_outcome_eq_split_vote P f i j
  rw [voterEffectTerm_def, mul_sub]
  calc
    (P.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal -
        (P.toMeasure {x | f x = j}).toReal * (P.toMeasure {x | x i = j}).toReal
      = (P.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal *
          (1 - (P.toMeasure {x | x i = j}).toReal) -
          (P.toMeasure ({x | f x = j} ∩ {x | x i ≠ j})).toReal *
            (P.toMeasure {x | x i = j}).toReal := by rw [h2]; ring
    _ = (P.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal *
          (P.toMeasure {x | x i ≠ j}).toReal -
          (P.toMeasure ({x | f x = j} ∩ {x | x i ≠ j})).toReal *
            (P.toMeasure {x | x i = j}).toReal := by
        have h1' : 1 - (P.toMeasure {x | x i = j}).toReal =
            (P.toMeasure {x | x i ≠ j}).toReal := by
          linarith
        rw [h1']
    _ = (P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal *
          (P.toMeasure[{x | f x = j} | {x | x i = j}]).toReal -
          (P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal *
            (P.toMeasure[{x | f x = j} | {x | x i ≠ j}]).toReal := by
        rw [← hmul1, ← hmul2]; ring

/-- When both events `X_i = j` and `X_i ≠ j` have positive probability, `voterEffectTerm f P i j`
equals the covariance divided by `P(X_i = j) * P(X_i ≠ j)`. -/
theorem voterEffectTerm_eq_covariance_div (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι) (j : α)
    (h1 : P.toMeasure {x | x i = j} ≠ 0) (h2 : P.toMeasure {x | x i ≠ j} ≠ 0) :
    voterEffectTerm f P i j =
      cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] /
        ((P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal) := by
  have hp1 : (P.toMeasure {x | x i = j}).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨h1, measure_ne_top _ _⟩
  have hp2 : (P.toMeasure {x | x i ≠ j}).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨h2, measure_ne_top _ _⟩
  rw [eq_div_iff (mul_ne_zero hp1 hp2), covariance_indicatorOutcome_indicatorVote_eq]
  ring

/-- Unconditional single-alternative covariance bound by the positive part of
`voterEffectTerm`. -/
theorem four_mul_cov_le_max_voterEffectTerm (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι) (j : α) :
    4 * cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤
      max (voterEffectTerm f P i j) 0 := by
  rw [covariance_indicatorOutcome_indicatorVote_eq, ← mul_assoc]
  have hc0 := four_mul_prob_mul_compl_nonneg P i j
  have hc1 := four_mul_prob_mul_compl_le_one P i j
  calc
    4 * ((P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal) *
        voterEffectTerm f P i j
      ≤ 4 * ((P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal) *
          max (voterEffectTerm f P i j) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
    _ ≤ 1 * max (voterEffectTerm f P i j) 0 :=
        mul_le_mul_of_nonneg_right hc1 (le_max_right _ _)
    _ = max (voterEffectTerm f P i j) 0 := one_mul _

/-- Unconditional absolute-value bound `4 * |cov| ≤ |voterEffectTerm|`. -/
theorem four_mul_abs_cov_le_abs_voterEffectTerm (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι) (j : α) :
    4 * |cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure]| ≤
      |voterEffectTerm f P i j| := by
  rw [covariance_indicatorOutcome_indicatorVote_eq, abs_mul]
  have hc0 := four_mul_prob_mul_compl_nonneg P i j
  have hc1 := four_mul_prob_mul_compl_le_one P i j
  have hp : |(P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal| =
      (P.toMeasure {x | x i = j}).toReal * (P.toMeasure {x | x i ≠ j}).toReal :=
    abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rw [hp, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)).trans_eq (one_mul _)

private lemma voterEffectTerm_nonneg_of_nonneg_cov (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι) (j : α)
    (h1 : P.toMeasure {x | x i = j} ≠ 0)
    (hcov : 0 ≤ cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure]) :
    0 ≤ voterEffectTerm f P i j := by
  by_cases h2 : P.toMeasure {x | x i ≠ j} = 0
  · rw [voterEffectTerm_def, cond_eq_zero_of_meas_eq_zero h2]
    simp [ENNReal.toReal_nonneg]
  · rw [voterEffectTerm_eq_covariance_div P f i j h1 h2]
    exact div_nonneg hcov (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

end SingleTermCovariance

section SumCovariance

variable {ι α : Type*} [Finite ι] [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Unconditional bound `4 * ∑ j, cov[1_{f = j}, 1_{X_i = j}] ≤ voterPosEffect f P i`. -/
theorem four_mul_sum_cov_le_voterPosEffect (P : PMF (ι → α)) (f : (ι → α) → α) (i : ι) :
    4 * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤
      voterPosEffect f P i := by
  rw [Finset.mul_sum, voterPosEffect_def]
  exact Finset.sum_le_sum fun j _ ↦ four_mul_cov_le_max_voterEffectTerm P f i j

/-- Unconditional bound `4 * ∑ j, cov[1_{f = j}, 1_{X_i = j}] ≤ voterAbsEffect f P i`. -/
theorem four_mul_sum_cov_le_voterAbsEffect (P : PMF (ι → α)) (f : (ι → α) → α) (i : ι) :
    4 * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤
      voterAbsEffect f P i :=
  (four_mul_sum_cov_le_voterPosEffect P f i).trans (voterPosEffect_le_voterAbsEffect f P i)

/-- When every `voterEffectTerm f P i j` is nonnegative, `4 * ∑ j, cov ≤ voterEffect f P i`. -/
theorem four_mul_sum_cov_le_voterEffect_of_nonneg (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι) (hnonneg : ∀ j : α, 0 ≤ voterEffectTerm f P i j) :
    4 * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤
      voterEffect f P i := by
  have hpos : voterPosEffect f P i = voterEffect f P i := by
    rw [voterPosEffect_def, voterEffect_def]
    refine Finset.sum_congr rfl fun j _ ↦ max_eq_left (hnonneg j)
  rw [← hpos]
  exact four_mul_sum_cov_le_voterPosEffect P f i

/-- When `P(X_i = j) ≠ 0` and `0 ≤ cov[1_{f = j}, 1_{X_i = j}]` for all `j`,
`4 * ∑ j, cov ≤ voterEffect f P i`. -/
theorem four_mul_sum_cov_le_voterEffect_of_nonneg_cov (P : PMF (ι → α))
    (f : (ι → α) → α) (i : ι)
    (hcov : ∀ j : α, P.toMeasure {x | x i = j} ≠ 0 ∧
      0 ≤ cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure]) :
    4 * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤
      voterEffect f P i :=
  four_mul_sum_cov_le_voterEffect_of_nonneg P f i fun j ↦
    voterEffectTerm_nonneg_of_nonneg_cov P f i j (hcov j).1 (hcov j).2

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega

/-- On `Fin 2`, when `0 < P(X_i = 1) < 1`, the two voter-effect terms are equal. -/
theorem voterEffectTerm_fin_two_zero_eq_one (P : PMF (ι → Fin 2))
    (f : (ι → Fin 2) → Fin 2) (i : ι)
    (h0 : P.toMeasure {x | x i = 0} ≠ 0) (h1 : P.toMeasure {x | x i = 1} ≠ 0) :
    voterEffectTerm f P i 0 = voterEffectTerm f P i 1 := by
  have hne0 : {x : ι → Fin 2 | x i ≠ 0} = {x | x i = 1} := by
    ext x; rcases fin_two_cases (x i) with h | h <;> simp [h]
  have hne1 : {x : ι → Fin 2 | x i ≠ 1} = {x | x i = 0} := by
    ext x; rcases fin_two_cases (x i) with h | h <;> simp [h]
  have hf0 : {x : ι → Fin 2 | f x = 0} = ({x | f x = 1})ᶜ := by
    ext x; rcases fin_two_cases (f x) with h | h <;> simp [h]
  have hprob0 : IsProbabilityMeasure P.toMeasure[|{x | x i = 0}] :=
    cond_isProbabilityMeasure h0
  have hprob1 : IsProbabilityMeasure P.toMeasure[|{x | x i = 1}] :=
    cond_isProbabilityMeasure h1
  have hm : MeasurableSet {x : ι → Fin 2 | f x = 1} := measurableSet_outcome_eq f 1
  have hc0 : (P.toMeasure[{x | f x = 0} | {x | x i = 0}]).toReal =
      1 - (P.toMeasure[{x | f x = 1} | {x | x i = 0}]).toReal := by
    rw [hf0, prob_compl_eq_one_sub hm,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  have hc1 : (P.toMeasure[{x | f x = 0} | {x | x i = 1}]).toReal =
      1 - (P.toMeasure[{x | f x = 1} | {x | x i = 1}]).toReal := by
    rw [hf0, prob_compl_eq_one_sub hm,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  rw [voterEffectTerm_def, voterEffectTerm_def, hne0, hne1, hc0, hc1]
  ring

/-- On `Fin 2`, unconditionally
`4 * ∑ j, cov[1_{f = j}, 1_{X_i = j}] ≤ max (voterEffect f P i) 0`. -/
theorem four_mul_sum_cov_fin_two_le (P : PMF (ι → Fin 2))
    (f : (ι → Fin 2) → Fin 2) (i : ι) :
    4 * ∑ j : Fin 2, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤
      max (voterEffect f P i) 0 := by
  by_cases h0 : P.toMeasure {x | x i = 0} = 0
  · have hc0 : cov[indicatorOutcome f 0, indicatorVote i 0; P.toMeasure] = 0 := by
      rw [covariance_indicatorOutcome_indicatorVote_eq, h0]; simp
    have hne1 : {x : ι → Fin 2 | x i ≠ 1} = {x | x i = 0} := by
      ext x; rcases fin_two_cases (x i) with h | h <;> simp [h]
    have hc1 : cov[indicatorOutcome f 1, indicatorVote i 1; P.toMeasure] = 0 := by
      rw [covariance_indicatorOutcome_indicatorVote_eq, hne1, h0]; simp
    rw [Fin.sum_univ_two, hc0, hc1]
    simp
  · by_cases h1 : P.toMeasure {x | x i = 1} = 0
    · have hne0 : {x : ι → Fin 2 | x i ≠ 0} = {x | x i = 1} := by
        ext x; rcases fin_two_cases (x i) with h | h <;> simp [h]
      have hc0 : cov[indicatorOutcome f 0, indicatorVote i 0; P.toMeasure] = 0 := by
        rw [covariance_indicatorOutcome_indicatorVote_eq, hne0, h1]; simp
      have hc1 : cov[indicatorOutcome f 1, indicatorVote i 1; P.toMeasure] = 0 := by
        rw [covariance_indicatorOutcome_indicatorVote_eq, h1]; simp
      rw [Fin.sum_univ_two, hc0, hc1]
      simp
    · have heq := voterEffectTerm_fin_two_zero_eq_one P f i h0 h1
      have heff : voterEffect f P i = 2 * voterEffectTerm f P i 1 := by
        rw [voterEffect_def, Fin.sum_univ_two, heq]; ring
      by_cases hnonneg : 0 ≤ voterEffect f P i
      · have ht1 : 0 ≤ voterEffectTerm f P i 1 := by linarith
        have ht0 : 0 ≤ voterEffectTerm f P i 0 := by linarith
        have hpos := four_mul_sum_cov_le_voterEffect_of_nonneg P f i (fun j ↦ by
          rcases fin_two_cases j with rfl | rfl <;> assumption)
        exact hpos.trans (le_max_left _ _)
      · have hneg : voterEffect f P i < 0 := lt_of_not_ge hnonneg
        have ht1 : voterEffectTerm f P i 1 ≤ 0 := by linarith
        have ht0 : voterEffectTerm f P i 0 ≤ 0 := by linarith
        have hcov0 : cov[indicatorOutcome f 0, indicatorVote i 0; P.toMeasure] ≤ 0 := by
          rw [covariance_indicatorOutcome_indicatorVote_eq]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ht0
        have hcov1 : cov[indicatorOutcome f 1, indicatorVote i 1; P.toMeasure] ≤ 0 := by
          rw [covariance_indicatorOutcome_indicatorVote_eq]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ht1
        have hsum : 4 * ∑ j : Fin 2, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤
            0 := by
          rw [Fin.sum_univ_two]
          linarith
        exact hsum.trans (le_max_right _ _)

end SumCovariance

/-! ### Weighted Plurality Covariance Lower Bound -/

section CovarianceLowerBoundHelpers

private lemma integral_voteWeight {ι α : Type*} [Fintype ι] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : ι → ℝ) (P : PMF (ι → α)) (j : α) :
    ∫ x, voteWeight w x j ∂P.toMeasure =
      ∑ i : ι, w i * (P.toMeasure {x | x i = j}).toReal := by
  have hfun : (fun x : ι → α ↦ voteWeight w x j) =
      fun x ↦ ∑ i : ι, w i * indicatorVote i j x := by
    ext x
    rw [voteWeight_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [indicatorVote_apply]
  have hint : ∀ i : ι, Integrable (fun x ↦ w i * indicatorVote i j x) P.toMeasure :=
    fun i ↦ ((memLp_indicatorVote P i j).integrable (by simp)).const_mul (w i)
  rw [hfun, integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_indicatorVote]

private lemma toReal_toMeasure_outcome_mem_finset {ι α : Type*} [Finite ι] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF (ι → α)) (f : (ι → α) → α) (s : Finset α) :
    (P.toMeasure {x | f x ∈ s}).toReal = ∑ j ∈ s, (P.toMeasure {x | f x = j}).toReal := by
  have hset : {x : ι → α | f x ∈ s} = ⋃ j ∈ s, {x : ι → α | f x = j} := by
    ext x; simp
  have hdisj : (s : Set α).PairwiseDisjoint fun j ↦ {x : ι → α | f x = j} := by
    intro j₁ _ j₂ _ hne
    exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne (hx1.symm.trans hx2)
  rw [hset, measure_biUnion_finset hdisj fun j _ ↦ (Set.toFinite _).measurableSet,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]

private lemma sum_toReal_toMeasure_outcome_eq_one {ι α : Type*} [Finite ι] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF (ι → α)) (f : (ι → α) → α) :
    ∑ j : α, (P.toMeasure {x | f x = j}).toReal = 1 := by
  rw [← toReal_toMeasure_outcome_mem_finset P f Finset.univ]
  have huniv : {x : ι → α | f x ∈ (Finset.univ : Finset α)} = Set.univ := by
    ext x; simp
  rw [huniv, measure_univ, ENNReal.toReal_one]

end CovarianceLowerBoundHelpers

section CovarianceLowerBound

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype ι] [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma sum_indicatorOutcome_mul_indicatorVote (f : (ι → α) → α)
    (i : ι) (x : ι → α) :
    ∑ j : α, indicatorOutcome f j x * indicatorVote i j x = indicatorVote i (f x) x := by
  rw [Finset.sum_eq_single (f x)]
  · simp [indicatorOutcome_apply]
  · intro j _ hj
    simp [indicatorOutcome_apply, hj.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (f x)) hmem

private lemma integral_voteWeight_winner (w : ι → ℝ) (f : (ι → α) → α) (P : PMF (ι → α)) :
    ∫ x, voteWeight w x (f x) ∂P.toMeasure =
      ∑ i : ι, w i *
        ∑ j : α, ∫ x, indicatorOutcome f j x * indicatorVote i j x ∂P.toMeasure := by
  have hfun : (fun x : ι → α ↦ voteWeight w x (f x)) =
      fun x ↦ ∑ i : ι, w i * ∑ j : α, indicatorOutcome f j x * indicatorVote i j x := by
    ext x
    simp_rw [sum_indicatorOutcome_mul_indicatorVote, voteWeight_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [indicatorVote_apply]
  rw [hfun, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]

/-- Covariance lower bound for weighted plurality (Eqs. (1)–(2)):
if `f` is weighted plurality with weights `w`, `A` is nonempty, and every `a ∈ A` beats every
`b ∉ A` in `w`-weighted average probability by at least `δ`, then
`δ * P(f(X) ∉ A) ≤ ∑ i, w_i * ∑ j, cov[1_{f = j}, 1_{X_i = j}]`. -/
theorem plurality_covariance_lower_bound
    {w : ι → ℝ} {f : (ι → α) → α} (hf : IsWeightedPluralityWith w f)
    (P : PMF (ι → α)) {A : Finset α} (hA : A.Nonempty) {δ : ℝ}
    (hgap : ∀ a ∈ A, ∀ b ∉ A,
      ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
        ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) :
    δ * (P.toMeasure {x | f x ∉ A}).toReal ≤
      ∑ i : ι, w i * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] := by
  let αo : α → ℝ := fun j ↦ (P.toMeasure {x | f x = j}).toReal
  let EW : α → ℝ := fun j ↦ ∑ i : ι, w i * (P.toMeasure {x | x i = j}).toReal
  let S : ℝ := ∑ j ∈ A, αo j
  obtain ⟨a₀, ha₀⟩ := hA
  let αt : α → ℝ := fun j ↦
    if S = 0 then (if j = a₀ then 1 else 0) else (if j ∈ A then αo j / S else 0)
  have hαo_nonneg : ∀ j : α, 0 ≤ αo j := fun _ ↦ ENNReal.toReal_nonneg
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hαo_nonneg j
  have hsum_αo : ∑ j : α, αo j = 1 := sum_toReal_toMeasure_outcome_eq_one P f
  have hS_le_one : S ≤ 1 := by
    rw [← hsum_αo]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun j _ _ ↦ hαo_nonneg j
  have hαt_nonneg : ∀ j : α, 0 ≤ αt j := by
    intro j
    dsimp only [αt]
    split_ifs with hS hj
    · norm_num
    · norm_num
    · exact div_nonneg (hαo_nonneg j) hS_nonneg
    · rfl
  have hαt_out : ∀ j ∉ A, αt j = 0 := by
    intro j hj
    have hja : j ≠ a₀ := fun h ↦ hj (h ▸ ha₀)
    by_cases hS : S = 0 <;> simp [αt, hS, hj, hja]
  have hsum_αt_A : ∑ j ∈ A, αt j = 1 := by
    dsimp only [αt]
    split_ifs with hS
    · simp [ha₀]
    · rw [← Finset.sum_div]
      exact div_self hS
  have hsum_αt : ∑ j : α, αt j = 1 := by
    rw [← Finset.sum_add_sum_compl A]
    have hcomp : ∑ j ∈ Aᶜ, αt j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hαt_out j (Finset.mem_compl.mp hj)
    rw [hsum_αt_A, hcomp, add_zero]
  have hpt : ∀ x : ι → α, ∑ j : α, αt j * voteWeight w x j ≤ voteWeight w x (f x) := by
    intro x
    calc
      ∑ j : α, αt j * voteWeight w x j
        ≤ ∑ j : α, αt j * voteWeight w x (f x) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hf.le_winner x j) (hαt_nonneg j)
      _ = (∑ j : α, αt j) * voteWeight w x (f x) := (Finset.sum_mul _ _ _).symm
      _ = voteWeight w x (f x) := by rw [hsum_αt, one_mul]
  have hint_bound : ∑ j : α, αt j * EW j ≤ ∫ x, voteWeight w x (f x) ∂P.toMeasure := by
    have hLHS : ∑ j : α, αt j * EW j = ∫ x, (∑ j : α, αt j * voteWeight w x j) ∂P.toMeasure := by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_voteWeight]
    rw [hLHS]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hcov_expand :
      ∑ i : ι, w i * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] =
        ∫ x, voteWeight w x (f x) ∂P.toMeasure - ∑ j : α, αo j * EW j := by
    have hterm : ∀ (i : ι) (j : α),
        cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] =
          ∫ x, indicatorOutcome f j x * indicatorVote i j x ∂P.toMeasure -
            αo j * (P.toMeasure {x | x i = j}).toReal := by
      intro i j
      rw [covariance_eq_sub (memLp_indicatorOutcome P f j) (memLp_indicatorVote P i j)]
      change ∫ x, indicatorOutcome f j x * indicatorVote i j x ∂P.toMeasure -
          (∫ x, indicatorOutcome f j x ∂P.toMeasure) *
            (∫ x, indicatorVote i j x ∂P.toMeasure) = _
      rw [integral_indicatorOutcome, integral_indicatorVote]
    calc
      ∑ i : ι, w i * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure]
        = ∑ i : ι,
            (w i * ∑ j : α, ∫ x, indicatorOutcome f j x * indicatorVote i j x ∂P.toMeasure -
              w i * ∑ j : α, αo j * (P.toMeasure {x | x i = j}).toReal) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
      _ = (∑ i : ι,
              w i * ∑ j : α, ∫ x, indicatorOutcome f j x * indicatorVote i j x ∂P.toMeasure) -
            ∑ i : ι, w i * ∑ j : α, αo j * (P.toMeasure {x | x i = j}).toReal := by
          rw [Finset.sum_sub_distrib]
      _ = ∫ x, voteWeight w x (f x) ∂P.toMeasure - ∑ j : α, αo j * EW j := by
          rw [← integral_voteWeight_winner w f P]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [EW]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hdiff : ∑ j : α, αt j * EW j - ∑ j : α, αo j * EW j =
      ∑ j ∈ A, (αt j - αo j) * EW j - ∑ j ∈ Aᶜ, αo j * EW j := by
    rw [← Finset.sum_add_sum_compl A (fun j ↦ αt j * EW j),
      ← Finset.sum_add_sum_compl A (fun j ↦ αo j * EW j)]
    have hcomp : ∑ j ∈ Aᶜ, αt j * EW j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hαt_out j (Finset.mem_compl.mp hj), zero_mul]
    rw [hcomp, add_zero, sub_eq_sub_iff_add_eq_add]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have hsub_nonneg : ∀ j ∈ A, 0 ≤ αt j - αo j := by
    intro j hj
    by_cases hS : S = 0
    · have hj0 : αo j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hαo_nonneg k)).mp hS j hj
      simp only [αt, hS, ↓reduceIte, hj0, sub_zero]
      split_ifs <;> norm_num
    · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS)
      simp only [αt, hS, ↓reduceIte, hj, sub_nonneg, le_div_iff₀ hSpos]
      exact mul_le_of_le_one_right (hαo_nonneg j) hS_le_one
  have hcomp_sum : ∑ j ∈ Aᶜ, αo j = (P.toMeasure {x | f x ∉ A}).toReal := by
    have hset : {x : ι → α | f x ∉ A} = {x : ι → α | f x ∈ Aᶜ} := by ext x; simp
    rw [hset, toReal_toMeasure_outcome_mem_finset]
  have hsum_diff : ∑ j ∈ A, (αt j - αo j) = (P.toMeasure {x | f x ∉ A}).toReal := by
    rw [Finset.sum_sub_distrib, hsum_αt_A, ← hcomp_sum]
    have hsplit : ∑ j ∈ A, αo j + ∑ j ∈ Aᶜ, αo j = 1 := by
      rw [Finset.sum_add_sum_compl, hsum_αo]
    linarith
  have hlower : δ * (P.toMeasure {x | f x ∉ A}).toReal ≤
      ∑ j : α, αt j * EW j - ∑ j : α, αo j * EW j := by
    rw [hdiff]
    by_cases hAc : Aᶜ.Nonempty
    · obtain ⟨b₀, hb₀, hb₀max⟩ := Finset.exists_max_image Aᶜ EW hAc
      have hA_bound : (P.toMeasure {x | f x ∉ A}).toReal * (EW b₀ + δ) ≤
          ∑ j ∈ A, (αt j - αo j) * EW j := by
        calc
          (P.toMeasure {x | f x ∉ A}).toReal * (EW b₀ + δ)
            = ∑ j ∈ A, (αt j - αo j) * (EW b₀ + δ) := by
              rw [← Finset.sum_mul, hsum_diff]
          _ ≤ ∑ j ∈ A, (αt j - αo j) * EW j := by
              refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hsub_nonneg j hj)
              exact hgap j hj b₀ (Finset.mem_compl.mp hb₀)
      have hAc_bound : ∑ j ∈ Aᶜ, αo j * EW j ≤ (P.toMeasure {x | f x ∉ A}).toReal * EW b₀ := by
        calc
          ∑ j ∈ Aᶜ, αo j * EW j
            ≤ ∑ j ∈ Aᶜ, αo j * EW b₀ :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hb₀max j hj) (hαo_nonneg j)
          _ = (P.toMeasure {x | f x ∉ A}).toReal * EW b₀ := by
              rw [← Finset.sum_mul, hcomp_sum]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hAc
      have hT0 : (P.toMeasure {x | f x ∉ A}).toReal = 0 := by
        rw [← hcomp_sum, hAc, Finset.sum_empty]
      have hS1 : S = 1 := by
        have hsplit : S + ∑ j ∈ Aᶜ, αo j = 1 := by
          dsimp only [S]
          rw [Finset.sum_add_sum_compl, hsum_αo]
        rw [hAc, Finset.sum_empty, add_zero] at hsplit
        exact hsplit
      have hA_zero : ∑ j ∈ A, (αt j - αo j) * EW j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp [αt, hS1, hj]
      rw [hT0, hAc, Finset.sum_empty, hA_zero]
      simp
  rw [hcov_expand]
  linarith

end CovarianceLowerBound

/-! ### Repaired Law of Large Numbers (Theorem 2.6(a)) -/

section LawOfLargeNumbers

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- General LLN step from per-voter covariance upper bounds `4 * ∑ j, cov ≤ 4 * δ * ε`. -/
theorem weightedPlurality_lln_of_cov_le
    {w : ι → ℝ} {f : (ι → α) → α} (hf : IsWeightedPluralityWith w f)
    (P : PMF (ι → α)) {A : Finset α} (hA : A.Nonempty) {δ ε : ℝ} (hδ : 0 < δ)
    (hcov : ∀ i : ι,
      4 * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤ 4 * δ * ε)
    (hgap : ∀ a ∈ A, ∀ b ∉ A,
      ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
        ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal := by
  have hlow := plurality_covariance_lower_bound hf P hA hgap
  have hsum_cov :
      ∑ i : ι, w i * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] ≤
        δ * ε := by
    calc
      ∑ i : ι, w i * ∑ j : α, cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure]
        ≤ ∑ i : ι, w i * (δ * ε) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hf.nonneg i)
          linarith [hcov i]
      _ = (∑ i : ι, w i) * (δ * ε) := (Finset.sum_mul _ _ _).symm
      _ = δ * ε := by rw [hf.sum_eq_one, one_mul]
  have hcompl_le : (P.toMeasure {x | f x ∉ A}).toReal ≤ ε :=
    le_of_mul_le_mul_left (hlow.trans hsum_cov) hδ
  have hmA : MeasurableSet {x : ι → α | f x ∈ A} := (Set.toFinite _).measurableSet
  have hcompl_eq : {x : ι → α | f x ∉ A} = ({x : ι → α | f x ∈ A})ᶜ := rfl
  have hprob : (P.toMeasure {x | f x ∉ A}).toReal = 1 - (P.toMeasure {x | f x ∈ A}).toReal := by
    rw [hcompl_eq, prob_compl_eq_one_sub hmA,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  linarith

/-- Repaired Theorem 2.6(a) using the positive-part voter effect `voterPosEffect`. -/
theorem weightedPlurality_lln_posEffect
    {w : ι → ℝ} {f : (ι → α) → α} (hf : IsWeightedPluralityWith w f)
    (P : PMF (ι → α)) {A : Finset α} (hA : A.Nonempty) {δ ε : ℝ} (hδ : 0 < δ)
    (heff : ∀ i : ι, voterPosEffect f P i ≤ 4 * δ * ε)
    (hgap : ∀ a ∈ A, ∀ b ∉ A,
      ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
        ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal :=
  weightedPlurality_lln_of_cov_le hf P hA hδ
    (fun i ↦ (four_mul_sum_cov_le_voterPosEffect P f i).trans (heff i)) hgap

/-- Repaired Theorem 2.6(a) using the absolute voter effect `voterAbsEffect`. -/
theorem weightedPlurality_lln_absEffect
    {w : ι → ℝ} {f : (ι → α) → α} (hf : IsWeightedPluralityWith w f)
    (P : PMF (ι → α)) {A : Finset α} (hA : A.Nonempty) {δ ε : ℝ} (hδ : 0 < δ)
    (heff : ∀ i : ι, voterAbsEffect f P i ≤ 4 * δ * ε)
    (hgap : ∀ a ∈ A, ∀ b ∉ A,
      ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
        ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal :=
  weightedPlurality_lln_of_cov_le hf P hA hδ
    (fun i ↦ (four_mul_sum_cov_le_voterAbsEffect P f i).trans (heff i)) hgap

/-- Repaired Theorem 2.6(a) using the signed `voterEffect` when every `voterEffectTerm` is
nonnegative. -/
theorem weightedPlurality_lln_of_nonneg_effectTerm
    {w : ι → ℝ} {f : (ι → α) → α} (hf : IsWeightedPluralityWith w f)
    (P : PMF (ι → α)) {A : Finset α} (hA : A.Nonempty) {δ ε : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ (i : ι) (j : α), 0 ≤ voterEffectTerm f P i j)
    (heff : ∀ i : ι, voterEffect f P i ≤ 4 * δ * ε)
    (hgap : ∀ a ∈ A, ∀ b ∉ A,
      ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
        ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal :=
  weightedPlurality_lln_of_cov_le hf P hA hδ
    (fun i ↦ (four_mul_sum_cov_le_voterEffect_of_nonneg P f i (hnonneg i)).trans (heff i)) hgap

/-- Repaired Theorem 2.6(a) using the signed `voterEffect` when all marginals `P(X_i = j)` are
positive and all voter-outcome covariances are nonnegative. -/
theorem weightedPlurality_lln_of_nonneg_cov
    {w : ι → ℝ} {f : (ι → α) → α} (hf : IsWeightedPluralityWith w f)
    (P : PMF (ι → α)) {A : Finset α} (hA : A.Nonempty) {δ ε : ℝ} (hδ : 0 < δ)
    (hcov : ∀ (i : ι) (j : α), P.toMeasure {x | x i = j} ≠ 0 ∧
      0 ≤ cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure])
    (heff : ∀ i : ι, voterEffect f P i ≤ 4 * δ * ε)
    (hgap : ∀ a ∈ A, ∀ b ∉ A,
      ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
        ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal :=
  weightedPlurality_lln_of_cov_le hf P hA hδ
    (fun i ↦ (four_mul_sum_cov_le_voterEffect_of_nonneg_cov P f i (hcov i)).trans (heff i)) hgap

/-- Binary (`Fin 2`) Theorem 2.6(a) for the signed `voterEffect`, holding unconditionally without
extra nonnegativity assumptions. -/
theorem weightedPlurality_lln_fin_two
    {w : ι → ℝ} {f : (ι → Fin 2) → Fin 2} (hf : IsWeightedPluralityWith w f)
    (P : PMF (ι → Fin 2)) {A : Finset (Fin 2)} (hA : A.Nonempty) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (heff : ∀ i : ι, voterEffect f P i ≤ 4 * δ * ε)
    (hgap : ∀ a ∈ A, ∀ b ∉ A,
      ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
        ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal :=
  weightedPlurality_lln_of_cov_le hf P hA hδ
    (fun i ↦ (four_mul_sum_cov_fin_two_le P f i).trans
      (max_le (heff i) (by positivity))) hgap

omit [Fintype α] [MeasurableSingletonClass α] in
private lemma gap_single_preferred {w : ι → ℝ} {f : (ι → α) → α}
    (hf : IsWeightedPluralityWith w f) (P : PMF (ι → α)) (a : α) {δ : ℝ}
    (hgap : ∀ (i : ι) (b : α), b ≠ a →
      (P.toMeasure {x | x i = a}).toReal ≥ (P.toMeasure {x | x i = b}).toReal + δ) :
    ∀ a' ∈ ({a} : Finset α), ∀ b ∉ ({a} : Finset α),
      ∑ i : ι, w i * (P.toMeasure {x | x i = a'}).toReal ≥
        ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ := by
  intro a' ha' b hb
  rw [Finset.mem_singleton] at ha'
  rw [Finset.mem_singleton] at hb
  subst ha'
  calc
    ∑ i : ι, w i * (P.toMeasure {x | x i = a'}).toReal
      ≥ ∑ i : ι, w i * ((P.toMeasure {x | x i = b}).toReal + δ) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hgap i b hb) (hf.nonneg i)
    _ = ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + (∑ i : ι, w i) * δ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ := by
        rw [hf.sum_eq_one, one_mul]

/-- Single-preferred-alternative specialization of Theorem 2.6(a) (`voterPosEffect` version). -/
theorem weightedPlurality_lln_single_preferred
    {f : (ι → α) → α} (hf : IsWeightedPlurality f)
    (P : PMF (ι → α)) (a : α) {δ ε : ℝ} (hδ : 0 < δ)
    (heff : ∀ i : ι, voterPosEffect f P i ≤ 4 * δ * ε)
    (hgap : ∀ (i : ι) (b : α), b ≠ a →
      (P.toMeasure {x | x i = a}).toReal ≥ (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x = a}).toReal := by
  obtain ⟨w, hw⟩ := isWeightedPlurality_iff.mp hf
  have hres := weightedPlurality_lln_posEffect hw P (Finset.singleton_nonempty a) hδ heff
    (gap_single_preferred hw P a hgap)
  simpa only [Finset.mem_singleton] using hres

/-- Single-preferred-alternative specialization of Theorem 2.6(a) (`voterAbsEffect` version). -/
theorem weightedPlurality_lln_single_preferred_absEffect
    {f : (ι → α) → α} (hf : IsWeightedPlurality f)
    (P : PMF (ι → α)) (a : α) {δ ε : ℝ} (hδ : 0 < δ)
    (heff : ∀ i : ι, voterAbsEffect f P i ≤ 4 * δ * ε)
    (hgap : ∀ (i : ι) (b : α), b ≠ a →
      (P.toMeasure {x | x i = a}).toReal ≥ (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x = a}).toReal := by
  obtain ⟨w, hw⟩ := isWeightedPlurality_iff.mp hf
  have hres := weightedPlurality_lln_absEffect hw P (Finset.singleton_nonempty a) hδ heff
    (gap_single_preferred hw P a hgap)
  simpa only [Finset.mem_singleton] using hres

/-- Single-preferred-alternative specialization of Theorem 2.6(a) on `Fin 2` (signed
`voterEffect`). -/
theorem weightedPlurality_lln_single_preferred_fin_two
    {f : (ι → Fin 2) → Fin 2} (hf : IsWeightedPlurality f)
    (P : PMF (ι → Fin 2)) (a : Fin 2) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (heff : ∀ i : ι, voterEffect f P i ≤ 4 * δ * ε)
    (hgap : ∀ (i : ι) (b : Fin 2), b ≠ a →
      (P.toMeasure {x | x i = a}).toReal ≥ (P.toMeasure {x | x i = b}).toReal + δ) :
    1 - ε ≤ (P.toMeasure {x | f x = a}).toReal := by
  obtain ⟨w, hw⟩ := isWeightedPlurality_iff.mp hf
  have hres := weightedPlurality_lln_fin_two hw P (Finset.singleton_nonempty a) hδ hε heff
    (gap_single_preferred hw P a hgap)
  simpa only [Finset.mem_singleton] using hres

/-- Existential quantifier form of Theorem 2.6(a) (`voterPosEffect` version): for every `δ > 0`
and `ε > 0`, there exists `τ > 0` uniformly across all `ι, α, f, w, P, A`. -/
theorem weightedPlurality_lln_posEffect_exists {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ τ > 0, ∀ {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
      [MeasurableSpace α] [MeasurableSingletonClass α]
      {w : ι → ℝ} {f : (ι → α) → α}, IsWeightedPluralityWith w f →
      ∀ (P : PMF (ι → α)) {A : Finset α}, A.Nonempty →
      (∀ i : ι, voterPosEffect f P i ≤ τ) →
      (∀ a ∈ A, ∀ b ∉ A,
        ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
          ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) →
      1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal := by
  refine ⟨4 * δ * ε, by positivity, ?_⟩
  intro ι α _ _ _ _ _ w f hf P A hA heff hgap
  exact weightedPlurality_lln_posEffect hf P hA hδ heff hgap

/-- Existential quantifier form of Theorem 2.6(a) (`voterAbsEffect` version): for every `δ > 0`
and `ε > 0`, there exists `τ > 0` uniformly across all `ι, α, f, w, P, A`. -/
theorem weightedPlurality_lln_absEffect_exists {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ τ > 0, ∀ {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
      [MeasurableSpace α] [MeasurableSingletonClass α]
      {w : ι → ℝ} {f : (ι → α) → α}, IsWeightedPluralityWith w f →
      ∀ (P : PMF (ι → α)) {A : Finset α}, A.Nonempty →
      (∀ i : ι, voterAbsEffect f P i ≤ τ) →
      (∀ a ∈ A, ∀ b ∉ A,
        ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
          ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) →
      1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal := by
  refine ⟨4 * δ * ε, by positivity, ?_⟩
  intro ι α _ _ _ _ _ w f hf P A hA heff hgap
  exact weightedPlurality_lln_absEffect hf P hA hδ heff hgap

/-- Existential quantifier form of Theorem 2.6(a) on `Fin 2` (unconditional signed
`voterEffect`). -/
theorem weightedPlurality_lln_fin_two_exists {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ τ > 0, ∀ {ι : Type*} [Fintype ι]
      {w : ι → ℝ} {f : (ι → Fin 2) → Fin 2}, IsWeightedPluralityWith w f →
      ∀ (P : PMF (ι → Fin 2)) {A : Finset (Fin 2)}, A.Nonempty →
      (∀ i : ι, voterEffect f P i ≤ τ) →
      (∀ a ∈ A, ∀ b ∉ A,
        ∑ i : ι, w i * (P.toMeasure {x | x i = a}).toReal ≥
          ∑ i : ι, w i * (P.toMeasure {x | x i = b}).toReal + δ) →
      1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal := by
  refine ⟨4 * δ * ε, by positivity, ?_⟩
  intro ι _ w f hf P A hA heff hgap
  exact weightedPlurality_lln_fin_two hf P hA hδ hε heff hgap

end LawOfLargeNumbers

end Papers.arxiv_1106_5423
