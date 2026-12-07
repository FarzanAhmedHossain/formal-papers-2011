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
public import Papers.arxiv_1106_5423.Examples
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Counterexamples for Formalization Notes

Concrete counterexamples on genuine probability carriers witnessing the source discrepancies in
Joe Neeman, *A law of large numbers for weighted plurality* (`arXiv:1106.5423v2`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1106_5423.counterexample_cov_ineq_general`: single-alternative and summed
  sign-reversal counterexample to `plurality.tex:155, 159`.
- `Papers.arxiv_1106_5423.thm1aCounterexampleWeights`,
  `Papers.arxiv_1106_5423.thm1aCounterexamplePMF`,
  `Papers.arxiv_1106_5423.counterexample_thm1a_and_wp_cov`,
  `Papers.arxiv_1106_5423.disproof_thm1a_literal`: 5-voter, 4-alternative neutral weighted
  plurality counterexample refuting the literal signed-effect inequality (`plurality.tex:159, 274`)
  and Theorem 2.6(a) (`plurality.tex:196-205, 282`) even under full-marginal positivity.
- `Papers.arxiv_1106_5423.counterexample_unanimous_effect`: full-support unanimous distribution
  on `k = 2` alternatives giving `voterEffect = 2 ≠ 1` (`plurality.tex:172`).
- `Papers.arxiv_1106_5423.counterexample_thm1b_non_neutral`: surjective non-weighted-plurality
  function refuting Theorem 2.6(b) without neutrality (`plurality.tex:207`).
- `Papers.arxiv_1106_5423.counterexample_prop_fair_missing_weight_conds`: neutral non-plurality
  function admitting negative weights refuting Proposition 2.7 without `w ≥ 0, ∑ w = 1`
  (`plurality.tex:308-312`).

## Source correspondence

From `plurality.tex` (`arXiv:1106.5423v2`):
- Section 2.2 covariance inequality (`plurality.tex:155, 159, 274`), Example 2.5 unanimous effect
  (`plurality.tex:172`), Theorem 2.6(a) (`plurality.tex:196-205, 282`), Theorem 2.6(b)
  (`plurality.tex:207`), Proposition 2.7 (`plurality.tex:308-312`).
-/

public section

namespace Papers.arxiv_1106_5423

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section Helpers

private lemma measurableSet_vote_eq_ce {ι α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (i : ι) (j : α) : MeasurableSet {x : ι → α | x i = j} :=
  (measurableSet_singleton j).preimage (measurable_pi_apply i)

private lemma measurableSet_vote_ne_ce {ι α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (i : ι) (j : α) : MeasurableSet {x : ι → α | x i ≠ j} :=
  (measurableSet_vote_eq_ce i j).compl

private lemma toReal_pmf_toMeasure_fintype_ce {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : PMF X) (S : Set X) :
    (P.toMeasure S).toReal = ∑ x : X, S.indicator (fun x ↦ (P x).toReal) x := by
  classical
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun x _ ↦ by
    by_cases hx : x ∈ S <;> simp [hx, P.apply_ne_top x]]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]

private lemma toReal_prob_compl_ce {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {S : Set X} (hS : MeasurableSet S) :
    (μ Sᶜ).toReal = 1 - (μ S).toReal := by
  rw [prob_compl_eq_one_sub hS, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]

private lemma cov_indicatorOutcome_indicatorVote_eq_sub {ι α : Type*} [Finite ι] [Finite α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF (ι → α)) (f : (ι → α) → α) (i : ι) (j : α) :
    cov[indicatorOutcome f j, indicatorVote i j; P.toMeasure] =
      (P.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal -
        (P.toMeasure {x | f x = j}).toReal * (P.toMeasure {x | x i = j}).toReal := by
  have hm_out : MeasurableSet {x : ι → α | f x = j} := (Set.toFinite _).measurableSet
  have hm_vote : MeasurableSet {x : ι → α | x i = j} := measurableSet_vote_eq_ce i j
  have hind_out : indicatorOutcome f j = Set.indicator {x | f x = j} (1 : (ι → α) → ℝ) := by
    ext x; simp [indicatorOutcome_apply, Set.indicator_apply]
  have hind_vote : indicatorVote i j = Set.indicator {x | x i = j} (1 : (ι → α) → ℝ) := by
    ext x; simp [indicatorVote_apply, Set.indicator_apply]
  have hind_mul : (fun x ↦ indicatorOutcome f j x * indicatorVote i j x) =
      Set.indicator ({x | f x = j} ∩ {x | x i = j}) (1 : (ι → α) → ℝ) := by
    ext x; simp only [indicatorOutcome_apply, indicatorVote_apply, Set.indicator_apply,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.one_apply]; split_ifs <;> simp_all
  rw [covariance_eq_sub (by rw [hind_out]; exact (memLp_const 1).indicator hm_out.nullMeasurableSet)
    (by rw [hind_vote]; exact (memLp_const 1).indicator hm_vote.nullMeasurableSet)]
  change ∫ x, indicatorOutcome f j x * indicatorVote i j x ∂P.toMeasure -
      (∫ x, indicatorOutcome f j x ∂P.toMeasure) * (∫ x, indicatorVote i j x ∂P.toMeasure) = _
  rw [hind_mul, hind_out, hind_vote, integral_indicator_one (hm_out.inter hm_vote),
    integral_indicator_one hm_out, integral_indicator_one hm_vote]
  simp [measureReal_def]

end Helpers

section ErrataCounterexamples

/-- Formalization Note 1a (`plurality.tex:155, 159, 274`): for general functions `f` with negative
`voterEffectTerm`, the factor `1 / (P(X_i = j) P(X_i ≠ j)) ≥ 4` reverses the inequality on
multiplication, so `voterEffectTerm < 4 * cov[...]` and `voterEffect < 4 * ∑ j, cov[...]`. -/
theorem counterexample_cov_ineq_general :
    let f : (Fin 1 → Fin 2) → Fin 2 := fun x ↦ 1 - x 0
    ∃ P : PMF (Fin 1 → Fin 2),
      (∀ j : Fin 2, 0 < (P.toMeasure {x | x 0 = j}).toReal ∧
        (P.toMeasure {x | x 0 = j}).toReal < 1) ∧
      voterEffectTerm f P 0 0 = -1 ∧
      4 * cov[indicatorOutcome f 0, indicatorVote 0 0; P.toMeasure] = -9 / 25 ∧
      voterEffectTerm f P 0 0 < 4 * cov[indicatorOutcome f 0, indicatorVote 0 0; P.toMeasure] ∧
      voterEffect f P 0 = -2 ∧
      4 * ∑ j : Fin 2, cov[indicatorOutcome f j, indicatorVote 0 j; P.toMeasure] = -18 / 25 ∧
      voterEffect f P 0 <
        4 * ∑ j : Fin 2, cov[indicatorOutcome f j, indicatorVote 0 j; P.toMeasure] := by
  classical
  let f : (Fin 1 → Fin 2) → Fin 2 := fun x ↦ 1 - x 0
  let P : PMF (Fin 1 → Fin 2) := PMF.ofFintype
    (fun x : Fin 1 → Fin 2 ↦ if x 0 = 0 then (1 / 10 : ℝ≥0∞) else 9 / 10) (by
      rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
      simp only [show ((Equiv.funUnique (Fin 1) (Fin 2)).symm 0 : Fin 1 → Fin 2) 0 = 0 from rfl,
        show ((Equiv.funUnique (Fin 1) (Fin 2)).symm 1 : Fin 1 → Fin 2) 0 = 1 from rfl,
        ite_true, one_ne_zero, ite_false]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, show (1 : ℝ≥0∞) + 9 = 10 by norm_num,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  refine ⟨P, ?_⟩
  have hprob : ∀ S : Set (Fin 1 → Fin 2), (P.toMeasure S).toReal =
      (if (fun _ : Fin 1 ↦ (0 : Fin 2)) ∈ S then (1 / 10 : ℝ) else 0) +
        (if (fun _ : Fin 1 ↦ (1 : Fin 2)) ∈ S then (9 / 10 : ℝ) else 0) := fun S ↦ by
    rw [toReal_pmf_toMeasure_fintype_ce, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two,
      show (Equiv.funUnique (Fin 1) (Fin 2)).symm 0 = fun _ ↦ 0 by ext i; simp,
      show (Equiv.funUnique (Fin 1) (Fin 2)).symm 1 = fun _ ↦ 1 by ext i; simp]
    simp only [P, PMF.ofFintype_apply, Set.indicator_apply]
    split_ifs <;> first | contradiction | norm_num
  have hne0 : ({x : Fin 1 → Fin 2 | x 0 ≠ 0} : Set _) = {x | x 0 = 1} := by ext x; simp; omega
  have hne1 : ({x : Fin 1 → Fin 2 | x 0 ≠ 1} : Set _) = {x | x 0 = 0} := by ext x; simp; omega
  have hcond : ∀ (j v : Fin 2), (P.toMeasure[{x | f x = j} | {x | x 0 = v}]).toReal =
      (P.toMeasure ({x | x 0 = v} ∩ {x | f x = j})).toReal /
        (P.toMeasure {x | x 0 = v}).toReal := fun j v ↦ by
    rw [cond_apply (measurableSet_vote_eq_ce 0 v), ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_eq_div]
  have hvet0 : voterEffectTerm f P 0 0 = -1 := by
    rw [voterEffectTerm_def, hne0, hcond, hcond]; simp_rw [f, hprob]; norm_num
  have hcov0 : 4 * cov[indicatorOutcome f 0, indicatorVote 0 0; P.toMeasure] = -9 / 25 := by
    rw [cov_indicatorOutcome_indicatorVote_eq_sub]; simp_rw [f, hprob]; norm_num
  have hveff : voterEffect f P 0 = -2 := by
    rw [voterEffect_def, Fin.sum_univ_two, voterEffectTerm_def, voterEffectTerm_def,
      hne0, hne1, hcond, hcond, hcond, hcond]; simp_rw [f, hprob]; norm_num
  have hcovsum : 4 * ∑ j : Fin 2, cov[indicatorOutcome f j, indicatorVote 0 j; P.toMeasure] =
      -18 / 25 := by
    rw [Fin.sum_univ_two, cov_indicatorOutcome_indicatorVote_eq_sub,
      cov_indicatorOutcome_indicatorVote_eq_sub]; simp_rw [f, hprob]; norm_num
  exact ⟨fun j ↦ by fin_cases j <;> rw [hprob] <;> norm_num,
    hvet0, hcov0, by linarith, hveff, hcovsum, by linarith⟩

private def ceWeightsNat : Fin 5 → ℕ := ![31, 25, 20, 14, 10]

/-- Voter weights `![31/100, 25/100, 20/100, 14/100, 10/100]` for the 5-voter, 4-alternative
counterexample to Theorem 2.6(a) and the weighted-plurality covariance inequality. -/
noncomputable def thm1aCounterexampleWeights (i : Fin 5) : ℝ :=
  (ceWeightsNat i : ℝ) / 100

lemma thm1aCounterexampleWeights_apply :
    thm1aCounterexampleWeights 0 = 31 / 100 ∧ thm1aCounterexampleWeights 1 = 25 / 100 ∧
      thm1aCounterexampleWeights 2 = 20 / 100 ∧ thm1aCounterexampleWeights 3 = 14 / 100 ∧
      thm1aCounterexampleWeights 4 = 10 / 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [thm1aCounterexampleWeights, ceWeightsNat]

private def ceProf : Fin 20 → Fin 5 → Fin 4 := ![
  ![0, 0, 1, 2, 1], ![0, 0, 2, 1, 1], ![0, 1, 2, 2, 0], ![0, 1, 2, 2, 1],
  ![0, 1, 2, 2, 3], ![0, 1, 2, 3, 3], ![0, 1, 3, 2, 2], ![0, 1, 3, 2, 3],
  ![0, 2, 2, 1, 0], ![0, 2, 3, 1, 1], ![0, 2, 3, 3, 1], ![0, 3, 1, 2, 1],
  ![1, 0, 2, 2, 0], ![2, 0, 1, 1, 0], ![2, 0, 2, 0, 0], ![2, 0, 3, 3, 1],
  ![2, 1, 0, 3, 0], ![2, 1, 3, 0, 0], ![3, 0, 1, 1, 0], ![3, 0, 2, 2, 0]]

private def ceNum : Fin 20 → ℕ :=
  ![18, 8, 21, 128, 44, 48, 55, 43, 21, 149, 80, 5, 5, 13, 19, 162, 55, 1, 79, 46]

private def ceWin : Fin 20 → Fin 4 :=
  ![0, 0, 0, 1, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 2, 3, 2, 2, 0, 0]

/-- Explicit 20-point `PMF (Fin 5 → Fin 4)` counterexample to Theorem 2.6(a) and the
multi-alternative covariance inequality for weighted plurality. -/
noncomputable def thm1aCounterexamplePMF : PMF (Fin 5 → Fin 4) :=
  (PMF.ofFintype (fun u : Fin 20 ↦ (ceNum u : ℝ≥0∞) / 1000) (by
    have hsum : ∑ u : Fin 20, ceNum u = 1000 := by decide
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, Nat.cast_ofNat, ← div_eq_mul_inv,
      ENNReal.div_self (by norm_num) (by norm_num)])).map ceProf

private lemma toReal_thm1aCounterexamplePMF_measure (S : Set (Fin 5 → Fin 4)) :
    (thm1aCounterexamplePMF.toMeasure S).toReal =
      ∑ u : Fin 20, S.indicator (fun _ ↦ (ceNum u : ℝ) / 1000) (ceProf u) := by
  classical
  rw [toReal_pmf_toMeasure_fintype_ce]
  have hval : ∀ x : Fin 5 → Fin 4, (thm1aCounterexamplePMF x).toReal =
      ∑ u : Fin 20, if ceProf u = x then (ceNum u : ℝ) / 1000 else 0 := fun x ↦ by
    rw [thm1aCounterexamplePMF, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun u _ ↦ by
      simp only [PMF.ofFintype_apply]; split_ifs <;> simp [ENNReal.div_ne_top]]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [PMF.ofFintype_apply]
    by_cases hx : x = ceProf u
    · subst hx; simp [ENNReal.toReal_div]
    · simp [hx, Ne.symm hx]
  have hswap : ∀ x : Fin 5 → Fin 4,
      S.indicator (fun x ↦ ∑ u : Fin 20, if ceProf u = x then (ceNum u : ℝ) / 1000 else 0) x =
        ∑ u : Fin 20, if ceProf u = x then S.indicator (fun _ ↦ (ceNum u : ℝ) / 1000) x else 0 :=
    fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [hval, hswap]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦
    (Finset.sum_eq_single (ceProf u) (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)).trans (by simp)

private def ceATbl : Fin 5 → Fin 4 → ℕ :=
  ![![620, 5, 250, 125], ![350, 395, 250, 5], ![55, 115, 340, 490],
    ![20, 270, 365, 345], ![260, 550, 55, 135]]

private def ceBTbl : Fin 4 → ℕ := ![490, 128, 140, 242]

private def ceCTbl : Fin 5 → Fin 4 → ℕ :=
  ![![347, 0, 75, 0], ![169, 128, 21, 0], ![0, 0, 84, 242],
    ![0, 0, 44, 242], ![164, 128, 0, 0]]

private lemma ceStrict : ∀ (u : Fin 20) (b : Fin 4), b ≠ ceWin u →
    (∑ i : Fin 5 with ceProf u i = b, ceWeightsNat i) <
      (∑ i : Fin 5 with ceProf u i = ceWin u, ceWeightsNat i) := by decide

private lemma ceA_eq : ∀ (i : Fin 5) (j : Fin 4),
    (∑ u : Fin 20, if ceProf u i = j then ceNum u else 0) = ceATbl i j := by decide

private lemma ceB_eq : ∀ j : Fin 4,
    (∑ u : Fin 20, if ceWin u = j then ceNum u else 0) = ceBTbl j := by decide

private lemma ceC_eq : ∀ (i : Fin 5) (j : Fin 4),
    (∑ u : Fin 20, if ceWin u = j ∧ ceProf u i = j then ceNum u else 0) = ceCTbl i j := by decide

/-- Formalization Notes 1b and 2 (`plurality.tex:159, 196-205, 274, 282`): on `Fin 5 → Fin 4`
with weights `w = (31, 25, 20, 14, 10) / 100`, EVERY weighted plurality rule `f` with weights `w`
has `w`-weighted preference gap `≥ 549 / 10000` for alternative `0`, yet `P(f(X) = 0) = 49 / 100`,
every voter effect is strictly negative (`voterEffect f P i < 0`), and
`voterEffect f P i < 0 < 4 * ∑ j, cov[1_{f=j}, 1_{X_i=j}]`. -/
theorem counterexample_thm1a_and_wp_cov :
    (∀ i, 0 ≤ thm1aCounterexampleWeights i) ∧
      (∑ i, thm1aCounterexampleWeights i = 1) ∧
      IsWeightedPluralityWith thm1aCounterexampleWeights
        (pluralityTieBreak thm1aCounterexampleWeights : (Fin 5 → Fin 4) → Fin 4) ∧
      ∀ f : (Fin 5 → Fin 4) → Fin 4,
        IsWeightedPluralityWith thm1aCounterexampleWeights f →
          (∀ i j, 0 < (thm1aCounterexamplePMF.toMeasure {x | x i = j}).toReal ∧
            (thm1aCounterexamplePMF.toMeasure {x | x i = j}).toReal < 1) ∧
          (∀ b : Fin 4, b ≠ 0 →
            ∑ i, thm1aCounterexampleWeights i *
              (thm1aCounterexamplePMF.toMeasure {x | x i = 0}).toReal ≥
              ∑ i, thm1aCounterexampleWeights i *
                (thm1aCounterexamplePMF.toMeasure {x | x i = b}).toReal + 549 / 10000) ∧
          (thm1aCounterexamplePMF.toMeasure {x | f x = 0}).toReal = 49 / 100 ∧
          (∀ i : Fin 5, voterEffect f thm1aCounterexamplePMF i < 0) ∧
          (∀ i : Fin 5,
            0 < 4 * ∑ j : Fin 4,
              cov[indicatorOutcome f j, indicatorVote i j; thm1aCounterexamplePMF.toMeasure] ∧
            voterEffect f thm1aCounterexamplePMF i < 4 * ∑ j : Fin 4,
              cov[indicatorOutcome f j, indicatorVote i j; thm1aCounterexamplePMF.toMeasure]) := by
  have hw0 : ∀ i, 0 ≤ thm1aCounterexampleWeights i := fun i ↦ by
    fin_cases i <;> norm_num [thm1aCounterexampleWeights, ceWeightsNat]
  have hw1 : ∑ i : Fin 5, thm1aCounterexampleWeights i = 1 := by
    simp [thm1aCounterexampleWeights, ceWeightsNat, Fin.sum_univ_five]; norm_num
  refine ⟨hw0, hw1, pluralityTieBreak_isWeightedPluralityWith hw0 hw1, fun f hf ↦ ?_⟩
  have hf_eq : ∀ u : Fin 20, f (ceProf u) = ceWin u := fun u ↦ by
    by_contra hne
    have hle := hf.le_winner (ceProf u) (ceWin u)
    have hlt : voteWeight thm1aCounterexampleWeights (ceProf u) (f (ceProf u)) <
        voteWeight thm1aCounterexampleWeights (ceProf u) (ceWin u) := by
      simp only [voteWeight_apply, thm1aCounterexampleWeights, ← Finset.sum_div]; gcongr
      exact_mod_cast ceStrict u (f (ceProf u)) hne
    linarith
  have ha_bounds : ∀ i j, 0 < ceATbl i j ∧ ceATbl i j < 1000 := by decide
  have hc_le_b : ∀ i j, ceCTbl i j ≤ ceBTbl j := by decide
  have hgap_nat : ∀ b' : Fin 4, b' ≠ 0 →
      ∑ i : Fin 5, ceWeightsNat i * ceATbl i 0 ≥
        ∑ i : Fin 5, ceWeightsNat i * ceATbl i b' + 5490 := by decide
  have hp_xi : ∀ i j, (thm1aCounterexamplePMF.toMeasure {x | x i = j}).toReal =
      (ceATbl i j : ℝ) / 1000 := fun i j ↦ by
    rw [toReal_thm1aCounterexamplePMF_measure, ← ceA_eq i j, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : ceProf u i = j <;> simp [h]
  have hp_xine : ∀ i j, (thm1aCounterexamplePMF.toMeasure {x | x i ≠ j}).toReal =
      ((1000 - ceATbl i j : ℕ) : ℝ) / 1000 := fun i j ↦ by
    rw [show ({x : Fin 5 → Fin 4 | x i ≠ j} : Set (Fin 5 → Fin 4)) = ({x | x i = j})ᶜ from rfl,
      toReal_prob_compl_ce _ (measurableSet_vote_eq_ce i j), hp_xi,
      Nat.cast_sub (ha_bounds i j).2.le]
    ring
  have hp_f : ∀ j, (thm1aCounterexamplePMF.toMeasure {x | f x = j}).toReal =
      (ceBTbl j : ℝ) / 1000 := fun j ↦ by
    rw [toReal_thm1aCounterexamplePMF_measure, ← ceB_eq j, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : ceWin u = j <;> simp [hf_eq, h]
  have hp_inter_eq : ∀ i j, (thm1aCounterexamplePMF.toMeasure ({x | f x = j} ∩
      {x | x i = j})).toReal = (ceCTbl i j : ℝ) / 1000 := fun i j ↦ by
    rw [toReal_thm1aCounterexamplePMF_measure, ← ceC_eq i j, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ ↦ by
      by_cases h1 : ceWin u = j <;> by_cases h2 : ceProf u i = j <;> simp [hf_eq, h1, h2]
  have hp_inter_ne : ∀ i j, (thm1aCounterexamplePMF.toMeasure ({x | f x = j} ∩
      {x | x i ≠ j})).toReal = ((ceBTbl j - ceCTbl i j : ℕ) : ℝ) / 1000 := fun i j ↦ by
    have hsplit : (thm1aCounterexamplePMF.toMeasure {x | f x = j}).toReal =
        (thm1aCounterexamplePMF.toMeasure ({x | f x = j} ∩ {x | x i = j})).toReal +
          (thm1aCounterexamplePMF.toMeasure ({x | f x = j} ∩ {x | x i ≠ j})).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), show {x : Fin 5 →
          Fin 4 | f x = j} ∩ {x | x i ≠ j} = {x | f x = j} \ {x | x i = j} from rfl,
        measure_inter_add_sdiff {x : Fin 5 → Fin 4 | f x = j} (measurableSet_vote_eq_ce i j)]
    rw [hp_f, hp_inter_eq, Nat.cast_sub (hc_le_b i j)] at *; linarith
  have hcov_eq : ∀ i j,
      cov[indicatorOutcome f j, indicatorVote i j; thm1aCounterexamplePMF.toMeasure] =
        (1000 * (ceCTbl i j : ℝ) - (ceBTbl j : ℝ) * (ceATbl i j : ℝ)) / 1000000 := fun i j ↦ by
    rw [cov_indicatorOutcome_indicatorVote_eq_sub, hp_inter_eq, hp_f, hp_xi]; ring
  have hterm_eq : ∀ i j, voterEffectTerm f thm1aCounterexamplePMF i j =
      (1000 * (ceCTbl i j : ℝ) - (ceBTbl j : ℝ) * (ceATbl i j : ℝ)) /
        ((ceATbl i j : ℝ) * (1000 - (ceATbl i j : ℝ))) := fun i j ↦ by
    have ha1 : (0 : ℝ) < (ceATbl i j : ℝ) := by exact_mod_cast (ha_bounds i j).1
    have ha2 : (0 : ℝ) < 1000 - ceATbl i j := sub_pos.mpr (by exact_mod_cast (ha_bounds i j).2)
    rw [voterEffectTerm_def, cond_apply (measurableSet_vote_eq_ce i j),
      cond_apply (measurableSet_vote_ne_ce i j), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, inv_mul_eq_div, Set.inter_comm
      {x : Fin 5 → Fin 4 | x i = j}, Set.inter_comm {x : Fin 5 → Fin 4 | x i ≠ j}, hp_inter_eq,
      hp_xi, hp_inter_ne, hp_xine, Nat.cast_sub (hc_le_b i j), Nat.cast_sub (ha_bounds i j).2.le]
    field_simp [ha1.ne', ha2.ne']; ring
  have heff_neg_all : ∀ i : Fin 5, voterEffect f thm1aCounterexamplePMF i < 0 := fun i ↦ by
    rw [voterEffect_def, Fin.sum_univ_four, hterm_eq, hterm_eq, hterm_eq, hterm_eq]
    fin_cases i <;> norm_num [ceATbl, ceBTbl, ceCTbl]
  refine ⟨fun i j ↦ ?_, fun b' hb' ↦ ?_, by rw [hp_f]; norm_num [ceBTbl], heff_neg_all,
      fun i ↦ ?_⟩
  · rw [hp_xi]; exact ⟨div_pos (by exact_mod_cast (ha_bounds i j).1) (by norm_num),
      (div_lt_one (by norm_num)).mpr (by exact_mod_cast (ha_bounds i j).2)⟩
  · have hgapR : ∑ i : Fin 5, (ceWeightsNat i : ℝ) * ceATbl i b' + 5490 ≤
        ∑ i : Fin 5, (ceWeightsNat i : ℝ) * ceATbl i 0 := by exact_mod_cast hgap_nat b' hb'
    have hsum_eq : ∀ j, ∑ i : Fin 5, (ceWeightsNat i : ℝ) / 100 * ((ceATbl i j : ℝ) / 1000) =
        (∑ i : Fin 5, (ceWeightsNat i : ℝ) * ceATbl i j) / 100000 := fun j ↦ by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [thm1aCounterexampleWeights, hp_xi]; rw [hsum_eq 0, hsum_eq b']; linarith
  · have hcov_i : 0 < 4 * ∑ j : Fin 4,
        cov[indicatorOutcome f j, indicatorVote i j; thm1aCounterexamplePMF.toMeasure] := by
      rw [Fin.sum_univ_four, hcov_eq, hcov_eq, hcov_eq, hcov_eq]
      fin_cases i <;> norm_num [ceATbl, ceBTbl, ceCTbl]
    exact ⟨hcov_i, (heff_neg_all i).trans hcov_i⟩

/-- Direct refutation of the literal signed-effect Theorem 2.6(a) (`plurality.tex:196-205`):
even restricting to neutral weighted plurality functions and full-support marginal distributions
(`0 < P(X_i = j) < 1`), there is no `τ > 0` for `δ = 549 / 10000` and `ε = 1 / 2` guaranteeing
`1 - ε ≤ P(f(X) ∈ A)` whenever `voterEffect f P i ≤ τ` for all voters `i`. -/
theorem disproof_thm1a_literal :
    ¬ (∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ τ > (0 : ℝ),
      ∀ (n k : ℕ) (w : Fin n → ℝ) (f : (Fin n → Fin k) → Fin k),
        IsNeutral f → IsWeightedPluralityWith w f →
        ∀ (P : PMF (Fin n → Fin k)),
          (∀ i j, 0 < (P.toMeasure {x | x i = j}).toReal ∧
            (P.toMeasure {x | x i = j}).toReal < 1) →
          ∀ (A : Finset (Fin k)), A.Nonempty →
            (∀ i : Fin n, voterEffect f P i ≤ τ) →
            (∀ a ∈ A, ∀ b ∉ A,
              ∑ i : Fin n, w i * (P.toMeasure {x | x i = a}).toReal ≥
                ∑ i : Fin n, w i * (P.toMeasure {x | x i = b}).toReal + δ) →
            1 - ε ≤ (P.toMeasure {x | f x ∈ A}).toReal) := by
  intro hthm
  obtain ⟨τ, hτ, hclaim⟩ := hthm (549 / 10000) (by norm_num) (1 / 2) (by norm_num)
  obtain ⟨_, _, hwp, hprop⟩ := counterexample_thm1a_and_wp_cov
  let f : (Fin 5 → Fin 4) → Fin 4 := pluralityTieBreak thm1aCounterexampleWeights
  have hneut : IsNeutral f := isNeutral_pluralityTieBreak thm1aCounterexampleWeights
  obtain ⟨hmarg, hgap, hprob, heff, _⟩ := hprop f hwp
  have hres := hclaim 5 4 thm1aCounterexampleWeights f hneut hwp thm1aCounterexamplePMF hmarg
    {0} (Finset.singleton_nonempty 0)
    (fun i ↦ (heff i).le.trans hτ.le)
    (fun a ha b hb ↦ by
      rw [Finset.mem_singleton] at ha hb
      subst ha
      exact hgap b hb)
  simp only [Finset.mem_singleton] at hres
  linarith

/-- Formalization Note 3 (`plurality.tex:172`): under a full-support unanimous distribution on
`k = 2` alternatives, the voter effect of `unweightedPlurality` is `k = 2`, not `1`. -/
theorem counterexample_unanimous_effect :
    let P : PMF (Fin 2 → Fin 2) := unanimousPMF (uniformFinPMF 2)
    let f := unweightedPlurality (n := 2) (α := Fin 2)
    IsWeightedPlurality f ∧
      (∀ (i j : Fin 2), P.toMeasure {x | x i = j} ≠ 0 ∧ P.toMeasure {x | x i ≠ j} ≠ 0) ∧
      (∀ i : Fin 2, P.toMeasure {x | ∀ l : Fin 2, x l = x i} = 1) ∧
      voterEffect f P 0 = 2 ∧
      voterEffect f P 0 ≠ 1 := by
  intro P f
  have hf : IsWeightedPlurality f :=
    (isWeightedPluralityWith_unweightedPlurality (n := 2) (α := Fin 2)).isWeightedPlurality
  have hμpos : ∀ j : Fin 2, uniformFinPMF 2 j ≠ 0 := fun j ↦ by simp [uniformFinPMF_apply]
  have heff : voterEffect f P 0 = 2 := by
    simpa using (voterEffect_unanimous_eq_card (uniformFinPMF 2) f hf 0 (by simp) hμpos).1
  refine ⟨hf, fun i j ↦ ⟨?_, ?_⟩, fun i ↦ ?_, heff, by linarith⟩
  · rw [toMeasure_unanimousPMF, tsum_eq_single j (fun a ha ↦ by simp [ha])]; simp
  · rw [toMeasure_unanimousPMF, tsum_eq_single (1 - j) fun a ha ↦ by
      simp [show a = j by fin_cases j <;> fin_cases a <;> simp_all]]
    fin_cases j <;> simp
  · rw [toMeasure_unanimousPMF]
    simp_rw [show ∀ a : Fin 2, ({x : Fin 2 → Fin 2 | ∀ l : Fin 2, x l = x i}).indicator
      (fun _ ↦ uniformFinPMF 2 a) (fun _ ↦ a) = uniformFinPMF 2 a from fun a ↦ by simp]
    exact (uniformFinPMF 2).tsum_coe

/-- Formalization Note 4 (`plurality.tex:207`): without `IsNeutral f`, Theorem 2.6(b) fails. Here
`f : (Fin 3 → Fin 2) → Fin 2` is surjective and not a weighted plurality rule, yet for every
distinct pair `(a, b)`, no distribution supported on `f⁻¹(a)` satisfies `P(X_i = b) > P(X_i = a)`
for all voters `i`. -/
theorem counterexample_thm1b_non_neutral :
    let f : (Fin 3 → Fin 2) → Fin 2 := fun x ↦
      if (x 1 = 1 ∧ x 2 = 1) ∨ (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0) then 1 else 0
    Function.Surjective f ∧ ¬ IsWeightedPlurality f ∧
      ∀ (a b : Fin 2), a ≠ b → ¬ ∃ P : PMF (Fin 3 → Fin 2),
        P.toMeasure {x | f x = a} = 1 ∧
          ∀ i : Fin 3, P.toMeasure {x | x i = a} < P.toMeasure {x | x i = b} := by
  intro f
  refine ⟨fun y ↦ by fin_cases y <;> [exact ⟨![0, 0, 0], by decide⟩; exact ⟨![1, 1, 1], by decide⟩],
      ?_, ?_⟩
  · intro hwp; obtain ⟨w, hw⟩ := isWeightedPlurality_iff.mp hwp
    have h1 := hw.le_of_eq (x := ![1, 0, 1]) (by decide : f ![1, 0, 1] = 0) 1
    have h2 := hw.le_of_eq (x := ![1, 1, 0]) (by decide : f ![1, 1, 0] = 0) 1
    have h3 := hw.le_of_eq (x := ![1, 0, 0]) (by decide : f ![1, 0, 0] = 1) 0
    simp only [voteWeight_apply, Finset.sum_filter, Fin.sum_univ_three] at h1 h2 h3
    norm_num at h1 h2 h3
    have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.sum_eq_one
    linarith [hw.nonneg 0, hw.nonneg 1, hw.nonneg 2]
  · rintro a b hab ⟨P, hP1, hPmarg⟩
    have hsupp : P.support ⊆ {x | f x = a} :=
      (P.toMeasure_apply_eq_one_iff (Set.toFinite _).measurableSet).mp hP1
    have hPsum : ∑ x : Fin 3 → Fin 2, (P x).toReal = 1 := by
      simpa using (toReal_pmf_toMeasure_fintype_ce P Set.univ).symm
    have hp_marg : ∀ i : Fin 3, (P.toMeasure {x | x i = 0}).toReal +
        (P.toMeasure {x | x i = 1}).toReal = 1 := fun i ↦ by
      rw [show ({x : Fin 3 → Fin 2 | x i = 1} : Set _) = ({x | x i = 0})ᶜ by
        ext x; simp; omega, toReal_prob_compl_ce _ (measurableSet_vote_eq_ce i 0)]; ring
    have hm_lt : ∀ i : Fin 3,
        (P.toMeasure {x | x i = a}).toReal < (P.toMeasure {x | x i = b}).toReal := fun i ↦
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (hPmarg i)
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · exact hab rfl
    · have h12 : (P.toMeasure {x | x 1 = 1}).toReal + (P.toMeasure {x | x 2 = 1}).toReal ≤ 1 := by
        simp_rw [toReal_pmf_toMeasure_fintype_ce]; rw [← Finset.sum_add_distrib, ← hPsum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx : x ∈ P.support
        · have hfx : f x = 0 := hsupp hx
          have hnot : ¬ (x 1 = 1 ∧ x 2 = 1) := fun ⟨h1, h2⟩ ↦ by simp [f, h1, h2] at hfx
          by_cases h1 : x 1 = 1 <;> by_cases h2 : x 2 = 1
          · exact absurd ⟨h1, h2⟩ hnot
          all_goals simp [h1, h2, ENNReal.toReal_nonneg]
        · simp [show P x = 0 by simpa [PMF.mem_support_iff] using hx, Set.indicator_apply]
      linarith [hm_lt 1, hm_lt 2, hp_marg 1, hp_marg 2]
    · have h012 : 2 * (P.toMeasure {x | x 0 = 1}).toReal +
          (P.toMeasure {x | x 1 = 1}).toReal + (P.toMeasure {x | x 2 = 1}).toReal ≥ 2 := by
        simp_rw [toReal_pmf_toMeasure_fintype_ce, Finset.mul_sum, ← Finset.sum_add_distrib]
        calc ∑ x : Fin 3 → Fin 2, (2 * {x | x 0 = 1}.indicator (fun x ↦ (P x).toReal) x +
              {x | x 1 = 1}.indicator (fun x ↦ (P x).toReal) x +
              {x | x 2 = 1}.indicator (fun x ↦ (P x).toReal) x)
            ≥ ∑ x : Fin 3 → Fin 2, 2 * (P x).toReal := Finset.sum_le_sum fun x _ ↦ by
              by_cases hx : x ∈ P.support
              · have hfx : f x = 1 := hsupp hx
                have hcond : (x 1 = 1 ∧ x 2 = 1) ∨ (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0) := by
                  dsimp [f] at hfx; split_ifs at hfx with hc <;> [exact hc; contradiction]
                rcases hcond with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
                · by_cases h0 : x 0 = 1 <;> simp [h0, h1, h2] <;>
                    linarith [ENNReal.toReal_nonneg (a := P x)]
                · simp [h0, h1, h2]
              · simp [show P x = 0 by simpa [PMF.mem_support_iff] using hx, Set.indicator_apply]
          _ = 2 := by rw [← Finset.mul_sum, hPsum, mul_one]
      linarith [hm_lt 0, hm_lt 1, hm_lt 2, hp_marg 0, hp_marg 1, hp_marg 2]
    · exact hab rfl

/-- Formalization Note 5 (`plurality.tex:308-312`): Proposition 2.7 fails when the
conditions `w_i ≥ 0` and `∑ w_i = 1` are omitted. On `Fin 3 → Fin 2`, `antiMajority x := 1 -
simpleMajority x` is neutral and not a weighted plurality rule, yet `w = fun _ ↦ -1` (`w ≠ 0`)
satisfies the weight inequality whenever `antiMajority` outputs `1` (or `0`). -/
theorem counterexample_prop_fair_missing_weight_conds :
    let antiMajority : (Fin 3 → Fin 2) → Fin 2 := fun x ↦ 1 - simpleMajority x
    IsNeutral antiMajority ∧ ¬ IsWeightedPlurality antiMajority ∧
      ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
        (∀ x, antiMajority x = 1 → voteWeight w x 0 ≤ voteWeight w x 1) ∧
        (∀ x, antiMajority x = 0 → voteWeight w x 1 ≤ voteWeight w x 0) := by
  intro antiMajority
  have hneut : IsNeutral antiMajority := by
    rw [isNeutral_fin_two_iff]; intro x; have hsm := (isNeutral_fin_two_iff
      (simpleMajority (n := 3))).mp (isNeutral_simpleMajority (by decide : Odd 3)) x
    dsimp [antiMajority]; rw [hsm]
  have hnot_wp : ¬ IsWeightedPlurality antiMajority := fun hwp ↦ by
    have h0 := hwp.apply_const 0
    have hsm0 : simpleMajority (fun _ : Fin 3 ↦ (0 : Fin 2)) = 0 := by
      rw [simpleMajority_def]; decide
    dsimp [antiMajority] at h0; rw [hsm0] at h0; revert h0; decide
  refine ⟨hneut, hnot_wp, fun _ ↦ -1, fun hw ↦ by
      have : (-1 : ℝ) = 0 := congr_fun hw 0; norm_num at this, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [antiMajority] at hx; rw [simpleMajority_def] at hx; split_ifs at hx with hlt
    · simp at hx
    · simp only [voteWeight_apply, Finset.sum_const, nsmul_eq_mul]
      linarith [show ((Finset.univ.filter fun i : Fin 3 ↦ x i = 1).card : ℝ) ≤
        ((Finset.univ.filter fun i : Fin 3 ↦ x i = 0).card : ℝ) from
        by exact_mod_cast not_lt.mp hlt]
  · dsimp [antiMajority] at hx; rw [simpleMajority_def] at hx; split_ifs at hx with hlt
    · simp only [voteWeight_apply, Finset.sum_const, nsmul_eq_mul]
      linarith [show ((Finset.univ.filter fun i : Fin 3 ↦ x i = 0).card : ℝ) ≤
        ((Finset.univ.filter fun i : Fin 3 ↦ x i = 1).card : ℝ) from by exact_mod_cast hlt.le]
    · simp at hx

end ErrataCounterexamples

end Papers.arxiv_1106_5423
