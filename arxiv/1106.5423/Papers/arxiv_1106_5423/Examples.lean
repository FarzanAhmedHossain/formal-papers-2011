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
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Data.Nat.Choose.Central

/-!
# Examples of Voter Effect for Weighted Plurality

This module formalizes Example 2.5 (`plurality.tex:162-189`) from Joe Neeman, *A law of large
numbers for weighted plurality* (`arXiv:1106.5423v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1106_5423.unanimousPMF`, `Papers.arxiv_1106_5423.uniformFinPMF`,
  `Papers.arxiv_1106_5423.uniformProdPMF`: unanimous and uniform product distributions.
- `Papers.arxiv_1106_5423.voterEffect_eq_zero_of_prodPMF_indep`,
  `Papers.arxiv_1106_5423.voterEffect_eq_zero_of_prodPMF_indep_all`: vanishing effect when
  `f` is independent of voter `i` under a product measure.
- `Papers.arxiv_1106_5423.voterEffectTerm_unanimous_eq_one`,
  `Papers.arxiv_1106_5423.voterEffect_unanimous_eq_card`,
  `Papers.arxiv_1106_5423.voterEffect_unanimous_eq_card_of_prob_const`: unanimous distribution
  effect (`1` per term, total `k`).
- `Papers.arxiv_1106_5423.unweightedPlurality_uniform_voterAbsEffect_le`,
  `Papers.arxiv_1106_5423.unweightedPlurality_uniform_voterEffect_le`: `O(1 / √n)` effect
  bound under independent uniform votes on `Fin k`.
- `Papers.arxiv_1106_5423.unweightedPlurality_biased_cond_prob_ge`,
  `Papers.arxiv_1106_5423.unweightedPlurality_biased_voterAbsEffect_le`: exponential Hoeffding
  effect bound `O(exp (-δ^2 n / 4))` under independent biased votes.

## Source correspondence

From `plurality.tex` (`arXiv:1106.5423v1`):
- Section 2.2, Example 2.5 (`plurality.tex:162-189`).
-/

public section

namespace Papers.arxiv_1106_5423

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Auxiliary Product-Measure and Support-Conditioning Helpers -/

section Helpers

private lemma measurableSet_vote_eq {ι α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (i : ι) (j : α) : MeasurableSet {x : ι → α | x i = j} :=
  (measurableSet_singleton j).preimage (measurable_pi_apply i)

private lemma measurableSet_vote_ne {ι α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (i : ι) (j : α) : MeasurableSet {x : ι → α | x i ≠ j} :=
  (measurableSet_vote_eq i j).compl

private lemma toReal_pmf_toMeasure_fintype {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : PMF X) (S : Set X) :
    (P.toMeasure S).toReal = ∑ x : X, S.indicator (fun x ↦ (P x).toReal) x := by
  classical
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun x _ ↦ by
    by_cases hx : x ∈ S <;> simp [hx, P.apply_ne_top x]]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]

private lemma toReal_prob_compl {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {S : Set X} (hS : MeasurableSet S) :
    (μ Sᶜ).toReal = 1 - (μ S).toReal := by
  rw [prob_compl_eq_one_sub hS, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]

private lemma toReal_ne_zero_of_measure_ne {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {S : Set X} (h : μ S ≠ 0) : (μ S).toReal ≠ 0 :=
  fun hz ↦ by rw [ENNReal.toReal_eq_zero_iff] at hz; exact hz.elim h (measure_ne_top μ S)

/-- Any weighted plurality function returns `a` on the unanimous profile `fun _ ↦ a`. -/
theorem IsWeightedPlurality.apply_const {ι α : Type*} [Fintype ι] [DecidableEq α]
    {f : (ι → α) → α} (hf : IsWeightedPlurality f) (a : α) : f (fun _ ↦ a) = a := by
  obtain ⟨w, hw⟩ := isWeightedPlurality_iff.mp hf
  by_contra hne
  have hle := hw.le_winner (fun _ ↦ a) a
  have h1 : voteWeight w (fun _ : ι ↦ a) a = 1 := by
    rw [voteWeight_apply]; simpa using hw.sum_eq_one
  have h0 : voteWeight w (fun _ : ι ↦ a) (f (fun _ ↦ a)) = 0 := by
    rw [voteWeight_apply]; exact Finset.sum_eq_zero fun i hi ↦
      absurd (Finset.mem_filter.mp hi).2 (Ne.symm hne)
  linarith

/-- On finite types, the measure of `ProbabilityTheory.prodPMF marginals` equals the product
measure `MeasureTheory.Measure.pi` of the marginal measures. -/
theorem toMeasure_prodPMF {ι : Type*} [Fintype ι] {Θ : ι → Type*}
    [∀ i, Fintype (Θ i)] [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]
    (marginals : ∀ i, PMF (Θ i)) :
    (ProbabilityTheory.prodPMF marginals).toMeasure =
      MeasureTheory.Measure.pi fun i ↦ (marginals i).toMeasure := by
  refine Measure.ext_of_singleton fun θ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton θ), prodPMF_apply,
    Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦
    (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (θ i))).symm

private lemma toReal_prodPMF_inter_finset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (marginals : ι → PMF α) (i : ι) (S : Finset α) (E : Set (ι → α)) :
    ((ProbabilityTheory.prodPMF marginals).toMeasure ({x | x i ∈ S} ∩ E)).toReal =
      ∑ v ∈ S, (marginals i v).toReal *
        ((ProbabilityTheory.prodPMF (fun l : {l : ι // l ≠ i} ↦ marginals l.1)).toMeasure
          {θo | extendProfile i v θo ∈ E}).toReal := by
  classical
  rw [toReal_pmf_toMeasure_fintype, sum_typeProfile_eq_sum_otherTypes i,
    ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [toReal_pmf_toMeasure_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θo _ ↦ ?_
    by_cases hmem : extendProfile i v θo ∈ E
    · simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq,
        extendProfile_self, hv, hmem, and_self, ite_true]
      rw [← PMF.toProbDist_apply, toProbDist_prodPMF, prodTypeDist_extendProfile,
        otherTypeDist_apply]; simp only [PMF.toProbDist_apply]; rw [← toReal_prodPMF_apply]
    · simp [hmem]
  · exact fun v _ hvS ↦ Finset.sum_eq_zero fun θo _ ↦ by
      rw [Set.indicator_of_notMem fun h ↦ hvS (by simpa [extendProfile_self] using h.1)]

private lemma toReal_prodPMF_vote_eq {ι α : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (marginals : ι → PMF α) (i : ι) (j : α) :
    ((ProbabilityTheory.prodPMF marginals).toMeasure {x | x i = j}).toReal =
      (marginals i j).toReal := by
  classical
  rw [show ({x : ι → α | x i = j} : Set (ι → α)) = {x | x i ∈ ({j} : Finset α)} ∩ Set.univ by
    ext x; simp, toReal_prodPMF_inter_finset]; simp

private lemma toReal_prodPMF_vote_ne {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (marginals : ι → PMF α) (i : ι) (j : α) :
    ((ProbabilityTheory.prodPMF marginals).toMeasure {x | x i ≠ j}).toReal =
      ∑ a ∈ Finset.univ.erase j, (marginals i a).toReal := by
  classical
  rw [show ({x : ι → α | x i ≠ j} : Set (ι → α)) = {x | x i ∈ Finset.univ.erase j} ∩ Set.univ
    by ext x; simp, toReal_prodPMF_inter_finset]; simp

private lemma toReal_cond_prodPMF_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (marginals : ι → PMF α) (i : ι) (v : α)
    (hv : (marginals i v).toReal ≠ 0) (E : Set (ι → α)) :
    ((ProbabilityTheory.prodPMF marginals).toMeasure[E | {x | x i = v}]).toReal =
      ((ProbabilityTheory.prodPMF (fun l : {l : ι // l ≠ i} ↦ marginals l.1)).toMeasure
        {θo | extendProfile i v θo ∈ E}).toReal := by
  classical
  rw [cond_apply (measurableSet_vote_eq i v), ENNReal.toReal_mul, ENNReal.toReal_inv,
    inv_mul_eq_div, toReal_prodPMF_vote_eq, show ({x : ι → α | x i = v} ∩ E : Set (ι → α)) =
      {x | x i ∈ ({v} : Finset α)} ∩ E by ext x; simp, toReal_prodPMF_inter_finset,
    Finset.sum_singleton, mul_div_cancel_left₀ _ hv]

end Helpers

/-! ### Part A: Example 2.5 -/

section Example2Indep

private lemma prodPMF_cond_indep_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (marginals : ι → PMF α) (f : (ι → α) → α) (i : ι) (j : α)
    (hf : ∀ x a', f (Function.update x i a') = f x) :
    let P := ProbabilityTheory.prodPMF marginals
    let P' := ProbabilityTheory.prodPMF (fun l : {l : ι // l ≠ i} ↦ marginals l.1)
    let p₀ := (P'.toMeasure {θo | f (extendProfile i j θo) = j}).toReal
    (P.toMeasure {x | x i = j} ≠ 0 →
      (P.toMeasure[{x | f x = j} | {x | x i = j}]).toReal = p₀) ∧
    (P.toMeasure {x | x i ≠ j} ≠ 0 →
      (P.toMeasure[{x | f x = j} | {x | x i ≠ j}]).toReal = p₀) := by
  classical
  intro P P' p₀
  have hf_ext : ∀ (a : α) (θo : OtherTypes (fun _ : ι ↦ α) i),
      f (extendProfile i a θo) = f (extendProfile i j θo) := fun a θo ↦ by
    have hupd : Function.update (extendProfile i j θo) i a = extendProfile i a θo := by
      rw [← extendProfile_restrictOther_eq_update, restrictOther_extendProfile]
    rw [← hupd, hf]
  refine ⟨fun hne0 ↦ ?_, fun hne0 ↦ ?_⟩
  · have hv := toReal_ne_zero_of_measure_ne P.toMeasure hne0
    rw [toReal_prodPMF_vote_eq] at hv
    exact toReal_cond_prodPMF_eq marginals i j hv {x | f x = j}
  · have hden_ne := toReal_ne_zero_of_measure_ne P.toMeasure hne0
    rw [toReal_prodPMF_vote_ne] at hden_ne
    have hset : ({x : ι → α | x i ≠ j} ∩ {x | f x = j} : Set (ι → α)) =
        {x | x i ∈ Finset.univ.erase j} ∩ {x | f x = j} := by ext x; simp
    rw [cond_apply (measurableSet_vote_ne i j), ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_eq_div, hset, toReal_prodPMF_inter_finset, toReal_prodPMF_vote_ne]
    simp_rw [Set.mem_ofPred_eq, hf_ext]; rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hden_ne]

/-- If `P = prodPMF marginals` is a product measure and `f` does not depend on coordinate `i`,
then `voterEffectTerm f P i j = 0` whenever `{x | x i = j}` and `{x | x i ≠ j}` have nonzero
measure. -/
theorem voterEffect_eq_zero_of_prodPMF_indep {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (marginals : ι → PMF α) (f : (ι → α) → α) (i : ι) (j : α)
    (hf : ∀ x a', f (Function.update x i a') = f x)
    (hpos : (ProbabilityTheory.prodPMF marginals).toMeasure {x | x i = j} ≠ 0)
    (hcompl : (ProbabilityTheory.prodPMF marginals).toMeasure {x | x i ≠ j} ≠ 0) :
    voterEffectTerm f (ProbabilityTheory.prodPMF marginals) i j = 0 := by
  have ⟨h1, h2⟩ := prodPMF_cond_indep_eq marginals f i j hf
  rw [voterEffectTerm_def, h1 hpos, h2 hcompl, sub_self]

/-- If `P = prodPMF marginals` is a product measure, `f` does not depend on coordinate `i`, and
every alternative has non-degenerate marginal probability at coordinate `i`, then `voterEffect`,
`voterAbsEffect`, and `voterPosEffect` all vanish at `i`. -/
theorem voterEffect_eq_zero_of_prodPMF_indep_all {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (marginals : ι → PMF α) (f : (ι → α) → α) (i : ι)
    (hf : ∀ x a', f (Function.update x i a') = f x)
    (hnondeg : ∀ j : α, (ProbabilityTheory.prodPMF marginals).toMeasure {x | x i = j} ≠ 0 ∧
      (ProbabilityTheory.prodPMF marginals).toMeasure {x | x i ≠ j} ≠ 0) :
    voterEffect f (ProbabilityTheory.prodPMF marginals) i = 0 ∧
      voterAbsEffect f (ProbabilityTheory.prodPMF marginals) i = 0 ∧
      voterPosEffect f (ProbabilityTheory.prodPMF marginals) i = 0 := by
  have hterm : ∀ j : α, voterEffectTerm f (ProbabilityTheory.prodPMF marginals) i j = 0 :=
    fun j ↦ voterEffect_eq_zero_of_prodPMF_indep marginals f i j hf
      (hnondeg j).1 (hnondeg j).2
  refine ⟨?_, ?_, ?_⟩ <;> simp [voterEffect_def, voterAbsEffect_def, voterPosEffect_def, hterm]

end Example2Indep

section Example2Unanimous

/-- Unanimous product-space distribution `μ.bind fun a ↦ PMF.pure (fun _ ↦ a)` supported on
constant profiles `X₁ = ⋯ = Xₙ`. -/
noncomputable def unanimousPMF {ι α : Type*} (μ : PMF α) : PMF (ι → α) :=
  μ.bind fun a ↦ PMF.pure (fun _ ↦ a)

lemma unanimousPMF_def {ι α : Type*} (μ : PMF α) :
    unanimousPMF (ι := ι) μ = μ.bind fun a ↦ PMF.pure (fun _ ↦ a) := by rfl

@[simp]
lemma unanimousPMF_apply_const {ι α : Type*} [Nonempty ι] (μ : PMF α) (a : α) :
    unanimousPMF (ι := ι) μ (fun _ ↦ a) = μ a := by
  classical
  rw [unanimousPMF_def, PMF.bind_apply, tsum_eq_single a]
  · simp
  · intro b hb; obtain ⟨i₀⟩ := ‹Nonempty ι›; simp [PMF.pure_apply, show (fun _ : ι ↦ a) ≠
      (fun _ ↦ b) from fun h ↦ hb (congr_fun h i₀).symm]

lemma toMeasure_unanimousPMF {ι α : Type*} [Countable ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (s : Set (ι → α)) :
    (unanimousPMF (ι := ι) μ).toMeasure s =
      ∑' a : α, s.indicator (fun _ ↦ μ a) (fun _ : ι ↦ a) := by
  classical
  rw [PMF.toMeasure_apply_eq_toOuterMeasure, unanimousPMF_def, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun a ↦ ?_
  rw [PMF.toOuterMeasure_pure_apply, Set.indicator_apply]; split_ifs <;> simp

/-- Under the unanimous distribution `unanimousPMF μ`, any rule `f` returning `a` on constant
profiles `fun _ ↦ a` has `P(f(X) = j | X_i = j) = 1`, `P(f(X) = j | X_i ≠ j) = 0`, and
`voterEffectTerm f (unanimousPMF μ) i j = 1` whenever `μ j ≠ 0` and `μ.toMeasure {a | a ≠ j} ≠ 0`.
-/
theorem voterEffectTerm_unanimous_eq_one_of_apply_const {ι α : Type*} [Countable ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (f : (ι → α) → α) (i : ι) (j : α)
    (hf : ∀ a : α, f (fun _ ↦ a) = a) (hμj : μ j ≠ 0)
    (hμne : μ.toMeasure {a | a ≠ j} ≠ 0) :
    (unanimousPMF (ι := ι) μ).toMeasure[{x | f x = j} | {x | x i = j}] = 1 ∧
      (unanimousPMF (ι := ι) μ).toMeasure[{x | f x = j} | {x | x i ≠ j}] = 0 ∧
      voterEffectTerm f (unanimousPMF (ι := ι) μ) i j = 1 := by
  classical
  let P := unanimousPMF (ι := ι) μ
  have h1 : P.toMeasure {x | x i = j} = μ j := by
    rw [toMeasure_unanimousPMF, tsum_eq_single j] <;> simp +contextual
  have hinter1 : P.toMeasure ({x | x i = j} ∩ {x | f x = j}) = μ j := by
    rw [toMeasure_unanimousPMF, tsum_eq_single j] <;> simp +contextual [hf j]
  have hne : P.toMeasure {x | x i ≠ j} = μ.toMeasure {a | a ≠ j} := by
    rw [toMeasure_unanimousPMF, show ({a : α | a ≠ j} : Set α) = ({j} : Set α)ᶜ from rfl,
      PMF.toMeasure_apply μ (measurableSet_singleton j).compl]
    exact tsum_congr fun a ↦ by simp [Set.indicator_apply]
  have hPne : P.toMeasure {x | x i ≠ j} ≠ 0 := hne ▸ hμne
  have hinter_ne : P.toMeasure ({x | x i ≠ j} ∩ {x | f x ≠ j}) = P.toMeasure {x | x i ≠ j} := by
    rw [toMeasure_unanimousPMF, toMeasure_unanimousPMF]
    exact tsum_congr fun a ↦ by by_cases ha : a = j <;> simp [ha, hf a]
  have hsum : P.toMeasure ({x | x i ≠ j} ∩ {x | f x ≠ j}) +
      P.toMeasure ({x | x i ≠ j} ∩ {x | f x = j}) = P.toMeasure {x | x i ≠ j} := by
    rw [toMeasure_unanimousPMF, toMeasure_unanimousPMF, toMeasure_unanimousPMF, ← tsum_add]
    exact tsum_congr fun a ↦ by by_cases ha : a = j <;> simp [ha, hf a]
  have hcond1 : P.toMeasure[{x | f x = j} | {x | x i = j}] = 1 := by
    rw [cond_apply (measurableSet_vote_eq i j), h1, hinter1,
      ENNReal.inv_mul_cancel hμj (μ.apply_ne_top j)]
  have hcond0 : P.toMeasure[{x | f x = j} | {x | x i ≠ j}] = 0 := by
    have hadd : P.toMeasure[{x | f x = j} | {x | x i ≠ j}] + 1 = 0 + 1 := by
      calc P.toMeasure[{x | f x = j} | {x | x i ≠ j}] + 1
          = (P.toMeasure {x | x i ≠ j})⁻¹ * (P.toMeasure ({x | x i ≠ j} ∩ {x | f x ≠ j}) +
              P.toMeasure ({x | x i ≠ j} ∩ {x | f x = j})) := by
            rw [cond_apply (measurableSet_vote_ne i j), mul_add, add_comm, hinter_ne,
              ENNReal.inv_mul_cancel hPne (measure_ne_top _ _)]
        _ = 0 + 1 := by rw [hsum, zero_add, ENNReal.inv_mul_cancel hPne (measure_ne_top _ _)]
    exact (ENNReal.add_left_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp hadd
  refine ⟨hcond1, hcond0, ?_⟩
  rw [voterEffectTerm_def, hcond1, hcond0]; simp

/-- Under the unanimous distribution `unanimousPMF μ`, any weighted plurality rule `f` satisfies
`P(f(X) = j | X_i = j) = 1`, `P(f(X) = j | X_i ≠ j) = 0`, and
`voterEffectTerm f (unanimousPMF μ) i j = 1` whenever `μ j ≠ 0` and `μ.toMeasure {a | a ≠ j} ≠ 0`.
-/
theorem voterEffectTerm_unanimous_eq_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (f : (ι → α) → α) (hf : IsWeightedPlurality f) (i : ι) (j : α)
    (hμj : μ j ≠ 0) (hμne : μ.toMeasure {a | a ≠ j} ≠ 0) :
    (unanimousPMF (ι := ι) μ).toMeasure[{x | f x = j} | {x | x i = j}] = 1 ∧
      (unanimousPMF (ι := ι) μ).toMeasure[{x | f x = j} | {x | x i ≠ j}] = 0 ∧
      voterEffectTerm f (unanimousPMF (ι := ι) μ) i j = 1 :=
  voterEffectTerm_unanimous_eq_one_of_apply_const μ f i j hf.apply_const hμj hμne

/-- Under a full-support unanimous distribution `unanimousPMF μ` on `k = Fintype.card α ≥ 2`
alternatives, the total voter effect of any weighted plurality rule equals `k` (and `voterAbsEffect`
and `voterPosEffect` also equal `k`). -/
theorem voterEffect_unanimous_eq_card {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (f : (ι → α) → α) (hf : IsWeightedPlurality f) (i : ι)
    (hcard : 2 ≤ Fintype.card α) (hμpos : ∀ j : α, μ j ≠ 0) :
    voterEffect f (unanimousPMF (ι := ι) μ) i = (Fintype.card α : ℝ) ∧
      voterAbsEffect f (unanimousPMF (ι := ι) μ) i = (Fintype.card α : ℝ) ∧
      voterPosEffect f (unanimousPMF (ι := ι) μ) i = (Fintype.card α : ℝ) := by
  have hterm : ∀ j : α, voterEffectTerm f (unanimousPMF (ι := ι) μ) i j = 1 := fun j ↦ by
    obtain ⟨b, hbj⟩ : ∃ b : α, b ≠ j := by
      by_contra! hall
      have hle1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      omega
    have hμne : μ.toMeasure {a | a ≠ j} ≠ 0 := fun hz ↦ hμpos b (le_zero_iff.mp (by
      rw [← PMF.toMeasure_apply_singleton μ b (measurableSet_singleton b), ← hz]
      exact measure_mono fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hbj))
    exact (voterEffectTerm_unanimous_eq_one μ f hf i j (hμpos j) hμne).2.2
  refine ⟨?_, ?_, ?_⟩ <;> simp [voterEffect_def, voterAbsEffect_def, voterPosEffect_def, hterm]

/-- Direct form for any distribution `P` supported on constant profiles (`X₁ = ⋯ = Xₙ` a.s.):
if `2 ≤ Fintype.card α` and every marginal `P(X_i = j)` is nonzero, then any weighted plurality
rule has `voterEffect = voterAbsEffect = voterPosEffect = Fintype.card α`. -/
theorem voterEffect_unanimous_eq_card_of_prob_const {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF (ι → α)) (f : (ι → α) → α) (hf : IsWeightedPlurality f) (i : ι)
    (hcard : 2 ≤ Fintype.card α)
    (hconst : P.toMeasure {x | ∀ l₁ l₂ : ι, x l₁ = x l₂} = 1)
    (hpos : ∀ j : α, P.toMeasure {x | x i = j} ≠ 0) :
    voterEffect f P i = (Fintype.card α : ℝ) ∧
      voterAbsEffect f P i = (Fintype.card α : ℝ) ∧
      voterPosEffect f P i = (Fintype.card α : ℝ) := by
  classical
  have hsupp : P.support ⊆ {x | ∀ l₁ l₂ : ι, x l₁ = x l₂} :=
    (P.toMeasure_apply_eq_one_iff (Set.toFinite _).measurableSet).mp hconst
  let μ : PMF α := P.map fun x ↦ x i
  have hP_eq : P = unanimousPMF (ι := ι) μ := by
    ext x
    rw [unanimousPMF_def, PMF.bind_apply]
    by_cases hxc : ∀ l₁ l₂ : ι, x l₁ = x l₂
    · have hxeq : x = fun _ : ι ↦ x i := funext fun l ↦ hxc l i
      rw [tsum_eq_single (x i)]
      · simp only [← hxeq, PMF.pure_apply_self, mul_one, μ, PMF.map_apply]
        rw [tsum_eq_single x]
        · simp
        · intro y hy
          by_cases hys : y ∈ P.support
          · have hyc := hsupp hys
            have hne : x i ≠ y i := fun h ↦ hy (funext fun l ↦ by rw [hyc l i, ← h, ← hxc l i])
            simp [hne]
          · simp [show P y = 0 by simpa [PMF.mem_support_iff] using hys]
      · intro a ha
        have hne : x ≠ fun _ : ι ↦ a := fun h ↦ ha (congr_fun h i).symm
        simp [PMF.pure_apply, hne]
    · have hPx : P x = 0 := by
        by_contra hne
        exact hxc (hsupp ((PMF.mem_support_iff P x).mpr hne))
      rw [hPx, Eq.comm]
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      have hne : x ≠ fun _ : ι ↦ a := fun h ↦ hxc (fun l₁ l₂ ↦ by rw [h])
      simp [PMF.pure_apply, hne]
  have hμpos : ∀ j : α, μ j ≠ 0 := fun j hz ↦ hpos j (by
    rw [hP_eq, toMeasure_unanimousPMF, tsum_eq_single j] <;> simp +contextual [hz])
  rw [hP_eq]
  exact voterEffect_unanimous_eq_card μ f hf i hcard hμpos

end Example2Unanimous

section Example2Uniform

/-- Uniform probability mass function on `Fin k` for `k ≠ 0`. -/
noncomputable def uniformFinPMF (k : ℕ) [NeZero k] : PMF (Fin k) :=
  PMF.ofFintype (fun _ : Fin k ↦ ((k : ℝ≥0∞))⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne k)) (ENNReal.natCast_ne_top k)])

lemma uniformFinPMF_def (k : ℕ) [NeZero k] :
    uniformFinPMF k = PMF.ofFintype (fun _ : Fin k ↦ ((k : ℝ≥0∞))⁻¹) (by
      simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne k))
        (ENNReal.natCast_ne_top k)]) := by rfl

@[simp, grind =]
lemma uniformFinPMF_apply (k : ℕ) [NeZero k] (a : Fin k) :
    uniformFinPMF k a = ((k : ℝ≥0∞))⁻¹ := by rfl

private lemma toReal_uniformFinPMF_apply (k : ℕ) [NeZero k] (a : Fin k) :
    (uniformFinPMF k a).toReal = (k : ℝ)⁻¹ := by
  rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Uniform independent product distribution on `Fin n → Fin k`. -/
noncomputable def uniformProdPMF (n k : ℕ) [NeZero k] : PMF (Fin n → Fin k) :=
  ProbabilityTheory.prodPMF (fun _ : Fin n ↦ uniformFinPMF k)

lemma uniformProdPMF_def (n k : ℕ) [NeZero k] :
    uniformProdPMF n k = ProbabilityTheory.prodPMF (fun _ : Fin n ↦ uniformFinPMF k) := by rfl

@[simp, grind =]
lemma uniformProdPMF_apply (n k : ℕ) [NeZero k] (x : Fin n → Fin k) :
    uniformProdPMF n k x = ((k : ℝ≥0∞) ^ n)⁻¹ := by
  rw [uniformProdPMF_def, prodPMF_apply]
  simp only [uniformFinPMF_apply, Finset.prod_const, Finset.card_fin, ENNReal.inv_pow]

private def voteCount {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (b : α) : ℕ :=
  (Finset.univ.filter fun l : Fin n ↦ x l = b).card

private def otherCount {n : ℕ} {α : Type*} [DecidableEq α]
    (i : Fin n) (θo : {l : Fin n // l ≠ i} → α) (b : α) : ℕ :=
  (Finset.univ.filter fun l : {l : Fin n // l ≠ i} ↦ θo l = b).card

private lemma voteCount_extendProfile {n : ℕ} {α : Type*} [DecidableEq α] (i : Fin n) (a : α)
    (θo : {l : Fin n // l ≠ i} → α) (b : α) :
    voteCount (extendProfile i a θo) b = otherCount i θo b + if a = b then 1 else 0 := by
  simp only [voteCount, otherCount, Finset.card_filter]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), extendProfile_self, add_comm]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun l ↦ l ≠ i) (by simp)]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [extendProfile_ne l.2]

private lemma unweightedPlurality_extendProfile_mono {n k : ℕ} [NeZero n]
    {f : (Fin n → Fin k) → Fin k}
    (hf : IsWeightedPluralityWith (fun _ : Fin n ↦ (1 : ℝ) / n) f)
    (i : Fin n) (j c : Fin k) (θo : {l : Fin n // l ≠ i} → Fin k)
    (hc : f (extendProfile i c θo) = j) :
    f (extendProfile i j θo) = j := by
  by_contra hne
  have hcw := isMaxCount_of_isWeightedPluralityWith_const hf (extendProfile i c θo)
    (f (extendProfile i j θo))
  have hmax_j := isMaxCount_of_isWeightedPluralityWith_const hf (extendProfile i j θo) j
  rw [hc] at hcw
  change voteCount (extendProfile i c θo) _ ≤ voteCount (extendProfile i c θo) j at hcw
  change voteCount (extendProfile i j θo) j ≤ voteCount (extendProfile i j θo) _ at hmax_j
  rw [voteCount_extendProfile, voteCount_extendProfile] at hcw hmax_j
  by_cases hcb : c = j
  · subst hcb; exact hne hc
  · split_ifs at hcw hmax_j <;> omega

private lemma unweightedPlurality_extendProfile_near_tie {n k : ℕ} [NeZero n]
    {f : (Fin n → Fin k) → Fin k}
    (hf : IsWeightedPluralityWith (fun _ : Fin n ↦ (1 : ℝ) / n) f)
    (i : Fin n) (j c : Fin k) (θo : {l : Fin n // l ≠ i} → Fin k)
    (hj : f (extendProfile i j θo) = j)
    (hc : f (extendProfile i c θo) ≠ j) :
    ∃ b : Fin k, b ≠ j ∧ |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1 := by
  let b := f (extendProfile i c θo)
  refine ⟨b, hc, ?_⟩
  have hmax_j := isMaxCount_of_isWeightedPluralityWith_const hf (extendProfile i j θo) b
  have hmax_c := isMaxCount_of_isWeightedPluralityWith_const hf (extendProfile i c θo) j
  rw [hj] at hmax_j
  change voteCount (extendProfile i j θo) b ≤ voteCount (extendProfile i j θo) j at hmax_j
  change voteCount (extendProfile i c θo) j ≤ voteCount (extendProfile i c θo) b at hmax_c
  rw [voteCount_extendProfile, voteCount_extendProfile] at hmax_j hmax_c
  have h1 : otherCount i θo b ≤ otherCount i θo j + 1 := by split_ifs at hmax_j <;> omega
  have h2 : otherCount i θo j ≤ otherCount i θo b + 1 := by
    by_cases hcj : c = j
    · subst hcj; exact absurd hj hc
    · split_ifs at hmax_c <;> omega
  rw [abs_le]; constructor <;> omega

private lemma card_otherIndex {n : ℕ} (i : Fin n) : Fintype.card {l : Fin n // l ≠ i} = n - 1 := by
  classical
  let e : {l : Fin n // l ≠ i} ≃ ↥(Finset.univ.erase i) :=
    ⟨fun l ↦ ⟨l.1, Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩⟩,
      fun l ↦ ⟨l.1, (Finset.mem_erase.mp l.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

private lemma card_fin_compl_pair {k : ℕ} (j b : Fin k) (hjb : b ≠ j) :
    Fintype.card {a : Fin k // a ≠ j ∧ a ≠ b} = k - 2 := by
  classical
  let s : Finset (Fin k) := (Finset.univ.erase j).erase b
  have hs : s.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
  let e : {a : Fin k // a ≠ j ∧ a ≠ b} ≃ ↥s :=
    ⟨fun a ↦ ⟨a.1, by simp [s, a.2.1, a.2.2]⟩, fun a ↦ ⟨a.1, by
      have ha := a.2; simp only [s, Finset.mem_erase, Finset.mem_univ, and_true] at ha
      exact ⟨ha.2, ha.1⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, hs]

private lemma fiber_card_and_near_tie_bound {n k : ℕ} (i : Fin n)
    (j b : Fin k) (hjb : b ≠ j) (S : Finset {l : Fin n // l ≠ i}) :
    let I' := {l : Fin n // l ≠ i}
    let M := Fintype.card I'
    let supp (θo : I' → Fin k) : Finset I' := Finset.univ.filter fun l ↦ θo l = j ∨ θo l = b
    (Finset.univ.filter fun θo : I' → Fin k ↦ supp θo = S).card =
      2 ^ S.card * (k - 2) ^ (M - S.card) ∧
    (Finset.univ.filter fun θo : I' → Fin k ↦
        supp θo = S ∧ |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1).card ≤
      2 * S.card.choose (S.card / 2) * (k - 2) ^ (M - S.card) := by
  classical
  intro I' M supp
  let C := {a : Fin k // a ≠ j ∧ a ≠ b}
  have hC : Fintype.card C = k - 2 := card_fin_compl_pair j b hjb
  have hSc : Fintype.card {l : I' // l ∉ S} = M - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let e : {θo : I' → Fin k // supp θo = S} ≃ (S → Bool) × ({l : I' // l ∉ S} → C) :=
    { toFun := fun θo ↦ (fun l ↦ decide (θo.1 l.1 = j), fun l ↦ ⟨θo.1 l.1, by
        simpa [supp] using (show l.1 ∉ supp θo.1 by simpa [θo.2] using l.2)⟩)
      invFun := fun p ↦ ⟨fun l ↦ if hl : l ∈ S then (if p.1 ⟨l, hl⟩ then j else b) else
          (p.2 ⟨l, hl⟩).1, by
        ext l; by_cases hl : l ∈ S
        · cases h : p.1 ⟨l, hl⟩ <;> simp [supp, hl, h]
        · simpa [supp, hl] using (p.2 ⟨l, hl⟩).2⟩
      left_inv := fun θo ↦ by
        ext l; by_cases hl : l ∈ S
        · have hm : l ∈ supp θo.1 := by simpa [θo.2] using hl
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hm with h | h <;> simp [hl, h, hjb]
        · simp [hl]
      right_inv := fun p ↦ by
        ext l
        · cases h : p.1 l <;> simp [h, hjb]
        · simp [l.2] }
  refine ⟨by rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fun, hC, hSc], ?_⟩
  have hcount_eq : ∀ θo : {θo : I' → Fin k // supp θo = S},
      otherCount i θo.1 j = (Finset.univ.filter fun l : S ↦ (e θo).1 l = true).card ∧
      otherCount i θo.1 b = S.card - (Finset.univ.filter fun l : S ↦ (e θo).1 l = true).card := by
    intro θo
    have hj_c : otherCount i θo.1 j = (Finset.univ.filter fun l : S ↦ (e θo).1 l = true).card :=
      Finset.card_bij (fun l hl ↦ ⟨l, (Finset.ext_iff.mp θo.2 l).mp
          (by simp [supp, (Finset.mem_filter.mp hl).2])⟩)
        (fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2, e])
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun l hl ↦ ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [e] using (Finset.mem_filter.mp hl).2⟩, Subtype.ext rfl⟩)
    have hb_c : otherCount i θo.1 b = (Finset.univ.filter fun l : S ↦ (e θo).1 l = false).card :=
      Finset.card_bij (fun l hl ↦ ⟨l, (Finset.ext_iff.mp θo.2 l).mp
          (by simp [supp, (Finset.mem_filter.mp hl).2])⟩)
        (fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2, hjb, e])
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun l hl ↦ by
          have hm : l.1 ∈ supp θo.1 := (Finset.ext_iff.mp θo.2 l.1).mpr l.2
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hm.resolve_left (by simpa [e] using (Finset.mem_filter.mp hl).2)⟩, Subtype.ext rfl⟩)
    have hsum_c : (Finset.univ.filter fun l : S ↦ (e θo).1 l = true).card +
        (Finset.univ.filter fun l : S ↦ (e θo).1 l = false).card = S.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp_all),
        show (Finset.univ.filter fun l : S ↦ (e θo).1 l = true) ∪
          (Finset.univ.filter fun l : S ↦ (e θo).1 l = false) = Finset.univ by
          ext l; cases h : (e θo).1 l <;> simp [h], Finset.card_univ, Fintype.card_coe]
    exact ⟨hj_c, by omega⟩
  let goodBool (r : ℕ) :=
    Finset.univ.filter fun u : S → Bool ↦ (Finset.univ.filter fun l : S ↦ u l = true).card = r
  have hgood_card : ∀ r : ℕ, (goodBool r).card = S.card.choose r := fun r ↦ by
    have hbij : (goodBool r).card = (Finset.powersetCard r (Finset.univ : Finset S)).card :=
      Finset.card_bij (fun u _ ↦ Finset.univ.filter fun l : S ↦ u l = true)
        (fun u hu ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h ↦ by
          ext l; have hl := Finset.ext_iff.mp h l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          cases h1 : u₁ l <;> cases h2 : u₂ l <;> simp_all)
        (fun A hA ↦ ⟨fun l ↦ decide (l ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact (Finset.mem_powersetCard.mp hA).2⟩, by ext l; simp⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
  let E_sub : Finset {θo : I' → Fin k // supp θo = S} :=
    Finset.univ.filter fun θo ↦ |(otherCount i θo.1 j : ℤ) - (otherCount i θo.1 b : ℤ)| ≤ 1
  rw [show (Finset.univ.filter fun θo : I' → Fin k ↦
      supp θo = S ∧ |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1).card = E_sub.card from
    Finset.card_bij (fun θo hθo ↦ ⟨θo, (Finset.mem_filter.mp hθo).2.1⟩)
      (fun θo hθo ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hθo).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun θo hθo ↦ ⟨θo.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, θo.2,
        (Finset.mem_filter.mp hθo).2⟩, Subtype.ext rfl⟩)]
  let target := (goodBool (S.card / 2) ∪ goodBool (S.card / 2 + 1)) ×ˢ
    (Finset.univ : Finset ({l : I' // l ∉ S} → C))
  have hle_target : E_sub.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun θo ↦ e θo) (fun θo hθo ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h)
    simp only [E_sub, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hθo
    obtain ⟨hj_c, hb_c⟩ := hcount_eq θo
    set r := (Finset.univ.filter fun l : S ↦ (e θo).1 l = true).card
    have hr_le : r ≤ S.card :=
      (Finset.card_filter_le Finset.univ _).trans_eq (by rw [Finset.card_univ, Fintype.card_coe])
    rw [hj_c, hb_c, abs_le] at hθo
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
    rcases (by omega : r = S.card / 2 ∨ r = S.card / 2 + 1) with hr | hr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  refine hle_target.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, hC, hSc]
  refine Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans ?_)
  rw [hgood_card, hgood_card]; have hmid := Nat.choose_le_middle (S.card / 2 + 1) S.card; omega

private lemma chebyshev_support_sum_le {n k : ℕ} [NeZero k] (i : Fin n)
    (j b : Fin k) (hjb : b ≠ j) :
    let I' := {l : Fin n // l ≠ i}
    let M := Fintype.card I'
    let supp (θo : I' → Fin k) : Finset I' := Finset.univ.filter fun l ↦ θo l = j ∨ θo l = b
    ∑ θo : I' → Fin k, (((supp θo).card : ℝ) - 2 * (M : ℝ) / k) ^ 2 ≤ (M : ℝ) * (k : ℝ) ^ M := by
  classical
  intro I' M supp
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let g : Fin k → ℝ := fun a ↦ (if a = j ∨ a = b then 1 else 0) - 2 / (k : ℝ)
  have hg_sum : ∑ a : Fin k, g a = 0 := by
    have htwo : ∑ a : Fin k, (if a = j ∨ a = b then (1 : ℝ) else 0) = 2 := by
      rw [← Finset.sum_filter, show (Finset.univ.filter fun a : Fin k ↦ a = j ∨ a = b) = {j, b} by
        ext a; simp, Finset.sum_pair hjb.symm]; norm_num
    simp only [g, Finset.sum_sub_distrib, htwo, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hg_sq_sum : ∑ a : Fin k, (g a) ^ 2 ≤ k := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun a _ ↦ ?_).trans_eq (by simp)
    have hle : |g a| ≤ 1 := by
      simp only [g, abs_le]
      by_cases hk2 : k = 1
      · exfalso; subst hk2; exact hjb (Subsingleton.elim b j)
      · have hdiv1 : 2 / (k : ℝ) ≤ 1 :=
          (div_le_one hkpos).mpr (by exact_mod_cast (by omega : 2 ≤ k))
        have hdiv0 : 0 ≤ 2 / (k : ℝ) := by positivity
        split_ifs <;> constructor <;> linarith
    nlinarith [sq_abs (g a), abs_nonneg (g a)]
  have hdiff_eq : ∀ θo : I' → Fin k,
      ((supp θo).card : ℝ) - 2 * (M : ℝ) / k = ∑ l : I', g (θo l) := fun θo ↦ by
    have hcard : ((supp θo).card : ℝ) = ∑ l : I', if θo l = j ∨ θo l = b then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
    simp only [hcard, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      M]; ring
  simp_rw [hdiff_eq, sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  calc ∑ l₁ : I', ∑ θo : I' → Fin k, ∑ l₂ : I', g (θo l₁) * g (θo l₂)
      = ∑ l₁ : I', ∑ l₂ : I', ∑ θo : I' → Fin k, g (θo l₁) * g (θo l₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l₁ : I', ∑ θo : I' → Fin k, (g (θo l₁)) ^ 2 := by
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.sum_eq_single l₁ (fun l₂ _ hl₂ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ l₁) h)]
        · simp_rw [sq]
        · let F : I' → Fin k → ℝ := fun l a ↦ if l = l₁ ∨ l = l₂ then g a else 1
          have hprod : ∀ θo : I' → Fin k, g (θo l₁) * g (θo l₂) = ∏ l : I', F l (θo l) :=
            fun θo ↦ by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁),
                ← Finset.mul_prod_erase (Finset.univ.erase l₁) _
                  (Finset.mem_erase.mpr ⟨hl₂, Finset.mem_univ l₂⟩), Finset.prod_eq_one fun l hl ↦ by
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
                  simp [F, hl.1, hl.2]]
              simp [F]
          simp_rw [hprod]; rw [← Fintype.prod_sum]
          exact Finset.prod_eq_zero (Finset.mem_univ l₁) (by simp [F, hg_sum])
    _ ≤ ∑ _l₁ : I', (k : ℝ) ^ M := Finset.sum_le_sum fun l₁ _ ↦ by
        let F : I' → Fin k → ℝ := fun l a ↦ if l = l₁ then (g a) ^ 2 else 1
        have hprod : ∀ θo : I' → Fin k, (g (θo l₁)) ^ 2 = ∏ l : I', F l (θo l) := fun θo ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁),
            Finset.prod_eq_one fun l hl ↦ by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl; simp [F, hl]]; simp [F]
        simp_rw [hprod]
        rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁),
          Finset.prod_congr (g := fun _ ↦ (k : ℝ)) rfl fun l hl ↦ by
            simp [F, (Finset.mem_erase.mp hl).1],
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l₁), Finset.card_univ,
          show ∑ a : Fin k, F l₁ a = ∑ a : Fin k, (g a) ^ 2 by simp [F]]
        have hM1 : 1 ≤ M := Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr ⟨l₁⟩)
        exact (mul_le_mul_of_nonneg_right hg_sq_sum (by positivity)).trans_eq
          (by rw [← pow_succ', Nat.sub_add_cancel hM1])
    _ = (M : ℝ) * (k : ℝ) ^ M := by simp [M]

private lemma prob_otherCount_near_tie_le {n k : ℕ} [NeZero k] (hn : 2 ≤ n)
    (i : Fin n) (j b : Fin k) (hjb : b ≠ j) :
    let P' := ProbabilityTheory.prodPMF (fun _ : {l : Fin n // l ≠ i} ↦ uniformFinPMF k)
    (P'.toMeasure {θo | |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1}).toReal ≤
      (2 * Real.sqrt (2 * k) + 2 * (k : ℝ) ^ 2) / Real.sqrt n := by
  classical
  intro P'
  let I' := {l : Fin n // l ≠ i}; let M := Fintype.card I'
  have hM : M = n - 1 := card_otherIndex i
  have hn_le_2M : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * M)
  have hM_real_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 1 ≤ M)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hkM_pos : (0 : ℝ) < (k : ℝ) ^ M := pow_pos hkpos M
  let supp (θo : I' → Fin k) : Finset I' := Finset.univ.filter fun l ↦ θo l = j ∨ θo l = b
  let E : Finset (I' → Fin k) :=
    Finset.univ.filter fun θo ↦ |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1
  have hP'E : (P'.toMeasure {θo | |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1}).toReal =
      (E.card : ℝ) / (k : ℝ) ^ M := by
    rw [toReal_pmf_toMeasure_fintype]
    have hterm : ∀ θo : I' → Fin k,
        (Set.indicator {θo | |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1}
          (fun θo ↦ (P' θo).toReal) θo) = if θo ∈ E then ((k : ℝ) ^ M)⁻¹ else 0 := fun θo ↦ by
      rw [Set.indicator_apply]; by_cases h : θo ∈ E
      · simp only [Set.mem_ofPred_eq, h, (Finset.mem_filter.mp h).2, ite_true]
        rw [toReal_prodPMF_apply]
        simp only [toReal_uniformFinPMF_apply, Finset.prod_const, Finset.card_univ, inv_pow]; rfl
      · have hc : ¬ |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1 :=
          fun hc ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        simp [h, hc]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  rw [hP'E, div_le_iff₀ hkM_pos]
  let R₁ : Finset (Finset I') := Finset.univ.filter fun S ↦ (M : ℝ) / k ≤ (S.card : ℝ)
  let R₂ : Finset (Finset I') := Finset.univ.filter fun S ↦ (S.card : ℝ) < (M : ℝ) / k
  let good (S : Finset I') := (E.filter fun θo ↦ supp θo = S).card
  let fib (S : Finset I') := (Finset.univ.filter fun θo : I' → Fin k ↦ supp θo = S).card
  have hfib_decomp : (E.card : ℝ) = ∑ S ∈ R₁, (good S : ℝ) + ∑ S ∈ R₂, (good S : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := supp) (fun _ _ ↦ Finset.mem_univ _), Nat.cast_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset I' ↦ (M : ℝ) / k ≤ S.card)]
    congr 1; exact Finset.sum_congr (by ext S; simp [R₂]) fun _ _ ↦ rfl
  have hR1 : ∑ S ∈ R₁, (good S : ℝ) ≤ (2 * Real.sqrt (2 * k) / Real.sqrt n) * (k : ℝ) ^ M := by
    have hsum_fib : ∑ S : Finset I', (fib S : ℝ) = (k : ℝ) ^ M := by
      have hnat := Finset.card_eq_sum_card_fiberwise (f := supp) (s := Finset.univ)
        (t := (Finset.univ : Finset (Finset I'))) fun _ _ ↦ Finset.mem_univ _
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hnat; exact_mod_cast hnat.symm
    calc ∑ S ∈ R₁, (good S : ℝ)
        ≤ ∑ S ∈ R₁, (2 * Real.sqrt (2 * k) / Real.sqrt n) * (fib S : ℝ) :=
          Finset.sum_le_sum fun S hS ↦ by
            have hS_ge : (M : ℝ) / k ≤ (S.card : ℝ) := (Finset.mem_filter.mp hS).2
            obtain ⟨hfib_eq, hbound⟩ := fiber_card_and_near_tie_bound i j b hjb S
            have hE_filt : good S = (Finset.univ.filter fun θo : I' → Fin k ↦
                supp θo = S ∧ |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1).card := by
              dsimp [good]; congr 1; ext θo
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            have hsqrt_le : Real.sqrt n ≤ Real.sqrt (2 * k) * Real.sqrt (S.card + 1) := by
              rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_sqrt ?_
              calc (n : ℝ) ≤ 2 * M := hn_le_2M
                _ = 2 * k * ((M : ℝ) / k) := by field_simp
                _ ≤ 2 * k * (S.card + 1 : ℝ) := by gcongr; linarith
            have hchoose_le : 2 * (S.card.choose (S.card / 2) : ℝ) ≤
                (2 * Real.sqrt (2 * k) / Real.sqrt n) * 2 ^ S.card := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
              calc (2 * (S.card.choose (S.card / 2) : ℝ)) * Real.sqrt n
                  ≤ 2 * (S.card.choose (S.card / 2) : ℝ) *
                      (Real.sqrt (2 * k) * Real.sqrt (S.card + 1)) := by gcongr
                _ = 2 * Real.sqrt (2 * k) *
                      ((S.card.choose (S.card / 2) : ℝ) * Real.sqrt (S.card + 1)) := by ring
                _ ≤ 2 * Real.sqrt (2 * k) * 2 ^ S.card := by
                    gcongr; exact Nat.choose_middle_mul_sqrt_le_two_pow S.card
            calc (good S : ℝ)
                ≤ 2 * (S.card.choose (S.card / 2) : ℝ) * ((k - 2 : ℕ) : ℝ) ^ (M - S.card) := by
                  rw [hE_filt]; exact_mod_cast hbound
              _ ≤ ((2 * Real.sqrt (2 * k) / Real.sqrt n) * 2 ^ S.card) *
                    ((k - 2 : ℕ) : ℝ) ^ (M - S.card) := by gcongr
              _ = (2 * Real.sqrt (2 * k) / Real.sqrt n) * (fib S : ℝ) := by
                  rw [show (fib S : ℝ) = 2 ^ S.card * ((k - 2 : ℕ) : ℝ) ^ (M - S.card) from
                    by exact_mod_cast hfib_eq]; ring
      _ = (2 * Real.sqrt (2 * k) / Real.sqrt n) * ∑ S ∈ R₁, (fib S : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (2 * Real.sqrt (2 * k) / Real.sqrt n) * (k : ℝ) ^ M := by
          rw [← hsum_fib]; exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)
  have hR2 : ∑ S ∈ R₂, (good S : ℝ) ≤ (2 * (k : ℝ) ^ 2 / Real.sqrt n) * (k : ℝ) ^ M := by
    let B : Finset (I' → Fin k) := Finset.univ.filter fun θo ↦ ((supp θo).card : ℝ) < (M : ℝ) / k
    have hR2_le_B : ∑ S ∈ R₂, (good S : ℝ) ≤ (B.card : ℝ) := by
      have h1 : ∑ S ∈ R₂, good S ≤ ∑ S ∈ R₂, fib S := Finset.sum_le_sum fun S _ ↦
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have h2 : ∑ S ∈ R₂, fib S = B.card := by
        symm; refine (Finset.card_eq_sum_card_fiberwise (f := supp) (s := B) (t := R₂)
          fun θo hθo ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hθo).2⟩).trans ?_
        refine Finset.sum_congr rfl fun S hS ↦ ?_; congr 1; ext θo
        simp only [B, R₂, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hS, h⟩⟩
      exact_mod_cast h1.trans_eq h2
    have hcheb_mul : (B.card : ℝ) * ((M : ℝ) / k) ^ 2 ≤ (M : ℝ) * (k : ℝ) ^ M :=
      calc (B.card : ℝ) * ((M : ℝ) / k) ^ 2
          = ∑ _θo ∈ B, ((M : ℝ) / k) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ θo ∈ B, (((supp θo).card : ℝ) - 2 * (M : ℝ) / k) ^ 2 :=
            Finset.sum_le_sum fun θo hθo ↦ by
            have hlt : ((supp θo).card : ℝ) < (M : ℝ) / k := (Finset.mem_filter.mp hθo).2
            have hdiff : (M : ℝ) / k < |((supp θo).card : ℝ) - 2 * (M : ℝ) / k| := by
              rw [lt_abs]; right; rw [mul_div_assoc]; linarith
            simpa [sq_abs] using (pow_le_pow_left₀ (by positivity) hdiff.le 2)
        _ ≤ ∑ θo : I' → Fin k, (((supp θo).card : ℝ) - 2 * (M : ℝ) / k) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
        _ ≤ (M : ℝ) * (k : ℝ) ^ M := chebyshev_support_sum_le i j b hjb
    have hB_le : (B.card : ℝ) ≤ ((k : ℝ) ^ 2 / M) * (k : ℝ) ^ M :=
      ((le_div_iff₀ (by positivity)).mpr hcheb_mul).trans_eq (by field_simp)
    have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
    have hk2_le : (k : ℝ) ^ 2 / M ≤ 2 * (k : ℝ) ^ 2 / Real.sqrt n := by
      have hsqrt_pos : (0 : ℝ) < Real.sqrt n := by positivity
      calc (k : ℝ) ^ 2 / M ≤ (k : ℝ) ^ 2 / (n / 2 : ℝ) := by gcongr; linarith
        _ = 2 * (k : ℝ) ^ 2 / n := by ring
        _ ≤ 2 * (k : ℝ) ^ 2 / Real.sqrt n := by gcongr
    exact hR2_le_B.trans (hB_le.trans (by gcongr))
  rw [hfib_decomp]
  exact (add_le_add hR1 hR2).trans_eq (by ring)

/-- Explicit `O(1 / √n)` upper bound on `voterAbsEffect` for any unweighted plurality function
under independent uniform votes on `Fin k` (`k ≥ 2`, `n ≥ 2`). -/
theorem unweightedPlurality_uniform_voterAbsEffect_le (k : ℕ) (hk : 2 ≤ k) :
    let : NeZero k := ⟨by omega⟩
    ∃ C > 0, ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∀ (f : (Fin n → Fin k) → Fin k),
        IsWeightedPluralityWith (fun _ : Fin n ↦ (1 : ℝ) / n) f →
        ∀ i : Fin n, voterAbsEffect f (uniformProdPMF n k) i ≤ C / Real.sqrt n := by
  have : NeZero k := ⟨by omega⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine ⟨(k : ℝ) * (k - 1) * (2 * Real.sqrt (2 * k) + 2 * (k : ℝ) ^ 2), by positivity, ?_⟩
  intro n _ hn f hf i
  let P := uniformProdPMF n k
  let marginals : Fin n → PMF (Fin k) := fun _ ↦ uniformFinPMF k
  let P' := ProbabilityTheory.prodPMF (fun _ : {l : Fin n // l ≠ i} ↦ uniformFinPMF k)
  have hP_eq : P = ProbabilityTheory.prodPMF marginals := rfl
  have hcard_er : ∀ j : Fin k, ((Finset.univ.erase j : Finset (Fin k)).card : ℝ) = (k : ℝ) - 1 :=
    fun j ↦ by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hsingle : ∀ j : Fin k, (P.toMeasure[{x | f x = j} | {x | x i = j}]).toReal =
      (P'.toMeasure {θo | f (extendProfile i j θo) = j}).toReal := fun j ↦
    toReal_cond_prodPMF_eq marginals i j (by rw [toReal_uniformFinPMF_apply]; positivity) _
  have hcompl : ∀ j : Fin k, (P.toMeasure[{x | f x = j} | {x | x i ≠ j}]).toReal =
      ((k : ℝ) - 1)⁻¹ * ∑ c ∈ Finset.univ.erase j,
        (P'.toMeasure {θo | f (extendProfile i c θo) = j}).toReal := fun j ↦ by
    have hden : (P.toMeasure {x | x i ≠ j}).toReal = ((k : ℝ) - 1) / k := by
      rw [hP_eq, toReal_prodPMF_vote_ne]
      simp only [marginals, toReal_uniformFinPMF_apply, Finset.sum_const, nsmul_eq_mul,
        hcard_er j, div_eq_mul_inv]
    rw [cond_apply (measurableSet_vote_ne i j), ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_eq_div, hden, hP_eq, show ({x : Fin n → Fin k | x i ≠ j} ∩ {x | f x = j} :
        Set (Fin n → Fin k)) = {x | x i ∈ Finset.univ.erase j} ∩ {x | f x = j} by ext; simp,
      toReal_prodPMF_inter_finset]
    simp_rw [Set.mem_ofPred_eq, marginals, toReal_uniformFinPMF_apply, ← Finset.mul_sum]
    change ((k : ℝ)⁻¹ * ∑ c ∈ Finset.univ.erase j,
        (P'.toMeasure {θo | f (extendProfile i c θo) = j}).toReal) / (((k : ℝ) - 1) / k) = _
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne k), hk1_pos.ne']
  let δ₀ := (2 * Real.sqrt (2 * k) + 2 * (k : ℝ) ^ 2) / Real.sqrt n
  have hdiff_c : ∀ (j c : Fin k), c ≠ j →
      |(P'.toMeasure {θo | f (extendProfile i j θo) = j}).toReal -
        (P'.toMeasure {θo | f (extendProfile i c θo) = j}).toReal| ≤ ((k : ℝ) - 1) * δ₀ := by
    intro j c _
    have hsub : {θo : {l : Fin n // l ≠ i} → Fin k | f (extendProfile i c θo) = j} ⊆
        {θo | f (extendProfile i j θo) = j} :=
      fun θo hθo ↦ unweightedPlurality_extendProfile_mono hf i j c θo hθo
    rw [abs_of_nonneg (sub_nonneg.mpr
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))),
      ← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
      ← measure_sdiff hsub (Set.toFinite _).measurableSet.nullMeasurableSet (measure_ne_top _ _)]
    have hcover : ({θo : {l : Fin n // l ≠ i} → Fin k | f (extendProfile i j θo) = j} \
        {θo | f (extendProfile i c θo) = j}) ⊆ ⋃ b ∈ Finset.univ.erase j,
          {θo | |(otherCount i θo j : ℤ) - (otherCount i θo b : ℤ)| ≤ 1} := by
      intro θo ⟨hj_eq, hc_ne⟩
      obtain ⟨b, hbj, htie⟩ := unweightedPlurality_extendProfile_near_tie hf i j c θo hj_eq hc_ne
      exact Set.mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨hbj, Finset.mem_univ b⟩, htie⟩
    calc (P'.toMeasure ({θo | f (extendProfile i j θo) = j} \
            {θo | f (extendProfile i c θo) = j})).toReal
        ≤ ∑ b ∈ Finset.univ.erase j,
            (P'.toMeasure {θo | |(otherCount i θo j : ℤ) -
              (otherCount i θo b : ℤ)| ≤ 1}).toReal := by
          rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
            ((measure_mono hcover).trans (measure_biUnion_finset_le _ _))
      _ ≤ ∑ _b ∈ Finset.univ.erase j, δ₀ :=
          Finset.sum_le_sum fun b hb ↦
            prob_otherCount_near_tie_le hn i j b (Finset.mem_erase.mp hb).1
      _ = ((k : ℝ) - 1) * δ₀ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_er j]
  have hterm_le : ∀ j : Fin k, |voterEffectTerm f P i j| ≤ ((k : ℝ) - 1) * δ₀ := fun j ↦ by
    have hdiff_eq : voterEffectTerm f P i j = ((k : ℝ) - 1)⁻¹ * ∑ c ∈ Finset.univ.erase j,
          ((P'.toMeasure {θo | f (extendProfile i j θo) = j}).toReal -
            (P'.toMeasure {θo | f (extendProfile i c θo) = j}).toReal) := by
      rw [voterEffectTerm_def, hsingle, hcompl, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hcard_er j, mul_sub, inv_mul_cancel_left₀ (ne_of_gt hk1_pos)]
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hk1_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun c hc ↦ hdiff_c j c (Finset.mem_erase.mp hc).1))
      (inv_nonneg.mpr hk1_pos.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard_er j, inv_mul_cancel_left₀ (ne_of_gt hk1_pos)]
  rw [voterAbsEffect_def]
  exact (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq (by simp [δ₀, Finset.sum_const]; ring)

/-- Under independent uniform votes on `Fin k` (`k ≥ 2`), the voter effect of any unweighted
plurality function is `O(1 / √n)`. -/
theorem unweightedPlurality_uniform_voterEffect_le (k : ℕ) (hk : 2 ≤ k) :
    let : NeZero k := ⟨by omega⟩
    ∃ C > 0, ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∀ (f : (Fin n → Fin k) → Fin k),
        IsWeightedPluralityWith (fun _ : Fin n ↦ (1 : ℝ) / n) f →
        ∀ i : Fin n, |voterEffect f (uniformProdPMF n k) i| ≤ C / Real.sqrt n := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨C, hCpos, hbound⟩ := unweightedPlurality_uniform_voterAbsEffect_le k hk
  refine ⟨C, hCpos, fun n _ hn f hf i ↦ ?_⟩
  rw [voterEffect_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (by simpa [voterAbsEffect_def] using hbound n hn f hf i)

end Example2Uniform

section Example2Biased

/-- Under independent votes on `α` with uniform `δ`-preference bias for alternative `a`, for
sufficiently large `n` and any unweighted plurality function `f`, the conditional probability
`P(f(X) = a | X_i = v)` is at least `1 - 2 * exp (-δ^2 n / 4)` for every `v` in the support of
voter `i`. -/
theorem unweightedPlurality_biased_cond_prob_ge {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
      ∀ (f : (Fin n → α) → α), IsWeightedPluralityWith (fun _ : Fin n ↦ (1 : ℝ) / n) f →
      ∀ (marginals : Fin n → PMF α),
        (∀ i (j : α), j ≠ a → ((marginals i) a).toReal ≥ ((marginals i) j).toReal + δ) →
        ∀ (i : Fin n) (v : α), (marginals i v).toReal ≠ 0 →
          ((ProbabilityTheory.prodPMF marginals).toMeasure[{x | f x = a} |
            {x | x i = v}]).toReal ≥ 1 - 2 * Real.exp (-δ ^ 2 * n / 4) := by
  let k := Fintype.card α
  refine ⟨max 10 (max (Nat.ceil (6 / δ) + 1) (Nat.ceil (16 * (k : ℝ) / δ ^ 2))), ?_⟩
  intro n _ hn f hf marginals hgap i v hv
  have hnceil1 : Nat.ceil (6 / δ) + 1 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnceil2 : Nat.ceil (16 * (k : ℝ) / δ ^ 2) ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let I' := {l : Fin n // l ≠ i}
  let P' := ProbabilityTheory.prodPMF (fun l : I' ↦ marginals l.1)
  have hM : Fintype.card I' = n - 1 := card_otherIndex i
  rw [toReal_cond_prodPMF_eq marginals i v hv {x | f x = a}]
  have hcompl_eq : (P'.toMeasure {θo | f (extendProfile i v θo) = a}).toReal =
      1 - (P'.toMeasure {θo | f (extendProfile i v θo) ≠ a}).toReal := by
    rw [show {θo : I' → α | f (extendProfile i v θo) = a} =
        ({θo : I' → α | f (extendProfile i v θo) ≠ a})ᶜ by ext; simp,
      toReal_prob_compl _ (Set.toFinite _).measurableSet]
  change (P'.toMeasure {θo | f (extendProfile i v θo) = a}).toReal ≥ _
  rw [hcompl_eq, ge_iff_le, sub_le_sub_iff_left]
  have hsub_union : {θo : I' → α | f (extendProfile i v θo) ≠ a} ⊆
      ⋃ b ∈ Finset.univ.erase a, {θo : I' → α | (-1 : ℝ) ≤ ∑ l : I',
        ((if θo l = b then (1 : ℝ) else 0) - (if θo l = a then 1 else 0))} := by
    intro θo hne
    let b := f (extendProfile i v θo)
    refine Set.mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩, ?_⟩
    have hmax := isMaxCount_of_isWeightedPluralityWith_const hf (extendProfile i v θo) a
    change voteCount (extendProfile i v θo) a ≤ voteCount (extendProfile i v θo) b at hmax
    rw [voteCount_extendProfile, voteCount_extendProfile] at hmax
    have hoc : ∀ c : α, (otherCount i θo c : ℝ) = ∑ l : I', if θo l = c then (1 : ℝ) else 0 :=
      fun c ↦ by simp only [otherCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]; convert rfl
    have hmaxR : (otherCount i θo a : ℝ) + (if v = a then 1 else 0) ≤
        (otherCount i θo b : ℝ) + (if v = b then 1 else 0) := by exact_mod_cast hmax
    rw [hoc a, hoc b] at hmaxR
    change (-1 : ℝ) ≤ _; simp only [Finset.sum_sub_distrib]; split_ifs at hmaxR <;> linarith
  have hmeas_union :
      (P'.toMeasure {θo | f (extendProfile i v θo) ≠ a}).toReal ≤
        ∑ b ∈ Finset.univ.erase a, (P'.toMeasure {θo | (-1 : ℝ) ≤ ∑ l : I',
          ((if θo l = b then (1 : ℝ) else 0) - (if θo l = a then 1 else 0))}).toReal := by
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      ((measure_mono hsub_union).trans (measure_biUnion_finset_le _ _))
  have h6 : (6 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (Nat.ceil_le.mp (by omega : Nat.ceil (6 / δ) ≤ n - 1))
  have h16 : (k : ℝ) ≤ (1 / 16 : ℝ) * n * δ ^ 2 := by
    linarith [(div_le_iff₀ (sq_pos_of_pos hδ)).mp (Nat.ceil_le.mp hnceil2)]
  have h_each : ∀ b ∈ Finset.univ.erase a,
      (P'.toMeasure {θo | (-1 : ℝ) ≤ ∑ l : I',
        ((if θo l = b then (1 : ℝ) else 0) - (if θo l = a then 1 else 0))}).toReal ≤
        Real.exp (-δ ^ 2 * n / 4 - k) := by
    intro b hb
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    let μ' : Measure (I' → α) := P'.toMeasure
    have hμ'_pi : μ' = Measure.pi fun l : I' ↦ (marginals l.1).toMeasure :=
      toMeasure_prodPMF (fun l : I' ↦ marginals l.1)
    let φ : I' → α → ℝ := fun _ x ↦ (if x = b then 1 else 0) - (if x = a then 1 else 0)
    let X : I' → (I' → α) → ℝ := fun l θo ↦ φ l (θo l)
    have hmeas_φ : ∀ l : I', Measurable (φ l) := fun _ ↦ measurable_of_finite _
    have hmeas_X : ∀ l : I', AEMeasurable (X l) μ' :=
      fun l ↦ ((hmeas_φ l).comp (measurable_pi_apply l)).aemeasurable
    have hmean : ∀ l : I', μ'[X l] = (marginals l.1 b).toReal - (marginals l.1 a).toReal :=
      fun l ↦ by
        have hmp := measurePreserving_eval (fun l : I' ↦ (marginals l.1).toMeasure) l
        have hind : ∀ c : α, ∫ x, (if x = c then (1 : ℝ) else 0) ∂(marginals l.1).toMeasure =
            (marginals l.1 c).toReal := fun c ↦ by
          rw [show (fun x : α ↦ if x = c then (1 : ℝ) else 0) = Set.indicator {c} (1 : α → ℝ) by
            ext x; simp [Set.indicator_apply], integral_indicator_one (measurableSet_singleton c),
            measureReal_def, PMF.toMeasure_apply_singleton _ c (measurableSet_singleton c)]
        rw [← (by rw [← hmp.map_eq, integral_map (measurable_pi_apply l).aemeasurable
            (hmeas_φ l).aestronglyMeasurable, ← hμ'_pi] :
            ∫ x, φ l x ∂(marginals l.1).toMeasure = μ'[X l]),
          integral_sub Integrable.of_finite Integrable.of_finite, hind b, hind a]
    have hmean_le : ∀ l : I', μ'[X l] ≤ -δ := fun l ↦ by rw [hmean l]; linarith [hgap l.1 b hba]
    have hindep : iIndepFun (fun l θo ↦ X l θo - μ'[X l]) μ' := by
      simpa [hμ'_pi, X] using iIndepFun_pi (X := fun l x ↦ φ l x - μ'[X l])
        fun l ↦ ((hmeas_φ l).sub measurable_const).aemeasurable
    have hsubG : ∀ l ∈ (Finset.univ : Finset I'),
        HasSubgaussianMGF (fun θo ↦ X l θo - μ'[X l]) 1 μ' := fun l _ ↦ by
      rw [show (1 : ℝ≥0) = (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 by ext; norm_num]
      refine hasSubgaussianMGF_of_mem_Icc (hmeas_X l) (ae_of_all _ fun θo ↦ ?_)
      simp only [X, φ, Set.mem_Icc]; split_ifs <;> norm_num
    let ε : ℝ := ((n - 1 : ℕ) : ℝ) * δ - 1
    have hε : 0 ≤ ε := by dsimp [ε]; linarith
    have hsub_event : {θo : I' → α | (-1 : ℝ) ≤ ∑ l : I',
          ((if θo l = b then (1 : ℝ) else 0) - (if θo l = a then 1 else 0))} ⊆
        {θo : I' → α | ε ≤ ∑ l : I', (X l θo - μ'[X l])} := fun θo hθo ↦ by
      have hsum_mean : ∑ l : I', μ'[X l] ≤ -(((n - 1 : ℕ) : ℝ) * δ) :=
        (Finset.sum_le_sum fun l _ ↦ hmean_le l).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, hM, nsmul_eq_mul]; ring)
      change (-1 : ℝ) ≤ ∑ l : I', X l θo at hθo
      simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib]; dsimp [ε]; linarith
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG hε
    have hsum_c : ((∑ _l ∈ (Finset.univ : Finset I'), (1 : ℝ≥0) : ℝ≥0) : ℝ) = ((n - 1 : ℕ) : ℝ) :=
      by rw [Finset.sum_const, Finset.card_univ, hM, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
    have hexp_le : -ε ^ 2 / (2 * ((∑ _l ∈ (Finset.univ : Finset I'), (1 : ℝ≥0) : ℝ≥0) : ℝ)) ≤
        -δ ^ 2 * n / 4 - k := by
      have hM_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      have h1 : 5 / 6 * (((n - 1 : ℕ) : ℝ) * δ) ≤ ε := by dsimp [ε]; linarith
      have h2 : (5 / 6 * (((n - 1 : ℕ) : ℝ) * δ)) ^ 2 ≤ ε ^ 2 := by
        nlinarith [show 0 ≤ 5 / 6 * (((n - 1 : ℕ) : ℝ) * δ) by positivity]
      have h3 : (25 / 72 : ℝ) * ((n - 1 : ℕ) : ℝ) * δ ^ 2 ≤ ε ^ 2 / (2 * ((n - 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [show (25 / 72 : ℝ) * ((n - 1 : ℕ) : ℝ) * δ ^ 2 * (2 * ((n - 1 : ℕ) : ℝ)) =
          (5 / 6 * (((n - 1 : ℕ) : ℝ) * δ)) ^ 2 by ring]
      have h4 : (9 / 10 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith [show (10 : ℝ) ≤ n by exact_mod_cast le_trans (le_max_left _ _) hn]
      have h5 : (5 / 16 : ℝ) * (n : ℝ) * δ ^ 2 ≤ (25 / 72 : ℝ) * ((n - 1 : ℕ) : ℝ) * δ ^ 2 := by
        nlinarith [sq_nonneg δ]
      rw [hsum_c, neg_div]; linarith
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_event)).trans ?_
    rw [← measureReal_def]
    exact hhoeff.trans (Real.exp_le_exp.mpr hexp_le)
  have hle1 : ((Finset.univ.erase a : Finset α).card : ℝ) * Real.exp (-(k : ℝ)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have hcard : ((Finset.univ.erase a : Finset α).card : ℝ) ≤ k := by
      exact_mod_cast Finset.card_le_univ _
    linarith [Real.add_one_le_exp (k : ℝ)]
  refine hmeas_union.trans ((Finset.sum_le_sum fun b hb ↦ h_each b hb).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.univ.erase a : Finset α).card : ℝ) * Real.exp (-δ ^ 2 * n / 4 - k)
      = ((Finset.univ.erase a : Finset α).card : ℝ) * Real.exp (-(k : ℝ)) *
          Real.exp (-δ ^ 2 * n / 4) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-δ ^ 2 * n / 4) :=
        mul_le_mul_of_nonneg_right (hle1.trans one_le_two) (Real.exp_pos _).le

/-- Under independent biased votes on `α` (`P(X_i = a) ≥ P(X_i = j) + δ` for `j ≠ a`) with
non-degenerate alternative `X_i ≠ a` (`(marginals i a).toReal < 1`), for any unweighted plurality
function `f`, both `|voterEffect|` and `voterAbsEffect` are `O(exp (-δ^2 n / 4))`. -/
theorem unweightedPlurality_biased_voterAbsEffect_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
      ∀ (f : (Fin n → α) → α), IsWeightedPluralityWith (fun _ : Fin n ↦ (1 : ℝ) / n) f →
      ∀ (marginals : Fin n → PMF α),
        (∀ i (j : α), j ≠ a → ((marginals i) a).toReal ≥ ((marginals i) j).toReal + δ) →
        ∀ i : Fin n, (marginals i a).toReal < 1 →
          |voterEffect f (ProbabilityTheory.prodPMF marginals) i| ≤
            voterAbsEffect f (ProbabilityTheory.prodPMF marginals) i ∧
          voterAbsEffect f (ProbabilityTheory.prodPMF marginals) i ≤
            C * Real.exp (-δ ^ 2 * n / 4) := by
  obtain ⟨N₀, hN₀⟩ := unweightedPlurality_biased_cond_prob_ge a hδ
  refine ⟨2 * max 1 (Fintype.card α : ℝ), by positivity, N₀, ?_⟩
  intro n _ hn f hf marginals hgap i hia_lt
  let P := ProbabilityTheory.prodPMF marginals
  let P' := ProbabilityTheory.prodPMF (fun l : {l : Fin n // l ≠ i} ↦ marginals l.1)
  let ε := 2 * Real.exp (-δ ^ 2 * n / 4)
  refine ⟨by rw [voterEffect_def, voterAbsEffect_def]; exact Finset.abs_sum_le_sum_abs _ _, ?_⟩
  have hma_pos : 0 < (marginals i a).toReal := by
    obtain ⟨b₀, hb₀⟩ : ∃ b : α, b ≠ a := by
      by_contra! hall
      have h1 : ∑ v : α, (marginals i v).toReal = (marginals i a).toReal :=
        Finset.sum_eq_single a (fun v _ hv ↦ absurd (hall v) hv) (by simp)
      have h2 : ∑ v : α, (marginals i v).toReal = 1 := by
        simpa using (toReal_pmf_toMeasure_fintype (marginals i) Set.univ).symm
      linarith
    linarith [ENNReal.toReal_nonneg (a := marginals i b₀), hgap i b₀ hb₀]
  have hv_le : ∀ v : α, (marginals i v).toReal *
      (P'.toMeasure {θo | f (extendProfile i v θo) ≠ a}).toReal ≤ ε * (marginals i v).toReal := by
    intro v; by_cases hv : (marginals i v).toReal = 0
    · simp [hv]
    · have hge := hN₀ n hn f hf marginals hgap i v hv
      rw [toReal_cond_prodPMF_eq marginals i v hv {x | f x = a}] at hge
      simp only [Set.mem_ofPred_eq] at hge
      have hcompl : (P'.toMeasure {θo | f (extendProfile i v θo) ≠ a}).toReal =
          1 - (P'.toMeasure {θo | f (extendProfile i v θo) = a}).toReal := by
        rw [show {θo | f (extendProfile i v θo) ≠ a} = ({θo | f (extendProfile i v θo) = a})ᶜ
          from rfl, toReal_prob_compl _ (Set.toFinite _).measurableSet]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  have hcond_S : ∀ S : Finset α, P.toMeasure {x | x i ∈ S} ≠ 0 →
      (P.toMeasure[{x | f x ≠ a} | {x | x i ∈ S}]).toReal ≤ ε := fun S hSne ↦ by
    have hSpos : 0 < (P.toMeasure {x | x i ∈ S}).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (toReal_ne_zero_of_measure_ne P.toMeasure hSne).symm
    have hsumS : (P.toMeasure {x | x i ∈ S}).toReal = ∑ v ∈ S, (marginals i v).toReal := by
      simpa using toReal_prodPMF_inter_finset marginals i S Set.univ
    rw [cond_apply (Set.toFinite _).measurableSet, ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_eq_div, div_le_iff₀ hSpos, toReal_prodPMF_inter_finset, hsumS, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ ↦ by simpa only [Set.mem_ofPred_eq] using hv_le v
  have hcond_le : ∀ (S : Finset α) (E : Set (Fin n → α)), E ⊆ {x | f x ≠ a} →
      (P.toMeasure[E | {x | x i ∈ S}]).toReal ≤ ε := fun S E hsub ↦ by
    by_cases hS0 : P.toMeasure {x | x i ∈ S} = 0
    · rw [cond_apply (Set.toFinite _).measurableSet, le_zero_iff.mp ((measure_mono
        Set.inter_subset_left).trans hS0.le), mul_zero, ENNReal.toReal_zero]; positivity
    · exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hcond_S S hS0)
  have hterm_le : ∀ j : α, |voterEffectTerm f P i j| ≤ ε := fun j ↦ by
    have hS1 : {x : Fin n → α | x i ∈ ({j} : Finset α)} = {x | x i = j} := by ext; simp
    have hS2 : {x : Fin n → α | x i ∈ Finset.univ.erase j} = {x | x i ≠ j} := by ext; simp
    rw [voterEffectTerm_def, abs_le]
    by_cases hja : j = a
    · subst hja
      have hma_meas : P.toMeasure {x | x i = j} ≠ 0 := fun hz ↦ by
        have h0 : (P.toMeasure {x | x i = j}).toReal = 0 := by simp [hz]
        rw [toReal_prodPMF_vote_eq] at h0; linarith
      have hne_meas : P.toMeasure {x | x i ≠ j} ≠ 0 := fun hz ↦ by
        have h0 : (P.toMeasure {x | x i ≠ j}).toReal = 0 := by simp [hz]
        rw [show ({x : Fin n → α | x i ≠ j} : Set (Fin n → α)) = ({x | x i = j})ᶜ from rfl,
          toReal_prob_compl _ (measurableSet_vote_eq i j), toReal_prodPMF_vote_eq] at h0; linarith
      have hc_ge : ∀ S : Finset α, P.toMeasure {x | x i ∈ S} ≠ 0 →
          1 - ε ≤ (P.toMeasure[{x | f x = j} | {x | x i ∈ S}]).toReal := fun S hS ↦ by
        have hp := cond_isProbabilityMeasure hS
        have hle := hcond_S S hS
        rw [show ({x : Fin n → α | f x ≠ j} : Set (Fin n → α)) = ({x | f x = j})ᶜ from rfl,
          toReal_prob_compl _ (Set.toFinite _).measurableSet] at hle; linarith
      have h1 := cond_isProbabilityMeasure hma_meas; have h2 := cond_isProbabilityMeasure hne_meas
      have hge1 := hc_ge {j} (by rwa [hS1]); rw [hS1] at hge1
      have hge2 := hc_ge (Finset.univ.erase j) (by rwa [hS2]); rw [hS2] at hge2
      have hle1 : (P.toMeasure[{x | f x = j} | {x | x i = j}]).toReal ≤ 1 :=
        (ENNReal.toReal_mono (by simp) prob_le_one).trans_eq ENNReal.toReal_one
      have hle2 : (P.toMeasure[{x | f x = j} | {x | x i ≠ j}]).toReal ≤ 1 :=
        (ENNReal.toReal_mono (by simp) prob_le_one).trans_eq ENNReal.toReal_one
      constructor <;> linarith
    · have hsub : {x : Fin n → α | f x = j} ⊆ {x | f x ≠ a} := fun _ hx ↦ by
        change f _ ≠ a; rw [show f _ = j from hx]; exact hja
      have hle1 := hcond_le {j} {x | f x = j} hsub; rw [hS1] at hle1
      have hle2 := hcond_le (Finset.univ.erase j) {x | f x = j} hsub; rw [hS2] at hle2
      constructor <;> linarith
        [ENNReal.toReal_nonneg (a := P.toMeasure[{x | f x = j} | {x | x i = j}]),
        ENNReal.toReal_nonneg (a := P.toMeasure[{x | f x = j} | {x | x i ≠ j}])]
  rw [voterAbsEffect_def]
  exact (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card α : ℝ) * ε = (2 * (Fintype.card α : ℝ)) * Real.exp (-δ ^ 2 * n / 4) := by
          dsimp [ε]; ring
      _ ≤ (2 * max 1 (Fintype.card α : ℝ)) * Real.exp (-δ ^ 2 * n / 4) := by
          gcongr; exact le_max_right _ _)

end Example2Biased

end Papers.arxiv_1106_5423
