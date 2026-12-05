module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punyashloka Biswal, "Hypercontractivity and
   its applications", arXiv:1101.2913, https://arxiv.org/abs/1101.2913. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1101_2913.GaussianReverseHypercontractivity
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Fast Graph Partitioning and the Constructive Big Core Analysis

This module formalizes Section 4.3 of Punyashloka Biswal,
*"Hypercontractivity and its applications"* (`arXiv:1101.2913`, `main.tex:528–598`):

* **SDP `ℓ₂²`-metric embeddings and `(σ, δ, ℓ)`-cores (`main.tex:539–557`)**:
  `IsL2SqMetric`, `IsUnitEmbedding`, `IsMatchingOn`, `IsMatchingCore`, and `IsCoreChain`.
* **Non-vacuity on intended SDP embeddings**: `isMatchingCore_nonvacuous` constructs, for every
  `m ≥ 1`, `0 < ℓ ≤ √2`, and `σ > 0`, a unit `ℓ₂²`-metric embedding of `2m` points in `ℝ^(2m + 1)`
  with positive spread and a `(σ, δ, ℓ)`-core carrying a perfect matching on a measurable set of
  Gaussian directions of measure `≥ δ > 0`.
* **Case-2 refutation of literal Theorem 12 (`main.tex:584–589`)**:
  `coreChain_dist_le_sqrt_mul` proves that under the SDP `ℓ₂²`-metric constraint (`main.tex:544`),
  every chain of `k` edges in a `(σ, δ, ℓ)`-core has endpoint distance at most `√k * ℓ` (matching
  Biswal's own observation at `main.tex:565`). Consequently, `constructive_big_core_literal_false`
  and `constructive_big_core_expected_count_zero` disprove the literal claim of Theorem 12 that
  chains of length `≤ P` have endpoints `≥ P * ℓ` apart with positive expected count
  `≥ exp(-O(P^2) n)` for any `P ≥ 2`: zero chains satisfy `‖x(v_k) - x(v_0)‖ ≥ P * ℓ`.
* **Positive correlated-Gaussian step bound from Theorem 11**: `sherman_active_direction_step_bound`
  applies `sherman_gaussian_isoperimetry` to the active direction set of a core.
-/

public section

namespace Papers.arxiv_1101_2913

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

/-! ### SDP `ℓ₂²`-Metric Embeddings, `(σ, δ, ℓ)`-Cores, and Chains -/

/-- The ARV semidefinite program `ℓ₂²`-triangle inequality (`main.tex:544`):
`‖x_i - x_k‖^2 ≤ ‖x_i - x_j‖^2 + ‖x_j - x_k‖^2` for all `i, j, k`. -/
@[expose] def IsL2SqMetric {V : Type*} {d : ℕ} (x : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j k : V, ‖x i - x k‖ ^ 2 ≤ ‖x i - x j‖ ^ 2 + ‖x j - x k‖ ^ 2

/-- Unit-vector constraint of the ARV semidefinite program (`main.tex:542`):
`‖x_i‖^2 = 1` for every vertex `i`. -/
@[expose] def IsUnitEmbedding {V : Type*} {d : ℕ} (x : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : V, ‖x i‖ ^ 2 = 1

/-- A symmetric, irreflexive, vertex-disjoint matching `M ⊆ V × V`. -/
@[expose] def IsMatchingOn {V : Type*} (M : Set (V × V)) : Prop :=
  (∀ a b, (a, b) ∈ M → a ≠ b) ∧
  (∀ a b, (a, b) ∈ M → (b, a) ∈ M) ∧
  (∀ a b c, (a, b) ∈ M → (a, c) ∈ M → b = c)

/-- A `(σ, δ, ℓ)`-core (`main.tex:555–557`) for an embedding `x : V → ℝ^d`:
for every direction `u ∈ ℝ^d`, `M u` is a matching of pairs `(a, b)` that are short
(`‖x_a - x_b‖ ≤ ℓ`) and stretched along `u` (`|⟨x_a - x_b, u⟩| ≥ σ`), and there is a measurable
set `U` of Gaussian measure at least `δ` on which `M u` is nonempty. -/
@[expose] def IsMatchingCore {V : Type*} {d : ℕ} (x : V → EuclideanSpace ℝ (Fin d))
    (σ δ ℓ : ℝ) (M : (Fin d → ℝ) → Set (V × V)) : Prop :=
  0 ≤ ℓ ∧
  (∀ u, IsMatchingOn (M u)) ∧
  (∀ u a b, (a, b) ∈ M u →
    ‖x a - x b‖ ≤ ℓ ∧ σ ≤ |inner ℝ (x a - x b) ((EuclideanSpace.equiv (Fin d) ℝ).symm u)|) ∧
  ∃ U : Set (Fin d → ℝ), MeasurableSet U ∧ δ ≤ (stdGaussianPi d).real U ∧
    ∀ u ∈ U, (M u).Nonempty

/-- A chain of length `k` following direction sequence `us : Fin k → (Fin d → ℝ)` in a core `M`:
each consecutive pair `(v_t, v_{t+1})` belongs to `M (us t)` (`main.tex:562–563, 586–588`). -/
@[expose] def IsCoreChain {V : Type*} {d : ℕ} (M : (Fin d → ℝ) → Set (V × V))
    {k : ℕ} (us : Fin k → (Fin d → ℝ)) (v : Fin (k + 1) → V) : Prop :=
  ∀ t : Fin k, (v t.castSucc, v t.succ) ∈ M (us t)

/-! ### Non-Vacuity Witness on Intended SDP Embeddings -/

/-- Concrete intended-domain non-vacuity witness for `IsUnitEmbedding`, `IsL2SqMetric`, and
`IsMatchingCore`: for every `m ≥ 1`, `0 < ℓ ≤ √2`, and `σ > 0`, there exist `d = 2 * m + 1`,
an embedding `x : Fin (2 * m) → EuclideanSpace ℝ (Fin d)` of `2 * m` unit vectors satisfying the
SDP `ℓ₂²`-triangle inequality and strictly positive total spread `∑_{i,j} ‖x_i - x_j‖^2 > 0`,
a constant `δ > 0`, and a `(σ, δ, ℓ)`-core `M` whose active direction set carries a perfect
matching on `Fin (2 * m)`. -/
public theorem isMatchingCore_nonvacuous {m : ℕ} (hm : 1 ≤ m) {ℓ σ : ℝ} (hℓ0 : 0 < ℓ)
    (hℓ2 : ℓ ≤ √2) (hσ : 0 < σ) :
    ∃ (x : Fin (2 * m) → EuclideanSpace ℝ (Fin (2 * m + 1))) (δ : ℝ)
      (M : (Fin (2 * m + 1) → ℝ) → Set (Fin (2 * m) × Fin (2 * m))),
      0 < δ ∧
      IsUnitEmbedding x ∧
      IsL2SqMetric x ∧
      0 < (∑ i : Fin (2 * m), ∑ j : Fin (2 * m), ‖x i - x j‖ ^ 2) ∧
      IsMatchingCore x σ δ ℓ M ∧
      ∃ U : Set (Fin (2 * m + 1) → ℝ), MeasurableSet U ∧ δ ≤ (stdGaussianPi (2 * m + 1)).real U ∧
        ∀ u ∈ U, ∀ a : Fin (2 * m), ∃ b : Fin (2 * m), (a, b) ∈ M u := by
  have hℓ2_sq : ℓ ^ 2 ≤ 2 := by
    have h := pow_le_pow_left₀ hℓ0.le hℓ2 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h1m_nn : 0 ≤ 1 - ℓ ^ 2 / 2 := by linarith
  set α : ℝ := √(1 - ℓ ^ 2 / 2)
  set β : ℝ := ℓ / √2
  have hβ_pos : 0 < β := by positivity
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    simp only [α, β, div_pow, Real.sq_sqrt h1m_nn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have h2β2 : 2 * β ^ 2 = ℓ ^ 2 := by
    simp only [β, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  -- Embed vertex `i : Fin (2 * m)` as `α • e_0 + β • e_{i + 1}` in `ℝ^(2 * m + 1)`
  let x : Fin (2 * m) → EuclideanSpace ℝ (Fin (2 * m + 1)) := fun i ↦
    (EuclideanSpace.equiv (Fin (2 * m + 1)) ℝ).symm fun r ↦
      if r = 0 then α else if r = i.succ then β else 0
  have hnorm_sq (i : Fin (2 * m)) : ‖x i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt (r : Fin (2 * m + 1)) :
        ‖x i r‖ ^ 2 = (if r = 0 then α ^ 2 else 0) + (if r = i.succ then β ^ 2 else 0) := by
      have hx_eval : x i r = if r = 0 then α else if r = i.succ then β else 0 := rfl
      rw [hx_eval, Real.norm_eq_abs, sq_abs]
      by_cases h0 : r = 0
      · subst h0
        simp [(Fin.succ_ne_zero i).symm]
      · by_cases hs : r = i.succ <;> simp [h0, hs]
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hαβ
  have hdist_sq (i j : Fin (2 * m)) : ‖x i - x j‖ ^ 2 = if i = j then 0 else ℓ ^ 2 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      rw [EuclideanSpace.norm_sq_eq]
      have hpt (r : Fin (2 * m + 1)) :
          ‖(x i - x j) r‖ ^ 2 =
            (if r = i.succ then β ^ 2 else 0) + (if r = j.succ then β ^ 2 else 0) := by
        have hxi : x i r = if r = 0 then α else if r = i.succ then β else 0 := rfl
        have hxj : x j r = if r = 0 then α else if r = j.succ then β else 0 := rfl
        rw [PiLp.sub_apply, hxi, hxj, Real.norm_eq_abs, sq_abs]
        by_cases h0 : r = 0
        · subst h0
          simp [(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
        · by_cases hi : r = i.succ
          · subst hi
            have hj : i.succ ≠ j.succ := fun heq ↦ hij (Fin.succ_injective _ heq)
            simp [hj]
          · by_cases hj : r = j.succ
            · subst hj
              simp [Ne.symm hij]
            · simp [h0, hi, hj]
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith
  have hl2sq : IsL2SqMetric x := by
    intro i j k
    rw [hdist_sq i k, hdist_sq i j, hdist_sq j k]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, zero_add, le_refl]
    · by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, add_zero, le_refl]
      · by_cases hik : i = k
        · subst hik
          simp only [hij, hjk, ↓reduceIte]; positivity
        · simp only [hij, hjk, hik, ↓reduceIte]; linarith [sq_nonneg ℓ]
  have hspread : 0 < ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), ‖x i - x j‖ ^ 2 := by
    have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hterm : 0 < ‖x ⟨0, by omega⟩ - x ⟨1, by omega⟩‖ ^ 2 := by
      simp only [hdist_sq, h0, ↓reduceIte]; positivity
    have hle1 : ‖x ⟨0, by omega⟩ - x ⟨1, by omega⟩‖ ^ 2 ≤
        ∑ j : Fin (2 * m), ‖x ⟨0, by omega⟩ - x j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin (2 * m) ↦ ‖x ⟨0, by omega⟩ - x j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)
    have hle2 : (∑ j : Fin (2 * m), ‖x ⟨0, by omega⟩ - x j‖ ^ 2) ≤
        ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), ‖x i - x j‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun i : Fin (2 * m) ↦ ∑ j : Fin (2 * m), ‖x i - x j‖ ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)
    linarith
  -- Fixed perfect matching pairing `(2k, 2k + 1)` on `Fin (2 * m)`
  let partner : Fin (2 * m) → Fin (2 * m) := fun a ↦
    if h : a.val % 2 = 0 then ⟨a.val + 1, by have := a.isLt; omega⟩
    else ⟨a.val - 1, by have := a.isLt; omega⟩
  have hpartner_val (a : Fin (2 * m)) :
      (partner a).val = if a.val % 2 = 0 then a.val + 1 else a.val - 1 := by
    by_cases h : a.val % 2 = 0 <;> simp [partner, h]
  have hpartner_ne (a : Fin (2 * m)) : a ≠ partner a := by
    intro h
    have hv := congr_arg Fin.val h
    rw [hpartner_val] at hv
    split_ifs at hv <;> omega
  have hpartner_invol (a : Fin (2 * m)) : partner (partner a) = a := by
    ext
    rw [hpartner_val, hpartner_val]
    split_ifs <;> omega
  -- Measurable active direction set `U`: for each `k < m`, `u (2k + 1) ≤ -t` and `u (2k + 2) > 0`
  set t : ℝ := σ / β
  have ht_pos : 0 < t := div_pos hσ hβ_pos
  let coordSet : Fin (2 * m + 1) → Set ℝ := fun r ↦
    if r.val = 0 then Set.univ
    else if r.val % 2 = 1 then Set.Iic (-t)
    else Set.Ioi 0
  let U : Set (Fin (2 * m + 1) → ℝ) := Set.univ.pi coordSet
  have hU_meas : MeasurableSet U := by
    refine MeasurableSet.univ_pi fun r ↦ ?_
    simp only [coordSet]
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Iic
    · exact measurableSet_Ioi
  have hU_pos : 0 < (stdGaussianPi (2 * m + 1)).real U := by
    rw [Measure.real, stdGaussianPi_pi]
    have hfac_pos (r : Fin (2 * m + 1)) : 0 < (gaussianReal 0 1 (coordSet r)).toReal := by
      simp only [coordSet]
      split_ifs
      · simp
      · have hpos := TauCeti.Probability.gaussianReal_Iic_pos 0 one_ne_zero (-t)
        exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
      · have hcdf : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
          rw [← cdf_eq_real, cdf_gaussianReal_zero_zero one_ne_zero]
          norm_num
        have hioi : (gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
          have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
          rw [← hcompl, measureReal_compl measurableSet_Iic, probReal_univ, hcdf]
          norm_num
        rw [Measure.real] at hioi
        linarith
    rw [ENNReal.toReal_prod]
    exact Finset.prod_pos fun r _ ↦ hfac_pos r
  -- Define `M u`: the perfect matching `{(a, partner a)}` when `u ∈ U`, and `∅` otherwise
  let M : (Fin (2 * m + 1) → ℝ) → Set (Fin (2 * m) × Fin (2 * m)) := fun u ↦
    {p | u ∈ U ∧ p.2 = partner p.1}
  have hM_match (u : Fin (2 * m + 1) → ℝ) : IsMatchingOn (M u) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro a b ⟨_, hab⟩
      dsimp only at hab
      rw [hab]
      exact hpartner_ne a
    · rintro a b ⟨hu, hab⟩
      dsimp only at hab
      refine ⟨hu, ?_⟩
      dsimp only
      rw [hab, hpartner_invol]
    · rintro a b c ⟨_, hab⟩ ⟨_, hac⟩
      dsimp only at hab hac
      rw [hab, hac]
  have hM_short_stretch (u : Fin (2 * m + 1) → ℝ) (a b : Fin (2 * m)) (hab : (a, b) ∈ M u) :
      ‖x a - x b‖ ≤ ℓ ∧
        σ ≤ |inner ℝ (x a - x b) ((EuclideanSpace.equiv (Fin (2 * m + 1)) ℝ).symm u)| := by
    rcases hab with ⟨hu, hab⟩
    dsimp only at hab
    subst hab
    constructor
    · have hsq : ‖x a - x (partner a)‖ ^ 2 = ℓ ^ 2 := by
        simp only [hdist_sq, hpartner_ne a, ↓reduceIte]
      have h1 := Real.sqrt_le_sqrt hsq.le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hℓ0.le] at h1
    · have hinner :
          inner ℝ (x a - x (partner a)) ((EuclideanSpace.equiv (Fin (2 * m + 1)) ℝ).symm u) =
            β * (u a.succ - u (partner a).succ) := by
        rw [PiLp.inner_apply]
        have hpt (r : Fin (2 * m + 1)) :
            inner ℝ ((x a - x (partner a)) r)
                (((EuclideanSpace.equiv (Fin (2 * m + 1)) ℝ).symm u) r) =
              (if r = a.succ then β * u r else 0) -
                (if r = (partner a).succ then β * u r else 0) := by
          have hxa : x a r = if r = 0 then α else if r = a.succ then β else 0 := rfl
          have hxp : x (partner a) r =
              if r = 0 then α else if r = (partner a).succ then β else 0 := rfl
          have hu_eval : ((EuclideanSpace.equiv (Fin (2 * m + 1)) ℝ).symm u) r = u r := rfl
          rw [PiLp.sub_apply, hxa, hxp, hu_eval]
          simp only [RCLike.inner_apply, conj_trivial]
          by_cases h0 : r = 0
          · subst h0
            simp [(Fin.succ_ne_zero a).symm, (Fin.succ_ne_zero (partner a)).symm]
          · by_cases ha : r = a.succ
            · subst ha
              have hp : a.succ ≠ (partner a).succ :=
                fun heq ↦ hpartner_ne a (Fin.succ_injective _ heq)
              simp [hp]; ring
            · by_cases hp : r = (partner a).succ
              · subst hp
                simp [(hpartner_ne a).symm]; ring
              · simp [h0, ha, hp]
        simp_rw [hpt]
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hinner, abs_mul, abs_of_pos hβ_pos]
      have hgap : t ≤ |u a.succ - u (partner a).succ| := by
        have ha_mem := hu a.succ (Set.mem_univ _)
        have hp_mem := hu (partner a).succ (Set.mem_univ _)
        simp only [coordSet, Fin.val_succ] at ha_mem hp_mem
        by_cases heven : a.val % 2 = 0
        · have h1 : (a.val + 1) ≠ 0 := by omega
          have h2 : (a.val + 1) % 2 = 1 := by omega
          have h3 : (partner a).val = a.val + 1 := by simp [partner, heven]
          have h4 : ((partner a).val + 1) ≠ 0 := by omega
          have h5 : ((partner a).val + 1) % 2 ≠ 1 := by omega
          simp only [h1, h2, ↓reduceIte, Set.mem_Iic] at ha_mem
          simp only [h4, h5, ↓reduceIte, Set.mem_Ioi] at hp_mem
          have hneg : u a.succ - u (partner a).succ ≤ -t := by linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have h1 : (a.val + 1) ≠ 0 := by omega
          have h2 : (a.val + 1) % 2 ≠ 1 := by omega
          have h3 : (partner a).val = a.val - 1 := by simp [partner, heven]
          have h4 : ((partner a).val + 1) ≠ 0 := by omega
          have h5 : ((partner a).val + 1) % 2 = 1 := by omega
          simp only [h1, h2, ↓reduceIte, Set.mem_Ioi] at ha_mem
          simp only [h4, h5, ↓reduceIte, Set.mem_Iic] at hp_mem
          have hpos : t ≤ u a.succ - u (partner a).succ := by linarith
          rw [abs_of_nonneg (by linarith)]
          exact hpos
      have hmul := mul_le_mul_of_nonneg_left hgap hβ_pos.le
      have hβt : β * t = σ := mul_div_cancel₀ σ hβ_pos.ne'
      linarith
  refine ⟨x, (stdGaussianPi (2 * m + 1)).real U, M, hU_pos, hnorm_sq, hl2sq, hspread,
    ⟨hℓ0.le, hM_match, hM_short_stretch, U, hU_meas, le_rfl, fun u hu ↦
      ⟨(⟨0, by omega⟩, partner ⟨0, by omega⟩), ⟨hu, rfl⟩⟩⟩,
    U, hU_meas, le_rfl, fun u hu a ↦ ⟨partner a, ⟨hu, rfl⟩⟩⟩

/-! ### `ℓ₂²`-Metric Chain Length Bound and Case-2 Disproof of Theorem 12 (`main.tex:584–589`) -/

/-- Under the SDP `ℓ₂²`-triangle inequality (`main.tex:544`), any chain of length `k` whose steps
have Euclidean length at most `ℓ` satisfies `‖x(v_k) - x(v_0)‖^2 ≤ k * ℓ^2` (`main.tex:565`). -/
public theorem coreChain_dist_sq_le {V : Type*} {d : ℕ} {x : V → EuclideanSpace ℝ (Fin d)}
    (hl2 : IsL2SqMetric x) {σ δ ℓ : ℝ} {M : (Fin d → ℝ) → Set (V × V)}
    (hcore : IsMatchingCore x σ δ ℓ M) {k : ℕ} {us : Fin k → (Fin d → ℝ)}
    {v : Fin (k + 1) → V} (hchain : IsCoreChain M us v) :
    ‖x (v (Fin.last k)) - x (v 0)‖ ^ 2 ≤ (k : ℝ) * ℓ ^ 2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have htri : ‖x (v (Fin.last (k + 1))) - x (v 0)‖ ^ 2 ≤
        ‖x (v (Fin.last (k + 1))) - x (v (Fin.last k).castSucc)‖ ^ 2 +
          ‖x (v (Fin.last k).castSucc) - x (v 0)‖ ^ 2 :=
      hl2 _ _ _
    have hstep_mem : (v (Fin.last k).castSucc, v (Fin.last k).succ) ∈ M (us (Fin.last k)) :=
      hchain (Fin.last k)
    have hstep_le : ‖x (v (Fin.last k).castSucc) - x (v (Fin.last k).succ)‖ ≤ ℓ :=
      (hcore.2.2.1 _ _ _ hstep_mem).1
    have hstep_sq : ‖x (v (Fin.last (k + 1))) - x (v (Fin.last k).castSucc)‖ ^ 2 ≤ ℓ ^ 2 := by
      have hsym : ‖x (v (Fin.last (k + 1))) - x (v (Fin.last k).castSucc)‖ =
          ‖x (v (Fin.last k).castSucc) - x (v (Fin.last k).succ)‖ := by
        rw [Fin.succ_last, norm_sub_rev]
      rw [hsym]
      exact pow_le_pow_left₀ (norm_nonneg _) hstep_le 2
    have hpref :
        IsCoreChain M (fun t : Fin k ↦ us t.castSucc) (fun i : Fin (k + 1) ↦ v i.castSucc) :=
      fun t ↦ by
        have h := hchain t.castSucc
        simpa [Fin.castSucc_succ] using h
    have hih := ih hpref
    simp only [Fin.castSucc_zero] at hih
    push_cast
    linarith

/-- Square-root form of `coreChain_dist_sq_le`: `‖x(v_k) - x(v_0)‖ ≤ √k * ℓ` (`main.tex:565`). -/
public theorem coreChain_dist_le_sqrt_mul {V : Type*} {d : ℕ} {x : V → EuclideanSpace ℝ (Fin d)}
    (hl2 : IsL2SqMetric x) {σ δ ℓ : ℝ} {M : (Fin d → ℝ) → Set (V × V)}
    (hcore : IsMatchingCore x σ δ ℓ M) {k : ℕ} {us : Fin k → (Fin d → ℝ)}
    {v : Fin (k + 1) → V} (hchain : IsCoreChain M us v) :
    ‖x (v (Fin.last k)) - x (v 0)‖ ≤ √(k : ℝ) * ℓ := by
  have hsq := coreChain_dist_sq_le hl2 hcore hchain
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg k),
    Real.sqrt_sq hcore.1] at h1
  exact h1

/-- **Case-2 Refutation of Theorem 12 (`main.tex:584–589`)**:
under the SDP `ℓ₂²`-metric constraint (`main.tex:544`), for ANY `(σ, δ, ℓ)`-core `M` with `ℓ > 0`,
ANY integer `P ≥ 2`, and ANY sequence of `k ≤ P` direction vectors in `ℝ^d`, **no** chain of
length `k` in `M` can have endpoints at Euclidean distance `≥ P * ℓ` apart (since every such chain
has endpoint distance at most `√k * ℓ ≤ √P * ℓ < P * ℓ`). -/
public theorem constructive_big_core_literal_false {V : Type*} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (hl2 : IsL2SqMetric x) {σ δ ℓ : ℝ} (hℓ : 0 < ℓ)
    {M : (Fin d → ℝ) → Set (V × V)} (hcore : IsMatchingCore x σ δ ℓ M)
    {P k : ℕ} (hP : 2 ≤ P) (hk : k ≤ P) (us : Fin k → (Fin d → ℝ)) :
    ¬∃ v : Fin (k + 1) → V, IsCoreChain M us v ∧ (P : ℝ) * ℓ ≤ ‖x (v (Fin.last k)) - x (v 0)‖ := by
  rintro ⟨v, hchain, hfar⟩
  have hnear := coreChain_dist_le_sqrt_mul hl2 hcore hchain
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP_gt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 1 < P)
  have hk_le : (k : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hk
  have hsqrt_lt : √(k : ℝ) < (P : ℝ) := by
    calc √(k : ℝ) ≤ √(P : ℝ) := Real.sqrt_le_sqrt hk_le
      _ < (P : ℝ) := by
          have hsq : (P : ℝ) < (P : ℝ) ^ 2 := by nlinarith
          have h := Real.sqrt_lt_sqrt hP_pos.le hsq
          rwa [Real.sqrt_sq hP_pos.le] at h
  have hlt : √(k : ℝ) * ℓ < (P : ℝ) * ℓ := mul_lt_mul_of_pos_right hsqrt_lt hℓ
  linarith

/-- Probabilistic corollary of `constructive_big_core_literal_false`: for any finite vertex set
`V`, any `ℓ₂²`-metric `(σ, δ, ℓ)`-core (`ℓ > 0`), any `P ≥ 2`, and ANY probability measure `μ` on
sequences of `≤ P` direction vectors, the expected number of chains whose endpoints are `≥ P * ℓ`
apart is `0`, strictly smaller than `exp(-C * P^2 * |V|)` for every `C : ℝ` (`main.tex:587–588`). -/
public theorem constructive_big_core_expected_count_zero {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} {x : V → EuclideanSpace ℝ (Fin d)}
    (hl2 : IsL2SqMetric x) {σ δ ℓ : ℝ} (hℓ : 0 < ℓ) {M : (Fin d → ℝ) → Set (V × V)}
    (hcore : IsMatchingCore x σ δ ℓ M) {P : ℕ} (hP : 2 ≤ P)
    (len : Ω → ℕ) (hlen : ∀ ω, len ω ≤ P) (dirs : (ω : Ω) → Fin (len ω) → (Fin d → ℝ))
    [∀ ω, DecidablePred fun v : Fin (len ω + 1) → V ↦
      IsCoreChain M (dirs ω) v ∧ (P : ℝ) * ℓ ≤ ‖x (v (Fin.last (len ω))) - x (v 0)‖]
    (C : ℝ) :
    (∫ ω,
        ((Finset.univ.filter fun v : Fin (len ω + 1) → V ↦
          IsCoreChain M (dirs ω) v ∧
            (P : ℝ) * ℓ ≤ ‖x (v (Fin.last (len ω))) - x (v 0)‖).card : ℝ) ∂μ) <
      Real.exp (-C * (P : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  have hzero (ω : Ω) :
      ((Finset.univ.filter fun v : Fin (len ω + 1) → V ↦
        IsCoreChain M (dirs ω) v ∧
          (P : ℝ) * ℓ ≤ ‖x (v (Fin.last (len ω))) - x (v 0)‖).card : ℝ) = 0 := by
    have hemp :
        (Finset.univ.filter fun v : Fin (len ω + 1) → V ↦
          IsCoreChain M (dirs ω) v ∧
            (P : ℝ) * ℓ ≤ ‖x (v (Fin.last (len ω))) - x (v 0)‖) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ h
      exact constructive_big_core_literal_false hl2 hℓ hcore hP (hlen ω) (dirs ω) ⟨v, h⟩
    simp [hemp]
  simp_rw [hzero, integral_zero]
  exact Real.exp_pos _

/-! ### Positive Correlated-Gaussian Step Bound from Theorem 11 (`main.tex:591–598`) -/

/-- Positive probabilistic consequence of Theorem 11 (`sherman_gaussian_isoperimetry`) for the
correlated Gaussian step of Section 4.3 (`main.tex:591–598`): for any measurable set `A ⊆ ℝ^d` of
active core directions with Gaussian measure `γ_d(A) ≥ δ > 0`, `0 ≤ ρ ≤ 1`, and `τ > 0`, the
Gaussian measure of directions `u` whose `ρ`-correlated Gaussian step `ρ u + √(1 - ρ²) u'` lands
in `A` with probability at most `τ` is at most `τ^(1 - ρ) / δ`. -/
public theorem sherman_active_direction_step_bound {d : ℕ} {ρ δ τ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ) (hτ : 0 < τ)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) (hAδ : δ ≤ (stdGaussianPi d).real A) :
    (stdGaussianPi d).real
        {u : Fin d → ℝ |
          (stdGaussianPi d).real
            {u' : Fin d → ℝ | (fun i ↦ ρ * u i + √(1 - ρ ^ 2) * u' i) ∈ A} ≤ τ} ≤
      τ ^ (1 - ρ) / δ := by
  have hApos : 0 < (stdGaussianPi d).real A := hδ.trans_le hAδ
  have h1 := sherman_gaussian_isoperimetry hρ0 hρ1 hτ hA hApos
  exact h1.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hτ.le _) hδ hAδ)

end Papers.arxiv_1101_2913
