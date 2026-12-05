module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Jindal, Gazal Kochar, Manjish Pal,
   "Maximum Matchings via Glauber Dynamics", arXiv:1107.2482v2, https://arxiv.org/abs/1107.2482v2.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1107_2482.ErgodicAndPathCoupling
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Conductance Upper Bound and Mixing-Time Lower Bound (Section 7)

This module formalizes Section 7 ("Lower Bound via Conductance") of Anant Jindal, Gazal Kochar,
and Manjish Pal, *Maximum Matchings via Glauber Dynamics* (`arXiv:1107.2482v2`), together with the
elementary reversible-chain conductance lower bound on mixing time from Section 4.3:

* `mixingTime_ge_of_cutConductance` and `mixingTime_ge_of_conductance`: For any finite reversible
  Markov chain with strictly positive stationary distribution `π`, mixing at threshold
  `0 < ε < 1 / 2` requires `(1 - 2 ε) ≤ t * ϕ`.
* **Section 7, Lemma 4 (`main.tex:610-613`)** (`lemma_conductance_upper_bound`): For every finite
  graph `G` with `m = |E| ≥ 1`, maximum matching size `k`, and fugacity `λ > 0`, the conductance
  of `glauberChain` satisfies `ϕ ≤ k / m` (with explicit constant `1`), and the same bound holds
  for the standard bottleneck ratio (`bottleneckRatio_le_maxMatchingSize_div_edges`).
* **Section 7, Lemma 5 (`main.tex:634-636`)** (`lemma_mixingTime_lower_bound`): Consequently, for
  every finite graph `G` with `m = |E| ≥ 1` and every `λ > 0`, every `t` with `T_{mix} ≤ t`
  satisfies `(1 - 1 / e) * (m / k) ≤ t` (so `T_{mix} = Ω(m / k)`).
-/

public section

open scoped ENNReal Cslib.Probability.PMF
open Cslib.Probability Cslib.Probability.PMF SimpleGraph

namespace Papers.arxiv_1107_2482

/-! ### General Conductance Lower Bound on Mixing Time -/

section GeneralConductance

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Reversibility implies symmetric ergodic flow across complementary cuts. -/
theorem cutFlow_compl_of_isReversible {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (S : Finset Ω) :
    cutFlow P π Sᶜ = cutFlow P π S := by
  rw [cutFlow_eq_sum, cutFlow_eq_sum, compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hb := congrArg ENNReal.toReal (hrev j i)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at hb

/-- Reversibility implies symmetric cut conductance across complementary cuts. -/
theorem cutConductance_compl_of_isReversible {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (S : Finset Ω) :
    cutConductance P π Sᶜ = cutConductance P π S := by
  rw [cutConductance_eq, cutConductance_eq, cutFlow_compl_of_isReversible hrev, compl_compl,
    mul_comm (subsetMass π Sᶜ)]

/-- The standard bottleneck ratio is at most the paper's symmetric conductance for any reversible
Markov chain on a nontrivial finite state space. -/
theorem bottleneckRatio_le_conductance [Nontrivial Ω] {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (hpos : ∀ x, 0 < π x) :
    bottleneckRatio P π ≤ conductance P π := by
  obtain ⟨S, hS, hSc, hSeq⟩ := exists_cutConductance_eq_conductance P π
  have hsum := subsetMass_add_compl π S
  by_cases hhalf : subsetMass π S ≤ 1 / 2
  · have hposS := subsetMass_pos_of_nonempty hpos hS
    have hposSc := subsetMass_pos_of_nonempty hpos hSc
    have hle1 : subsetMass π Sᶜ ≤ 1 := by linarith [subsetMass_nonneg π S]
    calc bottleneckRatio P π
        ≤ cutFlow P π S / subsetMass π S := bottleneckRatio_le_of_mem P π hS hhalf
      _ ≤ cutFlow P π S / (subsetMass π S * subsetMass π Sᶜ) := by
          rw [div_le_div_iff₀ hposS (mul_pos hposS hposSc)]
          have hq := cutFlow_nonneg P π S
          calc cutFlow P π S * (subsetMass π S * subsetMass π Sᶜ)
              = (cutFlow P π S * subsetMass π S) * subsetMass π Sᶜ := by ring
            _ ≤ (cutFlow P π S * subsetMass π S) * 1 :=
                mul_le_mul_of_nonneg_left hle1 (mul_nonneg hq hposS.le)
            _ = cutFlow P π S * subsetMass π S := mul_one _
      _ = conductance P π := by rw [← cutConductance_eq, hSeq]
  · have hhalf' : subsetMass π Sᶜ ≤ 1 / 2 := by linarith
    have hposS := subsetMass_pos_of_nonempty hpos hS
    have hposSc := subsetMass_pos_of_nonempty hpos hSc
    have hle1 : subsetMass π S ≤ 1 := by linarith [subsetMass_nonneg π Sᶜ]
    calc bottleneckRatio P π
        ≤ cutFlow P π Sᶜ / subsetMass π Sᶜ := bottleneckRatio_le_of_mem P π hSc hhalf'
      _ ≤ cutFlow P π Sᶜ / (subsetMass π Sᶜ * subsetMass π Sᶜᶜ) := by
          rw [compl_compl, div_le_div_iff₀ hposSc (mul_pos hposSc hposS)]
          have hq := cutFlow_nonneg P π Sᶜ
          calc cutFlow P π Sᶜ * (subsetMass π Sᶜ * subsetMass π S)
              = (cutFlow P π Sᶜ * subsetMass π Sᶜ) * subsetMass π S := by ring
            _ ≤ (cutFlow P π Sᶜ * subsetMass π Sᶜ) * 1 :=
                mul_le_mul_of_nonneg_left hle1 (mul_nonneg hq hposSc.le)
            _ = cutFlow P π Sᶜ * subsetMass π Sᶜ := mul_one _
      _ = cutConductance P π Sᶜ := (cutConductance_eq P π Sᶜ).symm
      _ = conductance P π := by rw [cutConductance_compl_of_isReversible hrev, hSeq]

omit [DecidableEq Ω] in
/-- Total variation distance dominates the difference in probability of any event `S`. -/
private theorem subsetMass_sub_le_dist (μ ν : PMF Ω) (S : Finset Ω) :
    subsetMass μ S - subsetMass ν S ≤ dist μ ν := by
  classical
  have h1 : subsetMass μ S - subsetMass ν S = ∑ x ∈ S, ((μ x).toReal - (ν x).toReal) := by
    rw [subsetMass_eq_sum, subsetMass_eq_sum, Finset.sum_sub_distrib]
  have h2 : subsetMass μ S - subsetMass ν S = ∑ x ∈ Sᶜ, ((ν x).toReal - (μ x).toReal) := by
    have ha := subsetMass_add_compl μ S
    have hb := subsetMass_add_compl ν S
    rw [show subsetMass μ S - subsetMass ν S = subsetMass ν Sᶜ - subsetMass μ Sᶜ by linarith,
      subsetMass_eq_sum, subsetMass_eq_sum, Finset.sum_sub_distrib]
  have hle1 : subsetMass μ S - subsetMass ν S ≤ ∑ x ∈ S, |(μ x).toReal - (ν x).toReal| := by
    rw [h1]
    exact (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
  have hle2 : subsetMass μ S - subsetMass ν S ≤ ∑ x ∈ Sᶜ, |(μ x).toReal - (ν x).toReal| := by
    rw [h2]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
  rw [Cslib.Probability.PMF.dist_eq, ← Finset.sum_add_sum_compl S]
  linarith

/-- Union-bound escape inequality: under a stationary start in `S`, the `t`-step probability of
exiting `S` is at most `t * Q(S, Sᶜ)`. -/
private theorem escape_sum_le_mul_cutFlow {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : P.IsStationary π) (S : Finset Ω) (t : ℕ) :
    ∑ i ∈ S, (π i).toReal * ∑ j ∈ Sᶜ, ((P ^ t) i j).toReal ≤ (t : ℝ) * cutFlow P π S := by
  induction t with
  | zero =>
    have hzero : ∀ i ∈ S, ∑ j ∈ Sᶜ, ((P ^ 0) i j).toReal = 0 := by
      intro i hi
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := fun heq => (Finset.mem_compl.mp hj) (heq ▸ hi)
      simp [hne]
    have hsum0 : ∑ i ∈ S, (π i).toReal * ∑ j ∈ Sᶜ, ((P ^ 0) i j).toReal = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, mul_zero]
    rw [hsum0]
    simp
  | succ t ih =>
    have hstep : ∀ i : Ω, ∑ j ∈ Sᶜ, ((P ^ (t + 1)) i j).toReal =
        (∑ z ∈ S, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal) +
        (∑ z ∈ Sᶜ, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal) := by
      intro i
      have hexp : ∑ j ∈ Sᶜ, ((P ^ (t + 1)) i j).toReal =
          ∑ z : Ω, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal := by
        calc ∑ j ∈ Sᶜ, ((P ^ (t + 1)) i j).toReal
            = ∑ j ∈ Sᶜ, ∑ z : Ω, ((P ^ t) i z).toReal * (P z j).toReal :=
              Finset.sum_congr rfl fun j _ => by
                rw [MarkovChain.pow_succ_apply, Cslib.Probability.PMF.bind_apply_toReal]
          _ = ∑ z : Ω, ∑ j ∈ Sᶜ, ((P ^ t) i z).toReal * (P z j).toReal := Finset.sum_comm
          _ = ∑ z : Ω, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal :=
              Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      rw [hexp, ← Finset.sum_add_sum_compl S]
    have hsplit : ∑ i ∈ S, (π i).toReal * ∑ j ∈ Sᶜ, ((P ^ (t + 1)) i j).toReal =
        (∑ i ∈ S, (π i).toReal * ∑ z ∈ S, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal) +
        (∑ i ∈ S, (π i).toReal * ∑ z ∈ Sᶜ, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hstep i, mul_add]
    have hpart1 :
        ∑ i ∈ S, (π i).toReal * ∑ z ∈ S, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal ≤
          cutFlow P π S := by
      have hle_univ :
          ∑ i ∈ S, (π i).toReal * ∑ z ∈ S, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal ≤
          ∑ i : Ω, (π i).toReal * ∑ z ∈ S, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal := by
        refine Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg ENNReal.toReal_nonneg ?_
        exact Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      have heq_flow :
          ∑ i : Ω, (π i).toReal * ∑ z ∈ S, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal =
            cutFlow P π S := by
        calc ∑ i : Ω, (π i).toReal * ∑ z ∈ S, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal
            = ∑ i : Ω, ∑ z ∈ S, ((π i).toReal * ((P ^ t) i z).toReal) * ∑ j ∈ Sᶜ, (P z j).toReal :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun z _ => by ring
          _ = ∑ z ∈ S, ∑ i : Ω, ((π i).toReal * ((P ^ t) i z).toReal) * ∑ j ∈ Sᶜ, (P z j).toReal :=
              Finset.sum_comm
          _ = ∑ z ∈ S, (∑ i : Ω, (π i).toReal * ((P ^ t) i z).toReal) * ∑ j ∈ Sᶜ, (P z j).toReal :=
              Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ z ∈ S, (π z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal := by
              refine Finset.sum_congr rfl fun z _ => ?_
              have hst : (π.bind (P ^ t) z).toReal = (π z).toReal :=
                congrArg (fun μ : PMF Ω => (μ z).toReal) (hπ.bind_pow t)
              rw [Cslib.Probability.PMF.bind_apply_toReal] at hst
              rw [hst]
          _ = cutFlow P π S := by
              rw [cutFlow_eq_sum]
              exact Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
      exact hle_univ.trans_eq heq_flow
    have hpart2 :
        ∑ i ∈ S, (π i).toReal * ∑ z ∈ Sᶜ, ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal ≤
          (t : ℝ) * cutFlow P π S := by
      refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
        ih
      refine Finset.sum_le_sum fun z _ => ?_
      have hle1 : ∑ j ∈ Sᶜ, (P z j).toReal ≤ 1 := by
        calc ∑ j ∈ Sᶜ, (P z j).toReal ≤ ∑ j : Ω, (P z j).toReal :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
          _ = 1 := Cslib.Probability.PMF.sum_toReal (P z)
      calc ((P ^ t) i z).toReal * ∑ j ∈ Sᶜ, (P z j).toReal
          ≤ ((P ^ t) i z).toReal * 1 := mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
        _ = ((P ^ t) i z).toReal := mul_one _
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    linarith

/-- Cut-conductance lower bound on total-variation distance to stationarity after `t` steps. -/
theorem distToStationary_ge_of_cutConductance {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : P.IsStationary π) {S : Finset Ω} (hposS : 0 < subsetMass π S) (t : ℕ) :
    subsetMass π Sᶜ * (1 - (t : ℝ) * cutConductance P π S) ≤ P.distToStationary π t := by
  have h1 : ∑ i ∈ S, (π i).toReal * (subsetMass ((P ^ t) i) S - subsetMass π S) ≤
      subsetMass π S * P.distToStationary π t := by
    conv_rhs => rw [subsetMass_eq_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact (subsetMass_sub_le_dist ((P ^ t) i) π S).trans (P.dist_le_distToStationary π t i)
  have h2 : ∑ i ∈ S, (π i).toReal * (subsetMass ((P ^ t) i) S - subsetMass π S) =
      subsetMass π S * subsetMass π Sᶜ -
        ∑ i ∈ S, (π i).toReal * ∑ j ∈ Sᶜ, ((P ^ t) i j).toReal := by
    have hcompl_S : ∀ i : Ω,
        subsetMass ((P ^ t) i) S - subsetMass π S =
          subsetMass π Sᶜ - ∑ j ∈ Sᶜ, ((P ^ t) i j).toReal := by
      intro i
      have ha := subsetMass_add_compl ((P ^ t) i) S
      have hb := subsetMass_add_compl π S
      rw [subsetMass_eq_sum ((P ^ t) i) Sᶜ] at ha
      linarith
    calc ∑ i ∈ S, (π i).toReal * (subsetMass ((P ^ t) i) S - subsetMass π S)
        = ∑ i ∈ S, ((π i).toReal * subsetMass π Sᶜ -
            (π i).toReal * ∑ j ∈ Sᶜ, ((P ^ t) i j).toReal) :=
          Finset.sum_congr rfl fun i _ => by rw [hcompl_S i, mul_sub]
      _ = (∑ i ∈ S, (π i).toReal * subsetMass π Sᶜ) -
            ∑ i ∈ S, (π i).toReal * ∑ j ∈ Sᶜ, ((P ^ t) i j).toReal := Finset.sum_sub_distrib _ _
      _ = subsetMass π S * subsetMass π Sᶜ -
            ∑ i ∈ S, (π i).toReal * ∑ j ∈ Sᶜ, ((P ^ t) i j).toReal := by
          rw [← Finset.sum_mul, ← subsetMass_eq_sum]
  have hesc := escape_sum_le_mul_cutFlow hπ S t
  have h3 : subsetMass π S * subsetMass π Sᶜ - (t : ℝ) * cutFlow P π S ≤
      subsetMass π S * P.distToStationary π t := by linarith
  by_cases hSc0 : subsetMass π Sᶜ = 0
  · rw [hSc0, zero_mul]
    exact P.distToStationary_nonneg π t
  · have hposSc : 0 < subsetMass π Sᶜ := lt_of_le_of_ne (subsetMass_nonneg π Sᶜ) (Ne.symm hSc0)
    have hrew : subsetMass π S * (subsetMass π Sᶜ * (1 - (t : ℝ) * cutConductance P π S)) =
        subsetMass π S * subsetMass π Sᶜ - (t : ℝ) * cutFlow P π S := by
      rw [cutConductance_eq]
      field_simp [hposS.ne', hposSc.ne']
    rw [← hrew] at h3
    exact le_of_mul_le_mul_left h3 hposS

/-- **Cut-conductance lower bound on mixing time**: for any reversible chain with strictly positive
stationary distribution `π` and any proper nonempty cut `(S, Sᶜ)`, every `t` with
`t_mix(ε) ≤ t` satisfies `1 - 2 ε ≤ t * cutConductance P π S`. -/
theorem mixingTime_ge_of_cutConductance {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (hpos : ∀ x, 0 < π x)
    {S : Finset Ω} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {ε : ℝ} {t : ℕ} (ht : P.mixingTime π ε ≤ t) :
    1 - 2 * ε ≤ (t : ℝ) * cutConductance P π S := by
  have hdt : P.distToStationary π t ≤ ε := (hrev.isStationary.mixingTime_le_iff ε t).mp ht
  have hsum := subsetMass_add_compl π S
  by_cases hhalf : subsetMass π S ≤ 1 / 2
  · have hSc_ge : 1 / 2 ≤ subsetMass π Sᶜ := by linarith
    have hlb := distToStationary_ge_of_cutConductance hrev.isStationary
      (subsetMass_pos_of_nonempty hpos hS) t
    have hcomb : subsetMass π Sᶜ * (1 - (t : ℝ) * cutConductance P π S) ≤ ε := hlb.trans hdt
    by_cases hle1 : 1 - (t : ℝ) * cutConductance P π S ≤ 0
    · have hε_nn : 0 ≤ ε := (P.distToStationary_nonneg π t).trans hdt
      linarith
    · push Not at hle1
      have hhalf_le : (1 / 2 : ℝ) * (1 - (t : ℝ) * cutConductance P π S) ≤
          subsetMass π Sᶜ * (1 - (t : ℝ) * cutConductance P π S) :=
        mul_le_mul_of_nonneg_right hSc_ge hle1.le
      linarith
  · have hS_ge : 1 / 2 ≤ subsetMass π S := by linarith
    have hlb := distToStationary_ge_of_cutConductance hrev.isStationary
      (subsetMass_pos_of_nonempty hpos hSc) t
    rw [compl_compl, cutConductance_compl_of_isReversible hrev] at hlb
    have hcomb : subsetMass π S * (1 - (t : ℝ) * cutConductance P π S) ≤ ε := hlb.trans hdt
    by_cases hle1 : 1 - (t : ℝ) * cutConductance P π S ≤ 0
    · have hε_nn : 0 ≤ ε := (P.distToStationary_nonneg π t).trans hdt
      linarith
    · push Not at hle1
      have hhalf_le : (1 / 2 : ℝ) * (1 - (t : ℝ) * cutConductance P π S) ≤
          subsetMass π S * (1 - (t : ℝ) * cutConductance P π S) :=
        mul_le_mul_of_nonneg_right hS_ge hle1.le
      linarith

/-- **Conductance lower bound on mixing time (Section 4.3)**: for any reversible chain on a
nontrivial finite state space with strictly positive `π`, every `t` with `t_mix(ε) ≤ t` satisfies
`1 - 2 ε ≤ t * conductance P π`. -/
theorem mixingTime_ge_of_conductance [Nontrivial Ω] {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (hpos : ∀ x, 0 < π x)
    {ε : ℝ} {t : ℕ} (ht : P.mixingTime π ε ≤ t) :
    1 - 2 * ε ≤ (t : ℝ) * conductance P π := by
  obtain ⟨S, hS, hSc, hSeq⟩ := exists_cutConductance_eq_conductance P π
  rw [← hSeq]
  exact mixingTime_ge_of_cutConductance hrev hpos hS hSc ht

end GeneralConductance

/-! ### Section 7: Conductance Upper Bound (Lemma 4) and Mixing-Time Lower Bound (Lemma 5) -/

section MatchingConductance

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `G` has at least one edge, the state space `Matching G` is nontrivial (contains `empty G`
and at least one singleton matching). -/
theorem nontrivial_matching_of_edgeFinset_nonempty (hE : G.edgeFinset.Nonempty) :
    Nontrivial (Matching G) := by
  obtain ⟨e, he⟩ := hE
  refine ⟨⟨Matching.empty G, Matching.singleton ((G.mem_edgeFinset).mp he), ?_⟩⟩
  intro heq
  have hc := congrArg Matching.card heq
  simp at hc

/-- Exact self-loop probability at any maximum matching `M` (`main.tex:616-619`). -/
theorem glauberChain_self_of_isMaxMatching {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) {M : Matching G} (hM : M.IsMaxMatching) :
    ((glauberChain G lam hlam hE) M M).toReal =
      1 - (M.card : ℝ) / ((G.edgeFinset.card : ℝ) * (1 + lam)) := by
  classical
  have hm : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  have hden : (1 + lam : ℝ) ≠ 0 := by linarith
  have hsub : M.edges ⊆ G.edgeFinset := fun e he => (G.mem_edgeFinset).mpr (M.mem_edgeSet he)
  rw [glauberChain_apply_toReal]
  have hterm : ∀ e ∈ G.edgeFinset,
      ((glauberEdgeStep G lam hlam M e) M).toReal =
        if e ∈ M.edges then lam / (1 + lam) else 1 := by
    intro e _
    rw [glauberEdgeStep_apply_toReal]
    by_cases he : e ∈ M.edges
    · have ht : M = M.tryInsert e := (Matching.tryInsert_of_mem he).symm
      have hr : M ≠ M.erase e := by
        intro heq
        have hc := Matching.card_erase_of_mem he
        rw [← heq] at hc
        omega
      rw [ite_eq_left he, ite_eq_left ht, ite_eq_right hr, add_zero]
    · have hnot : ¬ M.CanInsert e := Matching.not_canInsert_of_isMaxMatching hM he
      have ht : M = M.tryInsert e := (Matching.tryInsert_of_not_canInsert hnot).symm
      have hr : M = M.erase e := (Matching.erase_of_notMem he).symm
      rw [ite_eq_right he, ite_eq_left ht, ite_eq_left hr]
      field_simp [hden]
      ring
  rw [Finset.sum_congr rfl hterm]
  have hsum :
      ∑ e ∈ G.edgeFinset, (if e ∈ M.edges then lam / (1 + lam) else (1 : ℝ)) =
        (M.edges.card : ℝ) * (lam / (1 + lam)) +
          ((G.edgeFinset.card : ℝ) - (M.edges.card : ℝ)) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hf1 : G.edgeFinset.filter (· ∈ M.edges) = M.edges := Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr hsub)
    have hf2eq : G.edgeFinset.filter (· ∉ M.edges) = G.edgeFinset \ M.edges := by
      ext e
      simp [Finset.mem_sdiff]
    have hf2 : (G.edgeFinset.filter (· ∉ M.edges)).card + M.edges.card = G.edgeFinset.card := by
      rw [hf2eq, Finset.card_sdiff_add_card_eq_card hsub]
    rw [hf1]
    have hcast : ((G.edgeFinset.filter (· ∉ M.edges)).card : ℝ) =
        (G.edgeFinset.card : ℝ) - (M.edges.card : ℝ) := by
      have : ((G.edgeFinset.filter (· ∉ M.edges)).card : ℝ) + (M.edges.card : ℝ) =
          (G.edgeFinset.card : ℝ) := by exact_mod_cast hf2
      linarith
    rw [hcast]
  rw [hsum, ← Matching.card_eq_edges_card]
  field_simp [hm, hden]
  ring

/-- For a singleton cut `{M}` at a maximum matching `M`, the cut conductance is at most `k / m`
(`main.tex:615-630`). -/
theorem cutConductance_singleton_maxMatching_le [DecidableEq V] {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) {M : Matching G} (hM : M.IsMaxMatching) :
    cutConductance (glauberChain G lam hlam hE) (gibbsPMF G lam hlam) {M} ≤
      (Matching.maxMatchingSize G : ℝ) / (G.edgeFinset.card : ℝ) := by
  set P := glauberChain G lam hlam hE
  set π := gibbsPMF G lam hlam
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set k : ℕ := Matching.maxMatchingSize G
  have hm_pos : 0 < m := Nat.cast_pos.mpr hE.card_pos
  have hk_pos : 0 < k := Matching.maxMatchingSize_pos_of_edgeFinset_nonempty hE
  have hden_pos : 0 < 1 + lam := by linarith
  have hMcard : M.card = k := hM.eq_card
  have hπM_pos : 0 < (π M).toReal :=
    ENNReal.toReal_pos (gibbsPMF_apply_ne_zero G hlam M) (PMF.apply_ne_top π M)
  -- Step 1: Exact cut flow out of `{M}` is `π(M) * k / (m * (1 + λ))`.
  have hflow : cutFlow P π {M} = (π M).toReal * ((k : ℝ) / (m * (1 + lam))) := by
    rw [cutFlow_eq_sum, Finset.sum_singleton, ← Finset.mul_sum]
    congr 1
    have hsum1 : ∑ j : Matching G, (P M j).toReal = 1 := Cslib.Probability.PMF.sum_toReal (P M)
    have hsplit : (P M M).toReal + ∑ j ∈ ({M} : Finset (Matching G))ᶜ, (P M j).toReal = 1 := by
      have := Finset.sum_add_sum_compl ({M} : Finset (Matching G)) (fun j => (P M j).toReal)
      simpa [hsum1] using this
    have hself := glauberChain_self_of_isMaxMatching G hlam hE hM
    rw [hMcard] at hself
    linarith
  -- Step 2: Lower bound `π({M}ᶜ) ≥ 1 / (1 + λ)` using any `(k - 1)`-edge submatching `M.erase e₀`.
  have hcompl_ge : 1 / (1 + lam) ≤ subsetMass π ({M} : Finset (Matching G))ᶜ := by
    have hne : M.edges.Nonempty := Finset.card_pos.mp
      (by rw [← Matching.card_eq_edges_card, hMcard]; exact hk_pos)
    obtain ⟨e₀, he₀⟩ := hne
    let M' : Matching G := M.erase e₀
    have hM'ne : M' ≠ M := by
      intro heq
      have hc := Matching.card_erase_of_mem he₀
      rw [show M.erase e₀ = M from heq] at hc
      omega
    have hM'card : M'.card + 1 = k := by
      simpa [M', hMcard] using Matching.card_erase_of_mem he₀
    have hM'mem : M' ∈ ({M} : Finset (Matching G))ᶜ := by simp [hM'ne]
    have hle_compl : (π M').toReal ≤ subsetMass π ({M} : Finset (Matching G))ᶜ := by
      rw [subsetMass_eq_sum]
      exact Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) hM'mem
    have hratio : (π M).toReal = lam * (π M').toReal := by
      rw [gibbsPMF_apply_toReal, gibbsPMF_apply_toReal, hMcard, ← hM'card, pow_succ']
      ring
    have hadd : (π M).toReal + subsetMass π ({M} : Finset (Matching G))ᶜ = 1 := by
      have := subsetMass_add_compl π ({M} : Finset (Matching G))
      simpa [subsetMass_eq_sum] using this
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hSc_pos : 0 < subsetMass π ({M} : Finset (Matching G))ᶜ :=
    lt_of_lt_of_le (div_pos zero_lt_one hden_pos) hcompl_ge
  have hS_eq : subsetMass π ({M} : Finset (Matching G)) = (π M).toReal := by
    simp [subsetMass_eq_sum]
  rw [cutConductance_eq, hflow, hS_eq]
  rw [show (π M).toReal * ((k : ℝ) / (m * (1 + lam))) /
      ((π M).toReal * subsetMass π ({M} : Finset (Matching G))ᶜ) =
      (k : ℝ) / (m * ((1 + lam) * subsetMass π ({M} : Finset (Matching G))ᶜ)) by
    field_simp [hπM_pos.ne', hm_pos.ne', hden_pos.ne', hSc_pos.ne']]
  rw [div_le_div_iff₀ (by positivity) hm_pos]
  have h1 : 1 ≤ (1 + lam) * subsetMass π ({M} : Finset (Matching G))ᶜ := by
    have := (div_le_iff₀ hden_pos).mp hcompl_ge
    linarith
  calc (k : ℝ) * m = (k : ℝ) * m * 1 := (mul_one _).symm
    _ ≤ (k : ℝ) * m * ((1 + lam) * subsetMass π ({M} : Finset (Matching G))ᶜ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (k : ℝ) * (m * ((1 + lam) * subsetMass π ({M} : Finset (Matching G))ᶜ)) := by ring

/-- **Section 7, Lemma 4 (`main.tex:610-613`)**: For every finite graph `G` with `m = |E| ≥ 1`,
maximum matching size `k`, and every fugacity `λ > 0`, the conductance of `glauberChain` satisfies
`ϕ ≤ k / m` (explicit constant `1`, strengthening `ϕ ≤ O(k / m)`). -/
theorem lemma_conductance_upper_bound [DecidableEq V] {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) :
    conductance (glauberChain G lam hlam hE) (gibbsPMF G lam hlam) ≤
      (Matching.maxMatchingSize G : ℝ) / (G.edgeFinset.card : ℝ) := by
  obtain ⟨M, hM⟩ := Matching.exists_isMaxMatching G
  have hS : ({M} : Finset (Matching G)).Nonempty := Finset.singleton_nonempty M
  have hSc : ({M} : Finset (Matching G))ᶜ.Nonempty := by
    refine ⟨Matching.empty G, Finset.mem_compl.mpr ?_⟩
    simp only [Finset.mem_singleton]
    intro heq
    have hk := Matching.maxMatchingSize_pos_of_edgeFinset_nonempty hE
    have hc := hM.eq_card
    rw [← heq, Matching.card_empty] at hc
    omega
  exact (conductance_le_cutConductance _ _ hS hSc).trans
    (cutConductance_singleton_maxMatching_le G hlam hE hM)

/-- Corollary of Lemma 4 for the standard bottleneck ratio (`π(S) ≤ 1 / 2`). -/
theorem bottleneckRatio_le_maxMatchingSize_div_edges [DecidableEq V] {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) :
    bottleneckRatio (glauberChain G lam hlam hE) (gibbsPMF G lam hlam) ≤
      (Matching.maxMatchingSize G : ℝ) / (G.edgeFinset.card : ℝ) := by
  have : Nontrivial (Matching G) := nontrivial_matching_of_edgeFinset_nonempty G hE
  exact (bottleneckRatio_le_conductance (glauberChain_isReversible G hlam hE)
    (gibbsPMF_apply_pos G hlam)).trans (lemma_conductance_upper_bound G hlam hE)

/-- **Section 7, Lemma 5 (`main.tex:634-636`)**: For every finite graph `G` with `m = |E| ≥ 1`,
maximum matching size `k`, and every fugacity `λ > 0`, the mixing time `T_{mix}` satisfies
`T_{mix} ≥ (1 - 1 / e) * (m / k)` (so `T_{mix} = Ω(m / k)`). -/
theorem lemma_mixingTime_lower_bound {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty)
    {t : ℕ}
    (ht : paperMixingTime (glauberChain G lam hlam hE) (gibbsPMF G lam hlam) ≤ t) :
    (1 - 1 / Real.exp 1) * ((G.edgeFinset.card : ℝ) / (Matching.maxMatchingSize G : ℝ)) ≤ t := by
  classical
  have : Nontrivial (Matching G) := nontrivial_matching_of_edgeFinset_nonempty G hE
  rw [paperMixingTime_eq] at ht
  have hge := mixingTime_ge_of_conductance
    (glauberChain_isReversible G hlam hE) (gibbsPMF_apply_pos G hlam) ht
  have hcond := lemma_conductance_upper_bound G hlam hE
  have h2ε : 1 - 2 * paperMixThreshold = 1 - 1 / Real.exp 1 := by
    rw [paperMixThreshold_eq]
    field_simp [(Real.exp_pos 1).ne']
  rw [h2ε] at hge
  have hk_pos : (0 : ℝ) < Matching.maxMatchingSize G :=
    Nat.cast_pos.mpr (Matching.maxMatchingSize_pos_of_edgeFinset_nonempty hE)
  have hm_pos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr hE.card_pos
  have hprod : 1 - 1 / Real.exp 1 ≤
      (t : ℝ) * ((Matching.maxMatchingSize G : ℝ) / (G.edgeFinset.card : ℝ)) :=
    hge.trans (mul_le_mul_of_nonneg_left hcond (Nat.cast_nonneg t))
  rw [show (1 - 1 / Real.exp 1) * ((G.edgeFinset.card : ℝ) / (Matching.maxMatchingSize G : ℝ)) =
      (1 - 1 / Real.exp 1) / ((Matching.maxMatchingSize G : ℝ) / (G.edgeFinset.card : ℝ)) by
    field_simp [hk_pos.ne', hm_pos.ne']]
  rwa [div_le_iff₀ (div_pos hk_pos hm_pos)]

end MatchingConductance

end Papers.arxiv_1107_2482
