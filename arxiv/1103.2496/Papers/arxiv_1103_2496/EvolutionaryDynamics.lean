module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanyan Zhu, Hamidou Tembine, Tamer Basar,
   "Evolutionary Games for Multiple Access Control", arXiv:1103.2496 (v1),
   https://arxiv.org/abs/1103.2496. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1103_2496.EvolutionaryStability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Continuous-Strategy Constrained Evolutionary Game Dynamics and Rest Points

Section 2.5.2 (and the mixed-extension equilibrium bridge to Section 2) of Quanyan Zhu, Hamidou
Tembine, and Tamer Başar, *Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`):
continuous-strategy constrained revision protocols on Borel measure spaces, mass conservation,
constrained BNN, replicator, and $\theta$-Smith dynamics, mixed-extension vs. action-feasible
symmetric Nash equilibria, rest-point theorems, and full-support BNN Nash-stationarity equivalence.

## Main declarations

* `isMixedActionFeasible`, `meanDynamicsRate`, `microscopicRateDensity`,
  `meanDynamicsRate_self_eq_setIntegral_microscopicRateDensity`, `meanDynamicsRate_univ_eq_zero`,
  `counterexample_outer_mu_not_mass_conserving`: Feasibility, mean dynamics, and mass conservation.
* `constrainedBNNProtocol`, `constrainedReplicatorProtocol`, `constrainedThetaSmithProtocol`,
  `IsEvolutionaryRestPoint`, `IsMixedExtensionSymmetricNash`, `IsSymmetricMixedNash`,
  `expectedMixedPayoff_eq_integral_symmetricActionPayoff`,
  `isSymmetricMixedNash_of_isMixedExtensionSymmetricNash`,
  `dirac_isMixedExtensionSymmetricNash_iff`, `dirac_isSymmetricMixedNash_iff`,
  `symmetricEqRate_dirac_isMixedNash`: Revision protocols, rest points, and Nash bridges.
* `thm_symmetricMixedNash_isRestPoint`, `thm_isMixedExtensionSymmetricNash_isRestPoint`,
  `cor_constrainedESS_dirac_isRestPoint`, `thm_bnn_restPoint_iff_isSymmetricMixedNash`,
  `counterexample_bnn_restPoint_without_aefeasible_not_nash`: Rest-point theorems, BNN equivalence,
  and full-support counterexample without almost-everywhere mixed-action feasibility.

## Source correspondence

* Section 2 (lines 195–202 of `ISDG2010v3.tex`, `arXiv:1103.2496v1`) & Section 2.5.2
  (lines 429–495): `isMixedActionFeasible`, `meanDynamicsRate`,
  `microscopicRateDensity`, `meanDynamicsRate_self_eq_setIntegral_microscopicRateDensity`,
  `meanDynamicsRate_univ_eq_zero`, `constrainedBNNProtocol`, `constrainedReplicatorProtocol`,
  `constrainedThetaSmithProtocol`, `IsEvolutionaryRestPoint`, `IsMixedExtensionSymmetricNash`,
  `IsSymmetricMixedNash`, `dirac_isMixedExtensionSymmetricNash_iff`,
  `dirac_isSymmetricMixedNash_iff`, `symmetricEqRate_dirac_isMixedNash`,
  `expectedMixedPayoff_eq_integral_symmetricActionPayoff`,
  `isSymmetricMixedNash_of_isMixedExtensionSymmetricNash`, `thm_symmetricMixedNash_isRestPoint`,
  `thm_isMixedExtensionSymmetricNash_isRestPoint`, `cor_constrainedESS_dirac_isRestPoint`,
  `volume_restrict_Icc_pos_on_feasible`, `thm_bnn_restPoint_iff_isSymmetricMixedNash`.

## Formalization Notes

* Lines 451–454: integrating $V(a, \lambda_t)$ against $\mu \ne \lambda_t$ breaks mass conservation
  (`counterexample_outer_mu_not_mass_conserving`); `meanDynamicsRate` couples inflow to
  $\mu_{\mathrm{ref}}$ and outflow to $\lambda_t$ (`meanDynamicsRate_univ_eq_zero`).
* Lines 485–487: full support on $[0, C_{\{i\}}]$ and $(\lambda, \ldots, \lambda) \in
  \mathcal{M}(\mathcal{C})$ alone do not make a BNN rest point a symmetric Nash equilibrium
  (`counterexample_bnn_restPoint_without_aefeasible_not_nash`); almost-everywhere mixed-action
  feasibility alongside positive $\mu_{\mathrm{ref}}$-mass on open feasible subintervals restores
  the equivalence (`thm_bnn_restPoint_iff_isSymmetricMixedNash`).
-/

public section

namespace Papers.arxiv_1103_2496

open MeasureTheory
open scoped BigOperators ENNReal Topology

variable {ι : Type*}

private lemma update_const_mem_capacityRegion [DecidableEq ι] {C : Finset ι → ℝ} {b x y : ℝ}
    (hb : (fun _ : ι ↦ b) ∈ capacityRegion C) (hx : 0 ≤ x ∧ x ≤ b) (hy : 0 ≤ y ∧ y ≤ b) (i : ι) :
    Function.update (fun _ : ι ↦ x) i y ∈ capacityRegion C :=
  mem_capacityRegion_of_le (fun k ↦ by by_cases hk : k = i <;> simp [hk, hx.1, hy.1])
    (fun k ↦ by by_cases hk : k = i <;> simp [hk, hx.2, hy.2]) hb

private lemma update_const_sum_univ [Fintype ι] [DecidableEq ι] (r a : ℝ) (i : ι) :
    ∑ k : ι, Function.update (fun _ : ι ↦ r) i a k = a + ((Fintype.card ι : ℝ) - 1) * r := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, add_comm,
    Finset.sum_congr rfl fun k hk ↦
      Function.update_of_ne (Finset.ne_of_mem_erase hk) a (fun _ : ι ↦ r),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]

private lemma integral_update_dirac [DecidableEq ι] (lam : Measure ℝ) (i : ι) (a : ℝ) :
    (fun k ↦ ∫ x, x ∂Function.update (fun _ : ι ↦ lam) i (Measure.dirac a) k) =
      Function.update (fun _ : ι ↦ ∫ x, x ∂lam) i a := by
  ext k; by_cases hk : k = i <;> simp [hk]

/-! ### Continuous-Strategy Constrained Evolutionary Dynamics and Rest Points -/

/-- Single-user mixed-action feasibility $(\delta_a, \lambda, \ldots, \lambda) \in
\mathcal{M}(\mathcal{C})$. -/
def isMixedActionFeasible [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (i : ι) (a : ℝ) (lam : Measure ℝ) : Prop :=
  Function.update (fun _ : ι ↦ lam) i (Measure.dirac a) ∈ mixedCapacityRegion C

@[simp, grind =]
theorem isMixedActionFeasible_iff [Fintype ι] [DecidableEq ι] {C : Finset ι → ℝ} {i : ι} {a : ℝ}
    {lam : Measure ℝ} : isMixedActionFeasible C i a lam ↔
      Function.update (fun _ : ι ↦ lam) i (Measure.dirac a) ∈ mixedCapacityRegion C :=
  by exact Iff.rfl

private lemma dirac_isMixedActionFeasible_iff [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {i : ι} {a r : ℝ} :
    isMixedActionFeasible C i a (Measure.dirac r) ↔
      Function.update (fun _ : ι ↦ r) i a ∈ capacityRegion C := by
  rw [isMixedActionFeasible_iff, ← dirac_mem_mixedCapacityRegion_iff]
  have heq : Function.update (fun _ : ι ↦ Measure.dirac r) i (Measure.dirac a) =
      fun k ↦ Measure.dirac (Function.update (fun _ : ι ↦ r) i a k) := by
    ext k; by_cases hk : k = i <;> simp [hk]
  rw [heq]

/-- For $(\lambda, \ldots, \lambda) \in \mathcal{M}(\mathcal{C})$, the mixed-feasible actions form
$[0, \mathrm{maxFeasibleRate}(C, i, (\mathbb{E}[\lambda], \ldots, \mathbb{E}[\lambda]))]$. -/
theorem isMixedActionFeasible_iff_mem_Icc [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {i : ι} {lam : Measure ℝ}
    (hlam : (fun _ : ι ↦ lam) ∈ mixedCapacityRegion C) (a : ℝ) :
    isMixedActionFeasible C i a lam ↔
      a ∈ Set.Icc 0 (maxFeasibleRate C i (fun _ : ι ↦ ∫ x, x ∂lam)) := by
  have ⟨hprob, hmean⟩ := mem_mixedCapacityRegion_iff_mean_mem_capacityRegion.mp hlam
  rw [← coupledActionSet_eq_Icc (update_zero_mem_capacityRegion hmean i), mem_coupledActionSet_iff,
    isMixedActionFeasible_iff, mem_mixedCapacityRegion_iff_mean_mem_capacityRegion,
    integral_update_dirac]
  refine ⟨fun ⟨hupd_prob, hupd_cap⟩ ↦ ?_, fun ⟨⟨ha0, _⟩, hupd_cap⟩ ↦ ⟨fun k ↦ ?_, hupd_cap⟩⟩
  · have hdir := (hupd_prob i).2.1
    rw [Function.update_self, Measure.dirac_apply' a measurableSet_Iio] at hdir
    have ha0 : 0 ≤ a := by by_contra hlt; push Not at hlt; simp [hlt] at hdir
    exact ⟨⟨ha0, by simpa using le_singleton_of_mem_capacityRegion hupd_cap i⟩, hupd_cap⟩
  · by_cases hk : k = i
    · subst hk; rw [Function.update_self]
      exact ⟨inferInstance, by simp [Measure.dirac_apply' a measurableSet_Iio, not_lt.mpr ha0],
        integrable_dirac (by simp)⟩
    · rw [Function.update_of_ne hk]; exact hprob k

/-- Whenever $a$ is mixed-action feasible against $\lambda$, $F(a, \lambda)$ satisfies the
mean-rate indicator formula. -/
theorem symmetricActionPayoff_eq_meanBound_indicator_of_isMixedActionFeasible
    [Fintype ι] [DecidableEq ι] {C : Finset ι → ℝ} (g : ℝ → ℝ) {i : ι} {a : ℝ} {lam : Measure ℝ}
    (ha : isMixedActionFeasible C i a lam) :
    symmetricActionPayoff C g i a lam =
      (Set.Icc 0 (C Finset.univ - ((Fintype.card ι : ℝ) - 1) * ∫ x, x ∂lam)).indicator
        (fun x ↦ g x *
          (Measure.pi fun _ : {j : ι // j ≠ i} ↦ lam).real (opponentFeasibleSlice C i x)) a := by
  apply lem_symmetricActionPayoff_eq_meanBound_indicator
  have huniv := (mem_mixedCapacityRegion_iff_mean_mem_capacityRegion.mp ha).2.2
    Finset.univ ⟨i, Finset.mem_univ i⟩
  change ∑ k : ι, (fun k ↦ ∫ x, x ∂Function.update (fun _ : ι ↦ lam) i (Measure.dirac a) k) k ≤
    C Finset.univ at huniv
  rw [integral_update_dirac, update_const_sum_univ] at huniv; linarith

/-- Continuous-strategy mean evolutionary dynamics $\dot{\lambda}_t(E)$ with growth rate $K$,
reference measure $\mu_{\mathrm{ref}}$, and revision protocol $\beta$. -/
noncomputable def meanDynamicsRate (K : ℝ) (μ_ref : Measure ℝ)
    (β : Measure ℝ → ℝ → ℝ → ℝ) (lam : Measure ℝ) (E : Set ℝ) : ℝ :=
  K * ((∫ a in E, (∫ x, β lam x a ∂lam) ∂μ_ref) - (∫ a in E, (∫ x, β lam a x ∂μ_ref) ∂lam))

theorem meanDynamicsRate_def (K : ℝ) (μ_ref : Measure ℝ)
    (β : Measure ℝ → ℝ → ℝ → ℝ) (lam : Measure ℝ) (E : Set ℝ) :
    meanDynamicsRate K μ_ref β lam E =
      K * ((∫ a in E, (∫ x, β lam x a ∂lam) ∂μ_ref) - (∫ a in E, (∫ x, β lam a x ∂μ_ref) ∂lam)) :=
  by rfl

/-- Microscopic net rate density $V(a, \lambda) = K (\int \beta^x_a(\lambda)\, d\lambda(x) -
\int \beta^a_x(\lambda)\, d\lambda(x))$. -/
noncomputable def microscopicRateDensity (K : ℝ) (β : Measure ℝ → ℝ → ℝ → ℝ)
    (lam : Measure ℝ) (a : ℝ) : ℝ :=
  K * ((∫ x, β lam x a ∂lam) - (∫ x, β lam a x ∂lam))

theorem microscopicRateDensity_def (K : ℝ) (β : Measure ℝ → ℝ → ℝ → ℝ)
    (lam : Measure ℝ) (a : ℝ) :
    microscopicRateDensity K β lam a = K * ((∫ x, β lam x a ∂lam) - (∫ x, β lam a x ∂lam)) :=
  by rfl

/-- When $\mu_{\mathrm{ref}} = \lambda$, `meanDynamicsRate` equals
$\int_E V(a, \lambda)\, d\lambda(a)$. -/
theorem meanDynamicsRate_self_eq_setIntegral_microscopicRateDensity
    (K : ℝ) (β : Measure ℝ → ℝ → ℝ → ℝ) (lam : Measure ℝ) (E : Set ℝ)
    (h_in : IntegrableOn (fun a ↦ ∫ x, β lam x a ∂lam) E lam)
    (h_out : IntegrableOn (fun a ↦ ∫ x, β lam a x ∂lam) E lam) :
    meanDynamicsRate K lam β lam E = ∫ a in E, microscopicRateDensity K β lam a ∂lam := by
  simp only [meanDynamicsRate, microscopicRateDensity, integral_const_mul, integral_sub h_in h_out]

/-- Mass conservation $\dot{\lambda}_t(\mathbb{R}) = 0$ whenever $\beta(\lambda)$ is integrable on
$\lambda \otimes \mu_{\mathrm{ref}}$. -/
theorem meanDynamicsRate_univ_eq_zero (K : ℝ) (μ_ref : Measure ℝ)
    (β : Measure ℝ → ℝ → ℝ → ℝ) (lam : Measure ℝ) [SigmaFinite lam] [SigmaFinite μ_ref]
    (hint : Integrable (fun p : ℝ × ℝ ↦ β lam p.1 p.2) (lam.prod μ_ref)) :
    meanDynamicsRate K μ_ref β lam Set.univ = 0 := by
  rw [meanDynamicsRate, Measure.restrict_univ, Measure.restrict_univ,
    ← integral_prod_symm _ hint, ← integral_prod _ hint, sub_self, mul_zero]

/-- Constrained Brown–von Neumann–Nash (BNN) revision protocol $\beta^x_a(\lambda)$. -/
noncomputable def constrainedBNNProtocol [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (lam : Measure ℝ) (x a : ℝ) : ℝ := by
  classical
  exact if isMixedActionFeasible C i a lam ∧ isMixedActionFeasible C i x lam then
    max (symmetricActionPayoff C g i a lam - ∫ y, symmetricActionPayoff C g i y lam ∂lam) 0 else 0

theorem constrainedBNNProtocol_def [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (lam : Measure ℝ) (x a : ℝ) :
    constrainedBNNProtocol C g i lam x a = by
      classical
      exact if isMixedActionFeasible C i a lam ∧ isMixedActionFeasible C i x lam then
        max (symmetricActionPayoff C g i a lam - ∫ y, symmetricActionPayoff C g i y lam ∂lam) 0
      else 0 := by rfl

/-- Constrained replicator revision protocol $\beta^x_a(\lambda)$. -/
noncomputable def constrainedReplicatorProtocol [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (lam : Measure ℝ) (x a : ℝ) : ℝ := by
  classical
  exact if isMixedActionFeasible C i a lam ∧ isMixedActionFeasible C i x lam then
    max (symmetricActionPayoff C g i a lam - symmetricActionPayoff C g i x lam) 0 else 0

theorem constrainedReplicatorProtocol_def [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (lam : Measure ℝ) (x a : ℝ) :
    constrainedReplicatorProtocol C g i lam x a = by
      classical
      exact if isMixedActionFeasible C i a lam ∧ isMixedActionFeasible C i x lam then
        max (symmetricActionPayoff C g i a lam - symmetricActionPayoff C g i x lam) 0 else 0 :=
  by rfl

/-- Constrained $\theta$-Smith revision protocol $\beta^x_a(\lambda)$. -/
noncomputable def constrainedThetaSmithProtocol [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (θ : ℝ) (lam : Measure ℝ) (x a : ℝ) : ℝ := by
  classical
  exact if isMixedActionFeasible C i a lam ∧ isMixedActionFeasible C i x lam then
    (max (symmetricActionPayoff C g i a lam - symmetricActionPayoff C g i x lam) 0) ^ θ else 0

theorem constrainedThetaSmithProtocol_def [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (θ : ℝ) (lam : Measure ℝ) (x a : ℝ) :
    constrainedThetaSmithProtocol C g i θ lam x a = by
      classical
      exact if isMixedActionFeasible C i a lam ∧ isMixedActionFeasible C i x lam then
        (max (symmetricActionPayoff C g i a lam - symmetricActionPayoff C g i x lam) 0) ^ θ
      else 0 := by rfl

@[simp, grind =]
theorem constrainedThetaSmithProtocol_one [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (lam : Measure ℝ) (x a : ℝ) :
    constrainedThetaSmithProtocol C g i 1 lam x a =
      constrainedReplicatorProtocol C g i lam x a := by
  classical dsimp [constrainedThetaSmithProtocol, constrainedReplicatorProtocol]; split_ifs <;> simp

/-- Integrating `microscopicRateDensity` directly against $\mu_{\mathrm{ref}} \ne \lambda$ fails to
conserve mass for the constrained BNN protocol on the two-user AWGN MAC. -/
theorem counterexample_outer_mu_not_mass_conserving :
    let C := subsetCapacity (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) 1
    let g : ℝ → ℝ := fun x ↦ x + 1
    let rStar : ℝ := symmetricEqRate 1 1 1 (Fintype.card (Fin 2))
    let lam : Measure ℝ := Measure.dirac 0
    let μ_ref : Measure ℝ := Measure.dirac rStar
    (fun _ : Fin 2 ↦ lam) ∈ mixedCapacityRegion C ∧
      (fun _ : Fin 2 ↦ μ_ref) ∈ mixedCapacityRegion C ∧
      ∫ a, microscopicRateDensity 1 (constrainedBNNProtocol C g 0) lam a ∂μ_ref = rStar ∧
      ∫ a, microscopicRateDensity 1 (constrainedBNNProtocol C g 0) lam a ∂μ_ref ≠ 0 := by
  dsimp only
  set C := subsetCapacity (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) 1
  set g : ℝ → ℝ := fun x ↦ x + 1
  set rStar : ℝ := symmetricEqRate 1 1 1 (Fintype.card (Fin 2))
  have hr_pos : 0 < rStar := symmetricEqRate_pos one_pos one_pos one_pos Fintype.card_pos
  have hr_cap : (fun _ : Fin 2 ↦ rStar) ∈ capacityRegion C :=
    (const_mem_awgnCapacityRegion_iff one_pos zero_le_one zero_le_one).mpr ⟨hr_pos.le, le_rfl⟩
  have h0_cap : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ capacityRegion C :=
    zero_mem_capacityRegion fun _ _ ↦ subsetCapacity_nonneg one_pos (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_le_one)
  have hupd_cap := update_const_mem_capacityRegion hr_cap ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ 0
  have h0_feas : isMixedActionFeasible C 0 0 (Measure.dirac 0) :=
    dirac_isMixedActionFeasible_iff.mpr (by rwa [Function.update_eq_self])
  have hr_feas : isMixedActionFeasible C 0 rStar (Measure.dirac 0) :=
    dirac_isMixedActionFeasible_iff.mpr hupd_cap
  have hF0 : symmetricActionPayoff C g 0 0 (Measure.dirac 0) = 1 := by
    rw [(lem_symmetricActionPayoff_dirac_eq_meanBound_indicator C g 0 0 0).1,
      Function.update_eq_self, macPayoff_of_mem h0_cap]; norm_num [g]
  have hFr : symmetricActionPayoff C g 0 rStar (Measure.dirac 0) = rStar + 1 := by
    rw [(lem_symmetricActionPayoff_dirac_eq_meanBound_indicator C g 0 rStar 0).1,
      macPayoff_of_mem hupd_cap, Function.update_self]
  have hint_val : ∫ a, microscopicRateDensity 1 (constrainedBNNProtocol C g 0) (Measure.dirac 0) a
      ∂Measure.dirac rStar = rStar := by
    classical
    simp only [integral_dirac, microscopicRateDensity]; dsimp only [constrainedBNNProtocol]
    simp only [hr_feas, h0_feas, and_self, ↓reduceIte, integral_dirac, hFr, hF0, sub_self,
      max_self, add_sub_cancel_right, max_eq_left hr_pos.le]; ring
  exact ⟨dirac_mem_mixedCapacityRegion_iff.mpr h0_cap, dirac_mem_mixedCapacityRegion_iff.mpr hr_cap,
    hint_val, hint_val.symm ▸ hr_pos.ne'⟩

/-- Rest-point predicate $\dot{\lambda}_t(E) = 0$ for all Borel sets $E \subseteq \mathbb{R}$. -/
def IsEvolutionaryRestPoint (K : ℝ) (μ_ref : Measure ℝ)
    (β : Measure ℝ → ℝ → ℝ → ℝ) (lam : Measure ℝ) : Prop :=
  ∀ E : Set ℝ, MeasurableSet E → meanDynamicsRate K μ_ref β lam E = 0

@[simp, grind =]
theorem isEvolutionaryRestPoint_iff {K : ℝ} {μ_ref : Measure ℝ} {β : Measure ℝ → ℝ → ℝ → ℝ}
    {lam : Measure ℝ} : IsEvolutionaryRestPoint K μ_ref β lam ↔
      ∀ E : Set ℝ, MeasurableSet E → meanDynamicsRate K μ_ref β lam E = 0 := by exact Iff.rfl

/-- Symmetric Nash equilibrium in the mixed extension $\mathcal{M}(\mathcal{C})$, requiring
$(\lambda, \ldots, \lambda) \in \mathcal{M}(\mathcal{C})$ and optimality of $\lambda$ against all
unilateral mixed deviations $\nu$ with $(\nu, \lambda, \ldots, \lambda) \in
\mathcal{M}(\mathcal{C})$. -/
def IsMixedExtensionSymmetricNash [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (lam : Measure ℝ) : Prop :=
  (fun _ : ι ↦ lam) ∈ mixedCapacityRegion C ∧
    ∀ ν : Measure ℝ, Function.update (fun _ : ι ↦ lam) i ν ∈ mixedCapacityRegion C →
      expectedMixedPayoff C (fun _ ↦ g) i ν lam ≤ expectedMixedPayoff C (fun _ ↦ g) i lam lam

@[simp, grind =]
theorem isMixedExtensionSymmetricNash_iff [Fintype ι] [DecidableEq ι] {C : Finset ι → ℝ}
    {g : ℝ → ℝ} {i : ι} {lam : Measure ℝ} : IsMixedExtensionSymmetricNash C g i lam ↔
      (fun _ : ι ↦ lam) ∈ mixedCapacityRegion C ∧
        ∀ ν : Measure ℝ, Function.update (fun _ : ι ↦ lam) i ν ∈ mixedCapacityRegion C →
          expectedMixedPayoff C (fun _ ↦ g) i ν lam ≤
            expectedMixedPayoff C (fun _ ↦ g) i lam lam := by exact Iff.rfl

/-- Symmetric constrained mixed Nash equilibrium. -/
def IsSymmetricMixedNash [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (lam : Measure ℝ) : Prop :=
  (fun _ : ι ↦ lam) ∈ mixedCapacityRegion C ∧ (∀ᵐ x ∂lam, isMixedActionFeasible C i x lam) ∧
    ∀ a : ℝ, isMixedActionFeasible C i a lam →
      symmetricActionPayoff C g i a lam ≤ ∫ y, symmetricActionPayoff C g i y lam ∂lam

@[simp, grind =]
theorem isSymmetricMixedNash_iff [Fintype ι] [DecidableEq ι] {C : Finset ι → ℝ} {g : ℝ → ℝ}
    {i : ι} {lam : Measure ℝ} : IsSymmetricMixedNash C g i lam ↔
      (fun _ : ι ↦ lam) ∈ mixedCapacityRegion C ∧ (∀ᵐ x ∂lam, isMixedActionFeasible C i x lam) ∧
        ∀ a : ℝ, isMixedActionFeasible C i a lam →
          symmetricActionPayoff C g i a lam ≤ ∫ y, symmetricActionPayoff C g i y lam ∂lam :=
  by exact Iff.rfl

/-- A Dirac population state $\delta_r$ is a symmetric constrained mixed Nash equilibrium of the
homogeneous AWGN MAC rate game if and only if $r = C_{\mathcal{N}} / N$. -/
theorem dirac_isSymmetricMixedNash_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq r : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) (i : ι) :
    IsSymmetricMixedNash (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i (Measure.dirac r) ↔
      r = symmetricEqRate P h σ₀sq (Fintype.card ι) := by
  set C := subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq
  set rStar := symmetricEqRate P h σ₀sq (Fintype.card ι)
  refine ⟨fun ⟨hmem, _, hopt⟩ ↦ ?_, fun hr ↦ ?_⟩
  · have hr_cap := dirac_mem_mixedCapacityRegion_iff.mp hmem
    have hr_b := (const_mem_awgnCapacityRegion_iff hσ hP hh).mp hr_cap
    by_contra hne
    have hr_lt : r < rStar := lt_of_le_of_ne hr_b.2 hne
    have hrStar_cap : (fun _ : ι ↦ rStar) ∈ capacityRegion C :=
      (const_mem_awgnCapacityRegion_iff hσ hP hh).mpr ⟨le_trans hr_b.1 hr_lt.le, le_rfl⟩
    have hupd := update_const_mem_capacityRegion hrStar_cap ⟨hr_b.1, hr_lt.le⟩
      ⟨le_trans hr_b.1 hr_lt.le, le_rfl⟩ i
    have hle := hopt rStar (dirac_isMixedActionFeasible_iff.mpr hupd)
    rw [integral_dirac, (lem_symmetricActionPayoff_dirac_eq_meanBound_indicator C g i rStar r).1,
      (lem_symmetricActionPayoff_dirac_eq_meanBound_indicator C g i r r).1,
      Function.update_eq_self, macPayoff_of_mem hupd, macPayoff_of_mem hr_cap,
      Function.update_self] at hle
    exact not_lt_of_ge hle (hg_mono hr_b.1 (le_trans hr_b.1 hr_lt.le) hr_lt)
  · subst hr
    have hrStar_face := const_symmetricEqRate_mem_maxFace (ι := ι) hσ hP hh
    have hnash := (prop_const_isConstrainedPureNash_iff (ι := ι) hσ hP hh hg_mono hg_nonneg).mpr rfl
    have hmixed : (fun _ : ι ↦ Measure.dirac rStar) ∈ mixedCapacityRegion C :=
      dirac_mem_mixedCapacityRegion_iff.mpr hrStar_face.1
    refine ⟨hmixed, ?_, fun a _ ↦ ?_⟩
    · rw [ae_dirac_iff (by
          rw [show {a | isMixedActionFeasible C i a (Measure.dirac rStar)} =
              Set.Icc 0 (maxFeasibleRate C i fun _ : ι ↦ ∫ x, x ∂Measure.dirac rStar) from
            Set.ext fun a ↦ isMixedActionFeasible_iff_mem_Icc (i := i) hmixed a]
          exact isClosed_Icc.measurableSet),
        dirac_isMixedActionFeasible_iff, Function.update_eq_self]
      exact hrStar_face.1
    · rw [integral_dirac,
        (lem_symmetricActionPayoff_dirac_eq_meanBound_indicator C g i a rStar).1,
        (lem_symmetricActionPayoff_dirac_eq_meanBound_indicator C g i rStar rStar).1,
        Function.update_eq_self]
      exact (isConstrainedPureNash_iff.mp hnash).2 i a

/-- A Dirac population state $\delta_r$ is a symmetric Nash equilibrium in the mixed extension
$\mathcal{M}(\mathcal{C})$ of the homogeneous AWGN MAC rate game if and only if
$r = C_{\mathcal{N}} / N$. -/
theorem dirac_isMixedExtensionSymmetricNash_iff [Fintype ι] [DecidableEq ι]
    {P h σ₀sq r : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) (i : ι) :
    IsMixedExtensionSymmetricNash (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i
        (Measure.dirac r) ↔
      r = symmetricEqRate P h σ₀sq (Fintype.card ι) := by
  let _ : Nonempty ι := ⟨i⟩
  set C := subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq
  set rStar := symmetricEqRate P h σ₀sq (Fintype.card ι)
  refine ⟨fun ⟨hmem, hopt⟩ ↦ (dirac_isSymmetricMixedNash_iff hσ hP hh hg_mono hg_nonneg i).mp ?_,
    fun hr ↦ ?_⟩
  · refine ⟨hmem, ?_, fun a ha ↦ ?_⟩
    · rw [ae_dirac_iff (show MeasurableSet {a | isMixedActionFeasible C i a (Measure.dirac r)} by
          rw [show {a | isMixedActionFeasible C i a (Measure.dirac r)} =
              Set.Icc 0 (maxFeasibleRate C i fun _ : ι ↦ ∫ x, x ∂Measure.dirac r) from
            Set.ext fun a ↦ isMixedActionFeasible_iff_mem_Icc (i := i) hmem a]
          exact isClosed_Icc.measurableSet),
        dirac_isMixedActionFeasible_iff, Function.update_eq_self]
      exact dirac_mem_mixedCapacityRegion_iff.mp hmem
    · rw [integral_dirac]; have hle := hopt (Measure.dirac a) ha
      rwa [← symmetricActionPayoff_eq_expectedMixedPayoff_dirac,
        ← symmetricActionPayoff_eq_expectedMixedPayoff_dirac] at hle
  · subst hr
    have hrStar_nn : 0 ≤ rStar := symmetricEqRate_nonneg hσ hP hh _
    have hrStar_face := const_symmetricEqRate_mem_maxFace (ι := ι) hσ hP hh
    have hsum_rStar : rStar + ((Fintype.card ι : ℝ) - 1) * rStar = C Finset.univ := by
      rw [← update_const_sum_univ rStar rStar i, Function.update_eq_self]; exact hrStar_face.2
    refine ⟨dirac_mem_mixedCapacityRegion_iff.mpr hrStar_face.1, fun ν hν ↦ ?_⟩
    rw [← symmetricActionPayoff_eq_expectedMixedPayoff_dirac,
      (lem_symmetricActionPayoff_dirac_eq_meanBound_indicator C g i rStar rStar).1,
      Function.update_eq_self, macPayoff_of_mem hrStar_face.1]
    let μ_upd : ι → Measure ℝ := Function.update (fun _ : ι ↦ Measure.dirac rStar) i ν
    let _ : ∀ k, IsProbabilityMeasure (μ_upd k) := fun k ↦
      ((mem_mixedCapacityRegion_iff.mp hν).1 k).1
    have hae_coord : ∀ᵐ α ∂Measure.pi μ_upd, ∀ k, k ≠ i → α k = rStar := by
      rw [ae_all_iff]; intro k
      by_cases hk : k = i
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hk h
      · rw [ae_iff]
        let s : ι → Set ℝ := Function.update (fun _ ↦ Set.univ) k {rStar}ᶜ
        have hsub : {α : ι → ℝ | ¬ (k ≠ i → α k = rStar)} ⊆ Set.univ.pi s := fun α h j _ ↦ by
          by_cases hj : j = k
          · subst hj; dsimp only [s]; rw [Function.update_self]; exact fun heq ↦ h fun _ ↦ heq
          · simp [s, hj]
        refine measure_mono_null hsub ?_
        rw [Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ k)
          (by simp [μ_upd, s, hk, Measure.dirac_apply' rStar (measurableSet_singleton rStar).compl])
    have hae_le : (fun α ↦ macPayoff C (fun _ ↦ g) i α) ≤ᵐ[Measure.pi μ_upd] fun _ ↦ g rStar :=
      hae_coord.mono fun α hα ↦ by
        dsimp only; by_cases hmem : α ∈ capacityRegion C
        · have hupd_eq : α = Function.update (fun _ : ι ↦ rStar) i (α i) := by
            ext k; by_cases hk : k = i <;> simp [hk, hα]
          have huniv := hmem.2 Finset.univ ⟨i, Finset.mem_univ i⟩
          rw [hupd_eq, update_const_sum_univ] at huniv; rw [macPayoff_of_mem hmem]
          exact hg_mono.monotoneOn (hmem.1 i) hrStar_nn (by linarith)
        · rw [macPayoff_of_notMem hmem]; exact hg_nonneg rStar hrStar_nn
    have hC_nn : 0 ≤ C {i} := subsetCapacity_nonneg hσ (fun _ _ ↦ hP) (fun _ _ ↦ hh)
    let g₀ : ℝ → ℝ := fun x ↦ if 0 ≤ x then g x else 0
    have hg₀_mono : Monotone g₀ := fun x y hxy ↦ by
      dsimp [g₀]; split_ifs with hx hy hy
      · exact hg_mono.monotoneOn hx hy hxy
      · exact absurd (hx.trans hxy) hy
      · exact hg_nonneg y hy
      · rfl
    have hmeas : Measurable (fun α : ι → ℝ ↦ macPayoff C (fun _ ↦ g) i α) := by
      have heq : (fun α : ι → ℝ ↦ macPayoff C (fun _ ↦ g) i α) =
          (capacityRegion C).indicator (fun α ↦ g₀ (α i)) := by
        ext α; by_cases hmem : α ∈ capacityRegion C
        · simp [macPayoff_of_mem hmem, Set.indicator_of_mem hmem, g₀, hmem.1 i]
        · simp [macPayoff_of_notMem hmem, Set.indicator_of_notMem hmem]
      rw [heq]
      exact (hg₀_mono.measurable.comp (measurable_pi_apply i)).indicator
        (isClosed_capacityRegion C).measurableSet
    have hint : Integrable (fun α ↦ macPayoff C (fun _ ↦ g) i α) (Measure.pi μ_upd) :=
      Integrable.of_bound hmeas.aestronglyMeasurable (g (C {i}))
        (Filter.Eventually.of_forall fun α ↦ by
          by_cases hmem : α ∈ capacityRegion C
          · rw [macPayoff_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _ (hmem.1 i))]
            exact hg_mono.monotoneOn (hmem.1 i) hC_nn (le_singleton_of_mem_capacityRegion hmem i)
          · rw [macPayoff_of_notMem hmem, norm_zero]; exact hg_nonneg _ hC_nn)
    rw [expectedMixedPayoff_def]
    exact (integral_mono_ae hint (integrable_const _) hae_le).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])

/-- At the unique symmetric constrained ESS rate $r^* = C_{\mathcal{N}} / N$ of the homogeneous
AWGN MAC rate game, $\delta_{r^*}$ satisfies both `IsMixedExtensionSymmetricNash` and
`IsSymmetricMixedNash`. -/
theorem symmetricEqRate_dirac_isMixedNash [Fintype ι] [DecidableEq ι]
    {P h σ₀sq : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) (i : ι) :
    IsMixedExtensionSymmetricNash (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i
        (Measure.dirac (symmetricEqRate P h σ₀sq (Fintype.card ι))) ∧
      IsSymmetricMixedNash (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i
        (Measure.dirac (symmetricEqRate P h σ₀sq (Fintype.card ι))) := by
  let _ : Nonempty ι := ⟨i⟩
  exact ⟨(dirac_isMixedExtensionSymmetricNash_iff hσ hP hh hg_mono hg_nonneg i).mpr rfl,
    (dirac_isSymmetricMixedNash_iff hσ hP hh hg_mono hg_nonneg i).mpr rfl⟩

/-- Borel measurability of $a \mapsto F(a, \mu)$ when $g$ is continuous on $[0, C_{\{i\}}]$. -/
theorem measurable_symmetricActionPayoff [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ℝ → ℝ} (i : ι) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hg : ContinuousOn g (Set.Icc 0 (C {i}))) :
    Measurable (fun a ↦ symmetricActionPayoff C g i a μ) := by
  by_cases hC0 : 0 ≤ C {i}
  · let clamp : ℝ → ℝ := fun y ↦ max 0 (min y (C {i}))
    have hg_meas : Measurable (fun y ↦ g (clamp y)) :=
      (hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        fun y ↦ ⟨le_max_left _ _, max_le hC0 (min_le_right _ _)⟩).measurable
    let ν := Measure.pi (fun _ : {j : ι // j ≠ i} ↦ μ)
    have hslice_anti : Antitone (fun y : ℝ ↦ ν.real (opponentFeasibleSlice C i (max y 0))) :=
      fun y₁ y₂ hy ↦ measureReal_mono (opponentFeasibleSlice_anti (le_max_right y₁ 0)
        (max_le_max_right 0 hy)) (measure_ne_top ν _)
    have heq : (fun a ↦ symmetricActionPayoff C g i a μ) = (Set.Icc 0 (C {i})).indicator
        (fun y ↦ g (clamp y) * ν.real (opponentFeasibleSlice C i (max y 0))) := by
      ext a; rw [(lem_symmetricActionPayoff_eq C g i a μ).2]
      by_cases ha : a ∈ Set.Icc 0 (C {i})
      · simp [ha, clamp, ν, min_eq_left ha.2, max_eq_right ha.1, max_eq_left ha.1]
      · simp [ha]
    rw [heq]; exact (hg_meas.mul hslice_anti.measurable).indicator isClosed_Icc.measurableSet
  · have heq : (fun a ↦ symmetricActionPayoff C g i a μ) = 0 := by
      ext a; rw [(lem_symmetricActionPayoff_eq C g i a μ).2, Set.Icc_eq_empty hC0]; simp
    rw [heq]; exact measurable_const

/-- Integrability of $a \mapsto F(a, \mu)$ against any finite measure when $g$ is continuous on
$[0, C_{\{i\}}]$. -/
theorem integrable_symmetricActionPayoff_of_continuousOn [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ℝ → ℝ} (i : ι) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hg : ContinuousOn g (Set.Icc 0 (C {i}))) :
    Integrable (fun a ↦ symmetricActionPayoff C g i a μ) ν := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let πμ := Measure.pi (fun _ : {j : ι // j ≠ i} ↦ μ)
  refine Integrable.of_bound (measurable_symmetricActionPayoff i μ hg).aestronglyMeasurable
    (max M 0 * πμ.real Set.univ) (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [(lem_symmetricActionPayoff_eq C g i a μ).2]
  by_cases ha : a ∈ Set.Icc 0 (C {i})
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hM a ha) (le_max_left M 0))
      (measureReal_mono (Set.subset_univ _) (measure_ne_top πμ _))
      measureReal_nonneg (le_max_right M 0)
  · rw [Set.indicator_of_notMem ha, norm_zero]
    exact mul_nonneg (le_max_right M 0) measureReal_nonneg

private def insertOpponentMeasurableEquiv [DecidableEq ι] (i : ι) :
    ℝ × ({j : ι // j ≠ i} → ℝ) ≃ᵐ (ι → ℝ) where
  toFun p := insertOpponentRate i p.1 p.2
  invFun α := (α i, fun j ↦ α j.1)
  left_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
  right_inv α := by ext k; by_cases hk : k = i <;> simp [hk]
  measurable_toFun := measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k = i
    · subst hk; convert measurable_fst using 1
      exact funext fun p ↦ insertOpponentRate_self k p.1 p.2
    · have heq : (fun p : ℝ × ({j : ι // j ≠ i} → ℝ) ↦ insertOpponentRate i p.1 p.2 k) =
          fun p ↦ p.2 ⟨k, hk⟩ := funext fun p ↦ insertOpponentRate_ne hk p.1 p.2
      exact heq ▸ (measurable_pi_apply (⟨k, hk⟩ : {j : ι // j ≠ i})).comp measurable_snd
  measurable_invFun := (measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)

private lemma map_insertOpponentMeasurableEquiv_prod [Fintype ι] [DecidableEq ι]
    (i : ι) (ν μ : Measure ℝ) [SigmaFinite ν] [SigmaFinite μ] :
    Measure.map (insertOpponentMeasurableEquiv i)
        (ν.prod (Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ)) =
      Measure.pi (Function.update (fun _ : ι ↦ μ) i ν) := by
  let μ_upd : ι → Measure ℝ := Function.update (fun _ : ι ↦ μ) i ν
  let _ : ∀ k, SigmaFinite (μ_upd k) := fun k ↦ by
    by_cases hk : k = i <;> [subst hk; skip] <;> dsimp only [μ_upd] <;>
      [rw [Function.update_self]; rw [Function.update_of_ne hk]] <;> infer_instance
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (insertOpponentMeasurableEquiv i).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (insertOpponentMeasurableEquiv i) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (fun j : {j : ι // j ≠ i} ↦ s j.1) := by
    ext ⟨a, b⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod,
      insertOpponentMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    refine ⟨fun h ↦ ⟨by simpa using h i, fun j ↦ by simpa [j.2] using h j.1⟩, fun ⟨ha, hb⟩ k ↦ ?_⟩
    by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [hk] using hb ⟨k, hk⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    Fintype.prod_eq_mul_prod_subtype_ne (fun k ↦ μ_upd k (s k)) i]
  exact congrArg₂ _ (by simp [μ_upd]) (Finset.prod_congr rfl fun j _ ↦ by simp [μ_upd, j.2])

private lemma measurable_macPayoff_of_continuousOn [Countable ι]
    {C : Finset ι → ℝ} {g : ℝ → ℝ} (i : ι) (hg : ContinuousOn g (Set.Icc 0 (C {i}))) :
    Measurable (fun α : ι → ℝ ↦ macPayoff C (fun _ ↦ g) i α) := by
  by_cases hC0 : 0 ≤ C {i}
  · let clamp : ℝ → ℝ := fun y ↦ max 0 (min y (C {i}))
    have hg_cont : Continuous (fun α : ι → ℝ ↦ g (clamp (α i))) :=
      hg.comp_continuous (continuous_const.max ((continuous_apply i).min continuous_const))
        fun α ↦ ⟨le_max_left _ _, max_le hC0 (min_le_right _ _)⟩
    have heq : (fun α : ι → ℝ ↦ macPayoff C (fun _ ↦ g) i α) =
        (capacityRegion C).indicator (fun α ↦ g (clamp (α i))) := by
      ext α; by_cases hα : α ∈ capacityRegion C
      · rw [macPayoff_of_mem hα, Set.indicator_of_mem hα]
        simp [clamp, min_eq_left (le_singleton_of_mem_capacityRegion hα i), max_eq_right (hα.1 i)]
      · rw [macPayoff_of_notMem hα, Set.indicator_of_notMem hα]
    rw [heq]; exact hg_cont.measurable.indicator (isClosed_capacityRegion C).measurableSet
  · have heq : (fun α : ι → ℝ ↦ macPayoff C (fun _ ↦ g) i α) = 0 := by
      ext α; exact macPayoff_of_notMem fun hα ↦
        hC0 (le_trans (hα.1 i) (le_singleton_of_mem_capacityRegion hα i))
    rw [heq]; exact measurable_const

/-- Fubini representation $F_i(\nu, \mu) = \int F(a, \mu)\, d\nu(a)$ for finite Borel measures
$\nu, \mu$ when $g$ is continuous on $[0, C_{\{i\}}]$. -/
theorem expectedMixedPayoff_eq_integral_symmetricActionPayoff [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ℝ → ℝ} (i : ι) (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hg : ContinuousOn g (Set.Icc 0 (C {i}))) :
    expectedMixedPayoff C (fun _ ↦ g) i ν μ = ∫ a, symmetricActionPayoff C g i a μ ∂ν := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let πμ := Measure.pi (fun _ : {j : ι // j ≠ i} ↦ μ)
  have hint : Integrable (fun p : ℝ × ({j : ι // j ≠ i} → ℝ) ↦
      macPayoff C (fun _ ↦ g) i (insertOpponentMeasurableEquiv i p)) (ν.prod πμ) := by
    refine Integrable.of_bound ((measurable_macPayoff_of_continuousOn i hg).comp
      (insertOpponentMeasurableEquiv i).measurable).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    let α := insertOpponentMeasurableEquiv i p
    by_cases hα : α ∈ capacityRegion C
    · rw [macPayoff_of_mem hα]
      exact le_trans (hM (α i) ⟨hα.1 i, le_singleton_of_mem_capacityRegion hα i⟩) (le_max_left M 0)
    · rw [macPayoff_of_notMem hα, norm_zero]; exact le_max_right M 0
  rw [expectedMixedPayoff_def, ← map_insertOpponentMeasurableEquiv_prod i ν μ,
    integral_map_equiv (insertOpponentMeasurableEquiv i), integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [(lem_symmetricActionPayoff_eq C g i a μ).1]
  have hind : (fun b : {j : ι // j ≠ i} → ℝ ↦
        macPayoff C (fun _ ↦ g) i (insertOpponentMeasurableEquiv i (a, b))) =
      (opponentFeasibleSlice C i a).indicator (fun _ ↦ g a) := by
    ext b; dsimp [insertOpponentMeasurableEquiv]
    by_cases hb : b ∈ opponentFeasibleSlice C i a
    · rw [Set.indicator_of_mem hb, macPayoff_of_mem (mem_opponentFeasibleSlice_iff.mp hb),
        insertOpponentRate_self]
    · rw [Set.indicator_of_notMem hb,
        macPayoff_of_notMem (mt mem_opponentFeasibleSlice_iff.mpr hb)]
  rw [hind, integral_indicator_const (g a) (measurableSet_opponentFeasibleSlice C i a),
    smul_eq_mul, mul_comm]

/-- Every symmetric Nash equilibrium $\lambda$ in the mixed extension $\mathcal{M}(\mathcal{C})$
satisfying almost-everywhere mixed-action feasibility (with $g$ continuous on $[0, C_{\{i\}}]$) is
a symmetric constrained mixed Nash equilibrium. -/
theorem isSymmetricMixedNash_of_isMixedExtensionSymmetricNash [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ℝ → ℝ} {i : ι} {lam : Measure ℝ}
    (hnash : IsMixedExtensionSymmetricNash C g i lam)
    (hlam_feas : ∀ᵐ x ∂lam, isMixedActionFeasible C i x lam)
    (hg : ContinuousOn g (Set.Icc 0 (C {i}))) : IsSymmetricMixedNash C g i lam := by
  let _ : IsProbabilityMeasure lam := ((mem_mixedCapacityRegion_iff.mp hnash.1).1 i).1
  refine ⟨hnash.1, hlam_feas, fun a ha ↦ ?_⟩
  have hle := hnash.2 (Measure.dirac a) ha
  rwa [← symmetricActionPayoff_eq_expectedMixedPayoff_dirac,
    expectedMixedPayoff_eq_integral_symmetricActionPayoff i lam lam hg] at hle

/-- Every symmetric constrained mixed Nash equilibrium $\lambda$ with integrable payoff is a rest
point of constrained BNN, $\theta$-Smith ($\theta > 0$), and replicator dynamics. -/
theorem thm_symmetricMixedNash_isRestPoint [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ℝ → ℝ} {i : ι} {lam : Measure ℝ}
    (hnash : IsSymmetricMixedNash C g i lam)
    (hint : Integrable (fun y ↦ symmetricActionPayoff C g i y lam) lam)
    (K : ℝ) (μ_ref : Measure ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsEvolutionaryRestPoint K μ_ref (constrainedBNNProtocol C g i) lam ∧
      IsEvolutionaryRestPoint K μ_ref (constrainedThetaSmithProtocol C g i θ) lam ∧
      IsEvolutionaryRestPoint K lam (constrainedReplicatorProtocol C g i) lam := by
  classical
  let _ : IsProbabilityMeasure lam := ((mem_mixedCapacityRegion_iff.mp hnash.1).1 i).1
  have hbnn_zero : ∀ x a : ℝ, constrainedBNNProtocol C g i lam x a = 0 := fun x a ↦ by
    dsimp [constrainedBNNProtocol]; split_ifs with hfeas
    · exact max_eq_right (sub_nonpos.mpr (hnash.2.2 a hfeas.1))
    · rfl
  set Fbar : ℝ := ∫ y, symmetricActionPayoff C g i y lam ∂lam
  have hae_le : 0 ≤ᵐ[lam] fun x ↦ Fbar - symmetricActionPayoff C g i x lam :=
    hnash.2.1.mono fun x hx ↦ sub_nonneg.mpr (hnash.2.2 x hx)
  have hint_zero : ∫ x, (Fbar - symmetricActionPayoff C g i x lam) ∂lam = 0 := by
    rw [integral_sub (integrable_const Fbar) hint, integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hae_eq : ∀ᵐ x ∂lam, symmetricActionPayoff C g i x lam = Fbar :=
    ((integral_eq_zero_iff_of_nonneg_ae hae_le ((integrable_const Fbar).sub hint)).mp
      hint_zero).mono fun _ hx ↦ (sub_eq_zero.mp hx).symm
  have hsmith : ∀ τ : ℝ, 0 < τ → ∀ ν : Measure ℝ,
      IsEvolutionaryRestPoint K ν (constrainedThetaSmithProtocol C g i τ) lam := fun τ hτ ν E _ ↦ by
    have hae : ∀ᵐ u ∂lam, ∀ v : ℝ, constrainedThetaSmithProtocol C g i τ lam u v = 0 :=
      (hnash.2.1.and hae_eq).mono fun u ⟨_, hu_eq⟩ v ↦ by
        dsimp [constrainedThetaSmithProtocol]; split_ifs with hfeas
        · rw [max_eq_right (hu_eq ▸ sub_nonpos.mpr (hnash.2.2 v hfeas.1)), Real.zero_rpow hτ.ne']
        · rfl
    have hin : ∀ a : ℝ, ∫ x, constrainedThetaSmithProtocol C g i τ lam x a ∂lam = 0 :=
      fun a ↦ integral_eq_zero_of_ae (hae.mono fun x hx ↦ hx a)
    have hout : ∫ a in E, (∫ x, constrainedThetaSmithProtocol C g i τ lam a x ∂ν) ∂lam = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae (hae.mono fun a ha ↦ by simp [ha]))
    simp [meanDynamicsRate, hin, hout]
  exact ⟨fun E _ ↦ by simp [meanDynamicsRate, hbnn_zero], hsmith θ hθ μ_ref,
    funext₃ (constrainedThetaSmithProtocol_one C g i) ▸ hsmith 1 one_pos lam⟩

/-- Every mixed-extension symmetric Nash equilibrium $\lambda$ with continuous utility on
$[0, C_{\{i\}}]$ and almost-everywhere mixed-action feasibility is a rest point of constrained BNN,
$\theta$-Smith ($\theta > 0$), and replicator dynamics. -/
theorem thm_isMixedExtensionSymmetricNash_isRestPoint [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ℝ → ℝ} {i : ι} {lam : Measure ℝ}
    (hnash : IsMixedExtensionSymmetricNash C g i lam)
    (hlam_feas : ∀ᵐ x ∂lam, isMixedActionFeasible C i x lam)
    (hg : ContinuousOn g (Set.Icc 0 (C {i}))) (K : ℝ) (μ_ref : Measure ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsEvolutionaryRestPoint K μ_ref (constrainedBNNProtocol C g i) lam ∧
      IsEvolutionaryRestPoint K μ_ref (constrainedThetaSmithProtocol C g i θ) lam ∧
      IsEvolutionaryRestPoint K lam (constrainedReplicatorProtocol C g i) lam := by
  let _ : IsProbabilityMeasure lam := ((mem_mixedCapacityRegion_iff.mp hnash.1).1 i).1
  exact thm_symmetricMixedNash_isRestPoint
    (isSymmetricMixedNash_of_isMixedExtensionSymmetricNash hnash hlam_feas hg)
    (integrable_symmetricActionPayoff_of_continuousOn i lam lam hg) K μ_ref hθ

/-- Every constrained ESS $r$ yields a Dirac state $\delta_r$ that is a rest point of constrained
BNN, $\theta$-Smith ($\theta > 0$), and replicator dynamics. -/
theorem cor_constrainedESS_dirac_isRestPoint [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq r : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x)
    (hess : IsConstrainedESS (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g r)
    (i : ι) (K : ℝ) (μ_ref : Measure ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsEvolutionaryRestPoint K μ_ref
        (constrainedBNNProtocol (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i)
        (Measure.dirac r) ∧
      IsEvolutionaryRestPoint K μ_ref
        (constrainedThetaSmithProtocol (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i θ)
        (Measure.dirac r) ∧
      IsEvolutionaryRestPoint K (Measure.dirac r)
        (constrainedReplicatorProtocol (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i)
        (Measure.dirac r) :=
  thm_symmetricMixedNash_isRestPoint ((dirac_isSymmetricMixedNash_iff hσ hP hh hg_mono hg_nonneg
    i).mpr ((thm_isConstrainedESS_iff hσ hP hh hg_mono hg_nonneg).mp hess))
    (integrable_dirac (by simp)) K μ_ref hθ

private lemma tendsto_measureReal_slice_left [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (i : ι) (μ : Measure ℝ) [IsProbabilityMeasure μ] {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Filter.Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ).real
        (opponentFeasibleSlice C i (max 0 (a₀ - 1 / (n + 1 : ℝ))))) Filter.atTop
      (𝓝 ((Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ).real (opponentFeasibleSlice C i a₀))) := by
  let ν := Measure.pi (fun _ : {j : ι // j ≠ i} ↦ μ)
  let aSeq : ℕ → ℝ := fun n ↦ max 0 (a₀ - 1 / (n + 1 : ℝ))
  let s : ℕ → Set ({j : ι // j ≠ i} → ℝ) := fun n ↦ opponentFeasibleSlice C i (aSeq n)
  have haSeq_le : ∀ n, aSeq n ≤ a₀ := fun n ↦
    max_le ha₀.le (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
  have hs_anti : Antitone s := fun m n hmn ↦ opponentFeasibleSlice_anti (le_max_left _ _)
    (max_le_max_left 0 (by
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < m + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1 : (m + 1 : ℝ) ≤ n + 1)]))
  have haSeq_tendsto : Filter.Tendsto aSeq Filter.atTop (𝓝 a₀) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ a₀ - 1 / (n + 1 : ℝ)) Filter.atTop (𝓝 (a₀ - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hsub
    have hmax := ((continuous_const (y := (0 : ℝ))).max continuous_id).continuousAt.tendsto.comp
      hsub
    rwa [id_eq, max_eq_right ha₀.le] at hmax
  have hiInter : (⋂ n : ℕ, s n) = opponentFeasibleSlice C i a₀ := by
    refine Set.Subset.antisymm (fun b hb ↦ ?_) (Set.subset_iInter fun n ↦
      opponentFeasibleSlice_anti (le_max_left _ _) (haSeq_le n))
    rw [Set.mem_iInter] at hb
    rw [mem_opponentFeasibleSlice_iff]
    refine ⟨fun k ↦ ?_, fun Ω hne ↦ ?_⟩
    · by_cases hk : k = i <;> [subst hk; skip]
      · simpa using ha₀.le
      · simpa [hk] using (mem_opponentFeasibleSlice_iff.mp (hb 0)).1 k
    · by_cases hi : i ∈ Ω
      · have hsplit : ∀ x, ∑ k ∈ Ω, insertOpponentRate i x b k =
            x + ∑ k ∈ Ω.erase i, insertOpponentRate i 0 b k := fun x ↦ by
          rw [← Finset.sum_erase_add _ _ hi, insertOpponentRate_self, add_comm]
          exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk])
        have ht : Filter.Tendsto (fun n ↦ ∑ k ∈ Ω, insertOpponentRate i (aSeq n) b k)
            Filter.atTop (𝓝 (∑ k ∈ Ω, insertOpponentRate i a₀ b k)) := by
          simp_rw [hsplit]; exact haSeq_tendsto.add tendsto_const_nhds
        exact le_of_tendsto ht
          (Filter.Eventually.of_forall fun n ↦ (mem_opponentFeasibleSlice_iff.mp (hb n)).2 Ω hne)
      · have heq : ∑ k ∈ Ω, insertOpponentRate i a₀ b k =
            ∑ k ∈ Ω, insertOpponentRate i (aSeq 0) b k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [show k ≠ i from fun h ↦ hi (h ▸ hk)]
        rw [heq]; exact (mem_opponentFeasibleSlice_iff.mp (hb 0)).2 Ω hne
  have htend := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_opponentFeasibleSlice C i (aSeq n)).nullMeasurableSet)
    hs_anti ⟨0, measure_ne_top ν _⟩
  rw [hiInter] at htend; exact (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp htend

/-- Restricted Lebesgue measure on $[0, C_{\{i\}}]$ is a finite Borel measure giving positive mass
to every nonempty open subinterval of the feasible action set. -/
theorem volume_restrict_Icc_pos_on_feasible [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {i : ι} {lam : Measure ℝ}
    (hlam : (fun _ : ι ↦ lam) ∈ mixedCapacityRegion C) :
    IsFiniteMeasure (volume.restrict (Set.Icc 0 (C {i}))) ∧
      ∀ u v : ℝ, u < v → Set.Ioo u v ⊆ {a | isMixedActionFeasible C i a lam} →
        0 < (volume.restrict (Set.Icc 0 (C {i}))) (Set.Ioo u v) := by
  refine ⟨isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top),
    fun u v huv hsub ↦ ?_⟩
  have hsub_Icc : Set.Ioo u v ⊆ Set.Icc 0 (C {i}) := fun a ha ↦ by
    have hfeas := (isMixedActionFeasible_iff_mem_Icc hlam a).mp (hsub ha)
    exact ⟨hfeas.1, le_trans hfeas.2 (maxFeasibleRate_le_singleton C i _)⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Icc, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)

/-- Full-support BNN Nash-stationarity equivalence: for a feasible symmetric state $\lambda$ in an
AWGN MAC with continuous utility $g$ on $[0, C_{\{i\}}]$, $K \ne 0$, and finite reference measure
$\mu_{\mathrm{ref}}$ positive on nonempty open feasible subintervals, $\lambda$ is a BNN rest point
iff $\lambda$ is a symmetric constrained mixed Nash equilibrium. -/
theorem thm_bnn_restPoint_iff_isSymmetricMixedNash [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq K : ℝ} {g : ℝ → ℝ} {i : ι} {lam μ_ref : Measure ℝ} [IsFiniteMeasure μ_ref]
    (hσ : 0 < σ₀sq) (hPi : 0 < P i) (hhi : 0 < h i) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hK : K ≠ 0) (hg : ContinuousOn g (Set.Icc 0 (subsetCapacity P h σ₀sq {i})))
    (hlam : (fun _ : ι ↦ lam) ∈ mixedCapacityRegion (subsetCapacity P h σ₀sq))
    (hlam_feas : ∀ᵐ x ∂lam, isMixedActionFeasible (subsetCapacity P h σ₀sq) i x lam)
    (hμ_pos : ∀ u v : ℝ, u < v →
      Set.Ioo u v ⊆ {a | isMixedActionFeasible (subsetCapacity P h σ₀sq) i a lam} →
      0 < μ_ref (Set.Ioo u v)) :
    IsEvolutionaryRestPoint K μ_ref (constrainedBNNProtocol (subsetCapacity P h σ₀sq) g i) lam ↔
      IsSymmetricMixedNash (subsetCapacity P h σ₀sq) g i lam := by
  classical
  set C := subsetCapacity P h σ₀sq
  let _ : IsProbabilityMeasure lam := ((mem_mixedCapacityRegion_iff.mp hlam).1 i).1
  have hint_lam := integrable_symmetricActionPayoff_of_continuousOn (C := C) i lam lam hg
  refine ⟨fun hrest ↦ ⟨hlam, hlam_feas, fun a₀ ha₀_feas ↦ ?_⟩,
    fun hnash ↦ (thm_symmetricMixedNash_isRestPoint hnash hint_lam K μ_ref one_pos).1⟩
  by_contra hnot_le; push Not at hnot_le
  set Fbar : ℝ := ∫ y, symmetricActionPayoff C g i y lam ∂lam
  set B : ℝ := maxFeasibleRate C i (fun _ : ι ↦ ∫ x, x ∂lam)
  have hIfeas : {a | isMixedActionFeasible C i a lam} = Set.Icc 0 B :=
    Set.ext fun a ↦ isMixedActionFeasible_iff_mem_Icc hlam a
  have h0_cap : Function.update (fun _ : ι ↦ ∫ x, x ∂lam) i 0 ∈ awgnCapacityRegion P h σ₀sq :=
    update_zero_mem_capacityRegion (mem_mixedCapacityRegion_iff_mean_mem_capacityRegion.mp hlam).2 i
  have hr_min_pos : 0 < minGuaranteedRate P h σ₀sq i Finset.univ :=
    minGuaranteedRate_pos hσ hPi hhi hP hh (Finset.mem_univ i)
  have hr_le_B : minGuaranteedRate P h σ₀sq i Finset.univ ≤ B :=
    minGuaranteedRate_univ_le_maxFeasibleRate hσ hP hh h0_cap
  have hB_le_Ci : B ≤ C {i} := maxFeasibleRate_le_singleton C i _
  have ha₀_Icc : a₀ ∈ Set.Icc 0 B := (isMixedActionFeasible_iff_mem_Icc hlam a₀).mp ha₀_feas
  set c : ℝ := (symmetricActionPayoff C g i a₀ lam - Fbar) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hexists_interval : ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Icc 0 B ∧
      ∀ x ∈ Set.Ioo u v, Fbar + c ≤ symmetricActionPayoff C g i x lam := by
    let ν := Measure.pi (fun _ : {j : ι // j ≠ i} ↦ lam)
    rcases eq_or_lt_of_le ha₀_Icc.1 with rfl | ha₀_pos
    · have hcont := (hg 0 ⟨le_rfl, (hr_min_pos.le.trans hr_le_B).trans hB_le_Ci⟩).mul
        (continuousWithinAt_const (b := ν.real (opponentFeasibleSlice C i 0)))
      rcases Metric.tendsto_nhdsWithin_nhds.mp hcont c hc_pos with ⟨δ, hδ, hball⟩
      refine ⟨0, min (minGuaranteedRate P h σ₀sq i Finset.univ) (δ / 2),
        lt_min hr_min_pos (half_pos hδ),
        fun x hx ↦ ⟨hx.1.le, hx.2.le.trans ((min_le_left _ _).trans hr_le_B)⟩, fun x hx ↦ ?_⟩
      have hdist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact hx.2.trans_le ((min_le_right _ _).trans (half_le_self hδ.le))
      have hd := hball ⟨hx.1.le, (hx.2.le.trans (min_le_left _ _)).trans
        (hr_le_B.trans hB_le_Ci)⟩ hdist
      simp only [Pi.mul_apply] at hd; dsimp only [ν] at hd
      rw [← (lem_symmetricActionPayoff_eq C g i 0 lam).1,
        ← opponentFeasibleSlice_eq_of_le_minGuaranteedRate hσ hP hh hx.1.le
          (hx.2.le.trans (min_le_left _ _)),
        ← (lem_symmetricActionPayoff_eq C g i x lam).1, Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1, show symmetricActionPayoff C g i 0 lam - Fbar = 2 * c by
        dsimp [c]; ring]
    · have ha₀_Ci : a₀ ∈ Set.Icc 0 (C {i}) := ⟨ha₀_pos.le, ha₀_Icc.2.trans hB_le_Ci⟩
      have hg_lt : Filter.Tendsto g (𝓝[Set.Ioo 0 a₀] a₀) (𝓝 (g a₀)) :=
        (hg a₀ ha₀_Ci).mono fun x hx ↦ ⟨hx.1.le, hx.2.le.trans ha₀_Ci.2⟩
      have hf_lt : Filter.Tendsto (fun x ↦ ν.real (opponentFeasibleSlice C i x))
          (𝓝[Set.Ioo 0 a₀] a₀) (𝓝 (ν.real (opponentFeasibleSlice C i a₀))) :=
        Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ by
          rcases Metric.tendsto_atTop.mp (tendsto_measureReal_slice_left C i lam ha₀_pos) ε hε
            with ⟨N, hN⟩
          refine ⟨1 / (N + 1 : ℝ), by positivity, fun x hx hdx ↦ ?_⟩
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2)] at hdx
          have hge := measureReal_mono (opponentFeasibleSlice_anti (C := C) hx.1.le hx.2.le)
            (measure_ne_top ν _)
          have hle := measureReal_mono (opponentFeasibleSlice_anti (C := C)
            (le_max_left 0 (a₀ - 1 / (N + 1 : ℝ))) (max_le hx.1.le (by linarith)))
            (measure_ne_top ν _)
          have hN0 := hN N le_rfl
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge.trans hle))] at hN0
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
          dsimp only [ν] at hge hle hN0 ⊢; linarith
      rcases Metric.tendsto_nhdsWithin_nhds.mp (hg_lt.mul hf_lt) c hc_pos with ⟨δ, hδ, hball⟩
      refine ⟨max 0 (a₀ - δ / 2), a₀, max_lt ha₀_pos (by linarith),
        fun x hx ↦ ⟨((le_max_left 0 _).trans_lt hx.1).le, hx.2.le.trans ha₀_Icc.2⟩, fun x hx ↦ ?_⟩
      have hdx : dist x a₀ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2)]
        linarith [(le_max_right 0 (a₀ - δ / 2)).trans_lt hx.1]
      have hd := hball ⟨(le_max_left 0 _).trans_lt hx.1, hx.2⟩ hdx; dsimp only [ν] at hd
      rw [← (lem_symmetricActionPayoff_eq C g i x lam).1,
        ← (lem_symmetricActionPayoff_eq C g i a₀ lam).1, Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1, show symmetricActionPayoff C g i a₀ lam - Fbar = 2 * c by
        dsimp [c]; ring]
  rcases hexists_interval with ⟨u, v, huv, huv_sub, huv_ge⟩
  let φ : ℝ → ℝ := (Set.Icc 0 B).indicator
    (fun a ↦ max (symmetricActionPayoff C g i a lam - Fbar) 0)
  have hφ_nn : 0 ≤ φ := fun a ↦ by by_cases ha : a ∈ Set.Icc 0 B <;> simp [φ, ha]
  have hφ_meas : Measurable φ :=
    (((measurable_symmetricActionPayoff i lam hg).sub measurable_const).max
      measurable_const).indicator isClosed_Icc.measurableSet
  have hint_φ : ∀ ν : Measure ℝ, [IsFiniteMeasure ν] → Integrable φ ν := fun ν _ ↦ by
    refine Integrable.mono'
      ((integrable_symmetricActionPayoff_of_continuousOn (C := C) i lam ν hg).sub
        (integrable_const Fbar)).norm hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ ?_)
    by_cases ha : a ∈ Set.Icc 0 B
    · let z : ℝ := symmetricActionPayoff C g i a lam - Fbar
      simp only [φ, Set.indicator_of_mem ha, Pi.sub_apply, Real.norm_eq_abs]
      change |max z 0| ≤ |z|; rw [abs_of_nonneg (le_max_right z 0)]
      exact max_le (le_abs_self z) (abs_nonneg z)
    · simp [φ, ha]
  have hbnn_eq : ∀ x a : ℝ, constrainedBNNProtocol C g i lam x a =
      if isMixedActionFeasible C i x lam then φ a else 0 := fun x a ↦ by
    have ha_iff := isMixedActionFeasible_iff_mem_Icc (i := i) hlam a
    dsimp only [constrainedBNNProtocol, φ]; by_cases hx : isMixedActionFeasible C i x lam
    · simp only [hx, ↓reduceIte]; by_cases ha : isMixedActionFeasible C i a lam
      · simp only [ha, and_self, ↓reduceIte]; rw [Set.indicator_of_mem (ha_iff.mp ha)]
      · simp only [ha, false_and, ↓reduceIte]; rw [Set.indicator_of_notMem (mt ha_iff.mpr ha)]
    · simp only [hx, and_false, ↓reduceIte]
  set S : ℝ := ∫ x, φ x ∂μ_ref
  have hS_pos : 0 < S := by
    let ψ : ℝ → ℝ := (Set.Ioo u v).indicator (fun _ ↦ c)
    have hψ_le : ψ ≤ φ := fun x ↦ by
      by_cases hx : x ∈ Set.Ioo u v
      · simp only [ψ, φ, Set.indicator_of_mem hx, Set.indicator_of_mem (huv_sub hx)]
        exact le_trans (by linarith [huv_ge x hx]) (le_max_left _ _)
      · dsimp only [ψ]; rw [Set.indicator_of_notMem hx]; exact hφ_nn x
    have hμ_uv : 0 < μ_ref (Set.Ioo u v) := hμ_pos u v huv (by rwa [hIfeas])
    calc 0 < μ_ref.real (Set.Ioo u v) * c :=
          mul_pos (ENNReal.toReal_pos hμ_uv.ne' (measure_ne_top μ_ref _)) hc_pos
      _ = ∫ x, ψ x ∂μ_ref := by rw [integral_indicator_const c measurableSet_Ioo, smul_eq_mul]
      _ ≤ S := integral_mono ((integrable_const c).indicator measurableSet_Ioo) (hint_φ μ_ref) hψ_le
  let E₀ : Set ℝ := {a | φ a = 0}
  have hrest_E₀ := hrest E₀ (hφ_meas (measurableSet_singleton 0))
  have hin_E₀ : ∫ a in E₀, (∫ x, constrainedBNNProtocol C g i lam x a ∂lam) ∂μ_ref = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a (ha : φ a = 0) ↦ by simp [hbnn_eq, ha]
  have hout_E₀ : ∫ a in E₀, (∫ x, constrainedBNNProtocol C g i lam a x ∂μ_ref) ∂lam =
      lam.real E₀ * S := by
    have hae_out : ∀ᵐ a ∂(lam.restrict E₀),
        (∫ x, constrainedBNNProtocol C g i lam a x ∂μ_ref) = S :=
      ae_restrict_of_ae (hlam_feas.mono fun a ha ↦ by simp only [hbnn_eq, ha, ↓reduceIte, S])
    rw [integral_congr_ae hae_out, setIntegral_const, smul_eq_mul]
  rw [meanDynamicsRate, hin_E₀, hout_E₀, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero,
    mul_eq_zero] at hrest_E₀
  have hlam_real_E₀ : lam.real E₀ = 0 :=
    hrest_E₀.elim (fun h ↦ absurd h hK) (fun h ↦ h.elim id fun hS0 ↦ absurd hS0 hS_pos.ne')
  have hlam_E₀ : lam E₀ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hlam_real_E₀).resolve_right (measure_ne_top lam E₀)
  have hae_not_E₀ : ∀ᵐ a ∂lam, a ∉ E₀ := by rw [ae_iff]; convert hlam_E₀ using 2; ext a; simp
  have hae_φ_eq : φ =ᵐ[lam] fun a ↦ symmetricActionPayoff C g i a lam - Fbar :=
    (hlam_feas.and hae_not_E₀).mono fun a ⟨ha_feas, ha_not0⟩ ↦ by
      have ha_Icc := (isMixedActionFeasible_iff_mem_Icc hlam a).mp ha_feas
      have hφa_ne : φ a ≠ 0 := ha_not0
      dsimp only [φ] at hφa_ne ⊢; rw [Set.indicator_of_mem ha_Icc] at hφa_ne ⊢
      exact (le_or_gt (symmetricActionPayoff C g i a lam - Fbar) 0).elim
        (fun hle ↦ absurd (max_eq_right hle) hφa_ne) fun hgt ↦ max_eq_left hgt.le
  have hint_φ_zero : ∫ a, φ a ∂lam = 0 := by
    rw [integral_congr_ae hae_φ_eq, integral_sub hint_lam (integrable_const Fbar),
      integral_const, probReal_univ, one_smul, sub_self]
  have hlam_E₀c : lam E₀ᶜ = 0 :=
    ae_iff.mp ((integral_eq_zero_iff_of_nonneg hφ_nn (hint_φ lam)).mp hint_φ_zero)
  have huniv_zero : lam Set.univ = 0 := by
    rw [← Set.union_compl_self E₀]
    exact nonpos_iff_eq_zero.mp ((measure_union_le E₀ E₀ᶜ).trans (by simp [hlam_E₀, hlam_E₀c]))
  exact zero_ne_one (huniv_zero ▸ (measure_univ : lam Set.univ = 1))

private lemma awgn_fin2_log_bounds :
    (4 / 3 : ℝ) < Real.log 4 ∧ Real.log 4 < 7 / 5 ∧
      (3 / 2 : ℝ) < Real.log 7 ∧ Real.log 7 < 2 ∧ Real.log 4 + 1 / 2 ≤ Real.log 7 := by
  have hexp_lt (p q : ℕ) (y : ℝ) (hp : p ≠ 0) (hy : 0 < y) (hq : (q : ℝ) ≠ 0)
      (h : (2.7182818286 : ℝ) ^ p < y ^ q) : (p : ℝ) / q < Real.log y := by
    rw [Real.lt_log_iff_exp_lt hy]; refine lt_of_pow_lt_pow_left₀ q hy.le ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hq, ← mul_one (p : ℝ), Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hp) h
  have h2 : Real.log 4 < 7 / 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le ?_
    rw [← Real.exp_nat_mul, (by norm_num : ((5 : ℕ) : ℝ) * (7 / 5) = (7 : ℕ) * 1), Real.exp_nat_mul]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
  have h4 : Real.log 7 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), (by norm_num : (2 : ℝ) = (2 : ℕ) * 1),
      Real.exp_nat_mul]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
  have h5 : (1 / 2 : ℝ) < Real.log (7 / 4) := by
    simpa using hexp_lt 1 2 (7 / 4) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h5
  exact ⟨by simpa using hexp_lt 4 3 4 (by decide) (by norm_num) (by norm_num) (by norm_num), h2,
    by simpa using hexp_lt 3 2 7 (by decide) (by norm_num) (by norm_num) (by norm_num), h4,
    by linarith⟩

private lemma div_add_div_prob {a₁ a₂ d : ℝ≥0∞} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hsum : a₁ + a₂ = d) (hd0 : d ≠ 0) (hdt : d ≠ ⊤) :
    IsProbabilityMeasure ((a₁ / d) • μ₁ + (a₂ / d) • μ₂) :=
  ⟨by simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← ENNReal.add_div,
    hsum, ENNReal.div_self hd0 hdt]⟩

private lemma integral_div_add_div (a₁ a₂ d : ℝ≥0∞) (μ₁ μ₂ : Measure ℝ) (f : ℝ → ℝ)
    (ha₁ : a₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤) (hd0 : d ≠ 0) (hf₁ : Integrable f μ₁) (hf₂ : Integrable f μ₂) :
    Integrable f ((a₁ / d) • μ₁ + (a₂ / d) • μ₂) ∧
      ∫ x, f x ∂((a₁ / d) • μ₁ + (a₂ / d) • μ₂) =
        (a₁.toReal / d.toReal) * ∫ x, f x ∂μ₁ + (a₂.toReal / d.toReal) * ∫ x, f x ∂μ₂ := by
  have hi₁ := hf₁.smul_measure (ENNReal.div_ne_top ha₁ hd0)
  have hi₂ := hf₂.smul_measure (ENNReal.div_ne_top ha₂ hd0)
  refine ⟨hi₁.add_measure hi₂, ?_⟩
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_div]

private lemma integral_div_dirac_add (a₁ a₂ d : ℝ≥0∞) (x₁ x₂ : ℝ) (f : ℝ → ℝ)
    (ha₁ : a₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤) (hd0 : d ≠ 0) :
    Integrable f ((a₁ / d) • Measure.dirac x₁ + (a₂ / d) • Measure.dirac x₂) ∧
      ∫ x, f x ∂((a₁ / d) • Measure.dirac x₁ + (a₂ / d) • Measure.dirac x₂) =
        (a₁.toReal / d.toReal) * f x₁ + (a₂.toReal / d.toReal) * f x₂ := by
  have ⟨hi, heq⟩ := integral_div_add_div a₁ a₂ d (Measure.dirac x₁) (Measure.dirac x₂) f
    ha₁ ha₂ hd0 (integrable_dirac (by simp)) (integrable_dirac (by simp))
  rw [integral_dirac, integral_dirac] at heq; exact ⟨hi, heq⟩

/-- On $\iota = \mathrm{Fin}\,2$ ($P = 3$, $h = \sigma_0^2 = 1$, $g(x) = \max(x, 0)^{70}$), a
full-support probability measure $\lambda$ on $[0, C_{\{0\}}]$ with $(\lambda, \lambda) \in
\mathcal{M}(\mathcal{C})$ is a rest point of constrained BNN dynamics for every $K$ and
$\mu_{\mathrm{ref}}$, yet fails almost-everywhere mixed-action feasibility and is neither a
symmetric constrained mixed Nash equilibrium nor a mixed-extension symmetric Nash equilibrium. -/
theorem counterexample_bnn_restPoint_without_aefeasible_not_nash :
    let C := subsetCapacity (fun _ : Fin 2 ↦ (3 : ℝ)) (fun _ ↦ 1) 1
    let g : ℝ → ℝ := fun x ↦ max x 0 ^ 70
    let lam₀ : Measure ℝ :=
      (3 / 4 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 4 : ℝ≥0∞) • Measure.dirac (C {0})
    let unif : Measure ℝ := (volume (Set.Icc 0 (C {0})))⁻¹ • volume.restrict (Set.Icc 0 (C {0}))
    let lam : Measure ℝ := (99 / 100 : ℝ≥0∞) • lam₀ + (1 / 100 : ℝ≥0∞) • unif
    Continuous g ∧ StrictMonoOn g (Set.Ici 0) ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
      (fun _ : Fin 2 ↦ lam) ∈ mixedCapacityRegion C ∧
      lam (Set.Icc 0 (C {0}))ᶜ = 0 ∧
      (∀ U : Set ℝ, IsOpen U → (U ∩ Set.Icc 0 (C {0})).Nonempty → 0 < lam U) ∧
      (∀ K : ℝ, ∀ μ_ref : Measure ℝ,
        IsEvolutionaryRestPoint K μ_ref (constrainedBNNProtocol C g 0) lam) ∧
      ¬ (∀ᵐ x ∂lam, isMixedActionFeasible C 0 x lam) ∧
      ¬ IsSymmetricMixedNash C g 0 lam ∧
      ¬ IsMixedExtensionSymmetricNash C g 0 lam := by
  dsimp only
  set C := subsetCapacity (fun _ : Fin 2 ↦ (3 : ℝ)) (fun _ ↦ 1) 1
  set g : ℝ → ℝ := fun x ↦ max x 0 ^ 70; set b : ℝ := C {0}
  set lam₀ : Measure ℝ :=
    (3 / 4 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 4 : ℝ≥0∞) • Measure.dirac b
  set unif : Measure ℝ := (volume (Set.Icc 0 b))⁻¹ • volume.restrict (Set.Icc 0 b)
  set lam : Measure ℝ := (99 / 100 : ℝ≥0∞) • lam₀ + (1 / 100 : ℝ≥0∞) • unif
  have hg_cont : Continuous g := (continuous_id.max continuous_const).pow 70
  have hg_mono : StrictMonoOn g (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp [g]; rw [max_eq_left hx, max_eq_left hy]; exact pow_lt_pow_left₀ hxy hx (by norm_num)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ pow_nonneg (le_max_right x 0) 70
  have hb_eq : b = Real.log 4 := by dsimp [b, C]; rw [subsetCapacity_const]; norm_num
  have hC1 : C {1} = Real.log 4 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
  have hCuniv : C Finset.univ = Real.log 7 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
  obtain ⟨hb_gt, hb_lt, h7_gt, h7_lt, hb_half_le⟩ := hb_eq ▸ awgn_fin2_log_bounds
  have hb_pos : 0 < b := by linarith
  have hvol_eq : volume (Set.Icc 0 b) = ENNReal.ofReal b := by rw [Real.volume_Icc, sub_zero]
  have hvol_ne0 : volume (Set.Icc 0 b) ≠ 0 := hvol_eq ▸ (ENNReal.ofReal_pos.mpr hb_pos).ne'
  have hvol_netop : volume (Set.Icc 0 b) ≠ ⊤ := hvol_eq ▸ ENNReal.ofReal_ne_top
  let _ : IsProbabilityMeasure unif := ⟨by
    simp only [unif, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul]; exact ENNReal.inv_mul_cancel hvol_ne0 hvol_netop⟩
  let _ : IsProbabilityMeasure lam₀ := div_add_div_prob (by norm_num) (by norm_num) (by norm_num)
  let _ : IsProbabilityMeasure lam := div_add_div_prob (by norm_num) (by norm_num) (by norm_num)
  have hunif_compl : unif (Set.Icc 0 b)ᶜ = 0 := by
    simp [unif, Measure.restrict_apply isClosed_Icc.measurableSet.compl]
  have hlam_compl : lam (Set.Icc 0 b)ᶜ = 0 := by
    have h1 : (1 / 2 : ℝ) ∉ (Set.Icc 0 b)ᶜ := Set.notMem_compl_iff.mpr ⟨by norm_num, by linarith⟩
    have h2 : b ∉ (Set.Icc 0 b)ᶜ := Set.notMem_compl_iff.mpr ⟨hb_pos.le, le_rfl⟩
    simp only [lam, lam₀, add_apply, smul_apply, smul_eq_mul, hunif_compl,
      Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
      Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, add_zero]
  have hsub_Iio : Set.Iio 0 ⊆ (Set.Icc 0 b)ᶜ :=
    fun _ hx hm ↦ not_lt_of_ge hm.1 (Set.mem_Iio.mp hx)
  have hlam_Iio : lam (Set.Iio 0) = 0 := measure_mono_null hsub_Iio hlam_compl
  have hae_unif : ∀ᵐ x ∂unif, x ∈ Set.Icc 0 b := by rw [ae_iff]; convert hunif_compl using 2
  have hid_unif : Integrable id unif := Integrable.of_bound aemeasurable_id.aestronglyMeasurable b
    (hae_unif.mono fun x hx ↦ by rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hmean_unif_nn : 0 ≤ ∫ x, x ∂unif := integral_nonneg_of_ae (hae_unif.mono fun _ hx ↦ hx.1)
  have hmean_unif_le : ∫ x, x ∂unif ≤ b :=
    (integral_mono_ae hid_unif (integrable_const b) (hae_unif.mono fun _ hx ↦ hx.2)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have ⟨hid_lam₀, hmean_lam₀⟩ := integral_div_dirac_add 3 1 4 (1 / 2) b id
    (by norm_num) (by norm_num) (by norm_num)
  have ⟨hid_lam, hmean_lam⟩ := integral_div_add_div 99 1 100 lam₀ unif id
    (by norm_num) (by norm_num) (by norm_num) hid_lam₀ hid_unif
  have hmean_bounds : (561 / 800 : ℝ) ≤ ∫ x, x ∂lam ∧ ∫ x, x ∂lam ≤ 3 / 4 := by
    change (561 / 800 : ℝ) ≤ ∫ x, id x ∂lam ∧ ∫ x, id x ∂lam ≤ 3 / 4
    rw [hmean_lam, hmean_lam₀]; dsimp only [id_eq] at *; norm_num at *; constructor <;> linarith
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have hmem_mixed : (fun _ : Fin 2 ↦ lam) ∈ mixedCapacityRegion C := by
    rw [const_mem_mixedCapacityRegion_awgn_iff one_pos (by norm_num) zero_le_one]
    refine ⟨inferInstance, hlam_Iio, hid_lam, by linarith, ?_⟩
    rw [symmetricEqRate_def, hcard, (by norm_num : (1 : ℝ) + 2 * (3 * 1 / 1) = 7)]; linarith
  have hfull_supp : ∀ U : Set ℝ, IsOpen U → (U ∩ Set.Icc 0 b).Nonempty → 0 < lam U := by
    rintro U hU ⟨x, hxU, hx0, hxb⟩; rcases Metric.isOpen_iff.mp hU x hxU with ⟨δ, hδ, hball⟩
    let u := max 0 (x - δ / 2); let v := min b (x + δ / 2)
    have huv : u < v := max_lt (lt_min hb_pos (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub_U : Set.Ioo u v ⊆ U := fun y hy ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right 0 (x - δ / 2), hy.1],
        by linarith [min_le_right b (x + δ / 2), hy.2]⟩)
    have hsub_Icc : Set.Ioo u v ⊆ Set.Icc 0 b :=
      fun y hy ↦ ⟨(le_max_left 0 _).trans hy.1.le, hy.2.le.trans (min_le_left b _)⟩
    have hvol_uv : 0 < (volume.restrict (Set.Icc 0 b)) (Set.Ioo u v) := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Icc, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
    have hunif_pos : 0 < unif U := by
      simp only [unif, smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hvol_netop)
        (hvol_uv.trans_le (measure_mono hsub_U)).ne'
    simp only [lam, add_apply, smul_apply, smul_eq_mul]
    exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hunif_pos.ne') le_add_self
  let F : ℝ → ℝ := fun y ↦ symmetricActionPayoff C g 0 y lam
  let πlam := Measure.pi fun _ : {j : Fin 2 // j ≠ 0} ↦ lam
  have hF_nn : ∀ y, 0 ≤ F y := fun y ↦ by
    dsimp [F]; rw [(lem_symmetricActionPayoff_eq C g 0 y lam).1]
    exact mul_nonneg (hg_nn y) measureReal_nonneg
  have hF_le : ∀ y, F y ≤ g y := fun y ↦ by
    dsimp [F]; rw [(lem_symmetricActionPayoff_eq C g 0 y lam).1]
    exact mul_le_of_le_one_right (hg_nn y)
      ((measureReal_mono (Set.subset_univ _) (measure_ne_top πlam _)).trans_eq probReal_univ)
  let _ : Unique {j : Fin 2 // j ≠ 0} :=
    ⟨⟨⟨1, by decide⟩⟩, fun ⟨k, hk⟩ ↦ by fin_cases k <;> [contradiction; rfl]⟩
  have hmp := (measurePreserving_funUnique lam {j : Fin 2 // j ≠ 0}).symm
  let S : Set ℝ := (MeasurableEquiv.funUnique {j : Fin 2 // j ≠ 0} ℝ).symm ⁻¹'
    opponentFeasibleSlice C 0 b
  have hhalf_S : (1 / 2 : ℝ) ∈ S := by
    rw [Set.mem_preimage, mem_opponentFeasibleSlice_iff]
    refine ⟨fun k ↦ by fin_cases k <;> simp [hb_pos.le], fun Ω hne ↦ ?_⟩
    rcases (by fin_cases Ω <;> decide : Ω = ∅ ∨ Ω = {0} ∨ Ω = {1} ∨ Ω = Finset.univ) with
      rfl | rfl | rfl | rfl
    · simp at hne
    · rw [Finset.sum_singleton, insertOpponentRate_self]
    · rw [Finset.sum_singleton, insertOpponentRate_ne one_ne_zero, hC1, ← hb_eq]
      change (1 / 2 : ℝ) ≤ b; linarith
    · rw [Fin.sum_univ_two, insertOpponentRate_self, insertOpponentRate_ne one_ne_zero, hCuniv]
      change b + 1 / 2 ≤ Real.log 7; simpa [hb_eq] using hb_half_le
  have hFb_ge : (297 / 400 : ℝ) * b ^ 70 ≤ F b := by
    have hmeq : πlam (opponentFeasibleSlice C 0 b) = lam S :=
      (congrArg (fun ν ↦ ν (opponentFeasibleSlice C 0 b)) hmp.map_eq.symm).trans
        (Measure.map_apply hmp.measurable (measurableSet_opponentFeasibleSlice C 0 b))
    have hlam_half : (99 / 100 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ≤ lam {(1 / 2 : ℝ)} := by
      simp only [lam, lam₀, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
        Set.indicator_of_mem, Pi.one_apply, mul_one]
      exact (mul_le_mul_of_nonneg_left le_self_add zero_le).trans le_self_add
    have hlam_S : (297 / 400 : ℝ) ≤ πlam.real (opponentFeasibleSlice C 0 b) := by
      rw [Measure.real, hmeq]
      have htr := ENNReal.toReal_mono (measure_ne_top lam S)
        (hlam_half.trans (measure_mono (Set.singleton_subset_iff.mpr hhalf_S)))
      rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div] at htr
      norm_num at htr; exact htr
    dsimp [F]; rw [(lem_symmetricActionPayoff_eq C g 0 b lam).1]
    have hgb : g b = b ^ 70 := by dsimp [g]; rw [max_eq_left hb_pos.le]
    rw [hgb]; nlinarith [mul_le_mul_of_nonneg_right hlam_S (pow_nonneg hb_pos.le 70)]
  have hg_contOn : ContinuousOn g (Set.Icc 0 (C {0})) := hg_cont.continuousOn
  have ⟨hF_lam₀, hint_F_lam₀⟩ := integral_div_dirac_add 3 1 4 (1 / 2) b F
    (by norm_num) (by norm_num) (by norm_num)
  have hF_unif := integrable_symmetricActionPayoff_of_continuousOn 0 lam unif hg_contOn
  have ⟨_, hint_F_lam⟩ := integral_div_add_div 99 1 100 lam₀ unif F
    (by norm_num) (by norm_num) (by norm_num) hF_lam₀ hF_unif
  rw [hint_F_lam₀] at hint_F_lam; conv_rhs at hint_F_lam => norm_num
  change ∫ y, F y ∂lam = _ at hint_F_lam
  have hb_pow : (4 / 3 : ℝ) ^ 70 < b ^ 70 := pow_lt_pow_left₀ hb_gt (by norm_num) (by norm_num)
  have hF_unif_nn : 0 ≤ ∫ y, F y ∂unif := integral_nonneg_of_ae (Filter.Eventually.of_forall hF_nn)
  have hFbar_gt : (13 / 10 : ℝ) ^ 70 < ∫ y, F y ∂lam := by
    have hnum : (13 / 10 : ℝ) ^ 70 < (99 / 400) * (297 / 400) * (4 / 3) ^ 70 := by norm_num
    nlinarith [hint_F_lam, hFb_ge, hF_nn (1 / 2), hF_unif_nn, hb_pow, hnum]
  have hfeas_lt : ∀ a, isMixedActionFeasible C 0 a lam → a < 13 / 10 := fun a ha ↦ by
    have huniv := (mem_mixedCapacityRegion_iff_mean_mem_capacityRegion.mp ha).2.2
      Finset.univ ⟨0, Finset.mem_univ 0⟩
    change ∑ k : Fin 2, (fun k ↦ ∫ x, x ∂Function.update (fun _ : Fin 2 ↦ lam) 0
      (Measure.dirac a) k) k ≤ C Finset.univ at huniv
    rw [integral_update_dirac, update_const_sum_univ, hCuniv, hcard] at huniv; linarith
  have hbnn_zero : ∀ x a : ℝ, constrainedBNNProtocol C g 0 lam x a = 0 := fun x a ↦ by
    classical dsimp [constrainedBNNProtocol]; split_ifs with hfeas
    · have ha0 : 0 ≤ a := ((isMixedActionFeasible_iff_mem_Icc hmem_mixed a).mp hfeas.1).1
      have ha_pow : g a ≤ (13 / 10 : ℝ) ^ 70 := by
        dsimp [g]; rw [max_eq_left ha0]; exact pow_le_pow_left₀ ha0 (hfeas_lt a hfeas.1).le 70
      exact max_eq_right (sub_nonpos.mpr ((hF_le a).trans (ha_pow.trans hFbar_gt.le)))
    · rfl
  have hnot_aefeas : ¬ (∀ᵐ x ∂lam, isMixedActionFeasible C 0 x lam) := fun hae ↦ by
    have hsub : ({b} : Set ℝ) ⊆ {x | ¬ isMixedActionFeasible C 0 x lam} := fun x hx hfx ↦ by
      rw [Set.mem_singleton_iff.mp hx] at hfx; linarith [hfeas_lt b hfx]
    have hpos : 0 < lam {b} := by
      simp only [lam, lam₀, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
        Set.indicator_of_mem, Pi.one_apply, mul_one]
      exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num)
        (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 4) le_add_self).ne') le_self_add
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  have hnot_mixedExt : ¬ IsMixedExtensionSymmetricNash C g 0 lam := fun hnash ↦ by
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac b + (1 / 2 : ℝ≥0∞) • Measure.dirac 0
    let _ : IsProbabilityMeasure ν := div_add_div_prob (by norm_num) (by norm_num) (by norm_num)
    have hν_Iio : ν (Set.Iio 0) = 0 := by
      have hb_n : b ∉ Set.Iio (0 : ℝ) := by simp [hb_pos.le]
      simp [ν, Measure.dirac_apply' _ measurableSet_Iio, hb_n]
    have ⟨hid_ν, hmean_ν⟩ := integral_div_dirac_add 1 1 2 b 0 id
      (by norm_num) (by norm_num) (by norm_num)
    have hν_mean : 0 ≤ ∫ x, x ∂ν ∧ ∫ x, x ∂ν ≤ ∫ x, x ∂lam := by
      change 0 ≤ ∫ x, id x ∂ν ∧ ∫ x, id x ∂ν ≤ ∫ x, x ∂lam
      rw [hmean_ν]; dsimp only [id_eq]; norm_num; constructor <;> linarith
    have hν_feas : Function.update (fun _ : Fin 2 ↦ lam) 0 ν ∈ mixedCapacityRegion C := by
      rw [mem_mixedCapacityRegion_iff_mean_mem_capacityRegion]
      refine ⟨fun k ↦ ?_, mem_capacityRegion_of_le (fun k ↦ ?_) (fun k ↦ ?_)
        (mem_mixedCapacityRegion_iff_mean_mem_capacityRegion.mp hmem_mixed).2⟩
      · by_cases hk : k = 0 <;> [subst hk; skip]
        · rw [Function.update_self]; exact ⟨inferInstance, hν_Iio, hid_ν⟩
        · rw [Function.update_of_ne hk]; exact (mem_mixedCapacityRegion_iff.mp hmem_mixed).1 k
      · by_cases hk : k = 0 <;> simp [hk, hν_mean.1, (by linarith : (0 : ℝ) ≤ ∫ x, x ∂lam)]
      · by_cases hk : k = 0 <;> simp [hk, hν_mean.2]
    have hle_pay := hnash.2 ν hν_feas
    rw [expectedMixedPayoff_eq_integral_symmetricActionPayoff 0 ν lam hg_contOn,
      expectedMixedPayoff_eq_integral_symmetricActionPayoff 0 lam lam hg_contOn] at hle_pay
    have ⟨_, hint_F_ν⟩ := integral_div_dirac_add 1 1 2 b 0 F
      (by norm_num) (by norm_num) (by norm_num)
    conv_rhs at hint_F_ν => norm_num
    change ∫ y, F y ∂ν = _ at hint_F_ν
    have hFhalf_le : F (1 / 2) ≤ (1 / 2 : ℝ) ^ 70 := by
      refine (hF_le (1 / 2)).trans_eq ?_; dsimp [g]; rw [max_eq_left (by norm_num)]
    have hF_unif_le : ∫ y, F y ∂unif ≤ b ^ 70 :=
      (integral_mono_ae hF_unif (integrable_const (b ^ 70)) (hae_unif.mono fun y hy ↦ by
        refine (hF_le y).trans ?_; dsimp [g]; rw [max_eq_left hy.1]
        exact pow_le_pow_left₀ hy.1 hy.2 70)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    have hnum2 : (297 / 400 : ℝ) * (1 / 2) ^ 70 < (28397 / 160000) * (4 / 3) ^ 70 := by norm_num
    change ∫ y, F y ∂ν ≤ ∫ y, F y ∂lam at hle_pay; rw [hint_F_ν, hint_F_lam] at hle_pay
    nlinarith [hle_pay, hFb_ge, hF_nn 0, hFhalf_le, hF_unif_le, hb_pow, hnum2]
  exact ⟨hg_cont, hg_mono, fun x _ ↦ hg_nn x, hmem_mixed, hlam_compl, hfull_supp,
    fun K μ_ref E _ ↦ by simp [meanDynamicsRate, hbnn_zero], hnot_aefeas,
    fun hn ↦ hnot_aefeas hn.2.1, hnot_mixedExt⟩

/-- The unique symmetric pure Nash equilibrium $r^* = C_{\mathcal{N}} / N$ induces a Dirac state
$\delta_{r^*}$ that is a rest point of constrained BNN, $\theta$-Smith ($\theta > 0$), and
replicator dynamics. -/
theorem cor_symmetricPureNash_dirac_isRestPoint [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq r : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x)
    (hnash : IsConstrainedPureNash (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq)
      (fun _ ↦ g) (fun _ ↦ r))
    (i : ι) (K : ℝ) (μ_ref : Measure ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsEvolutionaryRestPoint K μ_ref
        (constrainedBNNProtocol (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i)
        (Measure.dirac r) ∧
      IsEvolutionaryRestPoint K μ_ref
        (constrainedThetaSmithProtocol (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i θ)
        (Measure.dirac r) ∧
      IsEvolutionaryRestPoint K (Measure.dirac r)
        (constrainedReplicatorProtocol (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g i)
        (Measure.dirac r) := by
  have hr_eq : r = symmetricEqRate P h σ₀sq (Fintype.card ι) :=
    (prop_const_isConstrainedPureNash_iff hσ hP hh hg_mono hg_nonneg).mp hnash
  subst hr_eq
  exact cor_constrainedESS_dirac_isRestPoint hσ hP hh hg_mono hg_nonneg
    ((thm_isConstrainedESS_iff hσ hP hh hg_mono hg_nonneg).mpr rfl) i K μ_ref hθ

/-- Unconditional non-degenerate witness showing that all hypotheses of
`thm_bnn_restPoint_iff_isSymmetricMixedNash` are jointly satisfied on a two-user AWGN MAC, both
at the symmetric equilibrium $\delta_{r^*}$ with restricted Lebesgue reference measure and at a
continuous full-support uniform measure $\lambda$ with $\mu_{\mathrm{ref}} = \lambda$. -/
theorem witness_thm_bnn_restPoint_iff_isSymmetricMixedNash :
    let P : Fin 2 → ℝ := fun _ ↦ 1
    let h : Fin 2 → ℝ := fun _ ↦ 1
    let C := subsetCapacity P h 1
    let g : ℝ → ℝ := fun x ↦ x
    let rStar : ℝ := symmetricEqRate 1 1 1 (Fintype.card (Fin 2))
    let lamDirac : Measure ℝ := Measure.dirac rStar
    let μLeb : Measure ℝ := volume.restrict (Set.Icc 0 (C {0}))
    let lamUnif : Measure ℝ :=
      (volume (Set.Icc 0 (1 / 2 : ℝ)))⁻¹ • volume.restrict (Set.Icc 0 (1 / 2))
    ((fun _ : Fin 2 ↦ lamDirac) ∈ mixedCapacityRegion C ∧
      (∀ᵐ x ∂lamDirac, isMixedActionFeasible C 0 x lamDirac) ∧
      (∀ u v : ℝ, u < v → Set.Ioo u v ⊆ {a | isMixedActionFeasible C 0 a lamDirac} →
        0 < μLeb (Set.Ioo u v)) ∧
      IsEvolutionaryRestPoint 1 μLeb (constrainedBNNProtocol C g 0) lamDirac ∧
      IsSymmetricMixedNash C g 0 lamDirac) ∧
    ((fun _ : Fin 2 ↦ lamUnif) ∈ mixedCapacityRegion C ∧
      (∀ᵐ x ∂lamUnif, isMixedActionFeasible C 0 x lamUnif) ∧
      (∀ u v : ℝ, u < v → Set.Ioo u v ⊆ Set.Ioo (0 : ℝ) (1 / 2) → 0 < lamUnif (Set.Ioo u v))) := by
  dsimp only
  set P : Fin 2 → ℝ := fun _ ↦ 1
  set h : Fin 2 → ℝ := fun _ ↦ 1
  set C := subsetCapacity P h 1
  set g : ℝ → ℝ := fun x ↦ x
  set rStar : ℝ := symmetricEqRate 1 1 1 (Fintype.card (Fin 2))
  set lamDirac : Measure ℝ := Measure.dirac rStar
  set μLeb : Measure ℝ := volume.restrict (Set.Icc 0 (C {0}))
  set lamUnif : Measure ℝ :=
    (volume (Set.Icc 0 (1 / 2 : ℝ)))⁻¹ • volume.restrict (Set.Icc 0 (1 / 2))
  have hg_mono : StrictMonoOn g (Set.Ici 0) := strictMonoOn_id
  have hg_nn : ∀ x ≥ 0, 0 ≤ g x := fun _ hx ↦ hx
  have hdirac := symmetricEqRate_dirac_isMixedNash (ι := Fin 2)
    one_pos zero_le_one zero_le_one hg_mono hg_nn 0
  have hvol := volume_restrict_Icc_pos_on_feasible (C := C) (i := 0) hdirac.2.1
  let _ : IsFiniteMeasure μLeb := hvol.1
  have hrest_dirac : IsEvolutionaryRestPoint 1 μLeb (constrainedBNNProtocol C g 0) lamDirac :=
    (thm_bnn_restPoint_iff_isSymmetricMixedNash (P := P) (h := h) (i := 0) one_pos one_pos
      one_pos (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) one_ne_zero continuous_id.continuousOn
      hdirac.2.1 hdirac.2.2.1 hvol.2).mpr hdirac.2
  have hvol_eq : volume (Set.Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [Real.volume_Icc, sub_zero]
  have hvol_ne0 : volume (Set.Icc (0 : ℝ) (1 / 2)) ≠ 0 :=
    hvol_eq ▸ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hvol_netop : volume (Set.Icc (0 : ℝ) (1 / 2)) ≠ ⊤ := hvol_eq ▸ ENNReal.ofReal_ne_top
  let _ : IsProbabilityMeasure lamUnif := ⟨by
    simp only [lamUnif, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hvol_ne0 hvol_netop⟩
  have hunif_compl : lamUnif (Set.Icc (0 : ℝ) (1 / 2))ᶜ = 0 := by
    simp [lamUnif, Measure.restrict_apply isClosed_Icc.measurableSet.compl]
  have hsub_Iio : Set.Iio (0 : ℝ) ⊆ (Set.Icc (0 : ℝ) (1 / 2))ᶜ :=
    fun _ hx hm ↦ not_lt_of_ge hm.1 (Set.mem_Iio.mp hx)
  have hunif_Iio : lamUnif (Set.Iio 0) = 0 := measure_mono_null hsub_Iio hunif_compl
  have hae_unif : ∀ᵐ x ∂lamUnif, x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    rw [ae_iff]; convert hunif_compl using 2
  have hid_unif : Integrable id lamUnif := by
    refine Integrable.of_bound aemeasurable_id.aestronglyMeasurable (1 / 2) ?_
    filter_upwards [hae_unif] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hmean_nn : 0 ≤ ∫ x, x ∂lamUnif := integral_nonneg_of_ae (hae_unif.mono fun _ hx ↦ hx.1)
  have hmean_le : ∫ x, x ∂lamUnif ≤ 1 / 2 :=
    (integral_mono_ae hid_unif (integrable_const (1 / 2)) (hae_unif.mono fun _ hx ↦ hx.2)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt
  have hunif_mixed : (fun _ : Fin 2 ↦ lamUnif) ∈ mixedCapacityRegion C := by
    rw [const_mem_mixedCapacityRegion_awgn_iff one_pos zero_le_one zero_le_one]
    refine ⟨inferInstance, hunif_Iio, hid_unif, hmean_nn, ?_⟩
    rw [symmetricEqRate_def]
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard]; norm_num; linarith
  have hunif_feas : ∀ᵐ x ∂lamUnif, isMixedActionFeasible C 0 x lamUnif := by
    refine hae_unif.mono fun x hx ↦ (isMixedActionFeasible_iff_mem_Icc hunif_mixed x).mpr
      ⟨hx.1, hx.2.trans (le_maxFeasibleRate_iff.mpr fun Ω h0 ↦ ?_)⟩
    have hcases : Ω = {0} ∨ Ω = Finset.univ := by revert Ω h0; decide
    rcases hcases with rfl | rfl
    · have hC0 : C {0} = Real.log 2 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
      simp [hC0]; linarith
    · have hCuniv : C Finset.univ = Real.log 3 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
      have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [hCuniv, herase, Finset.sum_singleton]; linarith
  have hunif_pos : ∀ u v : ℝ, u < v → Set.Ioo u v ⊆ Set.Ioo (0 : ℝ) (1 / 2) →
      0 < lamUnif (Set.Ioo u v) := fun u v huv hsub ↦ by
    have hsub_Icc : Set.Ioo u v ⊆ Set.Icc (0 : ℝ) (1 / 2) :=
      hsub.trans Set.Ioo_subset_Icc_self
    have hvol_uv : 0 < (volume.restrict (Set.Icc (0 : ℝ) (1 / 2))) (Set.Ioo u v) := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Icc, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
    simp only [lamUnif, smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hvol_netop) hvol_uv.ne'
  exact ⟨⟨hdirac.2.1, hdirac.2.2.1, hvol.2, hrest_dirac, hdirac.2⟩,
    ⟨hunif_mixed, hunif_feas, hunif_pos⟩⟩

end Papers.arxiv_1103_2496
