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

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Hybrid Multiple Access Model and Constrained Nash Equilibrium Characterization

This module formalizes Sections 3.1 and 3.2 of Quanyan Zhu, Hamidou Tembine, and Tamer Başar,
*Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`): the multi-user,
multi-receiver hybrid rate control and channel selection model, three-user polyhedral receiver
capacity region, constrained Nash equilibrium existence via Başar–Olsder concave games and exact
potential maximization under utilities continuous on $[0, \infty)$, residual-capacity best-response
rates, optimal receiver support sets, and Individual Optimization Problem (IOP) best responses.

## Main declarations

* `hybridSubsetCapacity`, `hybridMinGuaranteedRate`, `effectiveRate`, `receiverCapacityRegion`,
  `channelSimplexProfileSet`, `hybridFeasibleSet`, `isCompact_hybridFeasibleSet`,
  `hybridRateFeasibleSet`, `hybridCoupledActionSet`, `hybridExpectedPayoff`,
  `continuousOn_hybridExpectedPayoff`, `continuousOn_hybridExpectedPayoff_hybridFeasibleSet`,
  `hybridConstrainedPayoff`, `mem_receiverCapacityRegion_fin3_iff`: Hybrid model, continuity on
  non-negative profiles, and compactness of the coupled feasible set.
* `thm_basar_olsder_exists_nash`, `prop_predeterminedRates_exists_nash`,
  `prop_predeterminedRates_hybridExpectedPayoff_exists_nash`,
  `prop_predeterminedRates_coupledSlice_exists_nash`, `hybridPotential`,
  `hybridPotential_update_sub`, `continuousOn_hybridPotential`,
  `continuousOn_hybridPotential_hybridFeasibleSet`, `IsHybridConstrainedNash`,
  `isHybridConstrainedNash_of_isMaxOn_hybridPotential`, `prop_hybridGame_exists_nash`,
  `prop_hybridGame_exists_nash_hybridFeasibleSet`: Equilibrium existence via concave games and exact
  potential maximization for utilities continuous on `Set.Ici 0`.
* `hybridMaxFeasibleRate`, `hybridBestResponseRate`,
  `mem_hybridCoupledActionSet_iff_le_hybridMaxFeasibleRate`, `prop_hybrid_bestResponse_ineq`,
  `prop_hybrid_bestResponse_rate`, `prop_hybrid_pureReceiver_feasible`, `optimalReceiverSet`,
  `hybridOptimalReceiverSet`, `prop_optimalReceiver_multi`, `prop_optimalReceiver_singleton`,
  `counterexample_optimalReceiver_multi_arbitrary_simplex`: Residual-capacity best responses, IOP
  best-response characterization on `hybridCoupledActionSet`, and AWGN counterexample.

## Source correspondence

* Section 3.1 (lines 682–810 of `ISDG2010v3.tex`, `arXiv:1103.2496v1`): `hybridSubsetCapacity`,
  `hybridMinGuaranteedRate`, `effectiveRate`, `receiverCapacityRegion`,
  `channelSimplexProfileSet`, `hybridFeasibleSet`, `isCompact_hybridFeasibleSet`,
  `hybridRateFeasibleSet`, `hybridCoupledActionSet`, `hybridExpectedPayoff`,
  `continuousOn_hybridExpectedPayoff`, `continuousOn_hybridExpectedPayoff_hybridFeasibleSet`,
  `hybridConstrainedPayoff`, `threeUserIncidenceMatrix`, `mem_receiverCapacityRegion_fin3_iff`.
* Section 3.2 (lines 813–892): `thm_basar_olsder_exists_nash`,
  `prop_predeterminedRates_exists_nash`,
  `prop_predeterminedRates_hybridExpectedPayoff_exists_nash`,
  `prop_predeterminedRates_coupledSlice_exists_nash`, `hybridPotential`, `IsHybridConstrainedNash`,
  `prop_hybridGame_exists_nash`, `prop_hybridGame_exists_nash_hybridFeasibleSet`,
  `hybridMaxFeasibleRate`, `hybridBestResponseRate`, `prop_hybrid_bestResponse_ineq`,
  `prop_hybrid_bestResponse_rate`, `prop_hybrid_pureReceiver_feasible`, `optimalReceiverSet`,
  `hybridOptimalReceiverSet`, `prop_optimalReceiver_multi`, `prop_optimalReceiver_singleton`,
  `counterexample_optimalReceiver_multi_arbitrary_simplex`.

## Formalization Notes

* In Eq. (12) (line 741), the capacity display sums over $i \in \mathcal{N}$
  (with swapped cartesian factors), whereas the coalition bound sums over $i \in \Omega$ as in
  lines 786–809 and Eq. (18) (line 860); lines 779–780 repeat $P_1 h_1 + P_2 h_2$ for
  $\{1,3\}$ and $\{2,3\}$, corrected in lines 797–798. Moreover, line 798 repeats the remark that
  $M_3$ (`threeUserIncidenceMatrix`) is totally unimodular (its $3 \times 3$ submatrix on the three
  two-user rows has determinant $-2$, as formalized in `CapacityRegion.lean` via
  `det_submatrix_exampleM3_rows345` and `det_submatrix_exampleM3_mem`).
* In line 759, $\mathcal{F}$ is written shorthand as $\mathcal{F}_1 \times \mathcal{F}_2$;
  `hybridFeasibleSet` models the coupled feasible set and `hybridRateFeasibleSet` its rate
  projection, while predetermined-rate slices are covered by `prop_predeterminedRates_exists_nash`
  and `prop_predeterminedRates_coupledSlice_exists_nash`.
* In Proposition 6 (lines 872–891), when $|K^*_i| \ge 2$ (`hybridOptimalReceiverSet`), an
  arbitrary $\mathbf{p}_i \in \Delta(K^*_i)$ need not admit a feasible $\alpha_i$ maximizing
  `hybridExpectedPayoff` over `hybridCoupledActionSet`
  (`counterexample_optimalReceiver_multi_arbitrary_simplex`). Under `StrictMonoOn (g i) (Set.Ici 0)`
  and opponent feasibility, $(\alpha_i, \mathbf{p}_i) \in \mathrm{hybridCoupledActionSet}$ is a
  best response iff $\mathrm{supp}(\mathbf{p}_i) \subseteq K^*_i$ and
  $\alpha_i p_{ij} = \beta^*_{ij}$ whenever $p_{ij} > 0$, giving $\alpha_i = \sum_{j \in S}
  \beta^*_{ij}$ on $S = \mathrm{supp}(\mathbf{p}_i)$ (`prop_optimalReceiver_multi`).
-/

public section

namespace Papers.arxiv_1103_2496

/-! ### Section 3.1: Hybrid Model with Rate Control and Channel Selection -/

section HybridRateModel

variable {ι κ : Type*}

/-- Subset capacity $C_{j,\Omega} = \log(1 + \sum_{i \in \Omega} P_{ij} h_{ij} / \sigma_0^2)$ for a
subset $\Omega$ of users at receiver $j$ with transmit powers $P$, channel gains $h$, and noise
variance $\sigma_0^2$. -/
noncomputable def hybridSubsetCapacity (P h : ι → κ → ℝ) (σ₀sq : ℝ) (j : κ) (Ω : Finset ι) : ℝ :=
  Real.log (1 + ∑ i ∈ Ω, P i j * h i j / σ₀sq)
theorem hybridSubsetCapacity_def (P h : ι → κ → ℝ) (σ₀sq : ℝ) (j : κ) (Ω : Finset ι) :
    hybridSubsetCapacity P h σ₀sq j Ω = Real.log (1 + ∑ i ∈ Ω, P i j * h i j / σ₀sq) := by rfl
@[grind =] theorem hybridSubsetCapacity_apply (P h : ι → κ → ℝ) (σ₀sq : ℝ) (j : κ) (Ω : Finset ι) :
    hybridSubsetCapacity P h σ₀sq j Ω = Real.log (1 + ∑ i ∈ Ω, P i j * h i j / σ₀sq) := by rfl

/-- The subset capacity of the empty user set at any receiver is zero. -/
@[simp] theorem hybridSubsetCapacity_empty (P h : ι → κ → ℝ) (σ₀sq : ℝ) (j : κ) :
    hybridSubsetCapacity P h σ₀sq j ∅ = 0 := by simp [hybridSubsetCapacity_def]

/-- Non-negativity of `hybridSubsetCapacity` under positive noise variance and non-negative powers
and channel gains. -/
theorem hybridSubsetCapacity_nonneg {P h : ι → κ → ℝ} {σ₀sq : ℝ} {j : κ} {Ω : Finset ι}
    (hσ : 0 < σ₀sq) (hP : ∀ i ∈ Ω, 0 ≤ P i j) (hh : ∀ i ∈ Ω, 0 ≤ h i j) :
    0 ≤ hybridSubsetCapacity P h σ₀sq j Ω := by
  rw [hybridSubsetCapacity_def]
  have hsum : 0 ≤ ∑ i ∈ Ω, P i j * h i j / σ₀sq :=
    Finset.sum_nonneg fun i hi ↦ div_nonneg (mul_nonneg (hP i hi) (hh i hi)) hσ.le
  exact Real.log_nonneg (by linarith)

/-- Monotonicity of `hybridSubsetCapacity` with respect to subset inclusion
$\Omega_1 \subseteq \Omega_2$. -/
theorem hybridSubsetCapacity_mono {P h : ι → κ → ℝ} {σ₀sq : ℝ} {j : κ} {Ω₁ Ω₂ : Finset ι}
    (hsub : Ω₁ ⊆ Ω₂) (hσ : 0 < σ₀sq) (hP : ∀ i ∈ Ω₂, 0 ≤ P i j) (hh : ∀ i ∈ Ω₂, 0 ≤ h i j) :
    hybridSubsetCapacity P h σ₀sq j Ω₁ ≤ hybridSubsetCapacity P h σ₀sq j Ω₂ := by
  classical
  rw [hybridSubsetCapacity_def, hybridSubsetCapacity_def]
  have hsum₁ : 0 ≤ ∑ i ∈ Ω₁, P i j * h i j / σ₀sq :=
    Finset.sum_nonneg fun i hi ↦ div_nonneg (mul_nonneg (hP i (hsub hi)) (hh i (hsub hi))) hσ.le
  have hle : ∑ i ∈ Ω₁, P i j * h i j / σ₀sq ≤ ∑ i ∈ Ω₂, P i j * h i j / σ₀sq :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
      div_nonneg (mul_nonneg (hP i hi) (hh i hi)) hσ.le
  exact Real.log_le_log (by linarith) (by linarith)

/-- Minimum guaranteed rate $r_{ij,\Omega} = \log(1 + P_{ij} h_{ij} /
(\sigma_0^2 + \sum_{i' \in \Omega \setminus \{i\}} P_{i'j} h_{i'j}))$ for user $i$ at $j$. -/
noncomputable def hybridMinGuaranteedRate [DecidableEq ι] (P h : ι → κ → ℝ) (σ₀sq : ℝ)
    (i : ι) (j : κ) (Ω : Finset ι) : ℝ :=
  Real.log (1 + P i j * h i j / (σ₀sq + ∑ i' ∈ Ω.erase i, P i' j * h i' j))
theorem hybridMinGuaranteedRate_def [DecidableEq ι] (P h : ι → κ → ℝ) (σ₀sq : ℝ)
    (i : ι) (j : κ) (Ω : Finset ι) : hybridMinGuaranteedRate P h σ₀sq i j Ω =
      Real.log (1 + P i j * h i j / (σ₀sq + ∑ i' ∈ Ω.erase i, P i' j * h i' j)) := by rfl
@[grind =] theorem hybridMinGuaranteedRate_apply [DecidableEq ι] (P h : ι → κ → ℝ) (σ₀sq : ℝ)
    (i : ι) (j : κ) (Ω : Finset ι) : hybridMinGuaranteedRate P h σ₀sq i j Ω =
      Real.log (1 + P i j * h i j / (σ₀sq + ∑ i' ∈ Ω.erase i, P i' j * h i' j)) := by rfl

/-- Non-negativity of `hybridMinGuaranteedRate` under $\sigma_0^2 > 0$ and $P, h \ge 0$. -/
theorem hybridMinGuaranteedRate_nonneg [DecidableEq ι] {P h : ι → κ → ℝ} {σ₀sq : ℝ}
    {i : ι} {j : κ} {Ω : Finset ι} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k j) (hh : ∀ k, 0 ≤ h k j) :
    0 ≤ hybridMinGuaranteedRate P h σ₀sq i j Ω := by
  rw [hybridMinGuaranteedRate_def]
  have hden : 0 < σ₀sq + ∑ i' ∈ Ω.erase i, P i' j * h i' j :=
    add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (hh k))
  exact Real.log_nonneg (by linarith [div_nonneg (mul_nonneg (hP i) (hh i)) hden.le])

/-- Antitonicity of `hybridMinGuaranteedRate` under subset inclusion
$\Omega_1 \subseteq \Omega_2$. -/
theorem hybridMinGuaranteedRate_anti [DecidableEq ι] {P h : ι → κ → ℝ} {σ₀sq : ℝ}
    {i : ι} {j : κ} {Ω₁ Ω₂ : Finset ι} (hsub : Ω₁ ⊆ Ω₂) (hσ : 0 < σ₀sq)
    (hP : ∀ k, 0 ≤ P k j) (hh : ∀ k, 0 ≤ h k j) :
    hybridMinGuaranteedRate P h σ₀sq i j Ω₂ ≤ hybridMinGuaranteedRate P h σ₀sq i j Ω₁ := by
  rw [hybridMinGuaranteedRate_def, hybridMinGuaranteedRate_def]
  have hsum₁ : 0 ≤ ∑ i' ∈ Ω₁.erase i, P i' j * h i' j :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (hh k)
  have hsum_le : ∑ i' ∈ Ω₁.erase i, P i' j * h i' j ≤ ∑ i' ∈ Ω₂.erase i, P i' j * h i' j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hsub)
      fun k _ _ ↦ mul_nonneg (hP k) (hh k)
  have hnum : 0 ≤ P i j * h i j := mul_nonneg (hP i) (hh i)
  have hdiv := div_le_div_of_nonneg_left hnum (by linarith) (add_le_add_right hsum_le σ₀sq)
  exact Real.log_le_log (by linarith [div_nonneg hnum (by linarith :
    0 ≤ σ₀sq + ∑ i' ∈ Ω₂.erase i, P i' j * h i' j)]) (by linarith)

/-- Logarithmic chain decomposition $C_{j,\Omega} = C_{j,\Omega \setminus \{i\}} + r_{ij,\Omega}$
for any user $i \in \Omega$ at receiver $j$. -/
theorem hybridSubsetCapacity_eq_add_hybridMinGuaranteedRate [DecidableEq ι]
    {P h : ι → κ → ℝ} {σ₀sq : ℝ} {i : ι} {j : κ} {Ω : Finset ι}
    (hi : i ∈ Ω) (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k j) (hh : ∀ k, 0 ≤ h k j) :
    hybridSubsetCapacity P h σ₀sq j Ω =
      hybridSubsetCapacity P h σ₀sq j (Ω.erase i) + hybridMinGuaranteedRate P h σ₀sq i j Ω := by
  rw [hybridSubsetCapacity_def, hybridSubsetCapacity_def, hybridMinGuaranteedRate_def]
  have hS : 0 ≤ ∑ i' ∈ Ω.erase i, P i' j * h i' j :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (hh k)
  have hA : 0 ≤ ∑ i' ∈ Ω.erase i, P i' j * h i' j / σ₀sq :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hP k) (hh k)) hσ.le
  have hden : 0 < σ₀sq + ∑ i' ∈ Ω.erase i, P i' j * h i' j := by linarith
  have hfac₂ : 0 < 1 + P i j * h i j / (σ₀sq + ∑ i' ∈ Ω.erase i, P i' j * h i' j) := by
    linarith [div_nonneg (mul_nonneg (hP i) (hh i)) hden.le]
  rw [← Real.log_mul (by linarith) hfac₂.ne']; congr 1
  rw [← Finset.add_sum_erase Ω (fun k ↦ P k j * h k j / σ₀sq) hi,
    show ∑ i' ∈ Ω.erase i, P i' j * h i' j / σ₀sq = (∑ i' ∈ Ω.erase i, P i' j * h i' j) / σ₀sq by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]]
  have hσ_ne := hσ.ne'; have hden_ne := hden.ne'; field_simp; ring

/-- Effective transmission rate $\beta_{ij} = \alpha_i p_{ij}$ of user $i$ at receiver $j$. -/
def effectiveRate (α : ι → ℝ) (P : ι → κ → ℝ) (i : ι) (j : κ) : ℝ := α i * P i j
theorem effectiveRate_def (α : ι → ℝ) (P : ι → κ → ℝ) (i : ι) (j : κ) :
    effectiveRate α P i j = α i * P i j := by rfl
@[grind =] theorem effectiveRate_apply (α : ι → ℝ) (P : ι → κ → ℝ) (i : ι) (j : κ) :
    effectiveRate α P i j = α i * P i j := by rfl

/-- Non-negativity of `effectiveRate` for non-negative rate $\alpha_i$ and probability $p_{ij}$. -/
theorem effectiveRate_nonneg {α : ι → ℝ} {P : ι → κ → ℝ} {i : ι} {j : κ}
    (hα : 0 ≤ α i) (hP : 0 ≤ P i j) : 0 ≤ effectiveRate α P i j := mul_nonneg hα hP

/-- Capacity region $\mathcal{C}(j)$ at receiver $j$: profiles $(\alpha, \mathbf{P})$ with
$\alpha_i \ge 0$, $p_{ij} \in [0, 1]$, and $\sum_{i \in \Omega} \alpha_i p_{ij} \le C_{j,\Omega}$
for every nonempty $\Omega \subseteq \iota$. -/
@[expose] def receiverCapacityRegion (C : κ → Finset ι → ℝ) (j : κ) : Set ((ι → ℝ) × (ι → κ → ℝ)) :=
  {q | (∀ i, 0 ≤ q.1 i) ∧ (∀ i, q.2 i j ∈ Set.Icc 0 1) ∧
    ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, q.1 i * q.2 i j ≤ C j Ω}
theorem receiverCapacityRegion_def (C : κ → Finset ι → ℝ) (j : κ) :
    receiverCapacityRegion C j = {q | (∀ i, 0 ≤ q.1 i) ∧ (∀ i, q.2 i j ∈ Set.Icc 0 1) ∧
      ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, q.1 i * q.2 i j ≤ C j Ω} := by rfl
@[simp, grind =] theorem mem_receiverCapacityRegion_iff {C : κ → Finset ι → ℝ} {j : κ}
    {q : (ι → ℝ) × (ι → κ → ℝ)} : q ∈ receiverCapacityRegion C j ↔
      (∀ i, 0 ≤ q.1 i) ∧ (∀ i, q.2 i j ∈ Set.Icc 0 1) ∧
        ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, q.1 i * q.2 i j ≤ C j Ω := by exact Iff.rfl

/-- Convexity of the effective-rate polymatroid capacity polytope at receiver $j$. -/
theorem convex_effectiveRateCapacityRegion (C : κ → Finset ι → ℝ) (j : κ) :
    Convex ℝ {β : ι → ℝ | (∀ i, 0 ≤ β i) ∧
      ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, β i ≤ C j Ω} := by
  intro β₁ hβ₁ β₂ hβ₂ a b ha hb hab; rw [Set.mem_ofPred] at hβ₁ hβ₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hβ₁.1 i)) (mul_nonneg hb (hβ₂.1 i)), fun Ω hΩ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ i ∈ Ω, β₁ i + b * ∑ i ∈ Ω, β₂ i ≤ a * C j Ω + b * C j Ω :=
      add_le_add (mul_le_mul_of_nonneg_left (hβ₁.2 Ω hΩ) ha)
        (mul_le_mul_of_nonneg_left (hβ₂.2 Ω hΩ) hb)
    _ = C j Ω := by rw [← add_mul, hab, one_mul]

/-- For a fixed channel selection profile $P$, $\{\alpha \mid (\alpha, P) \in \mathcal{C}(j)\}$ is
convex. -/
theorem convex_fst_receiverCapacityRegion (C : κ → Finset ι → ℝ) (j : κ) (P : ι → κ → ℝ) :
    Convex ℝ {α : ι → ℝ | (α, P) ∈ receiverCapacityRegion C j} := by
  intro α₁ hα₁ α₂ hα₂ a b ha hb hab
  rw [Set.mem_ofPred, mem_receiverCapacityRegion_iff] at hα₁ hα₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hα₁.1 i)) (mul_nonneg hb (hα₂.1 i)),
    hα₁.2.1, fun Ω hΩ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ i ∈ Ω, α₁ i * P i j + b * ∑ i ∈ Ω, α₂ i * P i j ≤ a * C j Ω + b * C j Ω :=
      add_le_add (mul_le_mul_of_nonneg_left (hα₁.2.2 Ω hΩ) ha)
        (mul_le_mul_of_nonneg_left (hα₂.2.2 Ω hΩ) hb)
    _ = C j Ω := by rw [← add_mul, hab, one_mul]

/-- For a fixed rate vector $\alpha$, $\{P \mid (\alpha, P) \in \mathcal{C}(j)\}$ is convex. -/
theorem convex_snd_receiverCapacityRegion (C : κ → Finset ι → ℝ) (j : κ) (α : ι → ℝ) :
    Convex ℝ {P : ι → κ → ℝ | (α, P) ∈ receiverCapacityRegion C j} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  rw [Set.mem_ofPred, mem_receiverCapacityRegion_iff] at hP₁ hP₂ ⊢
  refine ⟨hP₁.1, fun i ↦ convex_Icc 0 1 (hP₁.2.1 i) (hP₂.2.1 i) ha hb hab, fun Ω hΩ ↦ ?_⟩
  have hterm : ∀ i ∈ Ω, α i * (a * P₁ i j + b * P₂ i j) =
      a * (α i * P₁ i j) + b * (α i * P₂ i j) := fun i _ ↦ by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    a * ∑ i ∈ Ω, α i * P₁ i j + b * ∑ i ∈ Ω, α i * P₂ i j ≤ a * C j Ω + b * C j Ω :=
      add_le_add (mul_le_mul_of_nonneg_left (hP₁.2.2 Ω hΩ) ha)
        (mul_le_mul_of_nonneg_left (hP₂.2.2 Ω hΩ) hb)
    _ = C j Ω := by rw [← add_mul, hab, one_mul]

/-- Closedness of the receiver capacity region $\mathcal{C}(j)$. -/
theorem isClosed_receiverCapacityRegion (C : κ → Finset ι → ℝ) (j : κ) :
    IsClosed (receiverCapacityRegion C j) := by
  have h1 : IsClosed {q : (ι → ℝ) × (ι → κ → ℝ) | ∀ i, 0 ≤ q.1 i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {q : (ι → ℝ) × (ι → κ → ℝ) | ∀ i, q.2 i j ∈ Set.Icc 0 1} := by
    simp only [Set.mem_Icc, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun i ↦ (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have h3 : IsClosed {q : (ι → ℝ) × (ι → κ → ℝ) |
      ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, q.1 i * q.2 i j ≤ C j Ω} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- Channel selection probability simplex profile set $\mathcal{F}_2 =
\{\mathbf{P} \mid \forall i, (\forall j, p_{ij} \ge 0) \land \sum_j p_{ij} = 1\}$. -/
@[expose] def channelSimplexProfileSet [Fintype κ] : Set (ι → κ → ℝ) :=
  {P : ι → κ → ℝ | ∀ i, (∀ j, 0 ≤ P i j) ∧ ∑ j : κ, P i j = 1}
theorem channelSimplexProfileSet_def [Fintype κ] :
    (channelSimplexProfileSet : Set (ι → κ → ℝ)) =
      {P : ι → κ → ℝ | ∀ i, (∀ j, 0 ≤ P i j) ∧ ∑ j : κ, P i j = 1} := by rfl
@[simp, grind =] theorem mem_channelSimplexProfileSet_iff [Fintype κ] {P : ι → κ → ℝ} :
    P ∈ (channelSimplexProfileSet : Set (ι → κ → ℝ)) ↔
      ∀ i, (∀ j, 0 ≤ P i j) ∧ ∑ j : κ, P i j = 1 := by exact Iff.rfl

/-- Every entry $p_{ij}$ of a simplex profile $P \in \mathcal{F}_2$ lies in $[0, 1]$. -/
theorem mem_Icc_of_mem_channelSimplexProfileSet [Fintype κ] {P : ι → κ → ℝ}
    (hP : P ∈ channelSimplexProfileSet) (i : ι) (j : κ) : P i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(hP i).1 j, (hP i).2 ▸ Finset.single_le_sum (fun j' _ ↦ (hP i).1 j') (Finset.mem_univ j)⟩

/-- Nonemptiness of $\mathcal{F}_2$ whenever the receiver set $\kappa$ is nonempty. -/
theorem nonempty_channelSimplexProfileSet [Fintype κ] [Nonempty κ] :
    (channelSimplexProfileSet : Set (ι → κ → ℝ)).Nonempty := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  refine ⟨fun _ j ↦ if j = j₀ then 1 else 0, fun _ ↦ ⟨fun _ ↦ ?_, by simp⟩⟩
  dsimp only; split_ifs <;> norm_num

/-- Convexity of the channel selection probability simplex profile set $\mathcal{F}_2$. -/
theorem convex_channelSimplexProfileSet [Fintype κ] :
    Convex ℝ (channelSimplexProfileSet : Set (ι → κ → ℝ)) := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab i
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha ((hP₁ i).1 j)) (mul_nonneg hb ((hP₂ i).1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    (hP₁ i).2, (hP₂ i).2, mul_one, hab]

/-- Closedness of the channel selection probability simplex profile set $\mathcal{F}_2$. -/
theorem isClosed_channelSimplexProfileSet [Fintype κ] :
    IsClosed (channelSimplexProfileSet : Set (ι → κ → ℝ)) := by
  simp only [channelSimplexProfileSet_def, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun _ ↦ (isClosed_iInter fun _ ↦
    isClosed_le continuous_const (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const)

/-- Compactness of $\mathcal{F}_2$ for finite user and receiver sets. -/
theorem isCompact_channelSimplexProfileSet [Fintype κ] :
    IsCompact (channelSimplexProfileSet : Set (ι → κ → ℝ)) :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
    isClosed_channelSimplexProfileSet
    fun _ hP i _ j _ ↦ mem_Icc_of_mem_channelSimplexProfileSet hP i j

/-- Joint feasible set $\mathcal{F} = \{(\alpha, \mathbf{P}) \mid
\mathbf{P} \in \mathcal{F}_2 \land \forall j, (\alpha, \mathbf{P}) \in \mathcal{C}(j)\}$. -/
@[expose]
def hybridFeasibleSet [Fintype κ] (C : κ → Finset ι → ℝ) : Set ((ι → ℝ) × (ι → κ → ℝ)) :=
  {q | q.2 ∈ channelSimplexProfileSet ∧ ∀ j : κ, q ∈ receiverCapacityRegion C j}
theorem hybridFeasibleSet_def [Fintype κ] (C : κ → Finset ι → ℝ) : hybridFeasibleSet C =
    {q | q.2 ∈ channelSimplexProfileSet ∧ ∀ j : κ, q ∈ receiverCapacityRegion C j} := by rfl
@[simp, grind =] theorem mem_hybridFeasibleSet_iff [Fintype κ] {C : κ → Finset ι → ℝ}
    {q : (ι → ℝ) × (ι → κ → ℝ)} : q ∈ hybridFeasibleSet C ↔
      q.2 ∈ channelSimplexProfileSet ∧ ∀ j : κ, q ∈ receiverCapacityRegion C j := by exact Iff.rfl

/-- Closedness of `hybridFeasibleSet`. -/
theorem isClosed_hybridFeasibleSet [Fintype κ] (C : κ → Finset ι → ℝ) :
    IsClosed (hybridFeasibleSet C) := by
  rw [hybridFeasibleSet_def, Set.ofPred_and]
  refine (isClosed_channelSimplexProfileSet.preimage continuous_snd).inter ?_
  simp only [Set.ofPred_forall]; exact isClosed_iInter fun j ↦ isClosed_receiverCapacityRegion C j

/-- Nonemptiness of `hybridFeasibleSet` when $\kappa$ is nonempty and $C \ge 0$. -/
theorem nonempty_hybridFeasibleSet [Fintype κ] [Nonempty κ] {C : κ → Finset ι → ℝ}
    (hC : ∀ j : κ, ∀ Ω : Finset ι, Ω.Nonempty → 0 ≤ C j Ω) :
    (hybridFeasibleSet C).Nonempty := by
  obtain ⟨P, hP⟩ :=
    (nonempty_channelSimplexProfileSet : (channelSimplexProfileSet : Set (ι → κ → ℝ)).Nonempty)
  exact ⟨(0, P), hP, fun j ↦ ⟨fun _ ↦ le_rfl,
    fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hP i j, fun Ω hΩ ↦ by simpa using hC j Ω hΩ⟩⟩

/-- Compactness of `hybridFeasibleSet` for any finite receiver set $\kappa$. -/
theorem isCompact_hybridFeasibleSet [Fintype κ] (C : κ → Finset ι → ℝ) :
    IsCompact (hybridFeasibleSet C) := by
  have hbox : IsCompact
      ((Set.pi Set.univ fun i : ι ↦ Set.Icc (0 : ℝ) (∑ j : κ, max 0 (C j {i}))) ×ˢ
        (channelSimplexProfileSet : Set (ι → κ → ℝ))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_channelSimplexProfileSet
  refine IsCompact.of_isClosed_subset hbox (isClosed_hybridFeasibleSet C) ?_
  rintro ⟨α, P⟩ ⟨hP, hcap⟩
  refine ⟨fun i _ ↦ ?_, hP⟩
  by_cases hκ : Nonempty κ
  · obtain ⟨j₀⟩ := hκ
    refine ⟨(hcap j₀).1 i, ?_⟩
    calc
      α i = α i * ∑ j : κ, P i j := by rw [(hP i).2, mul_one]
      _ = ∑ j : κ, α i * P i j := Finset.mul_sum _ _ _
      _ ≤ ∑ j : κ, C j {i} := Finset.sum_le_sum fun j _ ↦ by
        simpa using (hcap j).2.2 {i} (Finset.singleton_nonempty i)
      _ ≤ ∑ j : κ, max 0 (C j {i}) := Finset.sum_le_sum fun j _ ↦ le_max_right 0 _
  · rw [not_nonempty_iff] at hκ
    have hzero : (0 : ℝ) = 1 := by simpa using (hP i).2
    norm_num at hzero

/-- Rate feasible projection set
$\mathcal{F}_1 = \{\alpha \in \mathbb{R}^\iota_+ \mid
\exists \mathbf{P} \in \mathcal{F}_2, (\alpha, \mathbf{P}) \in \mathcal{F}\}$. -/
@[expose] def hybridRateFeasibleSet [Fintype κ] (C : κ → Finset ι → ℝ) : Set (ι → ℝ) :=
  {α : ι → ℝ | ∃ P ∈ channelSimplexProfileSet, (α, P) ∈ hybridFeasibleSet C}
theorem hybridRateFeasibleSet_def [Fintype κ] (C : κ → Finset ι → ℝ) :
    hybridRateFeasibleSet C =
      {α : ι → ℝ | ∃ P ∈ channelSimplexProfileSet, (α, P) ∈ hybridFeasibleSet C} := by rfl
@[simp, grind =] theorem mem_hybridRateFeasibleSet_iff [Fintype κ] {C : κ → Finset ι → ℝ}
    {α : ι → ℝ} : α ∈ hybridRateFeasibleSet C ↔
      ∃ P ∈ channelSimplexProfileSet, (α, P) ∈ hybridFeasibleSet C := by exact Iff.rfl

/-- Coupled action set $\mathcal{A}_i(\alpha_{-i}, \mathbf{p}_{-i})$ of user $i$ given opponents'
rate and channel-selection profile $(\alpha_{-i}, \mathbf{p}_{-i})$. -/
@[expose]
def hybridCoupledActionSet [Fintype κ] [DecidableEq ι] (C : κ → Finset ι → ℝ)
    (i : ι) (α : ι → ℝ) (P : ι → κ → ℝ) : Set (ℝ × (κ → ℝ)) :=
  {ap | (Function.update α i ap.1, Function.update P i ap.2) ∈ hybridFeasibleSet C}
theorem hybridCoupledActionSet_def [Fintype κ] [DecidableEq ι] (C : κ → Finset ι → ℝ)
    (i : ι) (α : ι → ℝ) (P : ι → κ → ℝ) :
    hybridCoupledActionSet C i α P =
      {ap | (Function.update α i ap.1, Function.update P i ap.2) ∈ hybridFeasibleSet C} := by rfl
@[simp, grind =] theorem mem_hybridCoupledActionSet_iff [Fintype κ] [DecidableEq ι]
    {C : κ → Finset ι → ℝ} {i : ι} {α : ι → ℝ} {P : ι → κ → ℝ} {ap : ℝ × (κ → ℝ)} :
    ap ∈ hybridCoupledActionSet C i α P ↔
      (Function.update α i ap.1, Function.update P i ap.2) ∈ hybridFeasibleSet C := by exact Iff.rfl

/-- Expected payoff
$\overline{U}_i(\alpha, \mathbf{P}) = \sum_{j \in \kappa} p_{ij} g_i(\alpha_i p_{ij})$
of user $i$ across all receivers $j \in \kappa$. -/
def hybridExpectedPayoff [Fintype κ] (g : ι → ℝ → ℝ) (i : ι) (α : ι → ℝ) (P : ι → κ → ℝ) : ℝ :=
  ∑ j : κ, P i j * g i (α i * P i j)
theorem hybridExpectedPayoff_def [Fintype κ] (g : ι → ℝ → ℝ) (i : ι) (α : ι → ℝ)
    (P : ι → κ → ℝ) : hybridExpectedPayoff g i α P = ∑ j : κ, P i j * g i (α i * P i j) := by rfl
@[grind =] theorem hybridExpectedPayoff_apply [Fintype κ] (g : ι → ℝ → ℝ) (i : ι) (α : ι → ℝ)
    (P : ι → κ → ℝ) : hybridExpectedPayoff g i α P = ∑ j : κ, P i j * g i (α i * P i j) := by rfl

/-- User $i'$'s expected payoff is invariant under unilateral updates by any other user
$i \ne i'$. -/
theorem hybridExpectedPayoff_update_of_ne [Fintype κ] [DecidableEq ι] (g : ι → ℝ → ℝ)
    (α : ι → ℝ) (P : ι → κ → ℝ) {i' i : ι} (hne : i' ≠ i) (α' : ℝ) (p' : κ → ℝ) :
    hybridExpectedPayoff g i' (Function.update α i α') (Function.update P i p') =
      hybridExpectedPayoff g i' α P := by
  simp [hybridExpectedPayoff_def, Function.update_of_ne hne]

private lemma continuousOn_sum {X α : Type*} [TopologicalSpace X] {s : Finset α}
    {f : α → X → ℝ} {t : Set X} (hf : ∀ a ∈ s, ContinuousOn (f a) t) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `hybridExpectedPayoff g i` on non-negative rate and weight profiles when $g_i$ is
continuous on $[0, \infty)$. -/
theorem continuousOn_hybridExpectedPayoff [Fintype κ] {g : ι → ℝ → ℝ} {i : ι}
    (hg : ContinuousOn (g i) (Set.Ici 0)) :
    ContinuousOn (fun q : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridExpectedPayoff g i q.1 q.2)
      {q | (∀ k, 0 ≤ q.1 k) ∧ ∀ k j, 0 ≤ q.2 k j} := by
  simp only [hybridExpectedPayoff_def]
  refine continuousOn_sum fun j _ ↦ ContinuousOn.mul
    (by fun_prop : Continuous fun q : (ι → ℝ) × (ι → κ → ℝ) ↦ q.2 i j).continuousOn ?_
  refine hg.comp
    (by fun_prop : Continuous fun q : (ι → ℝ) × (ι → κ → ℝ) ↦ q.1 i * q.2 i j).continuousOn ?_
  intro q hq; rw [Set.mem_ofPred] at hq
  exact Set.mem_Ici.mpr (mul_nonneg (hq.1 i) (hq.2 i j))

/-- Continuity of `hybridExpectedPayoff g i` on `hybridFeasibleSet C` when $g_i$ is continuous on
$[0, \infty)$. -/
theorem continuousOn_hybridExpectedPayoff_hybridFeasibleSet [Fintype κ]
    (C : κ → Finset ι → ℝ) {g : ι → ℝ → ℝ} {i : ι}
    (hg : ContinuousOn (g i) (Set.Ici 0)) :
    ContinuousOn (fun q : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridExpectedPayoff g i q.1 q.2)
      (hybridFeasibleSet C) := by
  by_cases hκ : Nonempty κ
  · obtain ⟨j₀⟩ := hκ
    refine (continuousOn_hybridExpectedPayoff hg).mono fun q hq ↦ ?_
    rw [Set.mem_ofPred]; exact ⟨(hq.2 j₀).1, fun k j ↦ (hq.1 k).1 j⟩
  · rw [not_nonempty_iff] at hκ
    have hzero : (fun q : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridExpectedPayoff g i q.1 q.2) =
        fun _ ↦ 0 := by ext q; simp [hybridExpectedPayoff_def]
    rw [hzero]; exact continuousOn_const

/-- Constrained hybrid payoff equal to `hybridExpectedPayoff g i q.1 q.2` on `hybridFeasibleSet C`
and $0$ outside the feasible region. -/
noncomputable def hybridConstrainedPayoff [Fintype κ] (C : κ → Finset ι → ℝ)
    (g : ι → ℝ → ℝ) (i : ι) (q : (ι → ℝ) × (ι → κ → ℝ)) : ℝ := by
  classical exact if q ∈ hybridFeasibleSet C then hybridExpectedPayoff g i q.1 q.2 else 0
theorem hybridConstrainedPayoff_def [Fintype κ] (C : κ → Finset ι → ℝ)
    (g : ι → ℝ → ℝ) (i : ι) (q : (ι → ℝ) × (ι → κ → ℝ)) :
    hybridConstrainedPayoff C g i q = by
      classical exact if q ∈ hybridFeasibleSet C then hybridExpectedPayoff g i q.1 q.2 else 0 :=
  by rfl

/-- Evaluation of `hybridConstrainedPayoff` on a feasible profile $q \in \mathcal{F}$. -/
theorem hybridConstrainedPayoff_of_mem [Fintype κ] {C : κ → Finset ι → ℝ}
    {g : ι → ℝ → ℝ} {i : ι} {q : (ι → ℝ) × (ι → κ → ℝ)} (hq : q ∈ hybridFeasibleSet C) :
    hybridConstrainedPayoff C g i q = hybridExpectedPayoff g i q.1 q.2 := by
  simp [hybridConstrainedPayoff_def, hq]

/-- Evaluation of `hybridConstrainedPayoff` outside the feasible region $\mathcal{F}$. -/
theorem hybridConstrainedPayoff_of_notMem [Fintype κ] {C : κ → Finset ι → ℝ}
    {g : ι → ℝ → ℝ} {i : ι} {q : (ι → ℝ) × (ι → κ → ℝ)} (hq : q ∉ hybridFeasibleSet C) :
    hybridConstrainedPayoff C g i q = 0 := by simp [hybridConstrainedPayoff_def, hq]

/-- The $7 \times 3$ subset-incidence matrix $M_3$ representing the seven nonempty user subset sum
constraints for a three-user capacity region $\mathcal{C}(j)$. -/
def threeUserIncidenceMatrix : Matrix (Fin 7) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

theorem threeUserIncidenceMatrix_def :
    threeUserIncidenceMatrix =
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1],
        ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]] := by rfl

/-- Explicit seven-inequality characterization of the three-user receiver capacity region
$\mathcal{C}(j)$ matching the singleton, pair, and full-set capacity bounds
$M_3 [p_{1j}\alpha_1, p_{2j}\alpha_2, p_{3j}\alpha_3]^T \le C_j$. -/
theorem mem_receiverCapacityRegion_fin3_iff {C : κ → Finset (Fin 3) → ℝ} {j : κ}
    {α : Fin 3 → ℝ} {P : Fin 3 → κ → ℝ} :
    (α, P) ∈ receiverCapacityRegion C j ↔
      (∀ i : Fin 3, 0 ≤ α i) ∧ (∀ i : Fin 3, P i j ∈ Set.Icc 0 1) ∧
      α 0 * P 0 j ≤ C j {0} ∧ α 1 * P 1 j ≤ C j {1} ∧ α 2 * P 2 j ≤ C j {2} ∧
      α 0 * P 0 j + α 1 * P 1 j ≤ C j {0, 1} ∧ α 0 * P 0 j + α 2 * P 2 j ≤ C j {0, 2} ∧
      α 1 * P 1 j + α 2 * P 2 j ≤ C j {1, 2} ∧
      α 0 * P 0 j + α 1 * P 1 j + α 2 * P 2 j ≤ C j {0, 1, 2} := by
  rw [mem_receiverCapacityRegion_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h Ω hΩ ↦ ?_⟩
  · refine ⟨by simpa using h {0} (Finset.singleton_nonempty 0),
      by simpa using h {1} (Finset.singleton_nonempty 1),
      by simpa using h {2} (Finset.singleton_nonempty 2),
      by simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using
        h {0, 1} (Finset.insert_nonempty 0 {1}),
      by simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using
        h {0, 2} (Finset.insert_nonempty 0 {2}),
      by simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using
        h {1, 2} (Finset.insert_nonempty 1 {2}), ?_⟩
    have h012 := h {0, 1, 2} (Finset.insert_nonempty 0 {1, 2})
    rwa [Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← add_assoc] at h012
  · rcases h with ⟨h0, h1, h2, h01, h02, h12, h012⟩
    by_cases hm0 : (0 : Fin 3) ∈ Ω <;> by_cases hm1 : (1 : Fin 3) ∈ Ω <;>
      by_cases hm2 : (2 : Fin 3) ∈ Ω
    · rwa [show Ω = {0, 1, 2} by ext x; fin_cases x <;> simp [hm0, hm1, hm2],
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← add_assoc]
    · rwa [show Ω = {0, 1} by ext x; fin_cases x <;> simp [hm0, hm1, hm2],
        Finset.sum_pair (by decide)]
    · rwa [show Ω = {0, 2} by ext x; fin_cases x <;> simp [hm0, hm1, hm2],
        Finset.sum_pair (by decide)]
    · rw [show Ω = {0} by ext x; fin_cases x <;> simp [hm0, hm1, hm2]]; simpa using h0
    · rwa [show Ω = {1, 2} by ext x; fin_cases x <;> simp [hm0, hm1, hm2],
        Finset.sum_pair (by decide)]
    · rw [show Ω = {1} by ext x; fin_cases x <;> simp [hm0, hm1, hm2]]; simpa using h1
    · rw [show Ω = {2} by ext x; fin_cases x <;> simp [hm0, hm1, hm2]]; simpa using h2
    · obtain ⟨x, hx⟩ := hΩ; fin_cases x <;> contradiction

end HybridRateModel

/-! ### Section 3.2: Characterization of Constrained Nash Equilibria -/

section Characterization

variable {ι κ : Type*}

/-- **Başar–Olsder pure-strategy Nash equilibrium existence theorem**: in a finite-player game
where each player's action set $A_i$ is a nonempty, closed, bounded, and convex subset of a
finite-dimensional real normed space $E_i$, and each payoff functional $\overline{U}_i$ is jointly
continuous on $\prod_j A_j$ and concave in player $i$'s action $a_i$ on $A_i$, there exists a
pure-strategy Nash equilibrium. -/
theorem thm_basar_olsder_exists_nash [Finite ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {A : ∀ i, Set (E i)} {U : ι → (∀ j, E j) → ℝ}
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hbdd : ∀ i, Bornology.IsBounded (A i))
    (hcont : ∀ i, ContinuousOn (U i) (Set.pi Set.univ A))
    (hconc : ∀ i, ∀ a ∈ Set.pi Set.univ A,
      ConcaveOn ℝ (A i) (fun y ↦ U i (Function.update a i y))) :
    ∃ a, GameTheory.IsNashEquilibriumOn A U a :=
  GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn hne
    (fun i ↦ Metric.isCompact_of_isClosed_isBounded (hclosed i) (hbdd i))
    hcont (fun i a ha ↦ (hconc i a ha).quasiconcaveOn)

/-- **Pure-strategy Nash equilibrium existence under predetermined transmission rates**: for
predetermined rates $\alpha \in \mathbb{R}^\iota$ and nonempty, closed, bounded, convex
channel-selection feasible sets $F_i \subseteq \mathbb{R}^\kappa$, if each player's expected payoff
$\mathbf{P} \mapsto \overline{U}_i(\alpha, \mathbf{P})$ is continuous on $\prod_j F_j$ and concave
in $\mathbf{p}_i$ on $F_i$, then the static channel-selection game admits a pure-strategy Nash
equilibrium. -/
theorem prop_predeterminedRates_exists_nash [Finite ι] [Finite κ] [DecidableEq ι]
    (α : ι → ℝ) {F : ι → Set (κ → ℝ)} {U : ι → (ι → ℝ) → (ι → κ → ℝ) → ℝ}
    (hne : ∀ i, (F i).Nonempty) (hclosed : ∀ i, IsClosed (F i))
    (hbdd : ∀ i, Bornology.IsBounded (F i))
    (hcont : ∀ i, ContinuousOn (fun P ↦ U i α P) (Set.pi Set.univ F))
    (hconc : ∀ i, ∀ P ∈ Set.pi Set.univ F,
      ConcaveOn ℝ (F i) (fun p_i ↦ U i α (Function.update P i p_i))) :
    ∃ P, GameTheory.IsNashEquilibriumOn F (fun i P ↦ U i α P) P := by
  let _ : Fintype κ := Fintype.ofFinite κ
  exact thm_basar_olsder_exists_nash hne hclosed hbdd hcont hconc

/-- Specialization of `prop_predeterminedRates_exists_nash` to `hybridExpectedPayoff g` for
non-negative predetermined rates $\alpha_i \ge 0$ and non-negative strategy sets $F_i$ when each
user's utility $g_i$ is continuous on $[0, \infty)$ and
$\mathbf{p}_i \mapsto \sum_j p_{ij} g_i(\alpha_i p_{ij})$ is concave on $F_i$. -/
theorem prop_predeterminedRates_hybridExpectedPayoff_exists_nash
    [Finite ι] [Fintype κ] [DecidableEq ι]
    {α : ι → ℝ} {g : ι → ℝ → ℝ} {F : ι → Set (κ → ℝ)}
    (hα_nonneg : ∀ i, 0 ≤ α i) (hF_nonneg : ∀ i, ∀ p ∈ F i, ∀ j, 0 ≤ p j)
    (hne : ∀ i, (F i).Nonempty) (hclosed : ∀ i, IsClosed (F i))
    (hbdd : ∀ i, Bornology.IsBounded (F i))
    (hg_cont : ∀ i, ContinuousOn (g i) (Set.Ici 0))
    (hconc : ∀ i, ConcaveOn ℝ (F i) (fun p_i : κ → ℝ ↦ ∑ j : κ, p_i j * g i (α i * p_i j))) :
    ∃ P, GameTheory.IsNashEquilibriumOn F (fun i P ↦ hybridExpectedPayoff g i α P) P := by
  refine prop_predeterminedRates_exists_nash α hne hclosed hbdd (fun i ↦ ?_) (fun i P _ ↦ ?_)
  · refine (continuousOn_hybridExpectedPayoff (hg_cont i)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun P hP ↦ ?_
    rw [Set.mem_ofPred]
    exact ⟨hα_nonneg, fun k j ↦ hF_nonneg k (P k) (hP k (Set.mem_univ k)) j⟩
  · simpa only [hybridExpectedPayoff_def, Function.update_self] using hconc i

/-- Exact potential function
$\Psi(\alpha, \mathbf{P}) = \sum_{i \in \iota} \sum_{j \in \kappa} p_{ij} g_i(\alpha_i p_{ij})$
of the hybrid rate control and channel selection game $\overline{\Xi}$. -/
def hybridPotential [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (α : ι → ℝ) (P : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, hybridExpectedPayoff g i α P
theorem hybridPotential_def [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (α : ι → ℝ) (P : ι → κ → ℝ) :
    hybridPotential g α P = ∑ i : ι, hybridExpectedPayoff g i α P := by rfl
@[grind =] theorem hybridPotential_apply [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (α : ι → ℝ)
    (P : ι → κ → ℝ) : hybridPotential g α P = ∑ i : ι, hybridExpectedPayoff g i α P := by rfl

/-- Exact potential game identity: any unilateral deviation by user $i$ from
$(\alpha_i, \mathbf{p}_i)$ to $(\alpha'_i, \mathbf{p}'_i)$ changes the potential $\Psi$ by user
$i$'s exact expected payoff difference $\overline{U}_i$. -/
theorem hybridPotential_update_sub [Fintype ι] [Fintype κ] [DecidableEq ι]
    (g : ι → ℝ → ℝ) (α : ι → ℝ) (P : ι → κ → ℝ) (i : ι) (α' : ℝ) (p' : κ → ℝ) :
    hybridPotential g (Function.update α i α') (Function.update P i p') - hybridPotential g α P =
      hybridExpectedPayoff g i (Function.update α i α') (Function.update P i p') -
        hybridExpectedPayoff g i α P := by
  simp only [hybridPotential_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single i (fun i' _ hne ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hybridExpectedPayoff_update_of_ne g α P hne α' p', sub_self]

/-- Continuity of the potential function $(\alpha, \mathbf{P}) \mapsto \Psi(\alpha, \mathbf{P})$
on non-negative rate and weight profiles when every user's utility function $g_i$ is continuous on
$[0, \infty)$. -/
theorem continuousOn_hybridPotential [Fintype ι] [Fintype κ] {g : ι → ℝ → ℝ}
    (hg : ∀ i, ContinuousOn (g i) (Set.Ici 0)) :
    ContinuousOn (fun q : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridPotential g q.1 q.2)
      {q | (∀ k, 0 ≤ q.1 k) ∧ ∀ k j, 0 ≤ q.2 k j} :=
  continuousOn_sum fun i _ ↦ continuousOn_hybridExpectedPayoff (hg i)

/-- Continuity of the potential function $(\alpha, \mathbf{P}) \mapsto \Psi(\alpha, \mathbf{P})$
on `hybridFeasibleSet C` when every user's utility function $g_i$ is continuous on
$[0, \infty)$. -/
theorem continuousOn_hybridPotential_hybridFeasibleSet [Fintype ι] [Fintype κ]
    (C : κ → Finset ι → ℝ) {g : ι → ℝ → ℝ}
    (hg : ∀ i, ContinuousOn (g i) (Set.Ici 0)) :
    ContinuousOn (fun q : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridPotential g q.1 q.2)
      (hybridFeasibleSet C) :=
  continuousOn_sum fun i _ ↦ continuousOn_hybridExpectedPayoff_hybridFeasibleSet C (hg i)

/-- Constrained pure-strategy Nash equilibrium of the hybrid rate control and channel selection game
$\overline{\Xi}$ on a joint feasible set
$F \subseteq (\iota \to \mathbb{R}) \times (\iota \to \kappa \to \mathbb{R})$. -/
@[expose] def IsHybridConstrainedNash [Fintype κ] [DecidableEq ι]
    (F : Set ((ι → ℝ) × (ι → κ → ℝ))) (g : ι → ℝ → ℝ) (q : (ι → ℝ) × (ι → κ → ℝ)) : Prop :=
  q ∈ F ∧ ∀ i : ι, ∀ (α' : ℝ) (p' : κ → ℝ),
    (Function.update q.1 i α', Function.update q.2 i p') ∈ F →
    hybridExpectedPayoff g i (Function.update q.1 i α') (Function.update q.2 i p') ≤
      hybridExpectedPayoff g i q.1 q.2
theorem isHybridConstrainedNash_def [Fintype κ] [DecidableEq ι]
    (F : Set ((ι → ℝ) × (ι → κ → ℝ))) (g : ι → ℝ → ℝ) (q : (ι → ℝ) × (ι → κ → ℝ)) :
    IsHybridConstrainedNash F g q =
      (q ∈ F ∧ ∀ i : ι, ∀ (α' : ℝ) (p' : κ → ℝ),
        (Function.update q.1 i α', Function.update q.2 i p') ∈ F →
        hybridExpectedPayoff g i (Function.update q.1 i α') (Function.update q.2 i p') ≤
          hybridExpectedPayoff g i q.1 q.2) := by rfl
@[simp, grind =] theorem isHybridConstrainedNash_iff [Fintype κ] [DecidableEq ι]
    {F : Set ((ι → ℝ) × (ι → κ → ℝ))} {g : ι → ℝ → ℝ} {q : (ι → ℝ) × (ι → κ → ℝ)} :
    IsHybridConstrainedNash F g q ↔
      q ∈ F ∧ ∀ i : ι, ∀ (α' : ℝ) (p' : κ → ℝ),
        (Function.update q.1 i α', Function.update q.2 i p') ∈ F →
        hybridExpectedPayoff g i (Function.update q.1 i α') (Function.update q.2 i p') ≤
          hybridExpectedPayoff g i q.1 q.2 := by exact Iff.rfl

/-- Every global maximizer of the Centralized Optimization Problem $\max_{q \in F} \Psi(q)$ on a
joint feasible set $F$ is a constrained Nash equilibrium of the hybrid game $\overline{\Xi}$. -/
theorem isHybridConstrainedNash_of_isMaxOn_hybridPotential [Fintype ι] [Fintype κ] [DecidableEq ι]
    {F : Set ((ι → ℝ) × (ι → κ → ℝ))} {g : ι → ℝ → ℝ} {q : (ι → ℝ) × (ι → κ → ℝ)} (hqF : q ∈ F)
    (hmax : IsMaxOn (fun x : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridPotential g x.1 x.2) F q) :
    IsHybridConstrainedNash F g q := by
  refine ⟨hqF, fun i α' p' hmem ↦ ?_⟩
  have hle : hybridPotential g (Function.update q.1 i α') (Function.update q.2 i p') ≤
      hybridPotential g q.1 q.2 := hmax hmem
  linarith [hybridPotential_update_sub g q.1 q.2 i α' p']

/-- **Existence of constrained Nash equilibrium in the hybrid rate control game**: for any nonempty
compact joint feasible set
$F \subseteq (\iota \to \mathbb{R}) \times (\iota \to \kappa \to \mathbb{R})$ of non-negative rate
and weight profiles and utilities $g_i$ continuous on $[0, \infty)$, the Centralized Optimization
Problem $\max_{q \in F} \Psi(q)$ attains a global maximum on $F$, which is a constrained Nash
equilibrium of the hybrid game $\overline{\Xi}$. -/
theorem prop_hybridGame_exists_nash [Fintype ι] [Fintype κ] [DecidableEq ι]
    {F : Set ((ι → ℝ) × (ι → κ → ℝ))} {g : ι → ℝ → ℝ}
    (hne : F.Nonempty) (hcomp : IsCompact F)
    (hF_nonneg : ∀ q ∈ F, (∀ i, 0 ≤ q.1 i) ∧ ∀ i j, 0 ≤ q.2 i j)
    (hg : ∀ i, ContinuousOn (g i) (Set.Ici 0)) :
    ∃ q ∈ F,
      IsMaxOn (fun x : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridPotential g x.1 x.2) F q ∧
      IsHybridConstrainedNash F g q := by
  have hcontOn : ContinuousOn (fun q : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridPotential g q.1 q.2) F :=
    (continuousOn_hybridPotential hg).mono fun q hq ↦ by rw [Set.mem_ofPred]; exact hF_nonneg q hq
  obtain ⟨q, hqF, hqMax⟩ := hcomp.exists_isMaxOn hne hcontOn
  exact ⟨q, hqF, hqMax, isHybridConstrainedNash_of_isMaxOn_hybridPotential hqF hqMax⟩

/-- **Existence of constrained Nash equilibrium in the AWGN hybrid rate control game**: when
$\sigma_0^2 > 0$, transmit powers $P_{ij}$ and channel gains $h_{ij}$ are non-negative, the finite
receiver set $\kappa$ is nonempty, and individual utilities $g_i$ are continuous on $[0, \infty)$,
the Centralized Optimization Problem $\max_{q \in \mathcal{F}} \Psi(q)$ attains a global maximum on
the joint feasible set $\mathcal{F} = \mathrm{hybridFeasibleSet}(C)$, which is a constrained Nash
equilibrium of the hybrid game $\overline{\Xi}$. -/
theorem prop_hybridGame_exists_nash_hybridFeasibleSet
    [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι]
    {P_pow h_gain : ι → κ → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i j, 0 ≤ P_pow i j) (hh : ∀ i j, 0 ≤ h_gain i j)
    (hg : ∀ i, ContinuousOn (g i) (Set.Ici 0)) :
    ∃ q ∈ hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq),
      IsMaxOn (fun x : (ι → ℝ) × (ι → κ → ℝ) ↦ hybridPotential g x.1 x.2)
        (hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq)) q ∧
      IsHybridConstrainedNash
        (hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq)) g q := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  exact prop_hybridGame_exists_nash
    (nonempty_hybridFeasibleSet fun j _ _ ↦
      hybridSubsetCapacity_nonneg hσ (fun i _ ↦ hP i j) (fun i _ ↦ hh i j))
    (isCompact_hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq))
    (fun q hq ↦ ⟨(hq.2 j₀).1, fun i j ↦ (hq.1 i).1 j⟩) hg

/-- **Existence of channel-selection equilibrium on the coupled feasible slice**: for predetermined
rates $\alpha : \iota \to \mathbb{R}$ whose coupled channel-selection slice
$\{\mathbf{P} \mid (\alpha, \mathbf{P}) \in \mathcal{F}\}$ is nonempty and utilities $g_i$
continuous on $[0, \infty)$, the potential $\mathbf{P}' \mapsto \Psi(\alpha, \mathbf{P}')$ attains
a global maximum on $\{\mathbf{P} \mid (\alpha, \mathbf{P}) \in \mathcal{F}\}$, which is a
constrained channel-selection Nash equilibrium under the coupled receiver capacity constraints. -/
theorem prop_predeterminedRates_coupledSlice_exists_nash
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {C : κ → Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hne : {P : ι → κ → ℝ | (α, P) ∈ hybridFeasibleSet C}.Nonempty)
    (hg : ∀ i, ContinuousOn (g i) (Set.Ici 0)) :
    ∃ P : ι → κ → ℝ,
      (α, P) ∈ hybridFeasibleSet C ∧
      IsMaxOn (hybridPotential g α) {P' : ι → κ → ℝ | (α, P') ∈ hybridFeasibleSet C} P ∧
      ∀ i : ι, ∀ p' : κ → ℝ, (α, Function.update P i p') ∈ hybridFeasibleSet C →
        hybridExpectedPayoff g i α (Function.update P i p') ≤
          hybridExpectedPayoff g i α P := by
  let S : Set (ι → κ → ℝ) := {P' | (α, P') ∈ hybridFeasibleSet C}
  have hS_comp : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_channelSimplexProfileSet (ι := ι) (κ := κ))
      ((isClosed_hybridFeasibleSet C).preimage (continuous_const.prodMk continuous_id))
      fun _ hP ↦ hP.1
  have hΨ_cont : ContinuousOn (hybridPotential g α) S :=
    (continuousOn_hybridPotential_hybridFeasibleSet C hg).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hP ↦ hP
  obtain ⟨P, hPS, hPMax⟩ := hS_comp.exists_isMaxOn hne hΨ_cont
  refine ⟨P, hPS, hPMax, fun i p' hupd ↦ ?_⟩
  have hsub := hybridPotential_update_sub g α P i (α i) p'
  rw [Function.update_eq_self] at hsub
  linarith [isMaxOn_iff.mp hPMax (Function.update P i p') hupd]

/-- Maximum feasible effective rate
$\min_{\Omega \ni i} (C_{j,\Omega} - \sum_{k \in \Omega \setminus \{i\}} \alpha_k p_{kj})$
available to user $i$ at receiver $j$ given opponents' rates and channel selection probabilities. -/
noncomputable def hybridMaxFeasibleRate [Fintype ι] [DecidableEq ι]
    (C : κ → Finset ι → ℝ) (i : ι) (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ) : ℝ :=
  (Finset.univ.filter (fun Ω : Finset ι ↦ i ∈ Ω)).inf'
    ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩⟩
    (fun Ω ↦ C j Ω - ∑ k ∈ Ω.erase i, α k * P k j)
theorem hybridMaxFeasibleRate_def [Fintype ι] [DecidableEq ι]
    (C : κ → Finset ι → ℝ) (i : ι) (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ) :
    hybridMaxFeasibleRate C i j α P = (Finset.univ.filter (fun Ω : Finset ι ↦ i ∈ Ω)).inf'
      ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩⟩
      (fun Ω ↦ C j Ω - ∑ k ∈ Ω.erase i, α k * P k j) := by rfl
@[grind =] theorem hybridMaxFeasibleRate_apply [Fintype ι] [DecidableEq ι]
    (C : κ → Finset ι → ℝ) (i : ι) (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ) :
    hybridMaxFeasibleRate C i j α P = (Finset.univ.filter (fun Ω : Finset ι ↦ i ∈ Ω)).inf'
      ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩⟩
      (fun Ω ↦ C j Ω - ∑ k ∈ Ω.erase i, α k * P k j) := by rfl

/-- For every subset $\Omega$ containing user $i$, `hybridMaxFeasibleRate C i j α P` is
bounded above by the residual capacity $C_{j,\Omega} - \sum_{k \in \Omega \setminus \{i\}}
\alpha_k p_{kj}$. -/
theorem hybridMaxFeasibleRate_le [Fintype ι] [DecidableEq ι]
    (C : κ → Finset ι → ℝ) {i : ι} (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ)
    {Ω : Finset ι} (hi : i ∈ Ω) :
    hybridMaxFeasibleRate C i j α P ≤ C j Ω - ∑ k ∈ Ω.erase i, α k * P k j :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ Ω, hi⟩)

/-- A real number $r$ is at most `hybridMaxFeasibleRate C i j α P` if and only if $r \le
C_{j,\Omega} - \sum_{k \in \Omega \setminus \{i\}} \alpha_k p_{kj}$ for every $\Omega \ni i$. -/
theorem le_hybridMaxFeasibleRate_iff [Fintype ι] [DecidableEq ι]
    {C : κ → Finset ι → ℝ} {i : ι} {j : κ} {α : ι → ℝ} {P : ι → κ → ℝ} {r : ℝ} :
    r ≤ hybridMaxFeasibleRate C i j α P ↔
      ∀ Ω : Finset ι, i ∈ Ω → r ≤ C j Ω - ∑ k ∈ Ω.erase i, α k * P k j :=
  ⟨fun h _ hi ↦ h.trans (hybridMaxFeasibleRate_le C j α P hi),
    fun h ↦ Finset.le_inf' _ _ fun Ω hΩ ↦ h Ω (Finset.mem_filter.mp hΩ).2⟩

/-- `hybridMaxFeasibleRate C i j α P` is invariant under unilateral updates by user $i$. -/
@[simp] theorem hybridMaxFeasibleRate_update_self [Fintype ι] [DecidableEq ι]
    (C : κ → Finset ι → ℝ) (i : ι) (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ) (α' : ℝ) (p' : κ → ℝ) :
    hybridMaxFeasibleRate C i j (Function.update α i α') (Function.update P i p') =
      hybridMaxFeasibleRate C i j α P := by
  simp only [hybridMaxFeasibleRate_def]; refine Finset.inf'_congr _ rfl fun Ω _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
    Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Best-response effective rate expression $\beta^*_{ij} = \max(r_{ij,\mathcal{N}},
\min_{\Omega \ni i} (C_{j,\Omega} - \sum_{k \in \Omega \setminus \{i\}} \alpha_k p_{kj}))$. -/
noncomputable def hybridBestResponseRate [Fintype ι] [DecidableEq ι]
    (P_pow h_gain : ι → κ → ℝ) (σ₀sq : ℝ) (i : ι) (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ) : ℝ :=
  max (hybridMinGuaranteedRate P_pow h_gain σ₀sq i j Finset.univ)
    (hybridMaxFeasibleRate (hybridSubsetCapacity P_pow h_gain σ₀sq) i j α P)
theorem hybridBestResponseRate_def [Fintype ι] [DecidableEq ι]
    (P_pow h_gain : ι → κ → ℝ) (σ₀sq : ℝ) (i : ι) (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ) :
    hybridBestResponseRate P_pow h_gain σ₀sq i j α P =
      max (hybridMinGuaranteedRate P_pow h_gain σ₀sq i j Finset.univ)
        (hybridMaxFeasibleRate (hybridSubsetCapacity P_pow h_gain σ₀sq) i j α P) := by rfl
@[grind =] theorem hybridBestResponseRate_apply [Fintype ι] [DecidableEq ι]
    (P_pow h_gain : ι → κ → ℝ) (σ₀sq : ℝ) (i : ι) (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ) :
    hybridBestResponseRate P_pow h_gain σ₀sq i j α P =
      max (hybridMinGuaranteedRate P_pow h_gain σ₀sq i j Finset.univ)
        (hybridMaxFeasibleRate (hybridSubsetCapacity P_pow h_gain σ₀sq) i j α P) := by rfl

/-- `hybridBestResponseRate` is invariant under unilateral updates by user $i$. -/
@[simp] theorem hybridBestResponseRate_update_self [Fintype ι] [DecidableEq ι]
    (P_pow h_gain : ι → κ → ℝ) (σ₀sq : ℝ) (i : ι) (j : κ) (α : ι → ℝ) (P : ι → κ → ℝ)
    (α' : ℝ) (p' : κ → ℝ) :
    hybridBestResponseRate P_pow h_gain σ₀sq i j (Function.update α i α') (Function.update P i p') =
      hybridBestResponseRate P_pow h_gain σ₀sq i j α P := by simp [hybridBestResponseRate_def]

/-- **Residual capacity bounds for feasible effective rates**: for any profile
$(\alpha, \mathbf{P}) \in \mathcal{C}(j)$, user $i$'s effective rate $\alpha_i p_{ij}$ satisfies
$0 \le \alpha_i p_{ij} \le C_{j,\Omega} - \sum_{k \in \Omega \setminus \{i\}} \alpha_k p_{kj}$ for
every $\Omega \ni i$, hence $\alpha_i p_{ij} \le \mathrm{hybridMaxFeasibleRate}\,C\,i\,j\,\alpha\,
\mathbf{P}$. -/
theorem prop_hybrid_bestResponse_ineq [Fintype ι] [DecidableEq ι]
    {C : κ → Finset ι → ℝ} {j : κ} {α : ι → ℝ} {P : ι → κ → ℝ}
    (hmem : (α, P) ∈ receiverCapacityRegion C j) (i : ι) :
    0 ≤ α i * P i j ∧
      (∀ Ω : Finset ι, i ∈ Ω → α i * P i j ≤ C j Ω - ∑ k ∈ Ω.erase i, α k * P k j) ∧
      α i * P i j ≤ hybridMaxFeasibleRate C i j α P := by
  have hΩ : ∀ Ω : Finset ι, i ∈ Ω → α i * P i j ≤ C j Ω - ∑ k ∈ Ω.erase i, α k * P k j := by
    intro Ω hi; have hsum := hmem.2.2 Ω ⟨i, hi⟩
    rw [← Finset.add_sum_erase Ω (fun k ↦ α k * P k j) hi] at hsum; linarith
  exact ⟨mul_nonneg (hmem.1 i) (hmem.2.1 i).1, hΩ, le_hybridMaxFeasibleRate_iff.mpr hΩ⟩

/-- Residual-capacity characterization of user $i$'s coupled action set
`hybridCoupledActionSet C i α P` when opponents' profile `(Function.update α i 0, P)` is
feasible. -/
theorem mem_hybridCoupledActionSet_iff_le_hybridMaxFeasibleRate
    [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι]
    {C : κ → Finset ι → ℝ} {i : ι} {α : ι → ℝ} {P : ι → κ → ℝ}
    (hopp : (Function.update α i 0, P) ∈ hybridFeasibleSet C) {α_i : ℝ} {p : κ → ℝ} :
    (α_i, p) ∈ hybridCoupledActionSet C i α P ↔
      0 ≤ α_i ∧ (∀ j, 0 ≤ p j) ∧ ∑ j : κ, p j = 1 ∧
        ∀ j : κ, α_i * p j ≤ hybridMaxFeasibleRate C i j α P := by
  rw [mem_hybridCoupledActionSet_iff, mem_hybridFeasibleSet_iff]
  refine ⟨fun ⟨hP_mem, hcap⟩ ↦ ?_, fun ⟨hα_nn, hp_nn, hp_sum, hle⟩ ↦ ?_⟩
  · obtain ⟨j₀⟩ := ‹Nonempty κ›
    have hp_mem := hP_mem i; simp only [Function.update_self] at hp_mem
    exact ⟨by simpa using (hcap j₀).1 i, hp_mem.1, hp_mem.2,
      fun j ↦ by simpa using (prop_hybrid_bestResponse_ineq (hcap j) i).2.2⟩
  · have hP_upd : Function.update P i p ∈ channelSimplexProfileSet := by
      rw [mem_channelSimplexProfileSet_iff]; intro m
      by_cases hmi : m = i
      · subst hmi; simp [hp_nn, hp_sum]
      · simpa [Function.update_of_ne hmi] using hopp.1 m
    refine ⟨hP_upd, fun j ↦ ⟨fun m ↦ ?_,
      fun m ↦ mem_Icc_of_mem_channelSimplexProfileSet hP_upd m j, fun Ω hΩ ↦ ?_⟩⟩
    · by_cases hmi : m = i
      · subst hmi; simpa using hα_nn
      · simpa [Function.update_of_ne hmi] using (hopp.2 j).1 m
    · by_cases hi : i ∈ Ω
      · rw [← Finset.add_sum_erase Ω
          (fun m ↦ Function.update α i α_i m * Function.update P i p m j) hi]
        have herase : ∑ m ∈ Ω.erase i, Function.update α i α_i m * Function.update P i p m j =
            ∑ m ∈ Ω.erase i, α m * P m j := Finset.sum_congr rfl fun m hm ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hm),
            Function.update_of_ne (Finset.ne_of_mem_erase hm)]
        simp only [Function.update_self, herase]
        linarith [le_hybridMaxFeasibleRate_iff.mp (hle j) Ω hi]
      · have hsum_eq : ∑ m ∈ Ω, Function.update α i α_i m * Function.update P i p m j =
            ∑ m ∈ Ω, Function.update α i 0 m * P m j := Finset.sum_congr rfl fun m hm ↦ by
          have hne : m ≠ i := by rintro rfl; exact hi hm
          rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
        rw [hsum_eq]; exact (hopp.2 j).2.2 Ω hΩ

/-- Whenever opponents' effective rates satisfy the receiver capacity constraints on all subsets not
containing $i$, $r_{ij,\mathcal{N}} \le \mathrm{hybridMaxFeasibleRate}$. -/
theorem hybridMinGuaranteedRate_le_hybridMaxFeasibleRate [Fintype ι] [DecidableEq ι]
    {P_pow h_gain : ι → κ → ℝ} {σ₀sq : ℝ} {i : ι} {j : κ} {α : ι → ℝ} {P : ι → κ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P_pow k j) (hh : ∀ k, 0 ≤ h_gain k j)
    (hopp : ∀ Ω' : Finset ι, i ∉ Ω' → Ω'.Nonempty →
      ∑ k ∈ Ω', α k * P k j ≤ hybridSubsetCapacity P_pow h_gain σ₀sq j Ω') :
    hybridMinGuaranteedRate P_pow h_gain σ₀sq i j Finset.univ ≤
      hybridMaxFeasibleRate (hybridSubsetCapacity P_pow h_gain σ₀sq) i j α P := by
  rw [le_hybridMaxFeasibleRate_iff]; intro Ω hi
  have herase_le : ∑ k ∈ Ω.erase i, α k * P k j ≤
      hybridSubsetCapacity P_pow h_gain σ₀sq j (Ω.erase i) := by
    rcases (Ω.erase i).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · exact hopp (Ω.erase i) (Finset.notMem_erase i Ω) hne
  linarith [hybridSubsetCapacity_eq_add_hybridMinGuaranteedRate hi hσ hP hh (Ω := Ω),
    hybridMinGuaranteedRate_anti (Finset.subset_univ Ω) hσ hP hh (i := i)]

/-- **Best-response effective rate characterization**: when $0 < \sigma_0^2$,
$P_{kj}, h_{kj} \ge 0$, opponents' effective rates are feasible at receiver $j$, and $g_i$ is
non-decreasing on $[0, \infty)$, `hybridBestResponseRate` equals `hybridMaxFeasibleRate` and
maximizes $g_i(\beta_{ij})$ on $[0, \mathrm{hybridMaxFeasibleRate}]$. -/
theorem prop_hybrid_bestResponse_rate [Fintype ι] [DecidableEq ι]
    {P_pow h_gain : ι → κ → ℝ} {σ₀sq : ℝ} {i : ι} {j : κ} {α : ι → ℝ} {P : ι → κ → ℝ} {g_i : ℝ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P_pow k j) (hh : ∀ k, 0 ≤ h_gain k j)
    (hopp : (Function.update α i 0, P) ∈
      receiverCapacityRegion (hybridSubsetCapacity P_pow h_gain σ₀sq) j)
    (hmono : MonotoneOn g_i (Set.Ici 0)) :
    hybridBestResponseRate P_pow h_gain σ₀sq i j α P =
      hybridMaxFeasibleRate (hybridSubsetCapacity P_pow h_gain σ₀sq) i j α P ∧
    0 ≤ hybridBestResponseRate P_pow h_gain σ₀sq i j α P ∧
    ∀ β_ij ∈ Set.Icc 0 (hybridMaxFeasibleRate (hybridSubsetCapacity P_pow h_gain σ₀sq) i j α P),
      g_i β_ij ≤ g_i (hybridBestResponseRate P_pow h_gain σ₀sq i j α P) := by
  have hopp' : ∀ Ω' : Finset ι, i ∉ Ω' → Ω'.Nonempty →
      ∑ k ∈ Ω', α k * P k j ≤ hybridSubsetCapacity P_pow h_gain σ₀sq j Ω' := fun Ω' hi' hne ↦ by
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [← Function.update_of_ne (show k ≠ i by rintro rfl; exact hi' hk) 0 α]]
    exact hopp.2.2 Ω' hne
  have hle := hybridMinGuaranteedRate_le_hybridMaxFeasibleRate hσ hP hh hopp'
  have heq : hybridBestResponseRate P_pow h_gain σ₀sq i j α P =
      hybridMaxFeasibleRate (hybridSubsetCapacity P_pow h_gain σ₀sq) i j α P := max_eq_right hle
  refine ⟨heq, heq ▸ (hybridMinGuaranteedRate_nonneg hσ hP hh).trans hle, fun β_ij hβ ↦ ?_⟩
  rw [heq]; exact hmono hβ.1 (hβ.1.trans hβ.2) hβ.2

/-- **Feasibility and payoff of pure receiver concentration**: concentrating user $i$'s channel
selection on any receiver $k \in \kappa$ at residual-capacity rate $\beta^*_{ik}$ belongs to
`hybridCoupledActionSet` and achieves expected payoff $g_i(\beta^*_{ik})$. -/
theorem prop_hybrid_pureReceiver_feasible
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P_pow h_gain : ι → κ → ℝ} {σ₀sq : ℝ} {i : ι} {α : ι → ℝ} {P : ι → κ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ m j, 0 ≤ P_pow m j) (hh : ∀ m j, 0 ≤ h_gain m j)
    (hopp : (Function.update α i 0, P) ∈ hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq))
    (g : ι → ℝ → ℝ) (k : κ) :
    (hybridBestResponseRate P_pow h_gain σ₀sq i k α P, fun j ↦ if j = k then 1 else 0) ∈
      hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) i α P ∧
    hybridExpectedPayoff g i
      (Function.update α i (hybridBestResponseRate P_pow h_gain σ₀sq i k α P))
      (Function.update P i (fun j ↦ if j = k then 1 else 0)) =
        g i (hybridBestResponseRate P_pow h_gain σ₀sq i k α P) := by
  let _ : Nonempty κ := ⟨k⟩
  have hbr := fun j : κ ↦ prop_hybrid_bestResponse_rate hσ (fun m ↦ hP m j)
    (fun m ↦ hh m j) (hopp.2 j) monotoneOn_id
  refine ⟨(mem_hybridCoupledActionSet_iff_le_hybridMaxFeasibleRate hopp).mpr ?_,
    by simp [hybridExpectedPayoff_def]⟩
  refine ⟨(hbr k).2.1, fun j ↦ by split_ifs <;> norm_num, by simp, fun j ↦ ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp [(hbr j).1]
  · simp only [hjk, ↓reduceIte, mul_zero]; exact (hbr j).1 ▸ (hbr j).2.1

/-- Optimal receiver set $K^*_i = \arg\max_{j \in \kappa} g_{ij}(\beta_{ij})$ for user $i$. -/
noncomputable def optimalReceiverSet [Fintype κ] (g : ι → κ → ℝ → ℝ) (β : ι → κ → ℝ) (i : ι) :
    Finset κ := Finset.univ.filter (fun j : κ ↦ ∀ j' : κ, g i j' (β i j') ≤ g i j (β i j))
theorem optimalReceiverSet_def [Fintype κ] (g : ι → κ → ℝ → ℝ) (β : ι → κ → ℝ) (i : ι) :
    optimalReceiverSet g β i =
      Finset.univ.filter (fun j : κ ↦ ∀ j' : κ, g i j' (β i j') ≤ g i j (β i j)) := by rfl
@[simp, grind =] theorem mem_optimalReceiverSet_iff [Fintype κ] {g : ι → κ → ℝ → ℝ}
    {β : ι → κ → ℝ} {i : ι} {j : κ} :
    j ∈ optimalReceiverSet g β i ↔ ∀ j' : κ, g i j' (β i j') ≤ g i j (β i j) := by
  simp [optimalReceiverSet_def]

/-- The optimal receiver set $K^*_i$ is nonempty for any finite nonempty receiver set $\kappa$. -/
theorem optimalReceiverSet_nonempty [Fintype κ] [Nonempty κ] (g : ι → κ → ℝ → ℝ)
    (β : ι → κ → ℝ) (i : ι) : (optimalReceiverSet g β i).Nonempty := by
  obtain ⟨kStar, _, hkStar⟩ :=
    Finset.exists_max_image Finset.univ (fun j : κ ↦ g i j (β i j)) Finset.univ_nonempty
  exact ⟨kStar, mem_optimalReceiverSet_iff.mpr fun j' ↦ hkStar j' (Finset.mem_univ j')⟩

/-- Hybrid optimal receiver set $K^*_i = \arg\max_{j \in \kappa} g_i(\beta^*_{ij})$ for user $i$
evaluated at `hybridBestResponseRate`. -/
noncomputable def hybridOptimalReceiverSet [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P_pow h_gain : ι → κ → ℝ) (σ₀sq : ℝ) (g : ι → ℝ → ℝ)
    (i : ι) (α : ι → ℝ) (P : ι → κ → ℝ) : Finset κ :=
  optimalReceiverSet (fun i' _ x ↦ g i' x)
    (fun i' j ↦ hybridBestResponseRate P_pow h_gain σ₀sq i' j α P) i
theorem hybridOptimalReceiverSet_def [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P_pow h_gain : ι → κ → ℝ) (σ₀sq : ℝ) (g : ι → ℝ → ℝ) (i : ι) (α : ι → ℝ) (P : ι → κ → ℝ) :
    hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P = optimalReceiverSet (fun i' _ x ↦ g i' x)
      (fun i' j ↦ hybridBestResponseRate P_pow h_gain σ₀sq i' j α P) i := by rfl
@[simp, grind =] theorem mem_hybridOptimalReceiverSet_iff [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P_pow h_gain : ι → κ → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    {i : ι} {α : ι → ℝ} {P : ι → κ → ℝ} {j : κ} :
    j ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P ↔
      ∀ j' : κ, g i (hybridBestResponseRate P_pow h_gain σ₀sq i j' α P) ≤
        g i (hybridBestResponseRate P_pow h_gain σ₀sq i j α P) := by
  simp [hybridOptimalReceiverSet_def]

/-- Nonemptiness of `hybridOptimalReceiverSet` for any finite nonempty receiver set $\kappa$. -/
theorem hybridOptimalReceiverSet_nonempty [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι]
    (P_pow h_gain : ι → κ → ℝ) (σ₀sq : ℝ) (g : ι → ℝ → ℝ) (i : ι) (α : ι → ℝ) (P : ι → κ → ℝ) :
    (hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P).Nonempty :=
  optimalReceiverSet_nonempty _ _ i

/-- For any non-decreasing utility $g_i$ on $[0, \infty)$ and any feasible coupled action
$(\alpha'_i, \mathbf{p}'_i) \in \mathrm{hybridCoupledActionSet}$, user $i$'s expected payoff is at
most $g_i(\beta^*_{ik^*})$ for any optimal receiver $k^* \in K^*_i$. -/
theorem hybridExpectedPayoff_le_of_mem_hybridCoupledActionSet
    [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι]
    {P_pow h_gain : ι → κ → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ} {i : ι} {α : ι → ℝ} {P : ι → κ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ m j, 0 ≤ P_pow m j) (hh : ∀ m j, 0 ≤ h_gain m j)
    (hopp : (Function.update α i 0, P) ∈ hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq))
    (hmono : MonotoneOn (g i) (Set.Ici 0))
    {kStar : κ} (hkStar : kStar ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P)
    {ap' : ℝ × (κ → ℝ)}
    (hap' : ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) i α P) :
    hybridExpectedPayoff g i (Function.update α i ap'.1) (Function.update P i ap'.2) ≤
      g i (hybridBestResponseRate P_pow h_gain σ₀sq i kStar α P) := by
  obtain ⟨hα'_nn, hp'_nn, hp'_sum, hle_max⟩ :=
    (mem_hybridCoupledActionSet_iff_le_hybridMaxFeasibleRate hopp).mp hap'
  rw [mem_hybridOptimalReceiverSet_iff] at hkStar
  simp only [hybridExpectedPayoff_def, Function.update_self]
  calc
    ∑ j : κ, ap'.2 j * g i (ap'.1 * ap'.2 j) ≤
        ∑ j : κ, ap'.2 j * g i (hybridBestResponseRate P_pow h_gain σ₀sq i kStar α P) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (((prop_hybrid_bestResponse_rate hσ (fun m ↦ hP m j) (fun m ↦ hh m j)
          (hopp.2 j) hmono).2.2 _ ⟨mul_nonneg hα'_nn (hp'_nn j), hle_max j⟩).trans (hkStar j))
        (hp'_nn j)
    _ = g i (hybridBestResponseRate P_pow h_gain σ₀sq i kStar α P) := by
      rw [← Finset.sum_mul, hp'_sum, one_mul]

/-- **IOP best-response characterization across multiple optimal receivers**: when opponents'
profile is feasible and $g_i$ is strictly increasing on $[0, \infty)$, a feasible coupled action
$(\alpha_i, \mathbf{p}) \in \mathrm{hybridCoupledActionSet}$ maximizes `hybridExpectedPayoff` over
`hybridCoupledActionSet` iff $\mathbf{p}$ vanishes outside
$K^*_i = \mathrm{hybridOptimalReceiverSet}$ and every active receiver $j \in K^*_i$ with $p_j > 0$
satisfies $\alpha_i p_j = \beta^*_{ij}$. Hence $\alpha_i = \sum_{j \in S} \beta^*_{ij}$ on
$S = \mathrm{supp}(\mathbf{p})$ (and $\alpha_i = \sum_{j \in K^*_i} \beta^*_{ij}$ whenever
$p_j > 0$ for all $j \in K^*_i$). -/
theorem prop_optimalReceiver_multi
    [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι]
    {P_pow h_gain : ι → κ → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ} {i : ι} {α : ι → ℝ} {P : ι → κ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ m j, 0 ≤ P_pow m j) (hh : ∀ m j, 0 ≤ h_gain m j)
    (hopp : (Function.update α i 0, P) ∈ hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq))
    (hg : StrictMonoOn (g i) (Set.Ici 0)) {α_i : ℝ} {p : κ → ℝ}
    (hfeas : (α_i, p) ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) i α P) :
    ((∀ ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) i α P,
        hybridExpectedPayoff g i (Function.update α i ap'.1) (Function.update P i ap'.2) ≤
          hybridExpectedPayoff g i (Function.update α i α_i) (Function.update P i p)) ↔
      (∀ j ∉ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P, p j = 0) ∧
        ∀ j ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P,
          0 < p j → α_i * p j = hybridBestResponseRate P_pow h_gain σ₀sq i j α P) ∧
    ((∀ ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) i α P,
        hybridExpectedPayoff g i (Function.update α i ap'.1) (Function.update P i ap'.2) ≤
          hybridExpectedPayoff g i (Function.update α i α_i) (Function.update P i p)) →
      (∀ S ⊆ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P,
        (∀ j ∉ S, p j = 0) → (∀ j ∈ S, 0 < p j) →
          α_i = ∑ j ∈ S, hybridBestResponseRate P_pow h_gain σ₀sq i j α P) ∧
      ((∀ j ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P, 0 < p j) →
        α_i = ∑ j ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P,
          hybridBestResponseRate P_pow h_gain σ₀sq i j α P)) := by
  classical
  obtain ⟨kStar, hkStar⟩ := hybridOptimalReceiverSet_nonempty P_pow h_gain σ₀sq g i α P
  obtain ⟨hα_nn, hp_nn, hp_sum, hle_max⟩ :=
    (mem_hybridCoupledActionSet_iff_le_hybridMaxFeasibleRate hopp).mp hfeas
  have hbr := fun j : κ ↦ prop_hybrid_bestResponse_rate hσ (fun m ↦ hP m j)
    (fun m ↦ hh m j) (hopp.2 j) hg.monotoneOn
  have hkStar_opt := mem_hybridOptimalReceiverSet_iff.mp hkStar
  set M : ℝ := g i (hybridBestResponseRate P_pow h_gain σ₀sq i kStar α P)
  have hterm_le : ∀ j : κ, g i (α_i * p j) ≤ M := fun j ↦
    ((hbr j).2.2 (α_i * p j) ⟨mul_nonneg hα_nn (hp_nn j), hle_max j⟩).trans (hkStar_opt j)
  have hdiff : M - hybridExpectedPayoff g i (Function.update α i α_i) (Function.update P i p) =
      ∑ j : κ, p j * (M - g i (α_i * p j)) := by
    simp only [hybridExpectedPayoff_def, Function.update_self, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp_sum, one_mul]
  have hiff :
      (∀ ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) i α P,
        hybridExpectedPayoff g i (Function.update α i ap'.1) (Function.update P i ap'.2) ≤
          hybridExpectedPayoff g i (Function.update α i α_i) (Function.update P i p)) ↔
      (∀ j ∉ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P, p j = 0) ∧
        ∀ j ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P,
          0 < p j → α_i * p j = hybridBestResponseRate P_pow h_gain σ₀sq i j α P := by
    refine ⟨fun hmax ↦ ?_, fun ⟨hsupp, hsat⟩ ap' hap' ↦ ?_⟩
    · have hpure := prop_hybrid_pureReceiver_feasible hσ hP hh hopp g kStar
      have hM_le : M ≤ hybridExpectedPayoff g i (Function.update α i α_i) (Function.update P i p) :=
        by have h := hmax _ hpure.1; rwa [hpure.2] at h
      have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hp_nn j) (sub_nonneg.mpr (hterm_le j))).mp
        (le_antisymm (by linarith) (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hp_nn j) (sub_nonneg.mpr (hterm_le j))))
      have hactive : ∀ j : κ, 0 < p j →
          j ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P ∧
            α_i * p j = hybridBestResponseRate P_pow h_gain σ₀sq i j α P := fun j hj_pos ↦ by
        have hg_eq_M : g i (α_i * p j) = M := by
          linarith [(mul_eq_zero.mp (hzero_each j (Finset.mem_univ j))).resolve_left hj_pos.ne']
        have hbr_eq_M : g i (hybridBestResponseRate P_pow h_gain σ₀sq i j α P) = M :=
          le_antisymm (hkStar_opt j)
            (hg_eq_M ▸ (hbr j).2.2 (α_i * p j) ⟨mul_nonneg hα_nn (hp_nn j), hle_max j⟩)
        exact ⟨mem_hybridOptimalReceiverSet_iff.mpr fun j' ↦ hbr_eq_M.symm ▸ hkStar_opt j',
          hg.injOn (Set.mem_Ici.mpr (mul_nonneg hα_nn (hp_nn j)))
            (Set.mem_Ici.mpr (hbr j).2.1) (hg_eq_M.trans hbr_eq_M.symm)⟩
      exact ⟨fun j hj_not ↦ (eq_or_lt_of_le (hp_nn j)).elim Eq.symm
        fun hpos ↦ absurd (hactive j hpos).1 hj_not, fun j _ hj_pos ↦ (hactive j hj_pos).2⟩
    · have hsum_zero : ∑ j : κ, p j * (M - g i (α_i * p j)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rcases eq_or_lt_of_le (hp_nn j) with h0 | hpos
        · rw [← h0, zero_mul]
        · by_cases hj : j ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P
          · rw [hsat j hj hpos,
              le_antisymm (hkStar_opt j) (mem_hybridOptimalReceiverSet_iff.mp hj _),
              sub_self, mul_zero]
          · exact absurd (hsupp j hj) hpos.ne'
      rw [show hybridExpectedPayoff g i (Function.update α i α_i) (Function.update P i p) = M by
        linarith]
      exact hybridExpectedPayoff_le_of_mem_hybridCoupledActionSet hσ hP hh hopp
        hg.monotoneOn hkStar hap'
  refine ⟨hiff, fun hmax ↦ ?_⟩
  obtain ⟨hsupp, hsat⟩ := hiff.mp hmax
  have hsum_S : ∀ S ⊆ hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P,
      (∀ j ∉ S, p j = 0) → (∀ j ∈ S, 0 < p j) →
        α_i = ∑ j ∈ S, hybridBestResponseRate P_pow h_gain σ₀sq i j α P := by
    intro S hS_sub hS_out hS_pos
    have hp_S : ∑ j ∈ S, p j = 1 :=
      hp_sum ▸ Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hS_out j hj
    rw [← mul_one α_i, ← hp_S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ hsat j (hS_sub hj) (hS_pos j hj)
  exact ⟨hsum_S, fun hfull ↦ hsum_S _ Finset.Subset.rfl hsupp hfull⟩

/-- **Singleton IOP best-response characterization**: when opponents' profile is feasible, $g_i$ is
strictly increasing on $[0, \infty)$, and $K^*_i = \{k^*\}$, a feasible coupled action
$(\alpha_i, \mathbf{p}) \in \mathrm{hybridCoupledActionSet}$ maximizes `hybridExpectedPayoff`
over `hybridCoupledActionSet` iff $p_{k^*} = 1$, $p_j = 0$ for $j \ne k^*$, and $\alpha_i =
\beta^*_{ik^*}$ (recovering $\alpha_i = \beta^*_{ik^*} / p_{k^*}$). -/
theorem prop_optimalReceiver_singleton
    [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    {P_pow h_gain : ι → κ → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    {i : ι} {α : ι → ℝ} {P : ι → κ → ℝ} {kStar : κ}
    (hσ : 0 < σ₀sq) (hP : ∀ m j, 0 ≤ P_pow m j) (hh : ∀ m j, 0 ≤ h_gain m j)
    (hopp : (Function.update α i 0, P) ∈ hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq))
    (hg : StrictMonoOn (g i) (Set.Ici 0))
    (hsingle : hybridOptimalReceiverSet P_pow h_gain σ₀sq g i α P = {kStar})
    {α_i : ℝ} {p : κ → ℝ}
    (hfeas : (α_i, p) ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) i α P) :
    ((∀ ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) i α P,
        hybridExpectedPayoff g i (Function.update α i ap'.1) (Function.update P i ap'.2) ≤
          hybridExpectedPayoff g i (Function.update α i α_i) (Function.update P i p)) ↔
      (∀ j : κ, p j = if j = kStar then 1 else 0) ∧
        α_i = hybridBestResponseRate P_pow h_gain σ₀sq i kStar α P) ∧
    (((∀ j : κ, p j = if j = kStar then 1 else 0) ∧
        α_i = hybridBestResponseRate P_pow h_gain σ₀sq i kStar α P) →
      α_i = hybridBestResponseRate P_pow h_gain σ₀sq i kStar α P / p kStar) := by
  have hmulti := (prop_optimalReceiver_multi hσ hP hh hopp hg hfeas).1
  obtain ⟨_, _, hp_sum, _⟩ :=
    (mem_hybridCoupledActionSet_iff_le_hybridMaxFeasibleRate hopp).mp hfeas
  rw [hmulti, hsingle]
  refine ⟨⟨fun ⟨hsupp, hsat⟩ ↦ ?_, fun ⟨hpt, hα_eq⟩ ↦ ?_⟩, fun ⟨hpt, hα_eq⟩ ↦ ?_⟩
  · have hpk : p kStar = 1 := by
      rw [← hp_sum, Finset.sum_eq_single kStar
        (fun j _ hj ↦ hsupp j (Finset.notMem_singleton.mpr hj))
        (fun hk ↦ absurd (Finset.mem_univ kStar) hk)]
    refine ⟨fun j ↦ ?_, by simpa [hpk] using hsat kStar (Finset.mem_singleton_self _) (by linarith)⟩
    by_cases hjk : j = kStar
    · subst hjk; simp [hpk]
    · simp [hjk, hsupp j (Finset.notMem_singleton.mpr hjk)]
  · exact ⟨fun j hj ↦ by simp [hpt j, Finset.notMem_singleton.mp hj],
      fun j hj _ ↦ by rw [Finset.mem_singleton.mp hj]; simp [hpt kStar, hα_eq]⟩
  · simp [hpt kStar, hα_eq]

/-- **AWGN counterexample to arbitrary simplex distributions on $K^*_i$ when $|K^*_i| \ge 2$**:
for $\iota = \mathrm{Fin}\,1$, $\kappa = \mathrm{Fin}\,2$, $P_{\mathrm{pow}} = 1$,
$h_{\mathrm{gain}} = 1$, $\sigma_0^2 = 1$, utility $g_0(x) = x + 1$, $\alpha = 0$, and
$P_{0j} = 1/2$, opponents' profile is feasible and $K^*_0 = \mathrm{Finset.univ}$ has cardinality
$2$ with $\beta^*_{0j} = \log 2$, yet (1) for $p = [1/3, 2/3]^T \in \Delta(K^*_0)$ no feasible
$\alpha_0$ makes $(\alpha_0, p)$ maximize `hybridExpectedPayoff` over `hybridCoupledActionSet`,
and (2) the pure action $(\log 2, [1, 0]^T)$ maximizes `hybridExpectedPayoff` over
`hybridCoupledActionSet` while $\log 2 \ne \sum_{j \in K^*_0} \beta^*_{0j}$. -/
theorem counterexample_optimalReceiver_multi_arbitrary_simplex :
    let P_pow : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let h_gain : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let σ₀sq : ℝ := 1
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x + 1
    let α : Fin 1 → ℝ := 0
    let P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    (Function.update α 0 0, P) ∈ hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq) ∧
      hybridOptimalReceiverSet P_pow h_gain σ₀sq g 0 α P = Finset.univ ∧
      (hybridOptimalReceiverSet P_pow h_gain σ₀sq g 0 α P).card = 2 ∧
      ((∀ j, 0 ≤ p j) ∧ ∑ j : Fin 2, p j = 1) ∧
      ¬ (∃ α_0 : ℝ,
          (α_0, p) ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) 0 α P ∧
          ∀ ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) 0 α P,
            hybridExpectedPayoff g 0 (Function.update α 0 ap'.1) (Function.update P 0 ap'.2) ≤
              hybridExpectedPayoff g 0 (Function.update α 0 α_0) (Function.update P 0 p)) ∧
      ((Real.log 2, ![1, 0]) ∈
          hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) 0 α P ∧
        (∀ ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) 0 α P,
          hybridExpectedPayoff g 0 (Function.update α 0 ap'.1) (Function.update P 0 ap'.2) ≤
            hybridExpectedPayoff g 0
              (Function.update α 0 (Real.log 2)) (Function.update P 0 ![1, 0])) ∧
        Real.log 2 ≠ ∑ j ∈ hybridOptimalReceiverSet P_pow h_gain σ₀sq g 0 α P,
          hybridBestResponseRate P_pow h_gain σ₀sq 0 j α P) := by
  dsimp only
  set P_pow : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1; set h_gain : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  set σ₀sq : ℝ := 1; set g : Fin 1 → ℝ → ℝ := fun _ x ↦ x + 1
  set α : Fin 1 → ℝ := 0; set P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  set p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_mem : P ∈ channelSimplexProfileSet := mem_channelSimplexProfileSet_iff.mpr
    fun _ ↦ ⟨fun _ ↦ by norm_num [P], by norm_num [Fin.sum_univ_two, P]⟩
  have hopp :
      (Function.update α 0 0, P) ∈ hybridFeasibleSet (hybridSubsetCapacity P_pow h_gain σ₀sq) := by
    rw [show Function.update α 0 0 = 0 by ext i; fin_cases i; rfl]
    refine ⟨hP_mem, fun j ↦ ⟨fun _ ↦ le_rfl,
      fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hP_mem i j, fun Ω _ ↦ ?_⟩⟩
    simpa using hybridSubsetCapacity_nonneg (by norm_num : (0 : ℝ) < σ₀sq)
      (fun _ _ ↦ by norm_num [P_pow]) (fun _ _ ↦ by norm_num [h_gain]) (j := j) (Ω := Ω)
  have hbr_eq : ∀ j : Fin 2,
      hybridBestResponseRate P_pow h_gain σ₀sq 0 j α P = Real.log 2 := fun j ↦ by
    rw [(prop_hybrid_bestResponse_rate (by norm_num : (0 : ℝ) < σ₀sq)
      (fun _ ↦ by norm_num [P_pow]) (fun _ ↦ by norm_num [h_gain]) (hopp.2 j) monotoneOn_id).1]
    have hle1 := hybridMaxFeasibleRate_le (hybridSubsetCapacity P_pow h_gain σ₀sq) j α P
      (Finset.mem_singleton_self (0 : Fin 1))
    norm_num [hybridSubsetCapacity_def, P_pow, h_gain, σ₀sq] at hle1
    refine le_antisymm hle1 (le_hybridMaxFeasibleRate_iff.mpr fun Ω h0 ↦ ?_)
    rw [show Ω = {0} by ext x; fin_cases x; simp [h0]]
    norm_num [hybridSubsetCapacity_def, P_pow, h_gain, σ₀sq]
  have hK : hybridOptimalReceiverSet P_pow h_gain σ₀sq g 0 α P = Finset.univ := by
    ext j; simp [mem_hybridOptimalReceiverSet_iff, hbr_eq]
  have hp_prob : (∀ j, 0 ≤ p j) ∧ ∑ j : Fin 2, p j = 1 :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [p], by norm_num [Fin.sum_univ_two, p]⟩
  have hg_strict : StrictMonoOn (g 0) (Set.Ici 0) := fun _ _ _ _ hxy ↦ by dsimp [g]; linarith
  have hno_br : ¬ (∃ α_0 : ℝ,
      (α_0, p) ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) 0 α P ∧
      ∀ ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) 0 α P,
        hybridExpectedPayoff g 0 (Function.update α 0 ap'.1) (Function.update P 0 ap'.2) ≤
          hybridExpectedPayoff g 0 (Function.update α 0 α_0) (Function.update P 0 p)) := by
    rintro ⟨α_0, hfeas_p, hmax_p⟩
    have hsat := ((prop_optimalReceiver_multi (by norm_num : (0 : ℝ) < σ₀sq)
      (fun _ _ ↦ by norm_num [P_pow]) (fun _ _ ↦ by norm_num [h_gain])
      hopp hg_strict hfeas_p).1.mp hmax_p).2
    have h0 := hsat 0 (by simp [hK]) (by norm_num [p])
    have h1 := hsat 1 (by simp [hK]) (by norm_num [p])
    rw [hbr_eq 0] at h0; rw [hbr_eq 1] at h1
    change α_0 * (1 / 3) = Real.log 2 at h0; change α_0 * (2 / 3) = Real.log 2 at h1; linarith
  have hpure_eq : (![1, 0] : Fin 2 → ℝ) = fun j : Fin 2 ↦ if j = 0 then 1 else 0 := by
    ext j; fin_cases j <;> simp
  have hpure := prop_hybrid_pureReceiver_feasible (by norm_num : (0 : ℝ) < σ₀sq)
    (fun _ _ ↦ by norm_num [P_pow]) (fun _ _ ↦ by norm_num [h_gain]) hopp g 0
  rw [hbr_eq 0, ← hpure_eq] at hpure
  have hpure_max :
      ∀ ap' ∈ hybridCoupledActionSet (hybridSubsetCapacity P_pow h_gain σ₀sq) 0 α P,
        hybridExpectedPayoff g 0 (Function.update α 0 ap'.1) (Function.update P 0 ap'.2) ≤
          hybridExpectedPayoff g 0
            (Function.update α 0 (Real.log 2)) (Function.update P 0 ![1, 0]) := by
    refine (prop_optimalReceiver_multi (by norm_num : (0 : ℝ) < σ₀sq)
      (fun _ _ ↦ by norm_num [P_pow]) (fun _ _ ↦ by norm_num [h_gain])
      hopp hg_strict hpure.1).1.mpr ⟨fun j hj ↦ by simp [hK] at hj, fun j _ hj_pos ↦ ?_⟩
    fin_cases j
    · simp [hbr_eq 0]
    · norm_num at hj_pos
  refine ⟨hopp, hK, by rw [hK]; simp, hp_prob, hno_br, hpure.1, hpure_max, ?_⟩
  rw [hK, Fin.sum_univ_two, hbr_eq 0, hbr_eq 1]; linarith

end Characterization

end Papers.arxiv_1103_2496
