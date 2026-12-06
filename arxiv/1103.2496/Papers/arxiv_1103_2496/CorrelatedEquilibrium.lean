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

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1103_2496.PureNashEquilibrium

import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Constrained Correlated Equilibria and Mixtures on the Maximal Face

This module formalizes Section 2.6 of Quanyan Zhu, Hamidou Tembine, and Tamer Başar,
*Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`): direct-signaling
constrained correlated equilibria (CCE) of multiple access channel (MAC) rate allocation games,
$[0, C_{\{i\}}]$-valued rule and Dirac characterizations, pure Nash characterizations for AWGN MAC
and single-sum capacity models, mixtures of constrained pure Nash equilibria, the two-user
non-Dirac extreme-point mixture, and probability measures on $\mathrm{Face}_{\max}(\mathcal{C})$.

## Main declarations

* `IsConstrainedCorrelatedEquilibrium`, `isConstrainedCorrelatedEquilibrium_iff_mem_Icc`,
  `isConstrainedCorrelatedEquilibrium_iff_mapsTo_Icc`, `integral_coupledFeasible_of_isCCE`,
  `integral_const_deviation_nonneg_of_isCCE`, `isConstrainedCorrelatedEquilibrium_dirac_iff`.
* `thm_miso_pureNash_eq_maxFace`, `sumOnlyCapacity`, `thm_sumOnly_pureNash_eq_simplex`,
  `counterexample_miso_simplex_outside_awgnCapacityRegion`.
* `macPayoff_sub_update_nonneg_of_isConstrainedPureNash`,
  `lem_mixture_pureNash_isConstrainedCorrelatedEquilibrium`, `isCCE_sum_smul_dirac_of_pureNash`.
* `twoUserCornerZero`, `twoUserCornerOne`, `twoUserMidpoint`, `twoUserCornerMixture`,
  `example_twoUser_extremeMixture_nonDirac_cce`,
  `dirac_pureNash_ssubset_constrainedCorrelatedEquilibrium`,
  `cor_convexCombination_extremePoints_maxFace_isCCE`,
  `cor_dirac_convexHull_extremePoints_maxFace_isCCE`, `cor_probMeasure_maxFace_isCCE`.

## Source correspondence

* Section 2.6 (lines 601–609 of `ISDG2010v3.tex`, `arXiv:1103.2496v1`):
  `IsConstrainedCorrelatedEquilibrium`, `isConstrainedCorrelatedEquilibrium_iff_mem_Icc`,
  `isConstrainedCorrelatedEquilibrium_iff_mapsTo_Icc`, `integral_coupledFeasible_of_isCCE`,
  `integral_const_deviation_nonneg_of_isCCE`, `isConstrainedCorrelatedEquilibrium_dirac_iff`.
* Section 2.6 (lines 610–632): `thm_miso_pureNash_eq_maxFace`, `sumOnlyCapacity`,
  `thm_sumOnly_pureNash_eq_simplex`, `lem_mixture_pureNash_isConstrainedCorrelatedEquilibrium`,
  `isCCE_sum_smul_dirac_of_pureNash`, `example_twoUser_extremeMixture_nonDirac_cce`,
  `dirac_pureNash_ssubset_constrainedCorrelatedEquilibrium`,
  `cor_convexCombination_extremePoints_maxFace_isCCE`, `cor_probMeasure_maxFace_isCCE`.

## Formalization Notes

* On line 612, the displayed maximal face is written as the simplex $\{\alpha \mid \alpha_i \ge 0,
  \sum_{k \in \mathcal{N}} \alpha_k = C_{\mathcal{N}}\}$, which holds under a pure sum constraint
  (`sumOnlyCapacity`, `thm_sumOnly_pureNash_eq_simplex`). Under `awgnCapacityRegion`, simplex
  corners violate individual bounds (`counterexample_miso_simplex_outside_awgnCapacityRegion`) and
  the pure Nash set is `maxFace (subsetCapacity P h σ₀sq)` (`thm_miso_pureNash_eq_maxFace`).
* As in `PureNashEquilibrium`, line 629 omits explicit $\alpha \in \mathcal{C}$ (automatic for
  $N = 2$, required for $N \ge 3$).
-/

public section

namespace Papers.arxiv_1103_2496

open MeasureTheory
open scoped BigOperators Matrix NNReal ENNReal

/-! ### Constrained Correlated Equilibrium and Equivalent Characterizations -/

section ConstrainedCorrelatedEquilibrium

variable {ι : Type*}

/-- A probability measure $\mu$ on rate profiles $\mathbb{R}^\iota$ is a constrained correlated
equilibrium for capacity function $C$ and utilities $g$ if $\mu(\mathcal{C}^c) = 0$ and no user $i$
can strictly increase expected payoff via any measurable assignment rule
$\bar{r}_i : \mathbb{R} \to \mathbb{R}$. -/
def IsConstrainedCorrelatedEquilibrium [DecidableEq ι] (C : Finset ι → ℝ) (g : ι → ℝ → ℝ)
    (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ (capacityRegion C)ᶜ = 0 ∧
    ∀ (i : ι) (r_bar : ℝ → ℝ), Measurable r_bar →
      Integrable (fun β : ι → ℝ ↦
        macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) μ ∧
      0 ≤ ∫ β, (macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) ∂μ

@[simp, grind =]
theorem isConstrainedCorrelatedEquilibrium_iff [DecidableEq ι] {C : Finset ι → ℝ}
    {g : ι → ℝ → ℝ} {μ : Measure (ι → ℝ)} :
    IsConstrainedCorrelatedEquilibrium C g μ ↔
      IsProbabilityMeasure μ ∧ μ (capacityRegion C)ᶜ = 0 ∧
        ∀ (i : ι) (r_bar : ℝ → ℝ), Measurable r_bar →
          Integrable (fun β : ι → ℝ ↦
            macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) μ ∧
          0 ≤ ∫ β,
            (macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) ∂μ :=
  by exact Iff.rfl

private lemma macPayoff_eq_indicator (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (i : ι) :
    macPayoff C g i = (capacityRegion C).indicator (fun β ↦ g i (β i)) := by
  ext β; by_cases hβ : β ∈ capacityRegion C
  · rw [macPayoff_of_mem hβ, Set.indicator_of_mem hβ]
  · rw [macPayoff_of_notMem hβ, Set.indicator_of_notMem hβ]

private lemma macPayoff_nonneg {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {i : ι}
    (hg_nonneg : ∀ x ≥ 0, 0 ≤ g i x) (β : ι → ℝ) : 0 ≤ macPayoff C g i β := by
  by_cases hβ : β ∈ capacityRegion C
  · exact macPayoff_of_mem hβ ▸ hg_nonneg (β i) ((mem_capacityRegion_iff.mp hβ).1 i)
  · simp [macPayoff_of_notMem hβ]

private lemma measurable_update_rule [DecidableEq ι] (i : ι) {r_bar : ℝ → ℝ}
    (hr : Measurable r_bar) :
    Measurable (fun β : ι → ℝ ↦ Function.update β i (r_bar (β i))) := by
  rw [measurable_pi_iff]; intro j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact hr.comp (measurable_pi_apply j)
  · simpa [Function.update_of_ne hj] using measurable_pi_apply j

/-- When $g_i$ is continuous on $[0, C_{\{i\}}]$, `macPayoff C g i` is Borel measurable. -/
theorem measurable_macPayoff [Countable ι] {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {i : ι}
    (hg : ContinuousOn (g i) (Set.Icc 0 (C {i}))) : Measurable (macPayoff C g i) := by
  by_cases hCi : C {i} < 0
  · refine (?_ : macPayoff C g i = fun _ ↦ 0) ▸ measurable_const
    ext β; exact macPayoff_of_notMem fun hβ ↦ by
      linarith [(mem_capacityRegion_iff.mp hβ).1 i, le_singleton_of_mem_capacityRegion hβ i]
  · push Not at hCi
    let clamp : ℝ → ℝ := fun x ↦ max 0 (min (C {i}) x)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have heq : macPayoff C g i =
        (capacityRegion C).indicator (fun β : ι → ℝ ↦ g i (clamp (β i))) := by
      rw [macPayoff_eq_indicator]; ext β; by_cases hβ : β ∈ capacityRegion C
      · simp [Set.indicator_of_mem hβ, clamp,
          min_eq_right (le_singleton_of_mem_capacityRegion hβ i),
          max_eq_right ((mem_capacityRegion_iff.mp hβ).1 i)]
      · simp [Set.indicator_of_notMem hβ]
    have hcont : Continuous (fun β : ι → ℝ ↦ g i (clamp (β i))) :=
      hg.comp_continuous (hclamp_cont.comp (continuous_apply i)) fun _ ↦
        ⟨le_max_left _ _, max_le hCi (min_le_left _ _)⟩
    exact heq ▸ hcont.measurable.indicator (isClosed_capacityRegion C).measurableSet

private lemma exists_norm_macPayoff_le {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {i : ι}
    (hg : ContinuousOn (g i) (Set.Icc 0 (C {i}))) :
    ∃ M : ℝ, ∀ β : ι → ℝ, ‖macPayoff C g i β‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨max M 0, fun β ↦ ?_⟩; by_cases hβ : β ∈ capacityRegion C
  · exact macPayoff_of_mem hβ ▸ le_trans (hM (β i) ⟨(mem_capacityRegion_iff.mp hβ).1 i,
      le_singleton_of_mem_capacityRegion hβ i⟩) (le_max_left M 0)
  · simp [macPayoff_of_notMem hβ]

/-- Under a finite Borel measure $\mu$ and continuity of $g_i$ on $[0, C_{\{i\}}]$, the payoff
difference under any measurable rule $\bar{r}_i : \mathbb{R} \to \mathbb{R}$ is integrable. -/
theorem integrable_macPayoff_sub_update [Countable ι] [DecidableEq ι] {C : Finset ι → ℝ}
    {g : ι → ℝ → ℝ} {i : ι} {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (hg : ContinuousOn (g i) (Set.Icc 0 (C {i}))) {r_bar : ℝ → ℝ} (hr : Measurable r_bar) :
    Integrable (fun β : ι → ℝ ↦
      macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) μ := by
  obtain ⟨M, hM⟩ := exists_norm_macPayoff_le (C := C) hg
  have hmeas := measurable_macPayoff (C := C) hg
  exact (Integrable.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall hM)).sub
    (Integrable.of_bound (hmeas.comp (measurable_update_rule i hr)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun _ ↦ hM _))

private lemma singleton_capacity_nonneg_of_prob_null_compl {C : Finset ι → ℝ}
    {μ : Measure (ι → ℝ)} (hprob : IsProbabilityMeasure μ) (hsupp : μ (capacityRegion C)ᶜ = 0)
    (i : ι) : 0 ≤ C {i} := by
  have hne : (capacityRegion C).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    rw [hemp, Set.compl_empty] at hsupp; exact one_ne_zero (hprob.measure_univ.symm.trans hsupp)
  rcases hne with ⟨α, hα⟩
  exact le_trans ((mem_capacityRegion_iff.mp hα).1 i) (le_singleton_of_mem_capacityRegion hα i)

private lemma macPayoff_sub_clamp_le [DecidableEq ι] {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {i : ι}
    (hg_nonneg : ∀ x ≥ 0, 0 ≤ g i x) (r_bar : ℝ → ℝ) (β : ι → ℝ) :
    macPayoff C g i β - macPayoff C g i (Function.update β i (max 0 (min (C {i}) (r_bar (β i))))) ≤
      macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i))) := by
  by_cases hmem : r_bar (β i) ∈ Set.Icc 0 (C {i})
  · simp [min_eq_right hmem.2, max_eq_right hmem.1]
  · have hnot : Function.update β i (r_bar (β i)) ∉ capacityRegion C := fun hupd ↦ hmem
      ⟨by simpa [Function.update_self] using (mem_capacityRegion_iff.mp hupd).1 i,
        by simpa [Function.update_self] using le_singleton_of_mem_capacityRegion hupd i⟩
    rw [macPayoff_of_notMem hnot, sub_zero]; exact sub_le_self _ (macPayoff_nonneg hg_nonneg _)

/-- When utilities $g_i$ are nonnegative on $[0, \infty)$ and continuous on $[0, C_{\{i\}}]$,
constrained correlated equilibrium is equivalent to testing measurable $[0, C_{\{i\}}]$-valued
assignment rules $\bar{r}_i : \mathbb{R} \to \mathbb{R}$. -/
theorem isConstrainedCorrelatedEquilibrium_iff_mem_Icc [Countable ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {μ : Measure (ι → ℝ)}
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) (hg_cont : ∀ i, ContinuousOn (g i) (Set.Icc 0 (C {i}))) :
    IsConstrainedCorrelatedEquilibrium C g μ ↔
      IsProbabilityMeasure μ ∧ μ (capacityRegion C)ᶜ = 0 ∧
        ∀ (i : ι) (r_bar : ℝ → ℝ), Measurable r_bar → (∀ x, r_bar x ∈ Set.Icc 0 (C {i})) →
          0 ≤ ∫ β,
            (macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) ∂μ := by
  refine ⟨fun ⟨hp, hs, hce⟩ ↦ ⟨hp, hs, fun i r hr _ ↦ (hce i r hr).2⟩, fun ⟨hp, hs, hce⟩ ↦
    ⟨hp, hs, fun i r_bar hr ↦ ?_⟩⟩
  have hint := integrable_macPayoff_sub_update (μ := μ) (hg_cont i) hr
  have hCi := singleton_capacity_nonneg_of_prob_null_compl hp hs i
  have hr_c : Measurable fun x ↦ max 0 (min (C {i}) (r_bar x)) :=
    measurable_const.max (measurable_const.min hr)
  exact ⟨hint, le_trans (hce i _ hr_c fun _ ↦ ⟨le_max_left _ _, max_le hCi (min_le_left _ _)⟩)
    (integral_mono (integrable_macPayoff_sub_update (hg_cont i) hr_c) hint
      (macPayoff_sub_clamp_le (hg_nonneg i) r_bar))⟩

/-- Constrained correlated equilibrium is equivalent to testing measurable assignment rules
$\bar{r}_i$ mapping $[0, C_{\{i\}}]$ into $[0, C_{\{i\}}]$. -/
theorem isConstrainedCorrelatedEquilibrium_iff_mapsTo_Icc [Countable ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {μ : Measure (ι → ℝ)}
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) (hg_cont : ∀ i, ContinuousOn (g i) (Set.Icc 0 (C {i}))) :
    IsConstrainedCorrelatedEquilibrium C g μ ↔
      IsProbabilityMeasure μ ∧ μ (capacityRegion C)ᶜ = 0 ∧
        ∀ (i : ι) (r_bar : ℝ → ℝ), Measurable r_bar →
          Set.MapsTo r_bar (Set.Icc 0 (C {i})) (Set.Icc 0 (C {i})) →
          0 ≤ ∫ β,
            (macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) ∂μ :=
  ⟨fun ⟨hp, hs, hce⟩ ↦ ⟨hp, hs, fun i r hr _ ↦ (hce i r hr).2⟩, fun ⟨hp, hs, hce⟩ ↦
    (isConstrainedCorrelatedEquilibrium_iff_mem_Icc hg_nonneg hg_cont).mpr
      ⟨hp, hs, fun i r hr hmem ↦ hce i r hr fun x _ ↦ hmem x⟩⟩

/-- For any constrained correlated equilibrium $\mu$ and measurable rule $\bar{r}_i$ satisfying
$\bar{r}_i(\beta_i) \in \mathcal{A}_i(\beta_{-i})$ on $\mathcal{C}$, $g_i(\beta_i) -
g_i(\bar{r}_i(\beta_i))$ is integrable, equals the gated payoff difference in expectation, and has
nonnegative integral. -/
theorem integral_coupledFeasible_of_isCCE [DecidableEq ι] {C : Finset ι → ℝ} {g : ι → ℝ → ℝ}
    {μ : Measure (ι → ℝ)} (hμ : IsConstrainedCorrelatedEquilibrium C g μ) (i : ι)
    {r_bar : ℝ → ℝ} (hr : Measurable r_bar)
    (hfeas : ∀ β ∈ capacityRegion C, r_bar (β i) ∈ coupledActionSet C i β) :
    Integrable (fun β : ι → ℝ ↦ g i (β i) - g i (r_bar (β i))) μ ∧
      ∫ β, (macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) ∂μ =
        ∫ β, (g i (β i) - g i (r_bar (β i))) ∂μ ∧
      0 ≤ ∫ β, (g i (β i) - g i (r_bar (β i))) ∂μ := by
  obtain ⟨hint, hnonneg⟩ := hμ.2.2 i r_bar hr
  have hae : (fun β : ι → ℝ ↦
        macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i)))) =ᵐ[μ]
      (fun β : ι → ℝ ↦ g i (β i) - g i (r_bar (β i))) := by
    filter_upwards [mem_ae_iff.mpr hμ.2.1] with β hβ
    rw [macPayoff_of_mem hβ, macPayoff_of_mem (mem_coupledActionSet_iff.mp (hfeas β hβ)).2,
      Function.update_self]
  exact ⟨hint.congr hae, integral_congr_ae hae, integral_congr_ae hae ▸ hnonneg⟩

/-- Every constrained correlated equilibrium $\mu$ satisfies the constant-rate deviation inequality
$\int (u_i(\beta) - u_i(\alpha'_i, \beta_{-i}))\,d\mu(\beta) \ge 0$ for each $i$ and $\alpha'_i$. -/
theorem integral_const_deviation_nonneg_of_isCCE [DecidableEq ι] {C : Finset ι → ℝ}
    {g : ι → ℝ → ℝ} {μ : Measure (ι → ℝ)} (hμ : IsConstrainedCorrelatedEquilibrium C g μ)
    (i : ι) (α'i : ℝ) :
    Integrable (fun β : ι → ℝ ↦
        macPayoff C g i β - macPayoff C g i (Function.update β i α'i)) μ ∧
      0 ≤ ∫ β, (macPayoff C g i β - macPayoff C g i (Function.update β i α'i)) ∂μ :=
  hμ.2.2 i (fun _ ↦ α'i) measurable_const

/-- A Dirac point mass $\delta_\alpha$ is a constrained correlated equilibrium if and only if
$\alpha$ is a constrained pure Nash equilibrium. -/
theorem isConstrainedCorrelatedEquilibrium_dirac_iff [Countable ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} :
    IsConstrainedCorrelatedEquilibrium C g (Measure.dirac α) ↔ IsConstrainedPureNash C g α := by
  rw [isConstrainedCorrelatedEquilibrium_iff, isConstrainedPureNash_iff]
  refine ⟨fun ⟨_, hsupp, hce⟩ ↦ ⟨by_contra fun hnot ↦ one_ne_zero
    ((Measure.dirac_apply_of_mem (s := (capacityRegion C)ᶜ) hnot).symm.trans hsupp), fun i y ↦ ?_⟩,
    fun ⟨hα, hnash⟩ ↦ ⟨inferInstance, ?_, fun i r_bar _ ↦ ⟨integrable_dirac (by simp), ?_⟩⟩⟩
  · have hconst := (hce i (fun _ ↦ y) measurable_const).2; rw [integral_dirac] at hconst; linarith
  · rw [Measure.dirac_apply α (capacityRegion C)ᶜ, Set.indicator_of_notMem (by simpa using hα)]
  · rw [integral_dirac]; linarith [hnash i (r_bar (α i))]

end ConstrainedCorrelatedEquilibrium

/-! ### Pure Nash Characterization: AWGN Capacity Region vs. Single-Sum Simplex -/

section MisoPureNash

variable {ι : Type*}

/-- For the single-receiver AWGN multiple access channel game, the set of constrained pure Nash
equilibria equals $\mathrm{Face}_{\max}(\mathcal{C})$. -/
theorem thm_miso_pureNash_eq_maxFace [Fintype ι] [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ}
    {g : ι → ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0)) (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    {α : ι → ℝ | IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α} =
      maxFace (subsetCapacity P h σ₀sq) :=
  prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg

/-- Coalition capacity function imposing only a uniform total sum-rate cap $C_{\mathcal{N}}$ on
every nonempty coalition $\Omega \subseteq \iota$ and $0$ on $\emptyset$. -/
def sumOnlyCapacity (cUniv : ℝ) (Ω : Finset ι) : ℝ := if Ω.Nonempty then cUniv else 0

theorem sumOnlyCapacity_def (cUniv : ℝ) (Ω : Finset ι) :
    sumOnlyCapacity cUniv Ω = if Ω.Nonempty then cUniv else 0 := by rfl

@[simp, grind =]
theorem sumOnlyCapacity_empty (cUniv : ℝ) : sumOnlyCapacity cUniv (∅ : Finset ι) = 0 := by
  simp [sumOnlyCapacity]

theorem sumOnlyCapacity_of_nonempty (cUniv : ℝ) {Ω : Finset ι} (hΩ : Ω.Nonempty) :
    sumOnlyCapacity cUniv Ω = cUniv := by simp [sumOnlyCapacity, hΩ]

/-- Under `sumOnlyCapacity`, the capacity region on a nonempty finite user set is
$\{\alpha \mid (\forall i, 0 \le \alpha_i) \land \sum_i \alpha_i \le C_{\mathcal{N}}\}$. -/
theorem capacityRegion_sumOnlyCapacity [Fintype ι] [Nonempty ι] (cUniv : ℝ) :
    capacityRegion (sumOnlyCapacity cUniv) =
      {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∑ i : ι, α i ≤ cUniv} := by
  ext α; rw [mem_capacityRegion_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hα0 ↦ ⟨fun h ↦ ?_, fun h Ω hΩ ↦ ?_⟩
  · simpa [sumOnlyCapacity_of_nonempty cUniv Finset.univ_nonempty] using
      h Finset.univ Finset.univ_nonempty
  · rw [sumOnlyCapacity_of_nonempty cUniv hΩ]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun i _ _ ↦ hα0 i) h

/-- Under `sumOnlyCapacity`, the maximal face on a nonempty finite user set is the simplex
$\{\alpha \mid (\forall i, 0 \le \alpha_i) \land \sum_i \alpha_i = C_{\mathcal{N}}\}$. -/
theorem maxFace_sumOnlyCapacity [Fintype ι] [Nonempty ι] (cUniv : ℝ) :
    maxFace (sumOnlyCapacity cUniv) =
      {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∑ i : ι, α i = cUniv} := by
  ext α; rw [mem_maxFace_iff, capacityRegion_sumOnlyCapacity,
    sumOnlyCapacity_of_nonempty cUniv Finset.univ_nonempty, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨h0, _⟩, hsum⟩ ↦ ⟨h0, hsum⟩, fun ⟨h0, hsum⟩ ↦ ⟨⟨h0, hsum.le⟩, hsum⟩⟩

/-- When only the grand-coalition sum constraint $\sum_{k \in \mathcal{N}} \alpha_k \le
C_{\mathcal{N}}$ is imposed via `sumOnlyCapacity`, the set of constrained pure Nash equilibria is
$\{\alpha \mid (\forall i, 0 \le \alpha_i) \land \sum_i \alpha_i = C_{\mathcal{N}}\}$. -/
theorem thm_sumOnly_pureNash_eq_simplex [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {cUniv : ℝ} {g : ι → ℝ → ℝ} (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    {α : ι → ℝ | IsConstrainedPureNash (sumOnlyCapacity cUniv) g α} =
      {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∑ i : ι, α i = cUniv} := by
  rw [← maxFace_sumOnlyCapacity (ι := ι) cUniv]
  ext α; rw [Set.mem_ofPred_eq, isConstrainedPureNash_iff, mem_maxFace_iff]
  constructor
  · rintro ⟨hα, hnash⟩
    refine ⟨hα, ?_⟩; rw [sumOnlyCapacity_of_nonempty cUniv Finset.univ_nonempty]
    have hα_simp := (capacityRegion_sumOnlyCapacity cUniv).le hα
    by_contra hne
    have hlt : ∑ k : ι, α k < cUniv := lt_of_le_of_ne hα_simp.2 hne
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let y : ℝ := α i₀ + (cUniv - ∑ k : ι, α k)
    have hy_gt : α i₀ < y := by dsimp [y]; linarith
    have hy_nonneg : 0 ≤ y := le_trans (hα_simp.1 i₀) hy_gt.le
    have hupd_mem : Function.update α i₀ y ∈ capacityRegion (sumOnlyCapacity cUniv) := by
      rw [capacityRegion_sumOnlyCapacity]
      refine ⟨fun k ↦ by by_cases hk : k = i₀ <;> simp [hk, hy_nonneg, hα_simp.1], ?_⟩
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), Function.update_self,
        Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) y α]
      dsimp [y]; linarith [Finset.sum_erase_add Finset.univ α (Finset.mem_univ i₀)]
    have hdev := hnash i₀ y
    rw [macPayoff_of_mem hα, macPayoff_of_mem hupd_mem, Function.update_self] at hdev
    exact not_lt_of_ge hdev (hg_mono i₀ (hα_simp.1 i₀) hy_nonneg hy_gt)
  · rintro ⟨hα, hsum⟩
    refine ⟨hα, fun i y ↦ ?_⟩; rw [macPayoff_of_mem hα]
    have hα0 := (mem_capacityRegion_iff.mp hα).1
    by_cases hy_mem : Function.update α i y ∈ capacityRegion (sumOnlyCapacity cUniv)
    · rw [macPayoff_of_mem hy_mem, Function.update_self]
      have hy_simp := (capacityRegion_sumOnlyCapacity cUniv).le hy_mem
      have hsum_upd : ∑ k : ι, Function.update α i y k ≤ ∑ k : ι, α k := by
        rw [hsum, sumOnlyCapacity_of_nonempty cUniv Finset.univ_nonempty]; exact hy_simp.2
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self,
        Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) y α]
        at hsum_upd
      exact (hg_mono i).monotoneOn (by simpa using hy_simp.1 i) (hα0 i)
        (by linarith [Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)])
    · exact macPayoff_of_notMem hy_mem ▸ hg_nonneg i (α i) (hα0 i)

/-- For $N = 2$ users with $P_i = 1, h_i = 1, \sigma_0^2 = 1$ and $g_i(x) = x + 1$, the simplex
corner $\alpha = (C_{\{0,1\}}, 0)$ satisfies $\alpha_i \ge 0$ and $\sum_i \alpha_i = C_{\{0,1\}}$,
yet violates $\alpha_0 \le C_{\{0\}}$, lies outside the AWGN capacity region, and is not a
constrained pure Nash equilibrium. -/
theorem counterexample_miso_simplex_outside_awgnCapacityRegion :
    let P : Fin 2 → ℝ := fun _ ↦ 1; let h : Fin 2 → ℝ := fun _ ↦ 1; let σ₀sq : ℝ := 1
    let g : Fin 2 → ℝ → ℝ := fun _ x ↦ x + 1
    let cUniv : ℝ := subsetCapacity P h σ₀sq Finset.univ; let α : Fin 2 → ℝ := ![cUniv, 0]
    (∀ i : Fin 2, 0 ≤ α i) ∧ ∑ i : Fin 2, α i = cUniv ∧
      subsetCapacity P h σ₀sq {0} < α 0 ∧ α ∉ awgnCapacityRegion P h σ₀sq ∧
      ¬ IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α ∧
      macPayoff (subsetCapacity P h σ₀sq) g 0 α <
        macPayoff (subsetCapacity P h σ₀sq) g 0 (Function.update α 0 0) := by
  dsimp only
  set P : Fin 2 → ℝ := fun _ ↦ 1; set h : Fin 2 → ℝ := fun _ ↦ 1; set σ₀sq : ℝ := 1
  set g : Fin 2 → ℝ → ℝ := fun _ x ↦ x + 1
  set cUniv : ℝ := subsetCapacity P h σ₀sq Finset.univ; set α : Fin 2 → ℝ := ![cUniv, 0]
  have hc0 : subsetCapacity P h σ₀sq {0} = Real.log 2 := by rw [subsetCapacity_const]; norm_num
  have hcUniv : cUniv = Real.log 3 := by
    change subsetCapacity P h σ₀sq Finset.univ = Real.log 3; rw [subsetCapacity_const]; norm_num
  have hcUniv_nonneg : 0 ≤ cUniv := hcUniv ▸ Real.log_nonneg (by norm_num)
  have h3 : subsetCapacity P h σ₀sq {0} < α 0 := by
    change subsetCapacity P h σ₀sq {0} < cUniv; rw [hc0, hcUniv]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hnot_mem : α ∉ awgnCapacityRegion P h σ₀sq := fun hmem ↦ by
    linarith [le_singleton_of_mem_capacityRegion hmem 0]
  have hupd_eq : Function.update α 0 0 = (0 : Fin 2 → ℝ) := by ext i; fin_cases i <;> rfl
  have hzero_mem : (0 : Fin 2 → ℝ) ∈ awgnCapacityRegion P h σ₀sq := zero_mem_capacityRegion
    fun _ _ ↦ subsetCapacity_nonneg (by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  refine ⟨fun i ↦ by fin_cases i <;> simp [α, hcUniv_nonneg], by simp [α, Fin.sum_univ_two],
    h3, hnot_mem, fun hn ↦ hnot_mem (isConstrainedPureNash_iff.mp hn).1, ?_⟩
  rw [macPayoff_of_notMem hnot_mem, hupd_eq, macPayoff_of_mem hzero_mem]; norm_num [g]

end MisoPureNash

/-! ### Mixtures of Pure Nash Equilibria and Two-User Non-Dirac Example -/

section MixturesAndTwoUserExample

variable {ι : Type*}

/-- At any constrained pure Nash equilibrium $\beta$, user $i$'s payoff gain over the rate
assigned by any rule $\bar{r}_i : \mathbb{R} \to \mathbb{R}$ is pointwise nonnegative. -/
theorem macPayoff_sub_update_nonneg_of_isConstrainedPureNash [DecidableEq ι] {C : Finset ι → ℝ}
    {g : ι → ℝ → ℝ} {β : ι → ℝ} (hβ : IsConstrainedPureNash C g β) (i : ι) (r_bar : ℝ → ℝ) :
    0 ≤ macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i))) :=
  sub_nonneg.mpr ((isConstrainedPureNash_iff.mp hβ).2 i (r_bar (β i)))

/-- Every Borel probability measure $\mu$ supported on the set of constrained pure Nash equilibria
is a constrained correlated equilibrium when each utility $g_i$ is continuous on $[0, C_{\{i\}}]$.
-/
theorem lem_mixture_pureNash_isConstrainedCorrelatedEquilibrium [Countable ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {μ : Measure (ι → ℝ)} (hprob : IsProbabilityMeasure μ)
    (hsupp : μ {α : ι → ℝ | IsConstrainedPureNash C g α}ᶜ = 0)
    (hg_cont : ∀ i, ContinuousOn (g i) (Set.Icc 0 (C {i}))) :
    IsConstrainedCorrelatedEquilibrium C g μ := by
  have hsupp_cap : μ (capacityRegion C)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun _ h ↦ (isConstrainedPureNash_iff.mp h).1)
      hsupp
  refine ⟨hprob, hsupp_cap, fun i r_bar hr ↦
    ⟨integrable_macPayoff_sub_update (μ := μ) (hg_cont i) hr, integral_nonneg_of_ae ?_⟩⟩
  filter_upwards [mem_ae_iff.mpr hsupp] with β hβ
  exact macPayoff_sub_update_nonneg_of_isConstrainedPureNash hβ i r_bar

private lemma measure_finset_sum_apply {κ X : Type*} [MeasurableSpace X] (s : Finset κ)
    (ν : κ → Measure X) (t : Set X) : (∑ k ∈ s, ν k) t = ∑ k ∈ s, ν k t := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, ih]

private lemma ennreal_coe_finset_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) :
    ∑ k ∈ s, (w k : ℝ≥0∞) = ((∑ k ∈ s, w k : ℝ≥0) : ℝ≥0∞) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ENNReal.coe_add, ih]

private lemma integrable_and_integral_sum_dirac [Countable ι] {κ : Type*} (s : Finset κ)
    (w : κ → ℝ≥0) (α : κ → (ι → ℝ)) (f : (ι → ℝ) → ℝ) :
    Integrable f (∑ k ∈ s, (w k : ℝ≥0∞) • Measure.dirac (α k)) ∧
      ∫ β, f β ∂(∑ k ∈ s, (w k : ℝ≥0∞) • Measure.dirac (α k)) = ∑ k ∈ s, (w k : ℝ) * f (α k) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hhd : Integrable f ((w k : ℝ≥0∞) • Measure.dirac (α k)) :=
      (integrable_dirac (a := α k) (f := f) (by simp)).smul_measure ENNReal.coe_ne_top
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact ⟨hhd.add_measure ih.1, by rw [integral_add_measure hhd ih.1, ih.2,
      integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]⟩

/-- Any finite convex combination $\sum_k w_k \delta_{\alpha^{(k)}}$ of Dirac measures at
constrained pure Nash equilibria $\alpha^{(k)}$ with $\sum_k w_k = 1$ is a constrained correlated
equilibrium. -/
theorem isCCE_sum_smul_dirac_of_pureNash [Countable ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {w : κ → ℝ≥0} (hw : ∑ k : κ, w k = 1)
    {α : κ → (ι → ℝ)} (hα : ∀ k, IsConstrainedPureNash C g (α k)) :
    IsConstrainedCorrelatedEquilibrium C g (∑ k : κ, (w k : ℝ≥0∞) • Measure.dirac (α k)) := by
  refine ⟨⟨?_⟩, ?_, fun i r_bar _ ↦ ?_⟩
  · rw [measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [ennreal_coe_finset_sum, hw, ENNReal.coe_one]
  · rw [measure_finset_sum_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmem : α k ∈ capacityRegion C := (isConstrainedPureNash_iff.mp (hα k)).1
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply (α k) (capacityRegion C)ᶜ,
      Set.indicator_of_notMem (by simpa using hmem), mul_zero]
  · obtain ⟨hint, heq⟩ := integrable_and_integral_sum_dirac Finset.univ w α
      (fun β ↦ macPayoff C g i β - macPayoff C g i (Function.update β i (r_bar (β i))))
    exact ⟨hint, heq ▸ Finset.sum_nonneg fun k _ ↦ mul_nonneg (NNReal.coe_nonneg (w k))
      (macPayoff_sub_update_nonneg_of_isConstrainedPureNash (hα k) i r_bar)⟩

/-- First corner $(r_{0,\mathcal{N}}, C_{\{0,1\}} - r_{0,\mathcal{N}})$ of the two-user maximal
face. -/
noncomputable def twoUserCornerZero (P h : Fin 2 → ℝ) (σ₀sq : ℝ) : Fin 2 → ℝ :=
  ![minGuaranteedRate P h σ₀sq 0 Finset.univ,
    subsetCapacity P h σ₀sq Finset.univ - minGuaranteedRate P h σ₀sq 0 Finset.univ]

theorem twoUserCornerZero_def (P h : Fin 2 → ℝ) (σ₀sq : ℝ) :
    twoUserCornerZero P h σ₀sq = ![minGuaranteedRate P h σ₀sq 0 Finset.univ,
      subsetCapacity P h σ₀sq Finset.univ - minGuaranteedRate P h σ₀sq 0 Finset.univ] :=
  by rfl

/-- Second corner $(C_{\{0,1\}} - r_{1,\mathcal{N}}, r_{1,\mathcal{N}})$ of the two-user maximal
face. -/
noncomputable def twoUserCornerOne (P h : Fin 2 → ℝ) (σ₀sq : ℝ) : Fin 2 → ℝ :=
  ![subsetCapacity P h σ₀sq Finset.univ - minGuaranteedRate P h σ₀sq 1 Finset.univ,
    minGuaranteedRate P h σ₀sq 1 Finset.univ]

theorem twoUserCornerOne_def (P h : Fin 2 → ℝ) (σ₀sq : ℝ) :
    twoUserCornerOne P h σ₀sq = ![subsetCapacity P h σ₀sq Finset.univ -
      minGuaranteedRate P h σ₀sq 1 Finset.univ, minGuaranteedRate P h σ₀sq 1 Finset.univ] :=
  by rfl

/-- Midpoint rate profile of the two-user AWGN maximal face. -/
noncomputable def twoUserMidpoint (P h : Fin 2 → ℝ) (σ₀sq : ℝ) : Fin 2 → ℝ :=
  ![(minGuaranteedRate P h σ₀sq 0 Finset.univ + subsetCapacity P h σ₀sq Finset.univ -
      minGuaranteedRate P h σ₀sq 1 Finset.univ) / 2,
    (minGuaranteedRate P h σ₀sq 1 Finset.univ + subsetCapacity P h σ₀sq Finset.univ -
      minGuaranteedRate P h σ₀sq 0 Finset.univ) / 2]

theorem twoUserMidpoint_def (P h : Fin 2 → ℝ) (σ₀sq : ℝ) :
    twoUserMidpoint P h σ₀sq = ![(minGuaranteedRate P h σ₀sq 0 Finset.univ +
      subsetCapacity P h σ₀sq Finset.univ - minGuaranteedRate P h σ₀sq 1 Finset.univ) / 2,
      (minGuaranteedRate P h σ₀sq 1 Finset.univ + subsetCapacity P h σ₀sq Finset.univ -
      minGuaranteedRate P h σ₀sq 0 Finset.univ) / 2] :=
  by rfl

/-- Equal-weight correlated mixture $\frac{1}{2}\delta_{e_0} + \frac{1}{2}\delta_{e_1}$. -/
noncomputable def twoUserCornerMixture (P h : Fin 2 → ℝ) (σ₀sq : ℝ) : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (twoUserCornerZero P h σ₀sq) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (twoUserCornerOne P h σ₀sq)

theorem twoUserCornerMixture_def (P h : Fin 2 → ℝ) (σ₀sq : ℝ) :
    twoUserCornerMixture P h σ₀sq = (1 / 2 : ℝ≥0∞) • Measure.dirac (twoUserCornerZero P h σ₀sq) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (twoUserCornerOne P h σ₀sq) :=
  by rfl

/-- For strictly positive noise variance, powers, and channel gains,
$r_{0,\mathcal{N}} + r_{1,\mathcal{N}} < C_{\{0,1\}}$. -/
theorem minGuaranteedRate_zero_add_one_lt_subsetCapacity {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 < P i) (hh : ∀ i, 0 < h i) :
    minGuaranteedRate P h σ₀sq 0 Finset.univ + minGuaranteedRate P h σ₀sq 1 Finset.univ <
      subsetCapacity P h σ₀sq Finset.univ := by
  have hr0 := subsetCapacity_sub_erase_eq_minGuaranteedRate hσ (fun i ↦ (hP i).le)
    (fun i ↦ (hh i).le) (Finset.mem_univ (0 : Fin 2))
  have hr1 := subsetCapacity_sub_erase_eq_minGuaranteedRate hσ (fun i ↦ (hP i).le)
    (fun i ↦ (hh i).le) (Finset.mem_univ (1 : Fin 2))
  rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide] at hr0
  rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide] at hr1
  have hcap_lt : subsetCapacity P h σ₀sq Finset.univ <
      subsetCapacity P h σ₀sq {0} + subsetCapacity P h σ₀sq {1} := by
    rw [subsetCapacity_def, subsetCapacity_def, subsetCapacity_def, Fin.sum_univ_two,
      Finset.sum_singleton, Finset.sum_singleton]
    have ha : 0 < P 0 * h 0 / σ₀sq := div_pos (mul_pos (hP 0) (hh 0)) hσ
    have hb : 0 < P 1 * h 1 / σ₀sq := div_pos (mul_pos (hP 1) (hh 1)) hσ
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_lt_log (by linarith) (by nlinarith)
  linarith

private lemma twoUserCornerZero_ne_twoUserCornerOne {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 < P i) (hh : ∀ i, 0 < h i) :
    twoUserCornerZero P h σ₀sq ≠ twoUserCornerOne P h σ₀sq := fun heq ↦ by
  have h0 := congr_fun heq 0; simp only [twoUserCornerZero, twoUserCornerOne, Matrix.cons_val_zero]
    at h0; linarith [minGuaranteedRate_zero_add_one_lt_subsetCapacity hσ hP hh]

private lemma eq_of_convex_combo_eq_lower {r x y a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hx : r ≤ x) (hy : r ≤ y) (hconv : a * x + b * y = r) : x = r := by
  by_contra hne
  have hax : a * r < a * x := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx (Ne.symm hne)) ha
  have hby : b * r ≤ b * y := mul_le_mul_of_nonneg_left hy hb.le
  linarith [show a * r + b * r = r by rw [← add_mul, hab, one_mul]]

private lemma twoUserCorner_mem_extremePoints {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k) (i : Fin 2) :
    Function.update (fun _ : Fin 2 ↦
        subsetCapacity P h σ₀sq Finset.univ - minGuaranteedRate P h σ₀sq i Finset.univ)
      i (minGuaranteedRate P h σ₀sq i Finset.univ) ∈
      (maxFace (subsetCapacity P h σ₀sq)).extremePoints ℝ := by
  set ri := minGuaranteedRate P h σ₀sq i Finset.univ
  set cUniv := subsetCapacity P h σ₀sq Finset.univ
  let corner : Fin 2 → ℝ := Function.update (fun _ ↦ cUniv - ri) i ri
  have hsum_r : minGuaranteedRate P h σ₀sq 0 Finset.univ +
      minGuaranteedRate P h σ₀sq 1 Finset.univ ≤ cUniv := by
    rcases nonempty_maxFace_awgn (ι := Fin 2) hσ hP hh with ⟨α, hα⟩
    have hsum : α 0 + α 1 = cUniv := by simpa [Fin.sum_univ_two] using (mem_maxFace_iff.mp hα).2
    linarith [minGuaranteedRate_le_of_mem_maxFace hσ hP hh hα 0,
      minGuaranteedRate_le_of_mem_maxFace hσ hP hh hα 1]
  have hmem : corner ∈ maxFace (subsetCapacity P h σ₀sq) := by
    rw [maxFace_fin2_eq_setOf_minGuaranteedRate_le hσ hP hh]
    refine ⟨fun j ↦ ?_, by fin_cases i <;> simp [corner, Fin.sum_univ_two, cUniv]⟩
    fin_cases i <;> fin_cases j <;> simp [corner, ri] <;> linarith
  rw [mem_extremePoints_iff_left]
  refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hab_eq⟩ ↦ ?_⟩
  have hcoord : a * x₁ i + b * x₂ i = ri := by simpa [corner] using congr_fun hab_eq i
  have hx₁i : x₁ i = ri := eq_of_convex_combo_eq_lower ha hb hab
    (minGuaranteedRate_le_of_mem_maxFace hσ hP hh hx₁ i)
    (minGuaranteedRate_le_of_mem_maxFace hσ hP hh hx₂ i) hcoord
  have hx₁_sum : x₁ 0 + x₁ 1 = cUniv := by simpa [Fin.sum_univ_two] using (mem_maxFace_iff.mp hx₁).2
  ext j; fin_cases i <;> fin_cases j <;> simp at hx₁i ⊢ <;> linarith

/-- The corner $(r_{0,\mathcal{N}}, C_{\{0,1\}} - r_{0,\mathcal{N}})$ is an extreme point of
$\mathrm{Face}_{\max}(\mathcal{C})$. -/
theorem twoUserCornerZero_mem_extremePoints_maxFace {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 ≤ P i) (hh : ∀ i, 0 ≤ h i) :
    twoUserCornerZero P h σ₀sq ∈ (maxFace (subsetCapacity P h σ₀sq)).extremePoints ℝ := by
  convert twoUserCorner_mem_extremePoints hσ hP hh 0 using 1; ext j; fin_cases j <;> rfl

/-- The corner $(C_{\{0,1\}} - r_{1,\mathcal{N}}, r_{1,\mathcal{N}})$ is an extreme point of
$\mathrm{Face}_{\max}(\mathcal{C})$. -/
theorem twoUserCornerOne_mem_extremePoints_maxFace {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 ≤ P i) (hh : ∀ i, 0 ≤ h i) :
    twoUserCornerOne P h σ₀sq ∈ (maxFace (subsetCapacity P h σ₀sq)).extremePoints ℝ := by
  convert twoUserCorner_mem_extremePoints hσ hP hh 1 using 1; ext j; fin_cases j <;> rfl

private lemma isCCE_twoUserCornerMixture {P h : Fin 2 → ℝ} {σ₀sq : ℝ} {g : Fin 2 → ℝ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 ≤ P i) (hh : ∀ i, 0 ≤ h i)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0)) (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    IsConstrainedCorrelatedEquilibrium (subsetCapacity P h σ₀sq) g
      (twoUserCornerMixture P h σ₀sq) := by
  let w : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 2
  let α : Fin 2 → (Fin 2 → ℝ) := ![twoUserCornerZero P h σ₀sq, twoUserCornerOne P h σ₀sq]
  have hα : ∀ k : Fin 2, IsConstrainedPureNash (subsetCapacity P h σ₀sq) g (α k) := fun k ↦ by
    change α k ∈ {β : Fin 2 → ℝ | IsConstrainedPureNash (subsetCapacity P h σ₀sq) g β}
    rw [prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg]
    fin_cases k
    · exact extremePoints_subset (twoUserCornerZero_mem_extremePoints_maxFace hσ hP hh)
    · exact extremePoints_subset (twoUserCornerOne_mem_extremePoints_maxFace hσ hP hh)
  have hmix_eq : twoUserCornerMixture P h σ₀sq =
      ∑ k : Fin 2, (w k : ℝ≥0∞) • Measure.dirac (α k) := by
    simp [twoUserCornerMixture, Fin.sum_univ_two, w, α]
  exact hmix_eq ▸ isCCE_sum_smul_dirac_of_pureNash (by simp [w]) hα

private lemma twoUserCornerMixture_ne_dirac {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 < P i) (hh : ∀ i, 0 < h i) (α : Fin 2 → ℝ) :
    twoUserCornerMixture P h σ₀sq ≠ Measure.dirac α := fun heq ↦ by
  have hne := twoUserCornerZero_ne_twoUserCornerOne hσ hP hh
  let e0 := twoUserCornerZero P h σ₀sq; let e1 := twoUserCornerOne P h σ₀sq
  have happ := congr_arg (fun ν : Measure (Fin 2 → ℝ) ↦ ν {e0}) heq
  simp only [twoUserCornerMixture, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply] at happ
  have he0_mem : e0 ∈ ({e0} : Set (Fin 2 → ℝ)) := Set.mem_singleton e0
  have he1_notMem : e1 ∉ ({e0} : Set (Fin 2 → ℝ)) := fun h ↦ hne (Set.mem_singleton_iff.mp h).symm
  rw [Set.indicator_of_mem he0_mem, Set.indicator_of_notMem he1_notMem] at happ
  by_cases hα : α = e0
  · subst hα; rw [Set.indicator_of_mem he0_mem] at happ; norm_num at happ
  · rw [Set.indicator_of_notMem hα] at happ; norm_num at happ

/-- Two-user extreme-point mixture construction: $r_0 + r_1 < C_{12}$, $e_0 \ne e_1$, both
$e_0, e_1$ are extreme points of $\mathrm{Face}_{\max}(\mathcal{C})$, and
$\mu_{\mathrm{mix}} = \frac{1}{2}\delta_{e_0} + \frac{1}{2}\delta_{e_1}$ is a constrained
correlated equilibrium distinct from $\delta_{\mathrm{mid}}$ and from every $\delta_\alpha$. -/
theorem example_twoUser_extremeMixture_nonDirac_cce {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    {g : Fin 2 → ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : ∀ i, 0 < P i) (hh : ∀ i, 0 < h i)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0)) (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    let r0 := minGuaranteedRate P h σ₀sq 0 Finset.univ
    let r1 := minGuaranteedRate P h σ₀sq 1 Finset.univ
    let C12 := subsetCapacity P h σ₀sq Finset.univ
    let e0 : Fin 2 → ℝ := ![r0, C12 - r0]; let e1 : Fin 2 → ℝ := ![C12 - r1, r1]
    let mid : Fin 2 → ℝ := ![(r0 + C12 - r1) / 2, (r1 + C12 - r0) / 2]
    let μ_mix : Measure (Fin 2 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e0 + (1 / 2 : ℝ≥0∞) • Measure.dirac e1
    r0 + r1 < C12 ∧ e0 ≠ e1 ∧
      e0 ∈ (maxFace (subsetCapacity P h σ₀sq)).extremePoints ℝ ∧
      e1 ∈ (maxFace (subsetCapacity P h σ₀sq)).extremePoints ℝ ∧
      IsConstrainedCorrelatedEquilibrium (subsetCapacity P h σ₀sq) g μ_mix ∧
      μ_mix ≠ Measure.dirac mid ∧ ∀ α : Fin 2 → ℝ, μ_mix ≠ Measure.dirac α :=
  ⟨minGuaranteedRate_zero_add_one_lt_subsetCapacity hσ hP hh,
    twoUserCornerZero_ne_twoUserCornerOne hσ hP hh,
    twoUserCornerZero_mem_extremePoints_maxFace hσ (fun i ↦ (hP i).le) (fun i ↦ (hh i).le),
    twoUserCornerOne_mem_extremePoints_maxFace hσ (fun i ↦ (hP i).le) (fun i ↦ (hh i).le),
    isCCE_twoUserCornerMixture hσ (fun i ↦ (hP i).le) (fun i ↦ (hh i).le) hg_mono hg_nonneg,
    twoUserCornerMixture_ne_dirac hσ hP hh (twoUserMidpoint P h σ₀sq),
    twoUserCornerMixture_ne_dirac hσ hP hh⟩

/-- For strictly positive noise variance, powers, and channel gains, the set of Dirac measures at
constrained pure Nash equilibria is a strict subset of the constrained correlated equilibria. -/
theorem dirac_pureNash_ssubset_constrainedCorrelatedEquilibrium {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    {g : Fin 2 → ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : ∀ i, 0 < P i) (hh : ∀ i, 0 < h i)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0)) (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    {μ : Measure (Fin 2 → ℝ) |
        ∃ α, IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α ∧ μ = Measure.dirac α} ⊂
      {μ : Measure (Fin 2 → ℝ) |
        IsConstrainedCorrelatedEquilibrium (subsetCapacity P h σ₀sq) g μ} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ ⟨_, hα, hμ⟩ ↦
    hμ ▸ isConstrainedCorrelatedEquilibrium_dirac_iff.mpr hα, fun heq ↦ ?_⟩
  have hmem : twoUserCornerMixture P h σ₀sq ∈
      {μ | IsConstrainedCorrelatedEquilibrium (subsetCapacity P h σ₀sq) g μ} :=
    isCCE_twoUserCornerMixture hσ (fun i ↦ (hP i).le) (fun i ↦ (hh i).le) hg_mono hg_nonneg
  rw [← heq] at hmem; rcases hmem with ⟨α, _, hdirac⟩
  exact twoUserCornerMixture_ne_dirac hσ hP hh α hdirac

end MixturesAndTwoUserExample

/-! ### Extreme-Point Convex Combinations and Maximal-Face Probability Distributions -/

section MaxFaceCorollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any finite convex combination $\sum_k w_k \delta_{e^{(k)}}$ of extreme points $e^{(k)}$ of
$\mathrm{Face}_{\max}(\mathcal{C})$ is a constrained correlated equilibrium. -/
theorem cor_convexCombination_extremePoints_maxFace_isCCE {κ : Type*} [Fintype κ]
    {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k)
    (hh : ∀ k, 0 ≤ h k) (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) {w : κ → ℝ≥0} (hw : ∑ k : κ, w k = 1)
    {e : κ → (ι → ℝ)} (he : ∀ k, e k ∈ (maxFace (subsetCapacity P h σ₀sq)).extremePoints ℝ) :
    IsConstrainedCorrelatedEquilibrium (subsetCapacity P h σ₀sq) g
      (∑ k : κ, (w k : ℝ≥0∞) • Measure.dirac (e k)) := by
  refine isCCE_sum_smul_dirac_of_pureNash hw fun k ↦ ?_
  change e k ∈ {α : ι → ℝ | IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α}
  rw [prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg]; exact extremePoints_subset (he k)

/-- Any profile $\alpha$ in the convex hull of the extreme points of $\mathrm{Face}_{\max}
(\mathcal{C})$ is a constrained pure Nash equilibrium with constrained correlated Dirac measure. -/
theorem cor_dirac_convexHull_extremePoints_maxFace_isCCE {P h : ι → ℝ} {σ₀sq : ℝ}
    {g : ι → ℝ → ℝ} {α : ι → ℝ} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0)) (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x)
    (hα : α ∈ convexHull ℝ ((maxFace (subsetCapacity P h σ₀sq)).extremePoints ℝ)) :
    IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α ∧
      IsConstrainedCorrelatedEquilibrium (subsetCapacity P h σ₀sq) g (Measure.dirac α) := by
  have hnash : IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α := by
    change α ∈ {β : ι → ℝ | IsConstrainedPureNash (subsetCapacity P h σ₀sq) g β}
    rw [prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg]
    exact convexHull_min extremePoints_subset (convex_maxFace (subsetCapacity P h σ₀sq)) hα
  exact ⟨hnash, isConstrainedCorrelatedEquilibrium_dirac_iff.mpr hnash⟩

/-- Every Borel probability distribution $\mu$ supported on $\mathrm{Face}_{\max}(\mathcal{C})$ is
a constrained correlated equilibrium when each $g_i$ is strictly increasing on $[0, \infty)$,
nonnegative, and continuous on $[0, C_{\{i\}}]$. -/
theorem cor_probMeasure_maxFace_isCCE {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    {μ : Measure (ι → ℝ)} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0)) (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x)
    (hg_cont : ∀ i, ContinuousOn (g i) (Set.Icc 0 (subsetCapacity P h σ₀sq {i})))
    (hprob : IsProbabilityMeasure μ) (hsupp : μ (maxFace (subsetCapacity P h σ₀sq))ᶜ = 0) :
    IsConstrainedCorrelatedEquilibrium (subsetCapacity P h σ₀sq) g μ := by
  rw [← prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg] at hsupp
  exact lem_mixture_pureNash_isConstrainedCorrelatedEquilibrium hprob hsupp hg_cont

end MaxFaceCorollaries

end Papers.arxiv_1103_2496
