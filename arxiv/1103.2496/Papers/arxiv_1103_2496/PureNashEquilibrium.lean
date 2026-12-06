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

public import Papers.arxiv_1103_2496.CapacityRegion

/-!
# Coupled Action Sets, Best-Reply Correspondence, and Constrained Pure Nash Equilibria

This module formalizes Section 2.2 of Quanyan Zhu, Hamidou Tembine, and Tamer Başar,
*Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`): coupled individual action
sets $\mathcal{A}_i(\alpha_{-i})$, indicator-gated individual payoff functions
$u_i(\alpha) = \mathbf{1}_{\mathcal{C}}(\alpha) g_i(\alpha_i)$, single-valued best-reply rate
correspondence, and the equivalence between constrained pure Nash equilibria and the maximal face
$\mathrm{Face}_{\max}(\mathcal{C})$ of the AWGN capacity region together with Pareto optimality.

## Main declarations

* `coupledActionSet`, `maxFeasibleRate`, `bestReplyRate`, `macPayoff`: Coupled action set
  $\mathcal{A}_i(\alpha_{-i})$, upper feasible rate bound, best-reply rate formula, and
  individual payoff function.
* `lem_bestReply_unique_argmax`: Single-valuedness and closed-form characterization of the best
  reply maximizing $u_i(y, \alpha_{-i})$ over $\mathcal{A}_i(\alpha_{-i})$.
* `IsConstrainedPureNash`, `IsParetoOptimalInRegion`: Constrained pure Nash equilibrium and Pareto
  optimality in $\mathcal{C}$.
* `prop_nashEquilibria_eq_maxFace`, `prop_nashEquilibria_paretoOptimal`: Characterization of
  constrained pure Nash equilibria as $\mathrm{Face}_{\max}(\mathcal{C})$ and Pareto optimality.
* `maxFace_fin2_eq_setOf_minGuaranteedRate_le`,
  `counterexample_prop1_fin3_outside_capacityRegion`: Two-user sufficiency of minimum-rate bounds
  versus three-user necessity of intersecting with $\mathcal{C}$.

## Source correspondence

* Section 2.2 (lines 246–262 of `ISDG2010v3.tex`, `arXiv:1103.2496v1`):
  `coupledActionSet`, `coupledActionSet_eq_Icc`, `macPayoff`.
* Section 2.2, Lemma 1 and Eq. (5) (lines 263–269): `maxFeasibleRate`, `bestReplyRate`,
  `bestReplyRate_eq_maxFeasibleRate`, `lem_bestReply_unique_argmax`.
* Section 2.2, Proposition 1 (lines 270–281): `prop_nashEquilibria_eq_maxFace`,
  `prop_nashEquilibria_paretoOptimal`, `convex_setOf_isConstrainedPureNash`,
  `isCompact_setOf_isConstrainedPureNash`, `maxFace_fin2_eq_setOf_minGuaranteedRate_le`.

## Formalization Notes

* In Proposition 1 (line 271), the displayed Nash equilibrium set omits explicit membership
  $\alpha \in \mathcal{C}$, which is stated in the proof on line 275. For $N = 2$ users,
  $\alpha_i \ge r_{i,\mathcal{N}}$ and $\sum_i \alpha_i = C_{\mathcal{N}}$ imply
  $\alpha \in \mathcal{C}$ (`maxFace_fin2_eq_setOf_minGuaranteedRate_le`), whereas for $N \ge 3$
  users intersecting with $\mathcal{C}$ is required
  (`counterexample_prop1_fin3_outside_capacityRegion`).
-/

public section

namespace Papers.arxiv_1103_2496

open scoped BigOperators Matrix

/-! ### Section 2.2: Payoffs, Coupled Action Set, Best Replies, and Pure Nash Equilibria -/

section PayoffsAndNash

variable {ι : Type*}

/-- The coupled action set $\mathcal{A}_i(\alpha_{-i}) = \{y \in [0, C_{\{i\}}] \mid
(y, \alpha_{-i}) \in \mathcal{C}\}$ of user $i$ given the opponents' rate profile $\alpha_{-i}$. -/
def coupledActionSet [DecidableEq ι] (C : Finset ι → ℝ) (i : ι) (α : ι → ℝ) : Set ℝ :=
  {y ∈ Set.Icc 0 (C {i}) | Function.update α i y ∈ capacityRegion C}

theorem coupledActionSet_def [DecidableEq ι] (C : Finset ι → ℝ) (i : ι) (α : ι → ℝ) :
    coupledActionSet C i α =
      {y ∈ Set.Icc 0 (C {i}) | Function.update α i y ∈ capacityRegion C} :=
  by rfl

@[simp, grind =]
theorem mem_coupledActionSet_iff [DecidableEq ι] {C : Finset ι → ℝ} {i : ι} {α : ι → ℝ} {y : ℝ} :
    y ∈ coupledActionSet C i α ↔
      (0 ≤ y ∧ y ≤ C {i}) ∧ Function.update α i y ∈ capacityRegion C :=
  by exact Iff.rfl

/-- If $\alpha \in \mathcal{C}$, then player $i$'s own rate $\alpha_i$ belongs to the coupled
action set $\mathcal{A}_i(\alpha_{-i})$. -/
theorem self_mem_coupledActionSet [DecidableEq ι] {C : Finset ι → ℝ} {α : ι → ℝ}
    (hα : α ∈ capacityRegion C) (i : ι) :
    α i ∈ coupledActionSet C i α := by
  refine ⟨⟨hα.1 i, le_singleton_of_mem_capacityRegion hα i⟩, ?_⟩
  simpa using hα

/-- Replacing a coordinate $\alpha_i$ of a feasible profile $\alpha \in \mathcal{C}$ by $0$
preserves membership in $\mathcal{C}$. -/
theorem update_zero_mem_capacityRegion [DecidableEq ι] {C : Finset ι → ℝ} {α : ι → ℝ}
    (hα : α ∈ capacityRegion C) (i : ι) :
    Function.update α i 0 ∈ capacityRegion C := by
  refine ⟨fun k ↦ ?_, fun Ω hΩ ↦ ?_⟩
  · by_cases hk : k = i
    · subst hk; simp
    · simp [hk, hα.1 k]
  · refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hα.2 Ω hΩ)
    by_cases hk : k = i
    · subst hk; simp [hα.1 k]
    · simp [hk]

/-- The maximum feasible rate $\min_{\Omega \ni i} (C_\Omega - \sum_{k \in \Omega \setminus \{i\}}
\alpha_k)$ available to player $i$ under the capacity constraints given $\alpha_{-i}$. -/
def maxFeasibleRate [Fintype ι] [DecidableEq ι] (C : Finset ι → ℝ) (i : ι) (α : ι → ℝ) : ℝ :=
  (Finset.univ.filter fun Ω : Finset ι ↦ i ∈ Ω).inf'
    ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩⟩
    (fun Ω ↦ C Ω - ∑ k ∈ Ω.erase i, α k)

theorem maxFeasibleRate_def [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (i : ι) (α : ι → ℝ) :
    maxFeasibleRate C i α =
      (Finset.univ.filter fun Ω : Finset ι ↦ i ∈ Ω).inf'
        ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩⟩
        (fun Ω ↦ C Ω - ∑ k ∈ Ω.erase i, α k) :=
  by rfl

theorem maxFeasibleRate_le_of_mem [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {i : ι} {α : ι → ℝ} {Ω : Finset ι} (hi : i ∈ Ω) :
    maxFeasibleRate C i α ≤ C Ω - ∑ k ∈ Ω.erase i, α k := by
  rw [maxFeasibleRate_def]
  exact Finset.inf'_le (fun S : Finset ι ↦ C S - ∑ k ∈ S.erase i, α k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ Ω, hi⟩)

theorem le_maxFeasibleRate_iff [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {i : ι} {α : ι → ℝ} {y : ℝ} :
    y ≤ maxFeasibleRate C i α ↔
      ∀ Ω : Finset ι, i ∈ Ω → y ≤ C Ω - ∑ k ∈ Ω.erase i, α k := by
  refine ⟨fun h Ω hi ↦ le_trans h (maxFeasibleRate_le_of_mem hi), fun h ↦ ?_⟩
  rw [maxFeasibleRate_def]
  exact Finset.le_inf' _ _ fun Ω hΩ ↦ h Ω (Finset.mem_filter.mp hΩ).2

theorem maxFeasibleRate_le_singleton [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (i : ι) (α : ι → ℝ) :
    maxFeasibleRate C i α ≤ C {i} := by
  simpa using maxFeasibleRate_le_of_mem (C := C) (i := i) (α := α) (Finset.mem_singleton_self i)

/-- Every feasible profile $\alpha \in \mathcal{C}$ satisfies $\alpha_i \le
\mathrm{maxFeasibleRate}(C, i, \alpha)$ for each user $i$. -/
theorem le_maxFeasibleRate_of_mem_capacityRegion [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {α : ι → ℝ} (hα : α ∈ capacityRegion C) (i : ι) :
    α i ≤ maxFeasibleRate C i α := by
  rw [le_maxFeasibleRate_iff]
  intro Ω hi
  have hsum := hα.2 Ω ⟨i, hi⟩
  rw [← Finset.sum_erase_add _ _ hi] at hsum
  linarith

/-- Whenever the baseline profile $(0, \alpha_{-i})$ is feasible in $\mathcal{C}$, the coupled
action set $\mathcal{A}_i(\alpha_{-i})$ is the closed interval
$[0, \mathrm{maxFeasibleRate}(C, i, \alpha)]$. -/
theorem coupledActionSet_eq_Icc [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {i : ι} {α : ι → ℝ}
    (h0 : Function.update α i 0 ∈ capacityRegion C) :
    coupledActionSet C i α = Set.Icc 0 (maxFeasibleRate C i α) := by
  ext y
  rw [mem_coupledActionSet_iff, Set.mem_Icc, le_maxFeasibleRate_iff]
  constructor
  · rintro ⟨⟨hy0, _⟩, hmem⟩
    refine ⟨hy0, fun Ω hi ↦ ?_⟩
    have hΩ := hmem.2 Ω ⟨i, hi⟩
    rw [← Finset.sum_erase_add _ _ hi, Function.update_self] at hΩ
    have herase : ∑ k ∈ Ω.erase i, Function.update α i y k = ∑ k ∈ Ω.erase i, α k :=
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) y α
    rw [herase] at hΩ
    linarith
  · rintro ⟨hy0, hle⟩
    have hyC : y ≤ C {i} := by simpa using hle {i} (Finset.mem_singleton_self i)
    refine ⟨⟨hy0, hyC⟩, fun k ↦ ?_, fun Ω hΩ ↦ ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using hy0
      · have hk0 := h0.1 k
        simpa [hk] using hk0
    · by_cases hi : i ∈ Ω
      · rw [← Finset.sum_erase_add _ _ hi, Function.update_self]
        have herase : ∑ k ∈ Ω.erase i, Function.update α i y k = ∑ k ∈ Ω.erase i, α k :=
          Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) y α
        rw [herase]
        linarith [hle Ω hi]
      · have hcongr : ∑ k ∈ Ω, Function.update α i y k = ∑ k ∈ Ω, Function.update α i 0 k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hne : k ≠ i := fun h ↦ hi (h ▸ hk)
            simp [hne]
        rw [hcongr]
        exact h0.2 Ω hΩ

/-- Player $i$'s best-reply rate formula $\max(r_{i,\mathcal{N}},
\min_{\Omega \ni i} (C_\Omega - \sum_{k \in \Omega \setminus \{i\}} \alpha_k))$. -/
noncomputable def bestReplyRate [Fintype ι] [DecidableEq ι] (P h : ι → ℝ) (σ₀sq : ℝ)
    (i : ι) (α : ι → ℝ) : ℝ :=
  max (minGuaranteedRate P h σ₀sq i Finset.univ)
    (maxFeasibleRate (subsetCapacity P h σ₀sq) i α)

theorem bestReplyRate_def [Fintype ι] [DecidableEq ι]
    (P h : ι → ℝ) (σ₀sq : ℝ) (i : ι) (α : ι → ℝ) :
    bestReplyRate P h σ₀sq i α =
      max (minGuaranteedRate P h σ₀sq i Finset.univ)
        (maxFeasibleRate (subsetCapacity P h σ₀sq) i α) :=
  by rfl

/-- Whenever the opponents' profile $(0, \alpha_{-i})$ is feasible in the AWGN capacity region, the
minimum guaranteed rate $r_{i,\mathcal{N}}$ is bounded above by the maximum feasible rate
$\min_{\Omega \ni i} (C_\Omega - \sum_{k \in \Omega \setminus \{i\}} \alpha_k)$. -/
theorem minGuaranteedRate_univ_le_maxFeasibleRate [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {i : ι} {α : ι → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (h0 : Function.update α i 0 ∈ awgnCapacityRegion P h σ₀sq) :
    minGuaranteedRate P h σ₀sq i Finset.univ ≤
      maxFeasibleRate (subsetCapacity P h σ₀sq) i α := by
  rw [le_maxFeasibleRate_iff]
  intro Ω hi
  have herase_eq : ∑ k ∈ Ω.erase i, α k = ∑ k ∈ Ω.erase i, Function.update α i 0 k :=
    Finset.sum_congr rfl fun k hk ↦ (Function.update_of_ne (Finset.ne_of_mem_erase hk) 0 α).symm
  have herase_le : ∑ k ∈ Ω.erase i, α k ≤ subsetCapacity P h σ₀sq (Ω.erase i) := by
    rw [herase_eq]
    exact sum_le_of_mem_capacityRegion (by simp) h0 (Ω.erase i)
  calc
    minGuaranteedRate P h σ₀sq i Finset.univ
      ≤ minGuaranteedRate P h σ₀sq i Ω := minGuaranteedRate_univ_le hσ hP hh i Ω hi
    _ = subsetCapacity P h σ₀sq Ω - subsetCapacity P h σ₀sq (Ω.erase i) :=
        (subsetCapacity_sub_erase_eq_minGuaranteedRate hσ hP hh hi).symm
    _ ≤ subsetCapacity P h σ₀sq Ω - ∑ k ∈ Ω.erase i, α k := by linarith

/-- When $(0, \alpha_{-i})$ is feasible in the AWGN capacity region, the best-reply rate
$\max(r_{i,\mathcal{N}}, \min_{\Omega \ni i} (C_\Omega - \sum_{k \in \Omega \setminus \{i\}}
\alpha_k))$ simplifies to $\mathrm{maxFeasibleRate}(C, i, \alpha)$ and belongs to the coupled
action set $\mathcal{A}_i(\alpha_{-i})$. -/
theorem bestReplyRate_eq_maxFeasibleRate [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {i : ι} {α : ι → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (h0 : Function.update α i 0 ∈ awgnCapacityRegion P h σ₀sq) :
    bestReplyRate P h σ₀sq i α = maxFeasibleRate (subsetCapacity P h σ₀sq) i α :=
  max_eq_right (minGuaranteedRate_univ_le_maxFeasibleRate hσ hP hh h0)

theorem bestReplyRate_mem_coupledActionSet [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {i : ι} {α : ι → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (h0 : Function.update α i 0 ∈ awgnCapacityRegion P h σ₀sq) :
    bestReplyRate P h σ₀sq i α ∈ coupledActionSet (subsetCapacity P h σ₀sq) i α := by
  rw [coupledActionSet_eq_Icc h0, bestReplyRate_eq_maxFeasibleRate hσ hP hh h0]
  refine ⟨?_, le_rfl⟩
  exact le_trans (minGuaranteedRate_nonneg hσ hP hh)
    (minGuaranteedRate_univ_le_maxFeasibleRate hσ hP hh h0)

/-- The individual payoff function $u_i(\alpha) = \mathbf{1}_{\mathcal{C}}(\alpha) g_i(\alpha_i)$ of
user $i$ in a local interaction, equal to $g_i(\alpha_i)$ when $\alpha \in \mathcal{C}$ and $0$
outside $\mathcal{C}$. -/
noncomputable def macPayoff (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (i : ι) (α : ι → ℝ) : ℝ := by
  classical exact if α ∈ capacityRegion C then g i (α i) else 0

theorem macPayoff_def (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (i : ι) (α : ι → ℝ) :
    macPayoff C g i α = by classical exact if α ∈ capacityRegion C then g i (α i) else 0 :=
  by rfl

theorem macPayoff_of_mem {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {i : ι} {α : ι → ℝ}
    (hα : α ∈ capacityRegion C) :
    macPayoff C g i α = g i (α i) := by
  classical simp [macPayoff, hα]

theorem macPayoff_of_notMem {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {i : ι} {α : ι → ℝ}
    (hα : α ∉ capacityRegion C) :
    macPayoff C g i α = 0 := by
  classical simp [macPayoff, hα]

/-- For a strictly increasing utility function $g_i$ on $[0, \infty)$ and feasible opponents'
profile $(0, \alpha_{-i}) \in \mathcal{C}$, the best-reply correspondence
$\arg\max_{y \in \mathcal{A}_i(\alpha_{-i})} u_i(y, \alpha_{-i})$ is single-valued and equal to
$\{\mathrm{bestReplyRate}(P, h, \sigma_0^2, i, \alpha)\}$. -/
theorem lem_bestReply_unique_argmax [Fintype ι] [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ}
    {g : ι → ℝ → ℝ} {i : ι} {α : ι → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (h0 : Function.update α i 0 ∈ awgnCapacityRegion P h σ₀sq)
    (hg : StrictMonoOn (g i) (Set.Ici 0)) :
    {y ∈ coupledActionSet (subsetCapacity P h σ₀sq) i α |
      ∀ z ∈ coupledActionSet (subsetCapacity P h σ₀sq) i α,
        macPayoff (subsetCapacity P h σ₀sq) g i (Function.update α i z) ≤
          macPayoff (subsetCapacity P h σ₀sq) g i (Function.update α i y)} =
      {bestReplyRate P h σ₀sq i α} := by
  have hbr_mem : bestReplyRate P h σ₀sq i α ∈ coupledActionSet (subsetCapacity P h σ₀sq) i α :=
    bestReplyRate_mem_coupledActionSet hσ hP hh h0
  have hIcc := coupledActionSet_eq_Icc h0
  have hbr_eq := bestReplyRate_eq_maxFeasibleRate hσ hP hh h0
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy_mem, hmax⟩
    have hy_le : y ≤ bestReplyRate P h σ₀sq i α := by
      rw [hIcc, ← hbr_eq] at hy_mem
      exact hy_mem.2
    by_contra hne
    have hy_lt : y < bestReplyRate P h σ₀sq i α := lt_of_le_of_ne hy_le hne
    have hpay_y :
        macPayoff (subsetCapacity P h σ₀sq) g i (Function.update α i y) = g i y := by
      rw [macPayoff_of_mem hy_mem.2, Function.update_self]
    have hpay_br :
        macPayoff (subsetCapacity P h σ₀sq) g i
          (Function.update α i (bestReplyRate P h σ₀sq i α)) =
          g i (bestReplyRate P h σ₀sq i α) := by
      rw [macPayoff_of_mem hbr_mem.2, Function.update_self]
    have hle := hmax (bestReplyRate P h σ₀sq i α) hbr_mem
    rw [hpay_br, hpay_y] at hle
    have hlt : g i y < g i (bestReplyRate P h σ₀sq i α) :=
      hg hy_mem.1.1 hbr_mem.1.1 hy_lt
    linarith
  · rintro rfl
    refine ⟨hbr_mem, fun z hz_mem ↦ ?_⟩
    rw [macPayoff_of_mem hz_mem.2, macPayoff_of_mem hbr_mem.2,
      Function.update_self, Function.update_self]
    have hz_le : z ≤ bestReplyRate P h σ₀sq i α := by
      rw [hIcc, ← hbr_eq] at hz_mem
      exact hz_mem.2
    exact hg.monotoneOn hz_mem.1.1 hbr_mem.1.1 hz_le

/-- A rate profile $\alpha$ is a constrained pure Nash equilibrium of the MAC rate allocation game
if $\alpha$ belongs to the capacity region $\mathcal{C}$ and no user $i$ can strictly increase
payoff $u_i$ by unilateral deviation. -/
def IsConstrainedPureNash [DecidableEq ι] (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) : Prop :=
  α ∈ capacityRegion C ∧
    ∀ i : ι, ∀ y : ℝ, macPayoff C g i (Function.update α i y) ≤ macPayoff C g i α

@[simp, grind =]
theorem isConstrainedPureNash_iff [DecidableEq ι] {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} :
    IsConstrainedPureNash C g α ↔
      α ∈ capacityRegion C ∧
        ∀ i : ι, ∀ y : ℝ, macPayoff C g i (Function.update α i y) ≤ macPayoff C g i α :=
  by exact Iff.rfl

/-- A rate profile $\alpha$ is Pareto optimal in the capacity region $\mathcal{C}$ if $\alpha \in
\mathcal{C}$ and no feasible profile $\beta \in \mathcal{C}$ weakly improves every user's payoff
while strictly improving at least one user's payoff. -/
def IsParetoOptimalInRegion (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) : Prop :=
  α ∈ capacityRegion C ∧
    ¬ ∃ β ∈ capacityRegion C,
      (∀ i, macPayoff C g i α ≤ macPayoff C g i β) ∧
        ∃ i, macPayoff C g i α < macPayoff C g i β

@[simp, grind =]
theorem isParetoOptimalInRegion_iff {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} :
    IsParetoOptimalInRegion C g α ↔
      α ∈ capacityRegion C ∧
        ¬ ∃ β ∈ capacityRegion C,
          (∀ i, macPayoff C g i α ≤ macPayoff C g i β) ∧
            ∃ i, macPayoff C g i α < macPayoff C g i β :=
  by exact Iff.rfl

/-- Tight-coalition closure under union for submodular AWGN capacities: if $\alpha \in \mathcal{C}$
saturates the capacity constraints of coalitions $A$ and $B$, then $\alpha$ also saturates the
capacity constraint of $A \cup B$. -/
private lemma sum_union_eq_subsetCapacity_of_tight [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ}
    {α : ι → ℝ} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hα : α ∈ awgnCapacityRegion P h σ₀sq) {A B : Finset ι}
    (hA : ∑ i ∈ A, α i = subsetCapacity P h σ₀sq A)
    (hB : ∑ i ∈ B, α i = subsetCapacity P h σ₀sq B) :
    ∑ i ∈ A ∪ B, α i = subsetCapacity P h σ₀sq (A ∪ B) := by
  have hU : ∑ i ∈ A ∪ B, α i ≤ subsetCapacity P h σ₀sq (A ∪ B) :=
    sum_le_of_mem_capacityRegion (by simp) hα (A ∪ B)
  have hI : ∑ i ∈ A ∩ B, α i ≤ subsetCapacity P h σ₀sq (A ∩ B) :=
    sum_le_of_mem_capacityRegion (by simp) hα (A ∩ B)
  have hsum : ∑ i ∈ A ∪ B, α i + ∑ i ∈ A ∩ B, α i = ∑ i ∈ A, α i + ∑ i ∈ B, α i :=
    Finset.sum_union_inter
  have hsubmod := subsetCapacity_union_add_inter_le hσ hP hh A B
  linarith

/-- If a feasible profile $\alpha \in \mathcal{C}$ has total rate strictly below the grand-coalition
capacity $C_{\mathcal{N}}$, then at least one user $i$ can strictly increase its rate to
$\mathrm{maxFeasibleRate}(C, i, \alpha) > \alpha_i$ while remaining in $\mathcal{C}$. -/
theorem exists_lt_maxFeasibleRate_of_sum_lt [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {α : ι → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hα : α ∈ awgnCapacityRegion P h σ₀sq)
    (hsum_lt : ∑ i : ι, α i < subsetCapacity P h σ₀sq Finset.univ) :
    ∃ i : ι, α i < maxFeasibleRate (subsetCapacity P h σ₀sq) i α := by
  by_contra hnot
  push Not at hnot
  have htight_each : ∀ i : ι, ∃ Ω : Finset ι,
      i ∈ Ω ∧ ∑ k ∈ Ω, α k = subsetCapacity P h σ₀sq Ω := by
    intro i
    have heq : maxFeasibleRate (subsetCapacity P h σ₀sq) i α = α i :=
      le_antisymm (hnot i) (le_maxFeasibleRate_of_mem_capacityRegion hα i)
    obtain ⟨Ω, hΩ_mem, hΩ_eq⟩ :=
      Finset.exists_mem_eq_inf' (s := Finset.univ.filter fun Ω : Finset ι ↦ i ∈ Ω)
        ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩⟩
        (fun Ω ↦ subsetCapacity P h σ₀sq Ω - ∑ k ∈ Ω.erase i, α k)
    rw [← maxFeasibleRate_def, heq] at hΩ_eq
    have hi : i ∈ Ω := (Finset.mem_filter.mp hΩ_mem).2
    refine ⟨Ω, hi, ?_⟩
    rw [← Finset.sum_erase_add _ _ hi]
    linarith
  have htight_superset : ∀ S : Finset ι, ∃ T : Finset ι,
      S ⊆ T ∧ ∑ k ∈ T, α k = subsetCapacity P h σ₀sq T := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, Finset.empty_subset ∅, by simp⟩
    | @insert i S _ ih =>
      rcases ih with ⟨T, hST, hT⟩
      rcases htight_each i with ⟨Ω, hiΩ, hΩ⟩
      refine ⟨T ∪ Ω, ?_, sum_union_eq_subsetCapacity_of_tight hσ hP hh hα hT hΩ⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact Finset.mem_union_right T hiΩ
      · exact Finset.mem_union_left Ω (hST hxS)
  rcases htight_superset Finset.univ with ⟨T, hT_sub, hT_eq⟩
  have hT_univ : T = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ hT_sub (Finset.mem_univ i)
  rw [hT_univ] at hT_eq
  linarith

/-- The set of constrained pure Nash equilibria of the AWGN multiple access channel rate allocation
game coincides with the maximal face $\mathrm{Face}_{\max}(\mathcal{C})$ of the capacity region. -/
theorem prop_nashEquilibria_eq_maxFace [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    {α : ι → ℝ | IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α} =
      maxFace (subsetCapacity P h σ₀sq) := by
  ext α
  simp only [Set.mem_ofPred_eq, isConstrainedPureNash_iff, mem_maxFace_iff]
  constructor
  · rintro ⟨hα, hnash⟩
    refine ⟨hα, ?_⟩
    have hle : ∑ i : ι, α i ≤ subsetCapacity P h σ₀sq Finset.univ :=
      sum_le_of_mem_capacityRegion (by simp) hα Finset.univ
    by_contra hne
    have hlt : ∑ i : ι, α i < subsetCapacity P h σ₀sq Finset.univ := lt_of_le_of_ne hle hne
    obtain ⟨i, hi_lt⟩ := exists_lt_maxFeasibleRate_of_sum_lt hσ hP hh hα hlt
    have h0 : Function.update α i 0 ∈ awgnCapacityRegion P h σ₀sq :=
      update_zero_mem_capacityRegion hα i
    have hy_mem :
        maxFeasibleRate (subsetCapacity P h σ₀sq) i α ∈
          coupledActionSet (subsetCapacity P h σ₀sq) i α := by
      rw [← bestReplyRate_eq_maxFeasibleRate hσ hP hh h0]
      exact bestReplyRate_mem_coupledActionSet hσ hP hh h0
    let y := maxFeasibleRate (subsetCapacity P h σ₀sq) i α
    have hpay_α : macPayoff (subsetCapacity P h σ₀sq) g i α = g i (α i) :=
      macPayoff_of_mem hα
    have hpay_y :
        macPayoff (subsetCapacity P h σ₀sq) g i (Function.update α i y) = g i y := by
      rw [macPayoff_of_mem hy_mem.2, Function.update_self]
    have hdev := hnash i y
    rw [hpay_α, hpay_y] at hdev
    have hg_lt : g i (α i) < g i y :=
      hg_mono i (hα.1 i) hy_mem.1.1 hi_lt
    linarith
  · rintro ⟨hα, hsum⟩
    refine ⟨hα, fun i y ↦ ?_⟩
    rw [macPayoff_of_mem hα]
    by_cases hy_mem : Function.update α i y ∈ capacityRegion (subsetCapacity P h σ₀sq)
    · rw [macPayoff_of_mem hy_mem, Function.update_self]
      have huniv : ∑ k : ι, Function.update α i y k ≤ subsetCapacity P h σ₀sq Finset.univ :=
        hy_mem.2 Finset.univ ⟨i, Finset.mem_univ i⟩
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self] at huniv
      have herase :
          ∑ k ∈ Finset.univ.erase i, Function.update α i y k =
            ∑ k ∈ Finset.univ.erase i, α k :=
        Finset.sum_congr rfl fun k hk ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hk) y α
      rw [herase, ← hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at huniv
      have hy_le : y ≤ α i := by linarith
      have hy_nonneg : 0 ≤ y := by simpa using hy_mem.1 i
      exact (hg_mono i).monotoneOn hy_nonneg (hα.1 i) hy_le
    · rw [macPayoff_of_notMem hy_mem]
      exact hg_nonneg i (α i) (hα.1 i)

/-- Every rate profile on the maximal face $\mathrm{Face}_{\max}(\mathcal{C})$ is Pareto optimal in
the capacity region whenever individual utilities $g_i$ are strictly increasing on $[0, \infty)$. -/
theorem isParetoOptimalInRegion_of_mem_maxFace [Fintype ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0)) (hα : α ∈ maxFace C) :
    IsParetoOptimalInRegion C g α := by
  refine ⟨hα.1, ?_⟩
  rintro ⟨β, hβ, hle, i₀, hlt⟩
  have hle_rate : ∀ i, α i ≤ β i := by
    intro i
    have hpay := hle i
    rw [macPayoff_of_mem hα.1, macPayoff_of_mem hβ] at hpay
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge hpay (hg_mono i (hβ.1 i) (hα.1.1 i) hnot)
  have hlt_rate : α i₀ < β i₀ := by
    rw [macPayoff_of_mem hα.1, macPayoff_of_mem hβ] at hlt
    by_contra hnot
    push Not at hnot
    exact not_le_of_gt hlt ((hg_mono i₀).monotoneOn (hβ.1 i₀) (hα.1.1 i₀) hnot)
  have hsum_lt : ∑ i : ι, α i < ∑ i : ι, β i :=
    Finset.sum_lt_sum (fun i _ ↦ hle_rate i) ⟨i₀, Finset.mem_univ i₀, hlt_rate⟩
  have hsum_β : ∑ i : ι, β i ≤ C Finset.univ :=
    hβ.2 Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
  linarith [hα.2]

/-- Every constrained pure Nash equilibrium of the AWGN multiple access channel rate allocation
game is Pareto optimal in the capacity region. -/
theorem prop_nashEquilibria_paretoOptimal [Finite ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x)
    (hα : IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α) :
    IsParetoOptimalInRegion (subsetCapacity P h σ₀sq) g α := by
  let _ := Fintype.ofFinite ι
  have hmem : α ∈ maxFace (subsetCapacity P h σ₀sq) := by
    rw [← prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg]
    exact hα
  exact isParetoOptimalInRegion_of_mem_maxFace hg_mono hmem

/-- The set of constrained pure Nash equilibria of the AWGN multiple access channel rate allocation
game is a convex subset of the capacity region. -/
theorem convex_setOf_isConstrainedPureNash [Finite ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    Convex ℝ {α : ι → ℝ | IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α} := by
  let _ := Fintype.ofFinite ι
  rw [prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg]
  exact convex_maxFace (subsetCapacity P h σ₀sq)

/-- The set of constrained pure Nash equilibria of the AWGN multiple access channel rate allocation
game is compact. -/
theorem isCompact_setOf_isConstrainedPureNash [Finite ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    IsCompact {α : ι → ℝ | IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α} := by
  let _ := Fintype.ofFinite ι
  rw [prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg]
  exact isCompact_maxFace (subsetCapacity P h σ₀sq)

private lemma finset_fin2_cases (Ω : Finset (Fin 2)) :
    Ω = ∅ ∨ Ω = {0} ∨ Ω = {1} ∨ Ω = Finset.univ := by
  fin_cases Ω <;> decide

/-- For $N = 2$ users ($\iota = \mathrm{Fin}\,2$), the conditions $\alpha_i \ge r_{i,\mathcal{N}}$
and $\sum_i \alpha_i = C_{\mathcal{N}}$ automatically imply membership in the AWGN capacity region,
so the maximal face equals $\{\alpha : \mathrm{Fin}\,2 \to \mathbb{R} \mid (\forall i,
r_{i,\mathcal{N}} \le \alpha_i) \land \sum_i \alpha_i = C_{\mathcal{N}}\}$. -/
theorem maxFace_fin2_eq_setOf_minGuaranteedRate_le {P h : Fin 2 → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k) :
    maxFace (subsetCapacity P h σ₀sq) =
      {α : Fin 2 → ℝ |
        (∀ i, minGuaranteedRate P h σ₀sq i Finset.univ ≤ α i) ∧
          ∑ i : Fin 2, α i = subsetCapacity P h σ₀sq Finset.univ} := by
  rw [maxFace_awgn_eq_setOf_minGuaranteedRate_le hσ hP hh]
  ext α
  simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  rintro ⟨hr, hsum⟩
  refine ⟨fun i ↦ le_trans (minGuaranteedRate_nonneg hσ hP hh) (hr i), fun Ω hΩ ↦ ?_⟩
  have hsum2 : α 0 + α 1 = subsetCapacity P h σ₀sq Finset.univ := by
    simpa [Fin.sum_univ_two] using hsum
  have hr0 := hr 0
  have hr1 := hr 1
  rw [← subsetCapacity_sub_erase_eq_minGuaranteedRate hσ hP hh (Finset.mem_univ 0)] at hr0
  rw [← subsetCapacity_sub_erase_eq_minGuaranteedRate hσ hP hh (Finset.mem_univ 1)] at hr1
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase0] at hr0
  rw [herase1] at hr1
  rcases finset_fin2_cases Ω with rfl | rfl | rfl | rfl
  · simp at hΩ
  · rw [Finset.sum_singleton]
    linarith
  · rw [Finset.sum_singleton]
    linarith
  · exact hsum.le

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma finset_fin3_cases (Ω : Finset (Fin 3)) :
    Ω = ∅ ∨ Ω = {0} ∨ Ω = {1} ∨ Ω = {2} ∨
      Ω = {0, 1} ∨ Ω = {0, 2} ∨ Ω = {1, 2} ∨ Ω = {0, 1, 2} := by
  fin_cases Ω <;> decide

/-- For $N = 3$ users ($\iota = \mathrm{Fin}\,3$) with symmetric parameters $P_i = 25, h_i = 1,
\sigma_0^2 = 1/10$ and strictly increasing positive utilities $g_i(x) = x + 1$, there exists a rate
profile $\alpha : \mathrm{Fin}\,3 \to \mathbb{R}$ satisfying $\alpha_i \ge r_{i,\mathcal{N}}$ for
all $i$ and $\sum_i \alpha_i = C_{\mathcal{N}}$ that violates the singleton capacity constraint
$\alpha_2 \le C_{\{2\}}$, lies outside the capacity region $\mathcal{C}$, and is not a constrained
pure Nash equilibrium. -/
theorem counterexample_prop1_fin3_outside_capacityRegion :
    let P : Fin 3 → ℝ := fun _ ↦ 25
    let h : Fin 3 → ℝ := fun _ ↦ 1
    let σ₀sq : ℝ := 1 / 10
    let g : Fin 3 → ℝ → ℝ := fun _ x ↦ x + 1
    let r : ℝ := minGuaranteedRate P h σ₀sq 0 Finset.univ
    let C_N : ℝ := subsetCapacity P h σ₀sq Finset.univ
    let α : Fin 3 → ℝ := ![r, r, C_N - 2 * r]
    (∀ i : Fin 3, minGuaranteedRate P h σ₀sq i Finset.univ ≤ α i) ∧
      ∑ i : Fin 3, α i = C_N ∧
      subsetCapacity P h σ₀sq {2} < α 2 ∧
      α ∉ awgnCapacityRegion P h σ₀sq ∧
      ¬ IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α ∧
      macPayoff (subsetCapacity P h σ₀sq) g 2 α <
        macPayoff (subsetCapacity P h σ₀sq) g 2 (Function.update α 2 0) := by
  dsimp only
  set P : Fin 3 → ℝ := fun _ ↦ 25
  set h : Fin 3 → ℝ := fun _ ↦ 1
  set σ₀sq : ℝ := 1 / 10
  set g : Fin 3 → ℝ → ℝ := fun _ x ↦ x + 1
  set r : ℝ := minGuaranteedRate P h σ₀sq 0 Finset.univ
  set C_N : ℝ := subsetCapacity P h σ₀sq Finset.univ
  set α : Fin 3 → ℝ := ![r, r, C_N - 2 * r]
  have hr_eq : ∀ i : Fin 3, minGuaranteedRate P h σ₀sq i Finset.univ = Real.log (751 / 501) := by
    intro i
    rw [minGuaranteedRate_eq_log (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (Finset.mem_univ i)]
    have hcard : ((Finset.univ : Finset (Fin 3)).erase i).card = 2 := by
      fin_cases i <;> decide
    have hsum : ∑ k ∈ (Finset.univ : Finset (Fin 3)).erase i, P k * h k = 50 := by
      simp [P, h, Finset.sum_const, hcard]
      norm_num
    rw [hsum]
    norm_num [P, h, σ₀sq]
  have hr_val : r = Real.log (751 / 501) := hr_eq 0
  have hCN_val : C_N = Real.log 751 := example1_subsetCapacity_univ
  have hC2_val : subsetCapacity P h σ₀sq {2} = Real.log 251 :=
    example1_subsetCapacity_singleton 2
  have hα2_eq : α 2 = C_N - 2 * r := rfl
  have hα2_gt_C2 : subsetCapacity P h σ₀sq {2} < α 2 := by
    rw [hα2_eq, hC2_val, hCN_val, hr_val]
    have hlog :
        Real.log 751 - 2 * Real.log (751 / 501) = Real.log (501 ^ 2 / 751) := by
      have h1 : (2 : ℝ) * Real.log (751 / 501) = Real.log ((751 / 501 : ℝ) ^ 2) := by
        rw [Real.log_pow]
        push_cast
        rfl
      rw [h1, ← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    rw [hlog]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hC2_gt_r : r < subsetCapacity P h σ₀sq {2} := by
    rw [hr_val, hC2_val]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h1 : ∀ i : Fin 3, minGuaranteedRate P h σ₀sq i Finset.univ ≤ α i := by
    intro i
    rw [hr_eq i, ← hr_val]
    rcases fin3_cases i with rfl | rfl | rfl
    · exact le_rfl
    · exact le_rfl
    · rw [hα2_eq]
      linarith
  have h2 : ∑ i : Fin 3, α i = C_N := by
    simp [α, Fin.sum_univ_three]
    ring
  have hnot_mem : α ∉ awgnCapacityRegion P h σ₀sq := by
    intro hmem
    have hle := le_singleton_of_mem_capacityRegion hmem 2
    linarith
  have hnot_nash : ¬ IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α :=
    fun hn ↦ hnot_mem hn.1
  have hupd_mem : Function.update α 2 0 ∈ awgnCapacityRegion P h σ₀sq := by
    have hr_nonneg : 0 ≤ r := hr_val ▸ Real.log_nonneg (by norm_num)
    have h2r_lt : 2 * r < Real.log 501 := by
      rw [hr_val]
      have hlog2 : (2 : ℝ) * Real.log (751 / 501) = Real.log ((751 / 501 : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; rfl
      rw [hlog2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hupd_eq : Function.update α 2 0 = ![r, r, 0] := by ext i; fin_cases i <;> rfl
    rw [hupd_eq]
    refine ⟨fun i ↦ by fin_cases i <;> simp [hr_nonneg], fun Ω hΩ ↦ ?_⟩
    have hC0 : subsetCapacity P h σ₀sq {0} = Real.log 251 := example1_subsetCapacity_singleton 0
    have hC1 : subsetCapacity P h σ₀sq {1} = Real.log 251 := example1_subsetCapacity_singleton 1
    have hC01 : subsetCapacity P h σ₀sq {0, 1} = Real.log 501 :=
      example1_subsetCapacity_pair (by decide)
    have hC02 : subsetCapacity P h σ₀sq {0, 2} = Real.log 501 :=
      example1_subsetCapacity_pair (by decide)
    have hC12 : subsetCapacity P h σ₀sq {1, 2} = Real.log 501 :=
      example1_subsetCapacity_pair (by decide)
    have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
    have hC012 : subsetCapacity P h σ₀sq {0, 1, 2} = Real.log 751 := by
      rw [huniv, example1_subsetCapacity_univ]
    have h251_501 : Real.log 251 < Real.log 501 := Real.log_lt_log (by norm_num) (by norm_num)
    have h501_751 : Real.log 501 < Real.log 751 := Real.log_lt_log (by norm_num) (by norm_num)
    rcases finset_fin3_cases Ω with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hΩ
    · rw [Finset.sum_singleton]; dsimp; linarith
    · rw [Finset.sum_singleton]; dsimp; linarith
    · rw [Finset.sum_singleton]; dsimp; linarith
    · rw [Finset.sum_pair (by decide)]; dsimp; linarith
    · rw [Finset.sum_pair (by decide)]; dsimp; linarith
    · rw [Finset.sum_pair (by decide)]; dsimp; linarith
    · rw [huniv, Fin.sum_univ_three]; dsimp; linarith
  have hpay_lt :
      macPayoff (subsetCapacity P h σ₀sq) g 2 α <
        macPayoff (subsetCapacity P h σ₀sq) g 2 (Function.update α 2 0) := by
    rw [macPayoff_of_notMem hnot_mem, macPayoff_of_mem hupd_mem, Function.update_self]
    norm_num [g]
  exact ⟨h1, h2, hα2_gt_C2, hnot_mem, hnot_nash, hpay_lt⟩

end PayoffsAndNash


end Papers.arxiv_1103_2496
