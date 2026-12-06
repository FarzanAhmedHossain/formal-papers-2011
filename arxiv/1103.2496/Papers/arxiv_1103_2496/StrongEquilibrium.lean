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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Papers.arxiv_1103_2496.PureNashEquilibrium

/-!
# Constrained Strong Equilibria, Potential Function, and Price of Anarchy

This module formalizes Section 2.3 of Quanyan Zhu, Hamidou Tembine, and Tamer Başar,
*Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`): coalitional deviations,
constrained $k$-strong and constrained strong equilibria, coincidence of constrained pure Nash and
constrained strong equilibria on $\mathrm{Face}_{\max}(\mathcal{C})$, the constrained potential
function $V(\alpha) = \mathbf{1}_{\mathcal{C}}(\alpha) \sum_i g_i(\alpha_i)$, and efficiency
bounds via the constrained strong price of anarchy and price of stability.

## Main declarations

* `coalitionDeviation`, `IsConstrainedKStrongEquilibrium`, `IsConstrainedStrongEquilibrium`:
  Simultaneous coalitional rate deviations and constrained $k$-strong / strong equilibria.
* `thm_maxFace_isConstrainedStrongEquilibrium`, `thm_maxFace_strong_coalitionProof`,
  `cor_pureNash_eq_constrainedStrongEquilibrium`: Sufficiency of $\mathrm{Face}_{\max}(\mathcal{C})$
  for constrained strong equilibrium and coincidence with constrained pure Nash equilibria.
* `constrainedPotential`, `socialWelfare`, `IsSocialOptimum`,
  `cor_localMax_constrainedPotential_isPureNash`,
  `cor_globalMax_constrainedPotential_isStrongAndSocialOpt`: Constrained potential function,
  interior partial derivatives, local maximizers as pure Nash equilibria, and global maximizers as
  constrained strong equilibria and social optima.
* `constrainedStrongPoA`, `constrainedPoS`, `thm_constrainedStrongPoA_id_eq_one`,
  `thm_constrainedStrongPoA_awgn_id_eq_one`, `thm_constrainedPoS_eq_one`,
  `thm_constrainedPoS_awgn_eq_one`: Constrained strong price of anarchy equal to $1$ for
  $g_i(x) = x$ and price of stability equal to $1$ for general strictly increasing nonnegative
  utilities.

## Source correspondence

* Section 2.3.1 (lines 286–312 of `ISDG2010v3.tex`, `arXiv:1103.2496v1`):
  `coalitionDeviation`, `IsConstrainedKStrongEquilibrium`, `IsConstrainedStrongEquilibrium`,
  `thm_maxFace_isConstrainedStrongEquilibrium`, `thm_maxFace_strong_coalitionProof`,
  `cor_pureNash_eq_constrainedStrongEquilibrium`.
* Section 2.3.2 (lines 313–321): `constrainedPotential`, `constrainedPotential_sub_update`,
  `deriv_constrainedPotential_update_of_mem_interior`,
  `cor_localMax_constrainedPotential_isPureNash`,
  `cor_globalMax_constrainedPotential_isStrongAndSocialOpt`.
* Section 2.3.3 (lines 323–345): `constrainedStrongPoA`, `constrainedPoS`,
  `thm_constrainedStrongPoA_id_eq_one`, `thm_constrainedStrongPoA_awgn_id_eq_one`,
  `thm_constrainedPoS_eq_one`, `thm_constrainedPoS_awgn_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1103_2496

open scoped BigOperators Matrix Topology

/-! ### Section 2.3.1: Constrained Strong Equilibria and Coalition Proofness -/

section StrongEquilibrium

variable {ι : Type*}

/-- Simultaneous coalitional deviation profile $(\alpha'_{Dev}, \alpha_{-Dev})$, in which members
$i \in Dev$ switch to rate $\alpha'_i$ while non-members $i \notin Dev$ keep rate $\alpha_i$. -/
def coalitionDeviation [DecidableEq ι] (Dev : Finset ι) (α α' : ι → ℝ) : ι → ℝ :=
  fun i ↦ if i ∈ Dev then α' i else α i

theorem coalitionDeviation_def [DecidableEq ι] (Dev : Finset ι) (α α' : ι → ℝ) :
    coalitionDeviation Dev α α' = fun i ↦ if i ∈ Dev then α' i else α i :=
  by rfl

@[simp, grind =]
theorem coalitionDeviation_apply [DecidableEq ι] (Dev : Finset ι) (α α' : ι → ℝ) (i : ι) :
    coalitionDeviation Dev α α' i = if i ∈ Dev then α' i else α i :=
  by rfl

@[grind =]
theorem coalitionDeviation_of_mem [DecidableEq ι] {Dev : Finset ι} {α α' : ι → ℝ} {i : ι}
    (hi : i ∈ Dev) :
    coalitionDeviation Dev α α' i = α' i := by
  simp [coalitionDeviation, hi]

@[grind =]
theorem coalitionDeviation_of_notMem [DecidableEq ι] {Dev : Finset ι} {α α' : ι → ℝ} {i : ι}
    (hi : i ∉ Dev) :
    coalitionDeviation Dev α α' i = α i := by
  simp [coalitionDeviation, hi]

@[simp, grind =]
theorem coalitionDeviation_empty [DecidableEq ι] (α α' : ι → ℝ) :
    coalitionDeviation ∅ α α' = α := by
  ext i
  simp

@[simp, grind =]
theorem coalitionDeviation_singleton [DecidableEq ι] (i : ι) (α α' : ι → ℝ) :
    coalitionDeviation {i} α α' = Function.update α i (α' i) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

@[simp, grind =]
theorem coalitionDeviation_univ [Fintype ι] [DecidableEq ι] (α α' : ι → ℝ) :
    coalitionDeviation Finset.univ α α' = α' := by
  ext i
  simp

@[simp, grind =]
theorem coalitionDeviation_self [DecidableEq ι] (Dev : Finset ι) (α : ι → ℝ) :
    coalitionDeviation Dev α α = α := by
  ext i
  simp

/-- First deviant rate constraint: any feasible coalitional deviation
$(\alpha'_{Dev}, \alpha_{-Dev}) \in \mathcal{C}$ satisfies $\alpha'_i \ge 0$ for all
$i \in Dev$. -/
theorem coalitionDeviation_nonneg_of_mem_capacityRegion [DecidableEq ι]
    {C : Finset ι → ℝ} {Dev : Finset ι} {α α' : ι → ℝ}
    (hmem : coalitionDeviation Dev α α' ∈ capacityRegion C) {i : ι} (hi : i ∈ Dev) :
    0 ≤ α' i := by
  have h := hmem.1 i
  simpa [hi] using h

/-- Second deviant rate constraint: for any nonempty sub-coalition
$\bar{\Omega} \subseteq Dev$, a feasible coalitional deviation
$(\alpha'_{Dev}, \alpha_{-Dev}) \in \mathcal{C}$ satisfies
$\sum_{i \in \bar{\Omega}} \alpha'_i \le C_{\bar{\Omega}}$. -/
theorem coalitionDeviation_sum_le_of_subset [DecidableEq ι]
    {C : Finset ι → ℝ} {Dev Ω : Finset ι} {α α' : ι → ℝ}
    (hmem : coalitionDeviation Dev α α' ∈ capacityRegion C)
    (hΩ_sub : Ω ⊆ Dev) (hΩ_ne : Ω.Nonempty) :
    ∑ i ∈ Ω, α' i ≤ C Ω := by
  have hsum : ∑ i ∈ Ω, α' i = ∑ i ∈ Ω, coalitionDeviation Dev α α' i :=
    Finset.sum_congr rfl fun i hi ↦ (coalitionDeviation_of_mem (hΩ_sub hi)).symm
  rw [hsum]
  exact hmem.2 Ω hΩ_ne

/-- Third deviant rate constraint: for any coalition $\Omega$ such
that $\Omega \cap Dev \ne \emptyset$, a feasible coalitional deviation
$(\alpha'_{Dev}, \alpha_{-Dev}) \in \mathcal{C}$ satisfies
$\sum_{i \in \Omega \cap Dev} \alpha'_i \le C_\Omega - \sum_{i \in \Omega \setminus Dev} \alpha_i$.
-/
theorem coalitionDeviation_sum_inter_le [DecidableEq ι]
    {C : Finset ι → ℝ} {Dev Ω : Finset ι} {α α' : ι → ℝ}
    (hmem : coalitionDeviation Dev α α' ∈ capacityRegion C)
    (hinter : (Ω ∩ Dev).Nonempty) :
    ∑ i ∈ Ω ∩ Dev, α' i ≤ C Ω - ∑ i ∈ Ω \ Dev, α i := by
  have hΩ_ne : Ω.Nonempty := hinter.mono Finset.inter_subset_left
  have hbound := hmem.2 Ω hΩ_ne
  have hsplit :
      ∑ i ∈ Ω, coalitionDeviation Dev α α' i =
        ∑ i ∈ Ω ∩ Dev, α' i + ∑ i ∈ Ω \ Dev, α i := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : Ω ∩ Dev ⊆ Ω),
      Finset.sdiff_inter_self_left, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ coalitionDeviation_of_mem (Finset.mem_inter.mp hi).2
    · exact Finset.sum_congr rfl fun i hi ↦ coalitionDeviation_of_notMem (Finset.mem_sdiff.mp hi).2
  linarith

/-- Grand-coalition deviant sum-rate bound ($\Omega = \mathcal{N}$): for any nonempty deviating
coalition $Dev$, a feasible deviation
$(\alpha'_{Dev}, \alpha_{-Dev}) \in \mathcal{C}$ satisfies
$\sum_{i \in Dev} \alpha'_i \le C_{\mathcal{N}} - \sum_{i \notin Dev} \alpha_i$. -/
theorem coalitionDeviation_sum_le_univ_sub [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {Dev : Finset ι} {α α' : ι → ℝ}
    (hmem : coalitionDeviation Dev α α' ∈ capacityRegion C) (hDev : Dev.Nonempty) :
    ∑ i ∈ Dev, α' i ≤ C Finset.univ - ∑ i ∈ Finset.univ \ Dev, α i := by
  have hinter : (Finset.univ ∩ Dev).Nonempty := by simpa using hDev
  simpa using coalitionDeviation_sum_inter_le hmem hinter

/-- If $\alpha \in \mathrm{Face}_{\max}(\mathcal{C})$ and $(\alpha'_{Dev}, \alpha_{-Dev}) \in
\mathcal{C}$ for a nonempty coalition $Dev$, then the deviants' total rate cannot exceed their
original total rate: $\sum_{i \in Dev} \alpha'_i \le \sum_{i \in Dev} \alpha_i$. -/
theorem coalitionDeviation_sum_le_sum_of_mem_maxFace [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {Dev : Finset ι} {α α' : ι → ℝ}
    (hα : α ∈ maxFace C) (hmem : coalitionDeviation Dev α α' ∈ capacityRegion C)
    (hDev : Dev.Nonempty) :
    ∑ i ∈ Dev, α' i ≤ ∑ i ∈ Dev, α i := by
  have hbound := coalitionDeviation_sum_le_univ_sub hmem hDev
  have hsplit : ∑ i ∈ Dev, α i + ∑ i ∈ Finset.univ \ Dev, α i = C Finset.univ := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Dev), hα.2]
  linarith

/-- A rate profile $\alpha$ is a constrained $k$-strong equilibrium if $\alpha \in \mathcal{C}$ and
no nonempty coalition $Dev$ of size $|Dev| = k$ has a feasible deviation
$(\alpha'_{Dev}, \alpha_{-Dev}) \in \mathcal{C}$ that strictly improves the payoff $u_i$ of every
member $i \in Dev$. -/
def IsConstrainedKStrongEquilibrium [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (k : ℕ) (α : ι → ℝ) : Prop :=
  α ∈ capacityRegion C ∧
    ∀ Dev : Finset ι, Dev.card = k → Dev.Nonempty →
      ∀ α' : ι → ℝ, coalitionDeviation Dev α α' ∈ capacityRegion C →
        ¬ ∀ i ∈ Dev, macPayoff C g i α < macPayoff C g i (coalitionDeviation Dev α α')

theorem isConstrainedKStrongEquilibrium_def [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (k : ℕ) (α : ι → ℝ) :
    IsConstrainedKStrongEquilibrium C g k α =
      (α ∈ capacityRegion C ∧
        ∀ Dev : Finset ι, Dev.card = k → Dev.Nonempty →
          ∀ α' : ι → ℝ, coalitionDeviation Dev α α' ∈ capacityRegion C →
            ¬ ∀ i ∈ Dev, macPayoff C g i α < macPayoff C g i (coalitionDeviation Dev α α')) :=
  by rfl

@[simp, grind =]
theorem isConstrainedKStrongEquilibrium_iff [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {k : ℕ} {α : ι → ℝ} :
    IsConstrainedKStrongEquilibrium C g k α ↔
      α ∈ capacityRegion C ∧
        ∀ Dev : Finset ι, Dev.card = k → Dev.Nonempty →
          ∀ α' : ι → ℝ, coalitionDeviation Dev α α' ∈ capacityRegion C →
            ¬ ∀ i ∈ Dev, macPayoff C g i α < macPayoff C g i (coalitionDeviation Dev α α') :=
  by exact Iff.rfl

/-- A rate profile $\alpha$ is a constrained strong equilibrium (Aumann 1959) if $\alpha \in
\mathcal{C}$ and no nonempty coalition $Dev \subseteq \mathcal{N}$ of any size can feasibly deviate
within $\mathcal{C}$ and strictly improve the payoff of every member of $Dev$. -/
def IsConstrainedStrongEquilibrium [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) : Prop :=
  α ∈ capacityRegion C ∧
    ∀ Dev : Finset ι, Dev.Nonempty →
      ∀ α' : ι → ℝ, coalitionDeviation Dev α α' ∈ capacityRegion C →
        ¬ ∀ i ∈ Dev, macPayoff C g i α < macPayoff C g i (coalitionDeviation Dev α α')

theorem isConstrainedStrongEquilibrium_def [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) :
    IsConstrainedStrongEquilibrium C g α =
      (α ∈ capacityRegion C ∧
        ∀ Dev : Finset ι, Dev.Nonempty →
          ∀ α' : ι → ℝ, coalitionDeviation Dev α α' ∈ capacityRegion C →
            ¬ ∀ i ∈ Dev, macPayoff C g i α < macPayoff C g i (coalitionDeviation Dev α α')) :=
  by rfl

@[simp, grind =]
theorem isConstrainedStrongEquilibrium_iff [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} :
    IsConstrainedStrongEquilibrium C g α ↔
      α ∈ capacityRegion C ∧
        ∀ Dev : Finset ι, Dev.Nonempty →
          ∀ α' : ι → ℝ, coalitionDeviation Dev α α' ∈ capacityRegion C →
            ¬ ∀ i ∈ Dev, macPayoff C g i α < macPayoff C g i (coalitionDeviation Dev α α') :=
  by exact Iff.rfl

/-- A feasible profile $\alpha \in \mathcal{C}$ is a constrained strong equilibrium if and only if
it is a constrained $k$-strong equilibrium for every coalition size $1 \le k \le |\mathcal{N}|$. -/
theorem isConstrainedStrongEquilibrium_iff_forall_k [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} :
    IsConstrainedStrongEquilibrium C g α ↔
      α ∈ capacityRegion C ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → IsConstrainedKStrongEquilibrium C g k α := by
  constructor
  · intro h
    refine ⟨h.1, fun k _ _ ↦ ⟨h.1, fun Dev _ hDev α' hmem ↦ h.2 Dev hDev α' hmem⟩⟩
  · rintro ⟨hα, hk⟩
    refine ⟨hα, fun Dev hDev α' hmem ↦ ?_⟩
    have h1 : 1 ≤ Dev.card := Finset.card_pos.mpr hDev
    have h2 : Dev.card ≤ Fintype.card ι := Dev.card_le_univ
    exact (hk Dev.card h1 h2).2 Dev rfl hDev α' hmem

/-- When individual utilities $g_i$ are strictly increasing on $[0, \infty)$, a profile $\alpha$ is
a constrained strong equilibrium if and only if it satisfies the Shapley weak-blocking criterion:
no nonempty coalition $Dev$ has a feasible deviation in $\mathcal{C}$ that weakly improves every
member of $Dev$ and strictly improves at least one member of $Dev$. -/
theorem isConstrainedStrongEquilibrium_iff_no_weakBlocking [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0)) :
    IsConstrainedStrongEquilibrium C g α ↔
      α ∈ capacityRegion C ∧
        ∀ Dev : Finset ι, Dev.Nonempty →
          ∀ α' : ι → ℝ, coalitionDeviation Dev α α' ∈ capacityRegion C →
            ¬ ((∀ i ∈ Dev, macPayoff C g i α ≤ macPayoff C g i (coalitionDeviation Dev α α')) ∧
              ∃ i ∈ Dev, macPayoff C g i α < macPayoff C g i (coalitionDeviation Dev α α')) := by
  constructor
  · rintro ⟨hα, hstrong⟩
    refine ⟨hα, fun Dev _ α' hmem ⟨hle, i₀, hi₀_mem, hi₀_lt⟩ ↦ ?_⟩
    let Dev' := Dev.filter fun i ↦ α i < α' i
    have hi₀_rate : α i₀ < α' i₀ := by
      rw [macPayoff_of_mem hα, macPayoff_of_mem hmem, coalitionDeviation_of_mem hi₀_mem] at hi₀_lt
      by_contra hnot
      push Not at hnot
      have hα'0 : 0 ≤ α' i₀ := coalitionDeviation_nonneg_of_mem_capacityRegion hmem hi₀_mem
      exact not_le_of_gt hi₀_lt ((hg_mono i₀).monotoneOn hα'0 (hα.1 i₀) hnot)
    have hDev'_ne : Dev'.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀_mem, hi₀_rate⟩⟩
    have hdev_eq : coalitionDeviation Dev' α α' = coalitionDeviation Dev α α' := by
      ext i
      by_cases hi : i ∈ Dev
      · by_cases hlt : α i < α' i
        · have hi' : i ∈ Dev' := Finset.mem_filter.mpr ⟨hi, hlt⟩
          simp [hi, hi']
        · have hi' : i ∉ Dev' := fun h ↦ hlt (Finset.mem_filter.mp h).2
          push Not at hlt
          have hpay := hle i hi
          rw [macPayoff_of_mem hα, macPayoff_of_mem hmem, coalitionDeviation_of_mem hi] at hpay
          have hα'0 : 0 ≤ α' i := coalitionDeviation_nonneg_of_mem_capacityRegion hmem hi
          have hge : α i ≤ α' i := by
            by_contra hnot
            push Not at hnot
            exact not_lt_of_ge hpay (hg_mono i hα'0 (hα.1 i) hnot)
          have heq : α' i = α i := le_antisymm hlt hge
          simp [hi, hi', heq]
      · have hi' : i ∉ Dev' := fun h ↦ hi (Finset.mem_filter.mp h).1
        simp [hi, hi']
    have hmem' : coalitionDeviation Dev' α α' ∈ capacityRegion C := by
      rwa [hdev_eq]
    refine hstrong Dev' hDev'_ne α' hmem' fun i hi' ↦ ?_
    have hi : i ∈ Dev := (Finset.mem_filter.mp hi').1
    have hlt : α i < α' i := (Finset.mem_filter.mp hi').2
    rw [macPayoff_of_mem hα, macPayoff_of_mem hmem', coalitionDeviation_of_mem hi']
    have hα'0 : 0 ≤ α' i := coalitionDeviation_nonneg_of_mem_capacityRegion hmem hi
    exact hg_mono i (hα.1 i) hα'0 hlt
  · rintro ⟨hα, hnoweak⟩
    refine ⟨hα, fun Dev hDev α' hmem hstrict ↦ ?_⟩
    rcases hDev with ⟨i₀, hi₀⟩
    exact hnoweak Dev ⟨i₀, hi₀⟩ α' hmem ⟨fun i hi ↦ (hstrict i hi).le, i₀, hi₀, hstrict i₀ hi₀⟩

/-- Every constrained $1$-strong equilibrium is a constrained pure Nash equilibrium whenever
utilities $g_i$ are nonnegative on $[0, \infty)$. -/
theorem isConstrainedPureNash_of_isConstrainedOneStrongEquilibrium [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x)
    (h1 : IsConstrainedKStrongEquilibrium C g 1 α) :
    IsConstrainedPureNash C g α := by
  rw [isConstrainedPureNash_iff]
  refine ⟨h1.1, fun i y ↦ ?_⟩
  by_cases hmem : Function.update α i y ∈ capacityRegion C
  · have hdev : coalitionDeviation {i} α (fun _ ↦ y) = Function.update α i y := by
      simp
    have hmem' : coalitionDeviation {i} α (fun _ ↦ y) ∈ capacityRegion C := by
      rwa [hdev]
    have hnot := h1.2 {i} (Finset.card_singleton i) (Finset.singleton_nonempty i) (fun _ ↦ y) hmem'
    rw [hdev] at hnot
    by_contra hlt
    push Not at hlt
    exact hnot fun j hj ↦ by
      rcases Finset.mem_singleton.mp hj with rfl
      exact hlt
  · rw [macPayoff_of_notMem hmem, macPayoff_of_mem h1.1]
    exact hg_nonneg i (α i) (h1.1.1 i)

/-- Every constrained strong equilibrium is a constrained pure Nash equilibrium (obtained by
specializing to coalitions of size $1$). -/
theorem isConstrainedPureNash_of_isConstrainedStrongEquilibrium [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x)
    (hstrong : IsConstrainedStrongEquilibrium C g α) :
    IsConstrainedPureNash C g α := by
  refine isConstrainedPureNash_of_isConstrainedOneStrongEquilibrium hg_nonneg ?_
  exact ⟨hstrong.1, fun Dev _ hDev α' hmem ↦ hstrong.2 Dev hDev α' hmem⟩

/-- Every constrained strong equilibrium is Pareto optimal in the capacity region $\mathcal{C}$
when individual utilities $g_i$ are strictly increasing on $[0, \infty)$. -/
theorem isParetoOptimalInRegion_of_isConstrainedStrongEquilibrium [Finite ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hstrong : IsConstrainedStrongEquilibrium C g α) :
    IsParetoOptimalInRegion C g α := by
  cases nonempty_fintype ι
  rw [isParetoOptimalInRegion_iff]
  refine ⟨hstrong.1, ?_⟩
  rintro ⟨β, hβ, hle, i₀, hlt⟩
  have hnoweak := (isConstrainedStrongEquilibrium_iff_no_weakBlocking hg_mono).mp hstrong
  have hdev : coalitionDeviation Finset.univ α β = β := coalitionDeviation_univ α β
  have hmem : coalitionDeviation Finset.univ α β ∈ capacityRegion C := by
    rwa [hdev]
  refine hnoweak.2 Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ β hmem ?_
  rw [hdev]
  exact ⟨fun i _ ↦ hle i, i₀, Finset.mem_univ i₀, hlt⟩

/-- Every rate profile $\alpha$ on the
maximal face $\mathrm{Face}_{\max}(\mathcal{C})$ of the capacity region is a constrained strong
equilibrium whenever individual utility functions $g_i$ are non-decreasing on $[0, \infty)$. -/
theorem thm_maxFace_isConstrainedStrongEquilibrium [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hg_mono : ∀ i, MonotoneOn (g i) (Set.Ici 0))
    (hα : α ∈ maxFace C) :
    IsConstrainedStrongEquilibrium C g α := by
  refine ⟨hα.1, fun Dev hDev α' hmem hstrict ↦ ?_⟩
  have hsum_le : ∑ i ∈ Dev, α' i ≤ ∑ i ∈ Dev, α i :=
    coalitionDeviation_sum_le_sum_of_mem_maxFace hα hmem hDev
  have hrate_lt : ∀ i ∈ Dev, α i < α' i := by
    intro i hi
    have hpay := hstrict i hi
    rw [macPayoff_of_mem hα.1, macPayoff_of_mem hmem, coalitionDeviation_of_mem hi] at hpay
    by_contra hnot
    push Not at hnot
    have hα'0 : 0 ≤ α' i := coalitionDeviation_nonneg_of_mem_capacityRegion hmem hi
    exact not_le_of_gt hpay (hg_mono i hα'0 (hα.1.1 i) hnot)
  have hsum_lt : ∑ i ∈ Dev, α i < ∑ i ∈ Dev, α' i :=
    Finset.sum_lt_sum_of_nonempty hDev hrate_lt
  linarith

/-- Shapley coalition-membership property on the maximal face: if $\alpha \in
\mathrm{Face}_{\max}(\mathcal{C})$, a coalition $Dev$ deviates feasibly to
$(\alpha'_{Dev}, \alpha_{-Dev}) \in \mathcal{C}$, and some member $i \in Dev$ strictly increases its
rate ($\alpha_i < \alpha'_i$), then some other member $j \in Dev$ must strictly decrease its rate
($\alpha'_j < \alpha_j$) and, under strictly increasing $g_j$, strictly lose payoff. -/
theorem thm_maxFace_strong_coalitionProof [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {Dev : Finset ι} {α α' : ι → ℝ}
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hα : α ∈ maxFace C) (hmem : coalitionDeviation Dev α α' ∈ capacityRegion C)
    (hinc : ∃ i ∈ Dev, α i < α' i) :
    ∃ j ∈ Dev,
      α' j < α j ∧ macPayoff C g j (coalitionDeviation Dev α α') < macPayoff C g j α := by
  rcases hinc with ⟨i₀, hi₀, hlt₀⟩
  have hsum_le : ∑ i ∈ Dev, α' i ≤ ∑ i ∈ Dev, α i :=
    coalitionDeviation_sum_le_sum_of_mem_maxFace hα hmem ⟨i₀, hi₀⟩
  have hex_lt : ∃ j ∈ Dev, α' j < α j := by
    by_contra hnot
    push Not at hnot
    have hsum_lt : ∑ i ∈ Dev, α i < ∑ i ∈ Dev, α' i :=
      Finset.sum_lt_sum hnot ⟨i₀, hi₀, hlt₀⟩
    linarith
  rcases hex_lt with ⟨j, hj, hj_lt⟩
  refine ⟨j, hj, hj_lt, ?_⟩
  rw [macPayoff_of_mem hmem, macPayoff_of_mem hα.1, coalitionDeviation_of_mem hj]
  have hα'j0 : 0 ≤ α' j := coalitionDeviation_nonneg_of_mem_capacityRegion hmem hj
  exact hg_mono j hα'j0 (hα.1.1 j) hj_lt

/-- In any capacity region $\mathcal{C}$ whose constrained pure Nash equilibria coincide with
$\mathrm{Face}_{\max}(\mathcal{C})$, the set of constrained strong equilibria also coincides with
$\mathrm{Face}_{\max}(\mathcal{C})$ and with the set of constrained pure Nash equilibria. -/
theorem setOf_isConstrainedStrongEquilibrium_eq_maxFace_of_pureNash_eq [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ}
    (hg_mono : ∀ i, MonotoneOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x)
    (hnash : {α : ι → ℝ | IsConstrainedPureNash C g α} = maxFace C) :
    {α : ι → ℝ | IsConstrainedStrongEquilibrium C g α} = maxFace C := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← hnash]
    intro α hα
    exact isConstrainedPureNash_of_isConstrainedStrongEquilibrium hg_nonneg hα
  · intro α hα
    exact thm_maxFace_isConstrainedStrongEquilibrium hg_mono hα

/-- In the AWGN multiple access channel rate
allocation game, the set of constrained pure Nash equilibria coincides with the set of constrained
strong equilibria, and both equal the maximal face $\mathrm{Face}_{\max}(\mathcal{C})$. -/
theorem cor_pureNash_eq_constrainedStrongEquilibrium [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    {α : ι → ℝ | IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α} =
        {α : ι → ℝ | IsConstrainedStrongEquilibrium (subsetCapacity P h σ₀sq) g α} ∧
      {α : ι → ℝ | IsConstrainedStrongEquilibrium (subsetCapacity P h σ₀sq) g α} =
        maxFace (subsetCapacity P h σ₀sq) := by
  have hnash := prop_nashEquilibria_eq_maxFace hσ hP hh hg_mono hg_nonneg
  have hstrong :=
    setOf_isConstrainedStrongEquilibrium_eq_maxFace_of_pureNash_eq
      (fun i ↦ (hg_mono i).monotoneOn) hg_nonneg hnash
  exact ⟨hnash.trans hstrong.symm, hstrong⟩

end StrongEquilibrium

/-! ### Section 2.3.2: Constrained Potential Function for Local Interaction -/

section PotentialFunction

variable {ι : Type*}

/-- The total social welfare $\sum_{i \in \mathcal{N}} g_i(\alpha_i)$ of a rate profile $\alpha$. -/
def socialWelfare [Fintype ι] (g : ι → ℝ → ℝ) (α : ι → ℝ) : ℝ :=
  ∑ i : ι, g i (α i)

theorem socialWelfare_def [Fintype ι] (g : ι → ℝ → ℝ) (α : ι → ℝ) :
    socialWelfare g α = ∑ i : ι, g i (α i) :=
  by rfl

/-- A rate profile $\alpha$ is a social optimum in the capacity region $\mathcal{C}$ if
$\alpha \in \mathcal{C}$ and $\alpha$ maximizes the social welfare $\sum_i g_i(\alpha_i)$ over
$\mathcal{C}$. -/
def IsSocialOptimum [Fintype ι] (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) : Prop :=
  α ∈ capacityRegion C ∧ IsMaxOn (socialWelfare g) (capacityRegion C) α

theorem isSocialOptimum_def [Fintype ι] (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) :
    IsSocialOptimum C g α =
      (α ∈ capacityRegion C ∧ IsMaxOn (socialWelfare g) (capacityRegion C) α) :=
  by rfl

@[simp, grind =]
theorem isSocialOptimum_iff [Fintype ι] {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} :
    IsSocialOptimum C g α ↔
      α ∈ capacityRegion C ∧ IsMaxOn (socialWelfare g) (capacityRegion C) α :=
  by exact Iff.rfl

/-- The constrained potential function $V(\alpha) = \mathbf{1}_{\mathcal{C}}(\alpha) \sum_{i=1}^N
g_i(\alpha_i)$ for local interaction in the capacity region $\mathcal{C}$. -/
noncomputable def constrainedPotential [Fintype ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) : ℝ := by
  classical exact if α ∈ capacityRegion C then ∑ i : ι, g i (α i) else 0

theorem constrainedPotential_def [Fintype ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) :
    constrainedPotential C g α =
      by classical exact if α ∈ capacityRegion C then ∑ i : ι, g i (α i) else 0 :=
  by rfl

theorem constrainedPotential_of_mem [Fintype ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} (hα : α ∈ capacityRegion C) :
    constrainedPotential C g α = ∑ i : ι, g i (α i) := by
  classical simp [constrainedPotential, hα]

theorem constrainedPotential_of_notMem [Fintype ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} (hα : α ∉ capacityRegion C) :
    constrainedPotential C g α = 0 := by
  classical simp [constrainedPotential, hα]

/-- For every rate profile $\alpha$ (inside or outside $\mathcal{C}$), the constrained potential
$V(\alpha)$ equals the sum of individual indicator payoffs $\sum_i u_i(\alpha)$. -/
theorem constrainedPotential_eq_sum_macPayoff [Fintype ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) :
    constrainedPotential C g α = ∑ i : ι, macPayoff C g i α := by
  by_cases hα : α ∈ capacityRegion C
  · rw [constrainedPotential_of_mem hα]
    exact Finset.sum_congr rfl fun i _ ↦ (macPayoff_of_mem hα).symm
  · rw [constrainedPotential_of_notMem hα]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ macPayoff_of_notMem hα

/-- Exact potential difference identity: for any feasible rate profile
$\alpha \in \mathcal{C}$ and feasible unilateral update $(\beta_i, \alpha_{-i}) \in \mathcal{C}$,
$V(\alpha) - V(\beta_i, \alpha_{-i}) = g_i(\alpha_i) - g_i(\beta_i)$. -/
theorem constrainedPotential_sub_update [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} {i : ι} {βᵢ : ℝ}
    (hα : α ∈ capacityRegion C) (hβ : Function.update α i βᵢ ∈ capacityRegion C) :
    constrainedPotential C g α - constrainedPotential C g (Function.update α i βᵢ) =
      g i (α i) - g i βᵢ := by
  rw [constrainedPotential_of_mem hα, constrainedPotential_of_mem hβ]
  rw [← Finset.sum_erase_add Finset.univ (fun k ↦ g k (α k)) (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add Finset.univ
    (fun k ↦ g k (Function.update α i βᵢ k)) (Finset.mem_univ i)]
  rw [Function.update_self]
  have herase :
      ∑ k ∈ Finset.univ.erase i, g k (Function.update α i βᵢ k) =
        ∑ k ∈ Finset.univ.erase i, g k (α k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase]
  ring

/-- The constrained potential function $V$ is an exact constrained potential for the MAC payoffs
$u_i$: for all $\alpha \in \mathcal{C}$ and $(\beta_i, \alpha_{-i}) \in \mathcal{C}$,
$V(\alpha) - V(\beta_i, \alpha_{-i}) = u_i(\alpha) - u_i(\beta_i, \alpha_{-i})$. -/
theorem constrainedPotential_sub_update_eq_macPayoff_sub [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} {i : ι} {βᵢ : ℝ}
    (hα : α ∈ capacityRegion C) (hβ : Function.update α i βᵢ ∈ capacityRegion C) :
    constrainedPotential C g α - constrainedPotential C g (Function.update α i βᵢ) =
      macPayoff C g i α - macPayoff C g i (Function.update α i βᵢ) := by
  rw [constrainedPotential_sub_update hα hβ, macPayoff_of_mem hα, macPayoff_of_mem hβ,
    Function.update_self]

private lemma eventually_update_mem_capacityRegion_of_mem_interior [DecidableEq ι]
    {C : Finset ι → ℝ} {α : ι → ℝ} (hα : α ∈ interior (capacityRegion C)) (i : ι) :
    ∀ᶠ x in 𝓝 (α i), Function.update α i x ∈ capacityRegion C := by
  have hcont : Continuous (fun x : ℝ ↦ Function.update α i x) :=
    Continuous.update continuous_const i continuous_id
  have hnhds : capacityRegion C ∈ 𝓝 (Function.update α i (α i)) := by
    rw [Function.update_eq_self]
    exact mem_interior_iff_mem_nhds.mp hα
  exact hcont.continuousAt hnhds

/-- Partial derivative of the constrained potential function $V$ in the interior of the capacity
region $\mathcal{C}$: if $\alpha \in \mathrm{int}(\mathcal{C})$ and
$g_i$ has derivative $g'_i(\alpha_i)$ at $\alpha_i$, then
$x \mapsto V(x, \alpha_{-i})$ has derivative $g'_i(\alpha_i)$ at $\alpha_i$. -/
theorem hasDerivAt_constrainedPotential_update_of_mem_interior [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} {i : ι} {g'i : ℝ}
    (hα : α ∈ interior (capacityRegion C))
    (hg : HasDerivAt (g i) g'i (α i)) :
    HasDerivAt (fun x ↦ constrainedPotential C g (Function.update α i x)) g'i (α i) := by
  have hev :
      (fun x ↦ constrainedPotential C g (Function.update α i x)) =ᶠ[𝓝 (α i)]
        fun x ↦ g i x + ∑ k ∈ Finset.univ.erase i, g k (α k) := by
    filter_upwards [eventually_update_mem_capacityRegion_of_mem_interior hα i] with x hx
    rw [constrainedPotential_of_mem hx,
      ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have herase :
        ∑ k ∈ Finset.univ.erase i, g k (Function.update α i x k) =
          ∑ k ∈ Finset.univ.erase i, g k (α k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase, add_comm]
  exact (hg.add_const (∑ k ∈ Finset.univ.erase i, g k (α k))).congr_of_eventuallyEq hev

/-- Partial derivative of the individual payoff $u_i$ in the interior of the capacity region
$\mathcal{C}$: if $\alpha \in \mathrm{int}(\mathcal{C})$ and $g_i$ has
derivative $g'_i(\alpha_i)$ at $\alpha_i$, then $x \mapsto u_i(x, \alpha_{-i})$ has derivative
$g'_i(\alpha_i)$ at $\alpha_i$. -/
theorem hasDerivAt_macPayoff_update_of_mem_interior [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} {i : ι} {g'i : ℝ}
    (hα : α ∈ interior (capacityRegion C))
    (hg : HasDerivAt (g i) g'i (α i)) :
    HasDerivAt (fun x ↦ macPayoff C g i (Function.update α i x)) g'i (α i) := by
  have hev :
      (fun x ↦ macPayoff C g i (Function.update α i x)) =ᶠ[𝓝 (α i)] g i := by
    filter_upwards [eventually_update_mem_capacityRegion_of_mem_interior hα i] with x hx
    rw [macPayoff_of_mem hx, Function.update_self]
  exact hg.congr_of_eventuallyEq hev

/-- In the interior of the capacity region $\mathcal{C}$, the partial derivatives of $V$ and $u_i$
with respect to $\alpha_i$ both equal $g'_i(\alpha_i)$:
$\frac{\partial}{\partial \alpha_i} V(\alpha) = g'_i(\alpha_i) = \frac{\partial}{\partial \alpha_i}
u_i(\alpha)$. -/
theorem deriv_constrainedPotential_update_of_mem_interior [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} {i : ι} {g'i : ℝ}
    (hα : α ∈ interior (capacityRegion C))
    (hg : HasDerivAt (g i) g'i (α i)) :
    deriv (fun x ↦ constrainedPotential C g (Function.update α i x)) (α i) = g'i ∧
      deriv (fun x ↦ macPayoff C g i (Function.update α i x)) (α i) = g'i :=
  ⟨(hasDerivAt_constrainedPotential_update_of_mem_interior hα hg).deriv,
    (hasDerivAt_macPayoff_update_of_mem_interior hα hg).deriv⟩

/-- Every local maximizer
of the constrained potential function $V$ in the capacity region $\mathcal{C}$ is a constrained pure
Nash equilibrium whenever individual utilities $g_i$ are strictly increasing and nonnegative on
$[0, \infty)$. -/
theorem cor_localMax_constrainedPotential_isPureNash [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x)
    (hα : α ∈ capacityRegion C)
    (hloc : IsLocalMaxOn (constrainedPotential C g) (capacityRegion C) α) :
    IsConstrainedPureNash C g α := by
  rw [isConstrainedPureNash_iff]
  refine ⟨hα, fun i y ↦ ?_⟩
  by_cases hy : Function.update α i y ∈ capacityRegion C
  · rw [macPayoff_of_mem hy, macPayoff_of_mem hα, Function.update_self]
    by_contra hlt
    push Not at hlt
    have hy0 : 0 ≤ y := by simpa using hy.1 i
    have hαi_lt_y : α i < y := by
      by_contra hnot
      push Not at hnot
      exact not_le_of_gt hlt ((hg_mono i).monotoneOn hy0 (hα.1 i) hnot)
    let γ : ℝ → (ι → ℝ) := fun t ↦ (1 - t) • α + t • Function.update α i y
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = α := by simp [γ]
    have hγ_eq_update : ∀ t : ℝ, γ t = Function.update α i ((1 - t) * α i + t * y) := by
      intro t
      ext k
      by_cases hk : k = i
      · subst hk; simp [γ]
      · simp [γ, hk]
        ring
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ capacityRegion C := by
      intro t ht
      exact convex_capacityRegion C hα hy (by linarith [ht.2]) ht.1 (by ring)
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hloc
    have hγ_ev : ∀ᶠ t : ℝ in 𝓝 0,
        γ t ∈ capacityRegion C → constrainedPotential C g (γ t) ≤ constrainedPotential C g α := by
      have h1 : Filter.Tendsto γ (𝓝 0) (𝓝 α) := by
        simpa [hγ0] using hγ_cont.tendsto 0
      exact h1.eventually hloc
    rcases Metric.eventually_nhds_iff.mp hγ_ev with ⟨ε, hε_pos, hε⟩
    let t : ℝ := min (1 / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε_pos)
    have ht_le_one : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have ht_dist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
    have hγt_mem : γ t ∈ capacityRegion C := hγ_mem t ⟨ht_pos.le, ht_le_one⟩
    have hV_le : constrainedPotential C g (γ t) ≤ constrainedPotential C g α :=
      hε ht_dist hγt_mem
    rw [hγ_eq_update t] at hγt_mem hV_le
    have hV_sub := constrainedPotential_sub_update (g := g) hα hγt_mem
    have hg_le : g i ((1 - t) * α i + t * y) ≤ g i (α i) := by linarith
    have hcoord_nonneg : 0 ≤ (1 - t) * α i + t * y :=
      add_nonneg (mul_nonneg (by linarith) (hα.1 i)) (mul_nonneg ht_pos.le hy0)
    have hcoord_gt : α i < (1 - t) * α i + t * y := by nlinarith
    have hg_gt : g i (α i) < g i ((1 - t) * α i + t * y) :=
      hg_mono i (hα.1 i) hcoord_nonneg hcoord_gt
    linarith
  · rw [macPayoff_of_notMem hy, macPayoff_of_mem hα]
    exact hg_nonneg i (α i) (hα.1 i)

/-- A feasible profile $\alpha \in \mathcal{C}$ is a social optimum if and only if it is a global
maximizer of the constrained potential function $V$ on $\mathcal{C}$. -/
theorem isSocialOptimum_iff_isMaxOn_constrainedPotential [Fintype ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ} (hα : α ∈ capacityRegion C) :
    IsSocialOptimum C g α ↔ IsMaxOn (constrainedPotential C g) (capacityRegion C) α := by
  rw [isSocialOptimum_iff, and_iff_right hα, isMaxOn_iff, isMaxOn_iff]
  refine ⟨fun h β hβ ↦ ?_, fun h β hβ ↦ ?_⟩
  · rw [constrainedPotential_of_mem hβ, constrainedPotential_of_mem hα]
    exact h β hβ
  · have h' := h β hβ
    rwa [constrainedPotential_of_mem hβ, constrainedPotential_of_mem hα] at h'

/-- In the AWGN multiple
access channel rate allocation game, every global maximizer $\alpha \in \mathcal{C}$ of the
constrained potential function $V$ on $\mathcal{C}$ is both a constrained strong equilibrium and a
social optimum. -/
theorem cor_globalMax_constrainedPotential_isStrongAndSocialOpt [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x)
    (hα : α ∈ capacityRegion (subsetCapacity P h σ₀sq))
    (hmax : IsMaxOn (constrainedPotential (subsetCapacity P h σ₀sq) g)
      (capacityRegion (subsetCapacity P h σ₀sq)) α) :
    IsConstrainedStrongEquilibrium (subsetCapacity P h σ₀sq) g α ∧
      IsSocialOptimum (subsetCapacity P h σ₀sq) g α := by
  have hnash : IsConstrainedPureNash (subsetCapacity P h σ₀sq) g α :=
    cor_localMax_constrainedPotential_isPureNash hg_mono hg_nonneg hα hmax.isLocalMaxOn
  have hstrong : IsConstrainedStrongEquilibrium (subsetCapacity P h σ₀sq) g α := by
    have hcor := (cor_pureNash_eq_constrainedStrongEquilibrium hσ hP hh hg_mono hg_nonneg).1
    exact Set.ext_iff.mp hcor α |>.mp hnash
  exact ⟨hstrong, (isSocialOptimum_iff_isMaxOn_constrainedPotential hα).mpr hmax⟩

private lemma continuousOn_finset_sum_apply {s : Set (ι → ℝ)} (S : Finset ι)
    {f : ι → (ι → ℝ) → ℝ} (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun α : ι → ℝ ↦ ∑ i ∈ S, f i α) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Whenever the capacity region $\mathcal{C}$ is nonempty and the individual utility functions
$g_i$ are continuous on $[0, C_{\{i\}}]$, the constrained potential function $V$ attains a global
maximum on $\mathcal{C}$. -/
theorem exists_isMaxOn_constrainedPotential [Fintype ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ}
    (hne : (capacityRegion C).Nonempty)
    (hg_cont : ∀ i, ContinuousOn (g i) (Set.Icc 0 (C {i}))) :
    ∃ α ∈ capacityRegion C,
      IsMaxOn (constrainedPotential C g) (capacityRegion C) α ∧ IsSocialOptimum C g α := by
  have hcont_sw : ContinuousOn (socialWelfare g) (capacityRegion C) := by
    refine continuousOn_finset_sum_apply Finset.univ fun i _ ↦ ?_
    refine (hg_cont i).comp (continuous_apply i).continuousOn ?_
    intro α hα
    exact ⟨hα.1 i, le_singleton_of_mem_capacityRegion hα i⟩
  obtain ⟨α, hα_mem, hα_max⟩ := (isCompact_capacityRegion C).exists_isMaxOn hne hcont_sw
  have hV_max : IsMaxOn (constrainedPotential C g) (capacityRegion C) α :=
    (isSocialOptimum_iff_isMaxOn_constrainedPotential hα_mem).mp ⟨hα_mem, hα_max⟩
  exact ⟨α, hα_mem, hV_max, ⟨hα_mem, hα_max⟩⟩

end PotentialFunction

/-! ### Section 2.3.3: Strong Price of Anarchy and Price of Stability -/

section PriceOfAnarchy

variable {ι : Type*}

/-- The constrained strong price of anarchy ($\mathrm{CSPoA}$) of the rate allocation game, defined
as the ratio between the total payoff at the worst constrained strong equilibrium and the maximum
feasible total payoff over the capacity region $\mathcal{C}$. -/
noncomputable def constrainedStrongPoA [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) : ℝ :=
  sInf ((fun α ↦ ∑ i : ι, macPayoff C g i α) '' {α | IsConstrainedStrongEquilibrium C g α}) /
    sSup ((fun α ↦ ∑ i : ι, macPayoff C g i α) '' capacityRegion C)

theorem constrainedStrongPoA_def [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) :
    constrainedStrongPoA C g =
      sInf ((fun α ↦ ∑ i : ι, macPayoff C g i α) '' {α | IsConstrainedStrongEquilibrium C g α}) /
        sSup ((fun α ↦ ∑ i : ι, macPayoff C g i α) '' capacityRegion C) :=
  by rfl

/-- The optimistic price of anarchy of the best constrained strong equilibrium (price of stability,
$\mathrm{PoS}$), defined as the ratio between the total payoff at the best constrained strong
equilibrium and the maximum feasible total payoff over $\mathcal{C}$. -/
noncomputable def constrainedPoS [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) : ℝ :=
  sSup ((fun α ↦ ∑ i : ι, macPayoff C g i α) '' {α | IsConstrainedStrongEquilibrium C g α}) /
    sSup ((fun α ↦ ∑ i : ι, macPayoff C g i α) '' capacityRegion C)

theorem constrainedPoS_def [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) :
    constrainedPoS C g =
      sSup ((fun α ↦ ∑ i : ι, macPayoff C g i α) '' {α | IsConstrainedStrongEquilibrium C g α}) /
        sSup ((fun α ↦ ∑ i : ι, macPayoff C g i α) '' capacityRegion C) :=
  by rfl

/-- For the identity utility function
$g_i(x) = x$, whenever the maximal face $\mathrm{Face}_{\max}(\mathcal{C})$ is nonempty, coincides
with the set of constrained strong equilibria, and has positive sum capacity $C_{\mathcal{N}} > 0$,
every constrained strong equilibrium achieves the social optimum value $C_{\mathcal{N}}$ and the
constrained strong price of anarchy equals $1$. -/
theorem thm_constrainedStrongPoA_id_eq_one [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C : Finset ι → ℝ}
    (hne : (maxFace C).Nonempty)
    (hstrong_eq :
      {α : ι → ℝ | IsConstrainedStrongEquilibrium C (fun _ x ↦ x) α} = maxFace C)
    (hC_pos : 0 < C Finset.univ) :
    constrainedStrongPoA C (fun _ x ↦ x) = 1 := by
  rw [constrainedStrongPoA_def, hstrong_eq]
  let f : (ι → ℝ) → ℝ := fun α ↦ ∑ i : ι, macPayoff C (fun _ x ↦ x) i α
  have hf_maxFace : ∀ α ∈ maxFace C, f α = C Finset.univ := by
    intro α hα
    have hcongr : ∑ i : ι, macPayoff C (fun _ x ↦ x) i α = ∑ i : ι, α i :=
      Finset.sum_congr rfl fun i _ ↦ macPayoff_of_mem hα.1
    dsimp [f]
    rw [hcongr, hα.2]
  have himg_maxFace : f '' maxFace C = {C Finset.univ} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact hf_maxFace α hα
    · rintro rfl
      rcases hne with ⟨α₀, hα₀⟩
      exact ⟨α₀, hα₀, hf_maxFace α₀ hα₀⟩
  have hSup_cap : sSup (f '' capacityRegion C) = C Finset.univ := by
    rcases hne with ⟨α₀, hα₀⟩
    have hmem : C Finset.univ ∈ f '' capacityRegion C :=
      ⟨α₀, hα₀.1, hf_maxFace α₀ hα₀⟩
    have hub : ∀ y ∈ f '' capacityRegion C, y ≤ C Finset.univ := by
      rintro y ⟨α, hα, rfl⟩
      have hcongr : f α = ∑ i : ι, α i :=
        Finset.sum_congr rfl fun i _ ↦ macPayoff_of_mem hα
      rw [hcongr]
      exact sum_univ_le_of_mem_capacityRegion hα
    exact le_antisymm (csSup_le ⟨C Finset.univ, hmem⟩ hub) (le_csSup ⟨C Finset.univ, hub⟩ hmem)
  rw [himg_maxFace, csInf_singleton, hSup_cap, div_self hC_pos.ne']

/-- In the AWGN multiple access channel rate allocation
game with identity utility $g_i(x) = x$, nonempty user set $\mathcal{N}$, positive noise variance
$\sigma_0^2 > 0$, and positive powers and channel gains $P_i > 0, h_i > 0$, the constrained strong
price of anarchy equals $1$. -/
theorem thm_constrainedStrongPoA_awgn_id_eq_one [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h : ι → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 < P i) (hh : ∀ i, 0 < h i) :
    constrainedStrongPoA (subsetCapacity P h σ₀sq) (fun _ x ↦ x) = 1 := by
  have hP_nn : ∀ i, 0 ≤ P i := fun i ↦ (hP i).le
  have hh_nn : ∀ i, 0 ≤ h i := fun i ↦ (hh i).le
  have hne : (maxFace (subsetCapacity P h σ₀sq)).Nonempty :=
    nonempty_maxFace_awgn hσ hP_nn hh_nn
  have hstrong_eq :
      {α : ι → ℝ |
        IsConstrainedStrongEquilibrium (subsetCapacity P h σ₀sq) (fun _ x ↦ x) α} =
        maxFace (subsetCapacity P h σ₀sq) :=
    (cor_pureNash_eq_constrainedStrongEquilibrium hσ hP_nn hh_nn
      (fun _ ↦ strictMono_id.strictMonoOn (Set.Ici 0)) (fun _ _ hx ↦ hx)).2
  have hC_pos : 0 < subsetCapacity P h σ₀sq Finset.univ :=
    subsetCapacity_pos hσ (fun i _ ↦ hP i) (fun i _ ↦ hh i) Finset.univ_nonempty
  exact thm_constrainedStrongPoA_id_eq_one hne hstrong_eq hC_pos

/-- If a social optimum $\alpha^* \in
\mathcal{C}$ with positive social welfare $\sum_i g_i(\alpha^*_i) > 0$ is also a constrained strong
equilibrium, then the price of stability $\mathrm{PoS}$ equals $1$. -/
theorem thm_constrainedPoS_eq_one [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hstrong : IsConstrainedStrongEquilibrium C g α)
    (hopt : IsSocialOptimum C g α)
    (hpos : 0 < socialWelfare g α) :
    constrainedPoS C g = 1 := by
  rw [constrainedPoS_def]
  let f : (ι → ℝ) → ℝ := fun β ↦ ∑ i : ι, macPayoff C g i β
  have hf_eq : ∀ β ∈ capacityRegion C, f β = socialWelfare g β := by
    intro β hβ
    exact Finset.sum_congr rfl fun i _ ↦ macPayoff_of_mem hβ
  have hfα : f α = socialWelfare g α := hf_eq α hopt.1
  have hub_cap : ∀ y ∈ f '' capacityRegion C, y ≤ f α := by
    rintro y ⟨β, hβ, rfl⟩
    rw [hf_eq β hβ, hfα]
    exact hopt.2 hβ
  have hub_se : ∀ y ∈ f '' {β | IsConstrainedStrongEquilibrium C g β}, y ≤ f α := by
    rintro y ⟨β, hβ, rfl⟩
    exact hub_cap (f β) ⟨β, hβ.1, rfl⟩
  have hmem_se : f α ∈ f '' {β | IsConstrainedStrongEquilibrium C g β} := ⟨α, hstrong, rfl⟩
  have hmem_cap : f α ∈ f '' capacityRegion C := ⟨α, hopt.1, rfl⟩
  have hSup_se : sSup (f '' {β | IsConstrainedStrongEquilibrium C g β}) = f α :=
    le_antisymm (csSup_le ⟨f α, hmem_se⟩ hub_se) (le_csSup ⟨f α, hub_se⟩ hmem_se)
  have hSup_cap : sSup (f '' capacityRegion C) = f α :=
    le_antisymm (csSup_le ⟨f α, hmem_cap⟩ hub_cap) (le_csSup ⟨f α, hub_cap⟩ hmem_cap)
  rw [hSup_se, hSup_cap, hfα, div_self hpos.ne']

private lemma exists_mem_maxFace_ge [Fintype ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} (hσ : 0 < σ₀sq) (hP : ∀ i, 0 ≤ P i) (hh : ∀ i, 0 ≤ h i)
    {α : ι → ℝ} (hα : α ∈ awgnCapacityRegion P h σ₀sq) :
    ∃ β ∈ maxFace (subsetCapacity P h σ₀sq), ∀ i, α i ≤ β i := by
  classical
  let K : Set (ι → ℝ) := awgnCapacityRegion P h σ₀sq ∩ ⋂ i : ι, {β : ι → ℝ | α i ≤ β i}
  have hK_ne : K.Nonempty := ⟨α, hα, Set.mem_iInter.mpr fun _ ↦ Set.mem_ofPred_eq.mpr le_rfl⟩
  have hK_closed : IsClosed K :=
    (isClosed_capacityRegion _).inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
  have hK_compact : IsCompact K :=
    (isCompact_awgnCapacityRegion P h σ₀sq).of_isClosed_subset hK_closed fun _ h ↦ h.1
  have hsum_cont : ContinuousOn (fun β : ι → ℝ ↦ ∑ i : ι, β i) K := by
    have haux : ∀ S : Finset ι, ContinuousOn (fun β : ι → ℝ ↦ ∑ i ∈ S, β i) K := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert i t hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (continuous_apply i).continuousOn.add ih
    exact haux Finset.univ
  obtain ⟨β, ⟨hβ_mem, hαβ_mem⟩, hβ_max⟩ := hK_compact.exists_isMaxOn hK_ne hsum_cont
  have hαβ : ∀ k, α k ≤ β k := fun k ↦ Set.mem_ofPred_eq.mp (Set.mem_iInter.mp hαβ_mem k)
  refine ⟨β, ⟨hβ_mem, ?_⟩, hαβ⟩
  have hle : ∑ i : ι, β i ≤ subsetCapacity P h σ₀sq Finset.univ :=
    sum_le_of_mem_capacityRegion (by simp) hβ_mem Finset.univ
  by_contra hne
  obtain ⟨i, hi_lt⟩ :=
    exists_lt_maxFeasibleRate_of_sum_lt hσ hP hh hβ_mem (lt_of_le_of_ne hle hne)
  let y := maxFeasibleRate (subsetCapacity P h σ₀sq) i β
  have h0 : Function.update β i 0 ∈ awgnCapacityRegion P h σ₀sq :=
    update_zero_mem_capacityRegion hβ_mem i
  have hy_mem : y ∈ coupledActionSet (subsetCapacity P h σ₀sq) i β := by
    dsimp only [y]
    rw [← bestReplyRate_eq_maxFeasibleRate hσ hP hh h0]
    exact bestReplyRate_mem_coupledActionSet hσ hP hh h0
  have hupd_K : Function.update β i y ∈ K := by
    refine ⟨(mem_coupledActionSet_iff.mp hy_mem).2,
      Set.mem_iInter.mpr fun k ↦ Set.mem_ofPred_eq.mpr ?_⟩
    by_cases hk : k = i
    · subst hk; rw [Function.update_self]; exact (hαβ k).trans hi_lt.le
    · rw [Function.update_of_ne hk]; exact hαβ k
  have hmax_le := isMaxOn_iff.mp hβ_max _ hupd_K
  have hsum_upd : ∑ k : ι, Function.update β i y k = y + ∑ k ∈ Finset.univ.erase i, β k := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), Function.update_self, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦
      Function.update_of_ne (Finset.ne_of_mem_erase hk) y β
  have hsum_β := Finset.sum_erase_add Finset.univ β (Finset.mem_univ i)
  linarith

/-- In the AWGN multiple access channel rate allocation game with nonempty user set $\mathcal{N}$,
$\sigma_0^2 > 0$, $P_i > 0$, $h_i > 0$, and strictly increasing nonnegative utilities $g_i$ on
$[0, \infty)$, the price of stability equals $1$. -/
theorem thm_constrainedPoS_awgn_eq_one [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {g : ι → ℝ → ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 < P i) (hh : ∀ i, 0 < h i)
    (hg_mono : ∀ i, StrictMonoOn (g i) (Set.Ici 0))
    (hg_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ g i x) :
    constrainedPoS (subsetCapacity P h σ₀sq) g = 1 := by
  have hP_nn : ∀ i, 0 ≤ P i := fun i ↦ (hP i).le
  have hh_nn : ∀ i, 0 ≤ h i := fun i ↦ (hh i).le
  let C := subsetCapacity P h σ₀sq
  let f : (ι → ℝ) → ℝ := fun α ↦ ∑ i : ι, macPayoff C g i α
  obtain ⟨α₀, hα₀⟩ := nonempty_maxFace_awgn hσ hP_nn hh_nn
  have hα₀_se : IsConstrainedStrongEquilibrium C g α₀ :=
    thm_maxFace_isConstrainedStrongEquilibrium (fun i ↦ (hg_mono i).monotoneOn) hα₀
  have hbdd_cap : BddAbove (f '' capacityRegion C) := by
    refine ⟨∑ i : ι, g i (C {i}), ?_⟩
    rintro y ⟨α, hα, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [macPayoff_of_mem hα]
    have hle := le_singleton_of_mem_capacityRegion hα i
    exact (hg_mono i).monotoneOn (hα.1 i) ((hα.1 i).trans hle) hle
  have hbdd_se : BddAbove (f '' {α | IsConstrainedStrongEquilibrium C g α}) :=
    hbdd_cap.mono (Set.image_mono fun _ h ↦ h.1)
  have hne_se : (f '' {α | IsConstrainedStrongEquilibrium C g α}).Nonempty :=
    ⟨f α₀, α₀, hα₀_se, rfl⟩
  have hne_cap : (f '' capacityRegion C).Nonempty := ⟨f α₀, α₀, hα₀.1, rfl⟩
  have hSup_eq :
      sSup (f '' {α | IsConstrainedStrongEquilibrium C g α}) = sSup (f '' capacityRegion C) := by
    refine le_antisymm (csSup_le_csSup hbdd_cap hne_se (Set.image_mono fun _ h ↦ h.1)) ?_
    refine csSup_le hne_cap ?_
    rintro y ⟨α, hα, rfl⟩
    obtain ⟨β, hβ_mf, hαβ⟩ := exists_mem_maxFace_ge hσ hP_nn hh_nn hα
    have hβ_se : IsConstrainedStrongEquilibrium C g β :=
      thm_maxFace_isConstrainedStrongEquilibrium (fun i ↦ (hg_mono i).monotoneOn) hβ_mf
    have hf_le : f α ≤ f β := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [macPayoff_of_mem hα, macPayoff_of_mem hβ_mf.1]
      exact (hg_mono i).monotoneOn (hα.1 i) (hβ_mf.1.1 i) (hαβ i)
    exact hf_le.trans (le_csSup hbdd_se ⟨β, hβ_se, rfl⟩)
  have hC_pos : 0 < C Finset.univ :=
    subsetCapacity_pos hσ (fun i _ ↦ hP i) (fun i _ ↦ hh i) Finset.univ_nonempty
  have hex_pos : ∃ i : ι, 0 < α₀ i := by
    by_contra hnot
    push Not at hnot
    have hsum_nonpos : ∑ i : ι, α₀ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnot i
    linarith [hα₀.2]
  rcases hex_pos with ⟨i₀, hi₀_pos⟩
  have hgi₀_pos : 0 < g i₀ (α₀ i₀) :=
    lt_of_le_of_lt (hg_nonneg i₀ 0 le_rfl)
      (hg_mono i₀ (le_rfl : (0 : ℝ) ≤ 0) hi₀_pos.le hi₀_pos)
  have hfα₀_pos : 0 < f α₀ := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [macPayoff_of_mem hα₀.1]; exact hg_nonneg i (α₀ i) (hα₀.1.1 i)
    · rw [macPayoff_of_mem hα₀.1]; exact hgi₀_pos
  have hSup_pos : 0 < sSup (f '' capacityRegion C) :=
    lt_of_lt_of_le hfα₀_pos (le_csSup hbdd_cap ⟨α₀, hα₀.1, rfl⟩)
  rw [constrainedPoS_def, hSup_eq, div_self hSup_pos.ne']

/-- For non-identity utilities $g_i \ne \mathrm{id}$, the constrained strong price of anarchy can be
strictly less than $1$: on $\iota = \mathrm{Fin}\,2$ with $P_i = h_i = \sigma_0^2 = 1$ and
$g_0(x) = x, g_1(x) = 10 x$, both maximal-face corners are constrained strong equilibria with
distinct social welfare, yielding $0 < \mathrm{CSPoA} < 1$. -/
theorem exists_constrainedStrongPoA_lt_one :
    let P : Fin 2 → ℝ := fun _ ↦ 1
    let h : Fin 2 → ℝ := fun _ ↦ 1
    let C := subsetCapacity P h 1
    let g : Fin 2 → ℝ → ℝ := ![fun x ↦ x, fun x ↦ 10 * x]
    0 < constrainedStrongPoA C g ∧ constrainedStrongPoA C g < 1 := by
  dsimp only
  set P : Fin 2 → ℝ := fun _ ↦ 1
  set h : Fin 2 → ℝ := fun _ ↦ 1
  set C := subsetCapacity P h 1
  set g : Fin 2 → ℝ → ℝ := ![fun x ↦ x, fun x ↦ 10 * x]
  have hC0 : C {0} = Real.log 2 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
  have hC1 : C {1} = Real.log 2 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
  have hC01 : C {0, 1} = Real.log 3 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
  have huniv_eq : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hCuniv : C Finset.univ = Real.log 3 := by rw [huniv_eq, hC01]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog3_lt_2log2 : Real.log 3 < 2 * Real.log 2 := by
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [h4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hpair_mem : ∀ a b : ℝ, 0 ≤ a → a ≤ Real.log 2 → 0 ≤ b → b ≤ Real.log 2 →
      a + b = Real.log 3 → ![a, b] ∈ maxFace C := by
    intro a b ha0 ha2 hb0 hb2 hab
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [ha0, hb0], fun Ω hΩ ↦ ?_⟩,
      by simp [Fin.sum_univ_two, hCuniv, hab]⟩
    have hcases : Ω = {0} ∨ Ω = {1} ∨ Ω = {0, 1} := by
      revert Ω hΩ; decide
    rcases hcases with rfl | rfl | rfl
    · simp [hC0, ha2]
    · simp [hC1, hb2]
    · rw [Finset.sum_pair (by decide), hC01]; simp; linarith
  let α₁ : Fin 2 → ℝ := ![Real.log 2, Real.log 3 - Real.log 2]
  let α₂ : Fin 2 → ℝ := ![Real.log 3 - Real.log 2, Real.log 2]
  have hα₁_mf : α₁ ∈ maxFace C :=
    hpair_mem (Real.log 2) (Real.log 3 - Real.log 2) hlog2_pos.le le_rfl
      (by linarith) (by linarith) (by ring)
  have hα₂_mf : α₂ ∈ maxFace C :=
    hpair_mem (Real.log 3 - Real.log 2) (Real.log 2) (by linarith) (by linarith)
      hlog2_pos.le le_rfl (by ring)
  have hg_mono : ∀ i : Fin 2, MonotoneOn (g i) (Set.Ici 0) := fun i ↦ by
    fin_cases i
    · exact monotoneOn_id
    · intro x _ y _ hxy; dsimp [g]; linarith
  have hα₁_se : IsConstrainedStrongEquilibrium C g α₁ :=
    thm_maxFace_isConstrainedStrongEquilibrium hg_mono hα₁_mf
  have hα₂_se : IsConstrainedStrongEquilibrium C g α₂ :=
    thm_maxFace_isConstrainedStrongEquilibrium hg_mono hα₂_mf
  let f : (Fin 2 → ℝ) → ℝ := fun α ↦ ∑ i : Fin 2, macPayoff C g i α
  have hf_eq : ∀ α ∈ capacityRegion C, f α = α 0 + 10 * α 1 := fun α hα ↦ by
    simp only [f, Fin.sum_univ_two, macPayoff_of_mem hα, g, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hf₁_eq : f α₁ = 10 * Real.log 3 - 9 * Real.log 2 := by
    rw [hf_eq α₁ hα₁_mf.1]; simp only [α₁, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hf₂_eq : f α₂ = Real.log 3 + 9 * Real.log 2 := by
    rw [hf_eq α₂ hα₂_mf.1]; simp only [α₂, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hf_nonneg : ∀ α : Fin 2 → ℝ, 0 ≤ f α := fun α ↦ by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hα : α ∈ capacityRegion C
    · rw [macPayoff_of_mem hα]; fin_cases i <;> dsimp [g] <;> linarith [hα.1 0, hα.1 1]
    · rw [macPayoff_of_notMem hα]
  have hbdd_below_se : BddBelow (f '' {α | IsConstrainedStrongEquilibrium C g α}) :=
    ⟨0, by rintro y ⟨α, _, rfl⟩; exact hf_nonneg α⟩
  have hbdd_above_cap : BddAbove (f '' capacityRegion C) := by
    refine ⟨g 0 (C {0}) + g 1 (C {1}), ?_⟩
    rintro y ⟨α, hα, rfl⟩
    rw [hf_eq α hα]
    have h0 := le_singleton_of_mem_capacityRegion hα 0
    have h1 := le_singleton_of_mem_capacityRegion hα 1
    dsimp [g]; linarith
  have hse_eq_mf : {α | IsConstrainedStrongEquilibrium C g α} = maxFace C := by
    refine setOf_isConstrainedStrongEquilibrium_eq_maxFace_of_pureNash_eq hg_mono
      (fun i x hx ↦ by fin_cases i <;> dsimp [g] <;> linarith) ?_
    exact prop_nashEquilibria_eq_maxFace one_pos (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun i ↦ by
        fin_cases i
        · exact strictMonoOn_id
        · intro x _ y _ hxy; dsimp [g]; linarith)
      (fun i x hx ↦ by fin_cases i <;> dsimp [g] <;> linarith)
  have hne_se : (f '' {α | IsConstrainedStrongEquilibrium C g α}).Nonempty :=
    ⟨f α₁, α₁, hα₁_se, rfl⟩
  have hInf_pos : 0 < sInf (f '' {α | IsConstrainedStrongEquilibrium C g α}) := by
    refine lt_of_lt_of_le (by linarith : 0 < Real.log 3) (le_csInf hne_se ?_)
    rintro y ⟨α, hα, rfl⟩
    have hmf : α ∈ maxFace C := hse_eq_mf ▸ hα
    rw [hf_eq α hmf.1]
    have hsum : α 0 + α 1 = Real.log 3 := by simpa [Fin.sum_univ_two, hCuniv] using hmf.2
    linarith [hmf.1.1 0, hmf.1.1 1]
  have hInf_le : sInf (f '' {α | IsConstrainedStrongEquilibrium C g α}) ≤ f α₁ :=
    csInf_le hbdd_below_se ⟨α₁, hα₁_se, rfl⟩
  have hle_Sup : f α₂ ≤ sSup (f '' capacityRegion C) :=
    le_csSup hbdd_above_cap ⟨α₂, hα₂_mf.1, rfl⟩
  have hf_lt : f α₁ < f α₂ := by rw [hf₁_eq, hf₂_eq]; linarith
  have hInf_lt_Sup :
      sInf (f '' {α | IsConstrainedStrongEquilibrium C g α}) < sSup (f '' capacityRegion C) :=
    lt_of_le_of_lt hInf_le (lt_of_lt_of_le hf_lt hle_Sup)
  have hSup_pos : 0 < sSup (f '' capacityRegion C) := lt_trans hInf_pos hInf_lt_Sup
  rw [constrainedStrongPoA_def]
  exact ⟨div_pos hInf_pos hSup_pos, (div_lt_one hSup_pos).mpr hInf_lt_Sup⟩

end PriceOfAnarchy


end Papers.arxiv_1103_2496
