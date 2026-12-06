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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_1103_2496.PureNashEquilibrium

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Symmetric Equilibria, Evolutionarily Stable Strategies, and Mixed Capacity Region

This module formalizes Section 2.5 (through Section 2.5.1, together with the mixed payoff of
Section 2) of Quanyan Zhu, Hamidou Tembine, and Tamer Başar,
*Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`): symmetric AWGN MAC rate
feasibility, uniqueness of the symmetric pure Nash equilibrium $r^* = C_{\mathcal{N}} / N$,
uniqueness of the pure constrained evolutionarily stable strategy (ESS), the mixed capacity region
$\mathcal{M}(\mathcal{C})$, and the symmetric mixed-strategy payoff formula $F(a, \mu)$.

## Main declarations

* `symmetricEqRate`, `const_mem_awgnCapacityRegion_iff`, `prop_const_isConstrainedPureNash_iff`,
  `prop_existsUnique_symmetric_pureNash`: Symmetric equal-share rate $r^* = C_{\mathcal{N}} / N$
  and unique symmetric pure Nash equilibrium characterization.
* `postEntrySymmetricProfile`, `IsConstrainedESS`, `thm_isConstrainedESS_iff`,
  `existsUnique_isConstrainedESS`, `counterexample_unrestricted_ess_conjunction_empty`:
  Constrained evolutionarily stable strategy characterization and uniqueness.
* `mixedCapacityRegion`, `const_mem_mixedCapacityRegion_awgn_iff`, `expectedMixedPayoff`,
  `opponentFeasibleSlice`, `symmetricActionPayoff`, `lem_symmetricActionPayoff_eq`,
  `lem_symmetricActionPayoff_eq_meanBound_indicator`,
  `lem_symmetricActionPayoff_dirac_eq_meanBound_indicator`,
  `counterexample_lem_mixedPayoff_indicator`: Mixed capacity region $\mathcal{M}(\mathcal{C})$,
  opponent feasible slice $\mathcal{D}_a$, and expected payoff formula $F(a, \mu)$.

## Source correspondence

* Section 2 (lines 195–202 of `ISDG2010v3.tex`, `arXiv:1103.2496v1`): `expectedMixedPayoff`,
  `expectedMixedPayoff_eq_setIntegral_capacityRegion`.
* Section 2.5 (lines 377–397): `symmetricEqRate`,
  `card_mul_symmetricEqRate_le_subsetCapacity`, `card_mul_symmetricEqRate_lt_subsetCapacity`,
  `const_mem_awgnCapacityRegion_iff`, `minGuaranteedRate_univ_le_symmetricEqRate`,
  `prop_const_isConstrainedPureNash_iff`, `prop_existsUnique_symmetric_pureNash`,
  `prop_dirac_const_isConstrainedPureNash_iff`, `postEntrySymmetricProfile`, `IsConstrainedESS`,
  `thm_isConstrainedESS_iff`, `existsUnique_isConstrainedESS`.
* Section 2.5.1 (Eq. (8), lines 404–426): `mixedCapacityRegion`,
  `integral_sum_pi_eq_sum_integral`, `const_mem_mixedCapacityRegion_awgn_iff`,
  `symmetricEqRate_lt_subsetCapacity_singleton`, `opponentFeasibleSlice`,
  `opponentFeasibleSlice_eq_residual`, `opponentFeasibleSlice_eq_of_le_minGuaranteedRate`,
  `symmetricActionPayoff`, `symmetricActionPayoff_eq_expectedMixedPayoff_dirac`,
  `lem_symmetricActionPayoff_eq`, `lem_symmetricActionPayoff_eq_meanBound_indicator`,
  `lem_symmetricActionPayoff_dirac_eq_meanBound_indicator`.

## Formalization Notes

* Lines 388–390: requiring $r_\varepsilon \in \mathcal{C}$ for all $m \ne r$ leaves no constrained
  ESS in $[0, C_{\{1\}}]$ for $N \ge 2$ (`counterexample_unrestricted_ess_conjunction_empty`);
  following lines 395–396, `IsConstrainedESS` quantifies over feasible invasions
  ($r_\varepsilon \in \mathcal{C}$ for small $\varepsilon > 0$).
* Line 415: $(m - 1)\mathbb{E}(\mu)$ means $(N - 1)\mathbb{E}(\mu)$, and the
  $[0, C_{\mathcal{N}} - (N - 1)\mathbb{E}(\mu)]$ indicator matches $F(a, \mu)$ when
  $a \le C_{\mathcal{N}} - (N - 1)\mathbb{E}(\mu)$ (line 406) or $\mu = \delta_r$, whereas a
  two-point feasible distribution $\mu$ can have $F(a, \mu) > 0$ above that bound
  (`counterexample_lem_mixedPayoff_indicator`).
-/

public section

namespace Papers.arxiv_1103_2496

open MeasureTheory
open scoped BigOperators ENNReal Topology

variable {ι : Type*}

/-! ### Symmetric AWGN MAC Rates and Unique Symmetric Pure Nash Equilibrium -/

/-- The capacity region $\mathcal{C}$ is downward closed in the nonnegative orthant. -/
theorem mem_capacityRegion_of_le {C : Finset ι → ℝ} {α β : ι → ℝ}
    (hβ0 : ∀ i, 0 ≤ β i) (hβα : ∀ i, β i ≤ α i) (hα : α ∈ capacityRegion C) :
    β ∈ capacityRegion C :=
  ⟨hβ0, fun Ω hΩ ↦ le_trans (Finset.sum_le_sum fun i _ ↦ hβα i) (hα.2 Ω hΩ)⟩

private lemma update_const_mem_capacityRegion [DecidableEq ι] {C : Finset ι → ℝ} {b x y : ℝ}
    (hb : (fun _ : ι ↦ b) ∈ capacityRegion C) (hx : 0 ≤ x ∧ x ≤ b) (hy : 0 ≤ y ∧ y ≤ b) (i : ι) :
    Function.update (fun _ : ι ↦ x) i y ∈ capacityRegion C :=
  mem_capacityRegion_of_le (fun k ↦ by by_cases hk : k = i <;> simp [hk, hx.1, hy.1])
    (fun k ↦ by by_cases hk : k = i <;> simp [hk, hx.2, hy.2]) hb

/-- Symmetric equal-share rate $r^* = \frac{1}{N} \log(1 + N \frac{P h}{\sigma_0^2})$. -/
noncomputable def symmetricEqRate (P h σ₀sq : ℝ) (N : ℕ) : ℝ :=
  Real.log (1 + (N : ℝ) * (P * h / σ₀sq)) / (N : ℝ)

theorem symmetricEqRate_def (P h σ₀sq : ℝ) (N : ℕ) :
    symmetricEqRate P h σ₀sq N = Real.log (1 + (N : ℝ) * (P * h / σ₀sq)) / (N : ℝ) := by rfl

/-- Dividing the homogeneous grand-coalition capacity $C_{\mathcal{N}}$ by $|\iota|$ yields
`symmetricEqRate`. -/
theorem subsetCapacity_const_univ_div_card [Fintype ι] (P h σ₀sq : ℝ) :
    subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq Finset.univ / (Fintype.card ι : ℝ) =
      symmetricEqRate P h σ₀sq (Fintype.card ι) := by
  rw [subsetCapacity_const, Finset.card_univ, symmetricEqRate_def]

/-- Nonnegativity of `symmetricEqRate` for $\sigma_0^2 > 0$, $P \ge 0$, and $h \ge 0$. -/
theorem symmetricEqRate_nonneg {P h σ₀sq : ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h) (N : ℕ) :
    0 ≤ symmetricEqRate P h σ₀sq N := by
  have hc : 0 ≤ (N : ℝ) * (P * h / σ₀sq) :=
    mul_nonneg (Nat.cast_nonneg N) (div_nonneg (mul_nonneg hP hh) hσ.le)
  exact div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg N)

/-- Strict positivity of `symmetricEqRate` for $\sigma_0^2 > 0$, $P > 0$, $h > 0$, and $N > 0$. -/
theorem symmetricEqRate_pos {P h σ₀sq : ℝ} {N : ℕ}
    (hσ : 0 < σ₀sq) (hP : 0 < P) (hh : 0 < h) (hN : 0 < N) : 0 < symmetricEqRate P h σ₀sq N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc : 0 < (N : ℝ) * (P * h / σ₀sq) := mul_pos hN_pos (div_pos (mul_pos hP hh) hσ)
  exact div_pos (Real.log_pos (by linarith)) hN_pos

private lemma mul_div_log_lt_of_pos {c : ℝ} {k n : ℕ} (hc : 0 < c) (hk : 0 < k) (hkn : k < n) :
    (k : ℝ) * (Real.log (1 + (n : ℝ) * c) / (n : ℝ)) < Real.log (1 + (k : ℝ) * c) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hk hkn)
  let t : ℝ := (k : ℝ) / (n : ℝ)
  have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn))
  have hy : 1 + (n : ℝ) * c ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [mul_pos hn_pos hc])
  have hne : (1 : ℝ) ≠ 1 + (n : ℝ) * c := by linarith [mul_pos hn_pos hc]
  have hconc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr one_pos) hy hne
    ht1 (div_pos hk_pos hn_pos) (by ring)
  have hcomb : (1 - t) • (1 : ℝ) + t • (1 + (n : ℝ) * c) = 1 + (k : ℝ) * c := by
    simp only [smul_eq_mul, t]; have := hn_pos.ne'; field_simp; ring
  rw [hcomb, smul_eq_mul, smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  exact (by simp only [t]; ring : (k : ℝ) * (Real.log (1 + (n : ℝ) * c) / (n : ℝ)) =
    t * Real.log (1 + (n : ℝ) * c)).trans_lt hconc

private lemma mul_div_log_le_of_nonneg {c : ℝ} {k n : ℕ} (hc : 0 ≤ c) (hkn : k ≤ n) :
    (k : ℝ) * (Real.log (1 + (n : ℝ) * c) / (n : ℝ)) ≤ Real.log (1 + (k : ℝ) * c) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hk_pos).ne']
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  exact (mul_div_log_lt_of_pos hc_pos hk_pos hkn_lt).le

/-- Concavity bound $|\Omega| \cdot \frac{C_{\mathcal{N}}}{|\iota|} \le C_\Omega$. -/
theorem card_mul_symmetricEqRate_le_subsetCapacity [Fintype ι] {P h σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h) (Ω : Finset ι) :
    (Ω.card : ℝ) * symmetricEqRate P h σ₀sq (Fintype.card ι) ≤
      subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq Ω := by
  rw [subsetCapacity_const, symmetricEqRate_def]
  exact mul_div_log_le_of_nonneg (div_nonneg (mul_nonneg hP hh) hσ.le) (Finset.card_le_univ Ω)

/-- Strict concavity slackness $|\Omega| \cdot \frac{C_{\mathcal{N}}}{|\iota|} < C_\Omega$ for
proper nonempty coalitions when $P, h, \sigma_0^2 > 0$. -/
theorem card_mul_symmetricEqRate_lt_subsetCapacity [Fintype ι] {P h σ₀sq : ℝ} {Ω : Finset ι}
    (hσ : 0 < σ₀sq) (hP : 0 < P) (hh : 0 < h) (hΩ : Ω.Nonempty) (hproper : Ω ≠ Finset.univ) :
    (Ω.card : ℝ) * symmetricEqRate P h σ₀sq (Fintype.card ι) <
      subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq Ω := by
  rw [subsetCapacity_const, symmetricEqRate_def]
  exact mul_div_log_lt_of_pos (div_pos (mul_pos hP hh) hσ) (Finset.card_pos.mpr hΩ)
    (Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Ω, hproper⟩))

/-- For $|\iota| \ge 2$ with $P, h, \sigma_0^2 > 0$, $C_{\mathcal{N}} / N < C_{\{i\}}$. -/
theorem symmetricEqRate_lt_subsetCapacity_singleton [Fintype ι] {P h σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : 0 < P) (hh : 0 < h) (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    symmetricEqRate P h σ₀sq (Fintype.card ι) <
      subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq {i} := by
  have hne : ({i} : Finset ι) ≠ Finset.univ := fun heq ↦ by
    have := congrArg Finset.card heq; simp only [Finset.card_singleton, Finset.card_univ] at this
    omega
  simpa using card_mul_symmetricEqRate_lt_subsetCapacity hσ hP hh (Finset.singleton_nonempty i) hne

/-- Symmetric AWGN feasibility: $(r, \ldots, r) \in \mathcal{C}$ iff $0 \le r \le C_{\mathcal{N}}
/ N$. -/
theorem const_mem_awgnCapacityRegion_iff [Fintype ι] [Nonempty ι] {P h σ₀sq r : ℝ}
    (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h) :
    (fun _ : ι ↦ r) ∈ awgnCapacityRegion (fun _ ↦ P) (fun _ ↦ h) σ₀sq ↔
      0 ≤ r ∧ r ≤ symmetricEqRate P h σ₀sq (Fintype.card ι) := by
  rw [mem_awgnCapacityRegion_iff]
  refine ⟨fun ⟨hr0, hsum⟩ ↦ ?_, fun ⟨hr0, hr_le⟩ ↦ ⟨fun _ ↦ hr0, fun Ω _ ↦ ?_⟩⟩
  · let i₀ : ι := Classical.arbitrary ι
    have huniv := hsum Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, subsetCapacity_const] at huniv
    exact ⟨hr0 i₀, by
      rwa [symmetricEqRate_def, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]⟩
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg Ω.card))
      (card_mul_symmetricEqRate_le_subsetCapacity hσ hP hh Ω)

/-- The equal-share profile $(r^*, \ldots, r^*)$ lies on $\mathrm{Face}_{\max}(\mathcal{C})$. -/
theorem const_symmetricEqRate_mem_maxFace [Fintype ι] [Nonempty ι] {P h σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h) :
    (fun _ : ι ↦ symmetricEqRate P h σ₀sq (Fintype.card ι)) ∈
      maxFace (subsetCapacity (fun _ ↦ P) (fun _ ↦ h) σ₀sq) := by
  rw [mem_maxFace_iff, ← awgnCapacityRegion_def, const_mem_awgnCapacityRegion_iff hσ hP hh]
  refine ⟨⟨symmetricEqRate_nonneg hσ hP hh _, le_rfl⟩, ?_⟩
  rw [Finset.sum_const, subsetCapacity_const, Finset.card_univ, nsmul_eq_mul, symmetricEqRate_def,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']

/-- In a homogeneous AWGN MAC, $r_{i,\mathcal{N}} \le C_{\mathcal{N}} / N$. -/
theorem minGuaranteedRate_univ_le_symmetricEqRate [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq : ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h) (i : ι) :
    minGuaranteedRate (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq i Finset.univ ≤
      symmetricEqRate P h σ₀sq (Fintype.card ι) :=
  minGuaranteedRate_le_of_mem_maxFace hσ (fun _ ↦ hP) (fun _ ↦ hh)
    (const_symmetricEqRate_mem_maxFace hσ hP hh) i

/-- A symmetric profile $(r, \ldots, r)$ is a constrained pure Nash equilibrium of the homogeneous
AWGN MAC rate game if and only if $r = C_{\mathcal{N}} / N$. -/
theorem prop_const_isConstrainedPureNash_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq r : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) :
    IsConstrainedPureNash (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) (fun _ ↦ g)
        (fun _ ↦ r) ↔ r = symmetricEqRate P h σ₀sq (Fintype.card ι) := by
  have heq := Set.ext_iff.mp (prop_nashEquilibria_eq_maxFace (P := fun _ : ι ↦ P)
    (h := fun _ ↦ h) (g := fun _ ↦ g) hσ (fun _ ↦ hP) (fun _ ↦ hh) (fun _ ↦ hg_mono)
    (fun _ ↦ hg_nonneg)) (fun _ ↦ r)
  simp only [Set.mem_ofPred_eq] at heq; rw [heq]
  refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun h ↦ h ▸ const_symmetricEqRate_mem_maxFace hσ hP hh⟩
  rw [Finset.sum_const, subsetCapacity_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rwa [symmetricEqRate_def, eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos).ne', mul_comm]

/-- Existence and uniqueness of the symmetric constrained pure Nash equilibrium rate. -/
theorem prop_existsUnique_symmetric_pureNash [Finite ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) :
    ∃! r : ℝ, IsConstrainedPureNash (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq)
      (fun _ ↦ g) (fun _ ↦ r) := by
  let _ := Fintype.ofFinite ι
  exact ⟨symmetricEqRate P h σ₀sq (Fintype.card ι),
    (prop_const_isConstrainedPureNash_iff hσ hP hh hg_mono hg_nonneg).mpr rfl,
    fun _ hr ↦ (prop_const_isConstrainedPureNash_iff hσ hP hh hg_mono hg_nonneg).mp hr⟩

/-- Dirac-measure formulation of the unique symmetric pure Nash equilibrium. -/
theorem prop_dirac_const_isConstrainedPureNash_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq r : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) :
    (∃ α : ι → ℝ, (∀ i, Measure.dirac r = Measure.dirac (α i)) ∧
        IsConstrainedPureNash (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) (fun _ ↦ g) α) ↔
      Measure.dirac r = Measure.dirac (symmetricEqRate P h σ₀sq (Fintype.card ι)) := by
  have hinj : ∀ x y : ℝ, Measure.dirac x = Measure.dirac y → x = y := fun x y hxy ↦ by
    by_contra hne
    simpa [Measure.dirac_apply' _ (measurableSet_singleton y), hne] using congrArg (· {y}) hxy
  refine ⟨fun ⟨α, hα, hn⟩ ↦ ?_, fun hd ↦ ⟨fun _ ↦ r, fun _ ↦ rfl,
    (prop_const_isConstrainedPureNash_iff hσ hP hh hg_mono hg_nonneg).mpr (hinj _ _ hd)⟩⟩
  have hα_eq : α = fun _ ↦ r := funext fun i ↦ (hinj r (α i) (hα i)).symm
  rw [hα_eq, prop_const_isConstrainedPureNash_iff hσ hP hh hg_mono hg_nonneg] at hn
  exact hn ▸ rfl

/-! ### Constrained Evolutionarily Stable Strategy (ESS) -/

/-- Post-entry symmetric profile $r_\varepsilon = \varepsilon m + (1 - \varepsilon) r$. -/
def postEntrySymmetricProfile (r m ε : ℝ) : ι → ℝ := fun _ ↦ ε * m + (1 - ε) * r

theorem postEntrySymmetricProfile_def (r m ε : ℝ) :
    postEntrySymmetricProfile (ι := ι) r m ε = fun _ ↦ ε * m + (1 - ε) * r := by rfl

@[simp, grind =]
theorem postEntrySymmetricProfile_apply (r m ε : ℝ) (i : ι) :
    postEntrySymmetricProfile r m ε i = ε * m + (1 - ε) * r := by rfl

/-- Constrained evolutionarily stable strategy (ESS). -/
def IsConstrainedESS [DecidableEq ι] (C : Finset ι → ℝ) (g : ℝ → ℝ) (r : ℝ) : Prop :=
  (fun _ : ι ↦ r) ∈ capacityRegion C ∧ ∀ m : ℝ, m ≠ r →
    (∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, postEntrySymmetricProfile r m ε ∈ capacityRegion C) →
    ∃ ε_m > 0, ∀ ε ∈ Set.Ioo 0 ε_m, postEntrySymmetricProfile r m ε ∈ capacityRegion C ∧ ∀ i : ι,
      macPayoff C (fun _ ↦ g) i (Function.update (postEntrySymmetricProfile r m ε) i m) <
        macPayoff C (fun _ ↦ g) i (Function.update (postEntrySymmetricProfile r m ε) i r)

@[simp, grind =]
theorem isConstrainedESS_iff [DecidableEq ι] {C : Finset ι → ℝ} {g : ℝ → ℝ} {r : ℝ} :
    IsConstrainedESS C g r ↔
      (fun _ : ι ↦ r) ∈ capacityRegion C ∧ ∀ m : ℝ, m ≠ r →
        (∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, postEntrySymmetricProfile r m ε ∈ capacityRegion C) →
        ∃ ε_m > 0, ∀ ε ∈ Set.Ioo 0 ε_m,
          postEntrySymmetricProfile r m ε ∈ capacityRegion C ∧ ∀ i : ι,
            macPayoff C (fun _ ↦ g) i (Function.update (postEntrySymmetricProfile r m ε) i m) <
              macPayoff C (fun _ ↦ g) i (Function.update (postEntrySymmetricProfile r m ε) i r) :=
  by exact Iff.rfl

private lemma rStar_beats_lt_postEntry [DecidableEq ι] {C : Finset ι → ℝ} {g : ℝ → ℝ}
    {r rStar ε : ℝ} (hg_mono : StrictMonoOn g (Set.Ici 0))
    (hrStar_mem : (fun _ : ι ↦ rStar) ∈ capacityRegion C)
    (hr0 : 0 ≤ r) (hr_lt : r < rStar) (hε0 : 0 < ε) (hε1 : ε < 1) (i : ι) :
    macPayoff C (fun _ ↦ g) i (Function.update (postEntrySymmetricProfile r rStar ε) i r) <
      macPayoff C (fun _ ↦ g) i
        (Function.update (postEntrySymmetricProfile r rStar ε) i rStar) := by
  have hrε : 0 ≤ ε * rStar + (1 - ε) * r ∧ ε * rStar + (1 - ε) * r ≤ rStar :=
    ⟨by nlinarith, by nlinarith⟩
  have h1 := update_const_mem_capacityRegion hrStar_mem hrε ⟨hr0, hr_lt.le⟩ i
  have h2 := update_const_mem_capacityRegion hrStar_mem hrε ⟨le_trans hr0 hr_lt.le, le_rfl⟩ i
  rw [postEntrySymmetricProfile_def, macPayoff_of_mem h1, macPayoff_of_mem h2,
    Function.update_self, Function.update_self]
  exact hg_mono hr0 (le_trans hr0 hr_lt.le) hr_lt

/-- In the homogeneous AWGN MAC rate game, $r$ is a constrained ESS if and only if
$r = C_{\mathcal{N}} / N$. -/
theorem thm_isConstrainedESS_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq r : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) :
    IsConstrainedESS (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g r ↔
      r = symmetricEqRate P h σ₀sq (Fintype.card ι) := by
  set C := subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq
  set rStar := symmetricEqRate P h σ₀sq (Fintype.card ι)
  have hrStar_nn : 0 ≤ rStar := symmetricEqRate_nonneg hσ hP hh _
  have hrStar_mem : (fun _ : ι ↦ rStar) ∈ capacityRegion C :=
    (const_mem_awgnCapacityRegion_iff hσ hP hh).mpr ⟨hrStar_nn, le_rfl⟩
  constructor
  · rintro ⟨hr_mem, hess⟩
    have hr_b := (const_mem_awgnCapacityRegion_iff hσ hP hh).mp hr_mem
    by_contra hne
    have hr_lt : r < rStar := lt_of_le_of_ne hr_b.2 hne
    have hfeas : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
        postEntrySymmetricProfile r rStar ε ∈ capacityRegion C := by
      refine ⟨1, one_pos, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩; rw [postEntrySymmetricProfile_def]
      exact (const_mem_awgnCapacityRegion_iff hσ hP hh).mpr
        ⟨by nlinarith [hr_b.1, hr_lt], by nlinarith [hr_lt]⟩
    rcases hess rStar (Ne.symm hne) hfeas with ⟨ε_m, hε_m, hbeat⟩
    let ε : ℝ := min (ε_m / 2) (1 / 2)
    have hstrict := (hbeat ε ⟨lt_min (half_pos hε_m) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_m)⟩).2 (Classical.arbitrary ι)
    exact not_lt_of_ge (rStar_beats_lt_postEntry hg_mono hrStar_mem hr_b.1 hr_lt
      (lt_min (half_pos hε_m) (by norm_num))
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) _).le hstrict
  · rintro rfl
    refine ⟨hrStar_mem, fun m hm_ne ⟨ε₀, hε₀, hε₀_mem⟩ ↦ ?_⟩
    have hmid_p := hε₀_mem (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩
    rw [postEntrySymmetricProfile_def] at hmid_p
    have hmid := (const_mem_awgnCapacityRegion_iff hσ hP hh).mp hmid_p
    have hm_lt : m < rStar := lt_of_le_of_ne (by nlinarith [half_pos hε₀, hmid.2]) hm_ne
    have hrStar_pos : 0 < rStar := lt_of_le_of_ne hrStar_nn fun hz ↦ by
      rw [← hz] at hmid hm_lt; nlinarith [half_pos hε₀, hmid.1, hm_lt]
    refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun ε hε ↦ ?_⟩
    have hprof := hε₀_mem ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hprof' := hprof; rw [postEntrySymmetricProfile_def] at hprof'
    have hrε_b := (const_mem_awgnCapacityRegion_iff hσ hP hh).mp hprof'
    refine ⟨hprof, fun i ↦ ?_⟩
    have hupd_r := update_const_mem_capacityRegion hrStar_mem hrε_b ⟨hrStar_nn, le_rfl⟩ i
    rw [postEntrySymmetricProfile_def, macPayoff_of_mem hupd_r, Function.update_self]
    by_cases hm0 : 0 ≤ m
    · have hupd_m := update_const_mem_capacityRegion hrStar_mem hrε_b ⟨hm0, hm_lt.le⟩ i
      rw [macPayoff_of_mem hupd_m, Function.update_self]
      exact hg_mono hm0 hrStar_pos.le hm_lt
    · rw [macPayoff_of_notMem fun hmem ↦ hm0 (by simpa using hmem.1 i)]
      exact lt_of_le_of_lt (hg_nonneg 0 le_rfl) (hg_mono le_rfl hrStar_pos.le hrStar_pos)

/-- Existence and uniqueness of the constrained ESS in a homogeneous AWGN MAC rate game. -/
theorem existsUnique_isConstrainedESS [Finite ι] [DecidableEq ι] [Nonempty ι]
    {P h σ₀sq : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h)
    (hg_mono : StrictMonoOn g (Set.Ici 0)) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) :
    ∃! r : ℝ, IsConstrainedESS (subsetCapacity (fun _ : ι ↦ P) (fun _ ↦ h) σ₀sq) g r := by
  let _ := Fintype.ofFinite ι
  exact ⟨symmetricEqRate P h σ₀sq (Fintype.card ι),
    (thm_isConstrainedESS_iff hσ hP hh hg_mono hg_nonneg).mpr rfl,
    fun _ hr ↦ (thm_isConstrainedESS_iff hσ hP hh hg_mono hg_nonneg).mp hr⟩

/-- On $\iota = \mathrm{Fin}\,2$ ($P = h = \sigma_0^2 = 1$, $g(x) = x + 1$), no rate $r$ satisfies
$(r, r) \in \mathcal{C}$ with unrestricted post-entry feasibility over $m \in [0, C_{\{0\}}]$. -/
theorem counterexample_unrestricted_ess_conjunction_empty :
    let P : Fin 2 → ℝ := fun _ ↦ 1
    let h : Fin 2 → ℝ := fun _ ↦ 1
    let C := subsetCapacity P h 1
    let g : ℝ → ℝ := fun x ↦ x + 1
    ¬ ∃ r : ℝ, (fun _ : Fin 2 ↦ r) ∈ awgnCapacityRegion P h 1 ∧
      ∀ m ∈ Set.Icc 0 (C {0}), m ≠ r → ∃ ε_m > 0, ∀ ε ∈ Set.Ioo 0 ε_m,
        postEntrySymmetricProfile r m ε ∈ awgnCapacityRegion P h 1 ∧
          macPayoff C (fun _ ↦ g) 0 (Function.update (postEntrySymmetricProfile r m ε) 0 m) <
            macPayoff C (fun _ ↦ g) 0 (Function.update (postEntrySymmetricProfile r m ε) 0 r) := by
  dsimp only; rintro ⟨r, hr_mem, hunres⟩
  set C := subsetCapacity (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) 1
  set rStar := symmetricEqRate 1 1 1 (Fintype.card (Fin 2))
  have hr_b := (const_mem_awgnCapacityRegion_iff one_pos zero_le_one zero_le_one).mp hr_mem
  have hrStar_lt : rStar < C {0} :=
    symmetricEqRate_lt_subsetCapacity_singleton one_pos one_pos one_pos (by decide) 0
  have hrStar_nn : 0 ≤ rStar := symmetricEqRate_nonneg one_pos zero_le_one zero_le_one _
  rcases eq_or_lt_of_le hr_b.2 with rfl | hr_lt
  · rcases hunres (C {0}) ⟨le_trans hrStar_nn hrStar_lt.le, le_rfl⟩ hrStar_lt.ne'
      with ⟨ε_m, hε_m, hcond⟩
    have hp := (hcond (ε_m / 2) ⟨half_pos hε_m, half_lt_self hε_m⟩).1
    rw [postEntrySymmetricProfile_def] at hp
    have hpost := (const_mem_awgnCapacityRegion_iff one_pos zero_le_one zero_le_one).mp hp
    nlinarith [half_pos hε_m, hpost.2, hrStar_lt]
  · rcases hunres rStar ⟨hrStar_nn, hrStar_lt.le⟩ hr_lt.ne' with ⟨ε_m, hε_m, hcond⟩
    let ε : ℝ := min (ε_m / 2) (1 / 2)
    have hrStar_cap : (fun _ : Fin 2 ↦ rStar) ∈ capacityRegion C :=
      (const_mem_awgnCapacityRegion_iff one_pos zero_le_one zero_le_one).mpr ⟨hrStar_nn, le_rfl⟩
    have hpay := (hcond ε ⟨lt_min (half_pos hε_m) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_m)⟩).2
    exact not_lt_of_ge (rStar_beats_lt_postEntry (fun _ _ _ _ hxy ↦ by linarith) hrStar_cap
      hr_b.1 hr_lt (lt_min (half_pos hε_m) (by norm_num))
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) 0).le hpay

/-! ### Mixed Capacity Region and Expected Payoff Formula -/

private lemma measure_pi_dirac {α : Type*} [Fintype α] {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    (x : ∀ a, β a) : Measure.pi (fun a ↦ Measure.dirac (x a)) = Measure.dirac x := by
  refine Measure.pi_eq fun s hs ↦ ?_
  by_cases hx : ∀ a, x a ∈ s a
  · have hmem : x ∈ Set.univ.pi s := fun a _ ↦ hx a
    simp only [Measure.dirac_apply' x (MeasurableSet.univ_pi hs), hmem, Set.indicator_of_mem,
      Pi.one_apply]
    exact (Finset.prod_eq_one fun a _ ↦ by simp [Measure.dirac_apply' (x a) (hs a), hx a]).symm
  · have hnot : x ∉ Set.univ.pi s := fun h ↦ hx fun a ↦ h a (Set.mem_univ a)
    rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hnot]
    push Not at hx; rcases hx with ⟨a, ha⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ a)
      (by simp [Measure.dirac_apply' (x a) (hs a), ha])).symm

private lemma integral_nonneg_of_Iio_null {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    0 ≤ ∫ x, x ∂μ :=
  integral_nonneg_of_ae (by rw [Filter.EventuallyLE, ae_iff]; convert h0 using 2; ext x; simp)

/-- The mixed capacity region $\mathcal{M}(\mathcal{C})$ of probability measure profiles on
$[0, \infty)$ with integrable means satisfying expected coalition sum-rate bounds. -/
def mixedCapacityRegion [Fintype ι] (C : Finset ι → ℝ) : Set (ι → Measure ℝ) :=
  {μ | (∀ i, IsProbabilityMeasure (μ i) ∧ μ i (Set.Iio 0) = 0 ∧ Integrable id (μ i)) ∧
    ∀ Ω : Finset ι, Ω.Nonempty → ∫ α, (∑ i ∈ Ω, α i) ∂(Measure.pi μ) ≤ C Ω}

@[simp, grind =]
theorem mem_mixedCapacityRegion_iff [Fintype ι] {C : Finset ι → ℝ} {μ : ι → Measure ℝ} :
    μ ∈ mixedCapacityRegion C ↔
      (∀ i, IsProbabilityMeasure (μ i) ∧ μ i (Set.Iio 0) = 0 ∧ Integrable id (μ i)) ∧
        ∀ Ω : Finset ι, Ω.Nonempty → ∫ α, (∑ i ∈ Ω, α i) ∂(Measure.pi μ) ≤ C Ω := by exact Iff.rfl

/-- Expected coalition sum-rate under $\bigotimes_j \mu_j$ equals $\sum_{i \in \Omega}
\mathbb{E}[\mu_i]$. -/
theorem integral_sum_pi_eq_sum_integral [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {Ω : Finset ι} (hint : ∀ i ∈ Ω, Integrable id (μ i)) :
    ∫ α, (∑ i ∈ Ω, α i) ∂(Measure.pi μ) = ∑ i ∈ Ω, ∫ x, x ∂(μ i) := by
  rw [integral_finsetSum Ω (f := fun i (α : ι → ℝ) ↦ α i) fun i hi ↦ integrable_eval (hint i hi)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_eval

/-- Membership in $\mathcal{M}(\mathcal{C})$ is equivalent to $(\mathbb{E}[\mu_i])_{i \in \iota} \in
\mathcal{C}$ for probability measures on $[0, \infty)$ with integrable identity. -/
theorem mem_mixedCapacityRegion_iff_mean_mem_capacityRegion [Fintype ι]
    {C : Finset ι → ℝ} {μ : ι → Measure ℝ} :
    μ ∈ mixedCapacityRegion C ↔
      (∀ i, IsProbabilityMeasure (μ i) ∧ μ i (Set.Iio 0) = 0 ∧ Integrable id (μ i)) ∧
        (fun i ↦ ∫ x, x ∂(μ i)) ∈ capacityRegion C := by
  rw [mem_mixedCapacityRegion_iff, mem_capacityRegion_iff]
  refine and_congr_right fun hp ↦ ?_
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hp i).1
  refine ⟨fun hΩ ↦ ⟨fun i ↦ integral_nonneg_of_Iio_null (hp i).2.1, fun Ω hne ↦ ?_⟩,
    fun ⟨_, hΩ⟩ Ω hne ↦ ?_⟩
  · rw [← integral_sum_pi_eq_sum_integral fun i _ ↦ (hp i).2.2]; exact hΩ Ω hne
  · rw [integral_sum_pi_eq_sum_integral fun i _ ↦ (hp i).2.2]; exact hΩ Ω hne

/-- A Dirac profile $(\delta_{\alpha_i})_{i \in \iota}$ belongs to $\mathcal{M}(\mathcal{C})$ iff
$\alpha \in \mathcal{C}$. -/
theorem dirac_mem_mixedCapacityRegion_iff [Fintype ι] {C : Finset ι → ℝ} {α : ι → ℝ} :
    (fun i ↦ Measure.dirac (α i)) ∈ mixedCapacityRegion C ↔ α ∈ capacityRegion C := by
  rw [mem_mixedCapacityRegion_iff_mean_mem_capacityRegion]; simp only [integral_dirac]
  refine ⟨fun h ↦ h.2, fun hα ↦ ⟨fun i ↦ ⟨inferInstance, ?_, integrable_dirac (by simp)⟩, hα⟩⟩
  simp [Measure.dirac_apply' (α i) measurableSet_Iio, not_lt.mpr (hα.1 i)]

/-- Symmetric mixed capacity characterization for the homogeneous AWGN MAC. -/
theorem const_mem_mixedCapacityRegion_awgn_iff [Fintype ι] [Nonempty ι]
    {P h σ₀sq : ℝ} {μ : Measure ℝ} (hσ : 0 < σ₀sq) (hP : 0 ≤ P) (hh : 0 ≤ h) :
    (fun _ : ι ↦ μ) ∈ mixedCapacityRegion (subsetCapacity (fun _ ↦ P) (fun _ ↦ h) σ₀sq) ↔
      IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧
        0 ≤ ∫ x, x ∂μ ∧ ∫ x, x ∂μ ≤ symmetricEqRate P h σ₀sq (Fintype.card ι) := by
  rw [mem_mixedCapacityRegion_iff_mean_mem_capacityRegion, ← awgnCapacityRegion_def,
    const_mem_awgnCapacityRegion_iff hσ hP hh]
  let i₀ : ι := Classical.arbitrary ι
  exact ⟨fun ⟨hp, hm0, hm1⟩ ↦ ⟨(hp i₀).1, (hp i₀).2.1, (hp i₀).2.2, hm0, hm1⟩,
    fun ⟨hp, h0, hi, hm0, hm1⟩ ↦ ⟨fun _ ↦ ⟨hp, h0, hi⟩, hm0, hm1⟩⟩

/-- Expected payoff $F_i(\nu, \mu) = \int u_i(\alpha)\, d(\nu \otimes \bigotimes_{j \ne i} \mu)$. -/
noncomputable def expectedMixedPayoff [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (i : ι) (ν μ : Measure ℝ) : ℝ :=
  ∫ α, macPayoff C g i α ∂(Measure.pi (Function.update (fun _ : ι ↦ μ) i ν))

theorem expectedMixedPayoff_def [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (i : ι) (ν μ : Measure ℝ) :
    expectedMixedPayoff C g i ν μ =
      ∫ α, macPayoff C g i α ∂(Measure.pi (Function.update (fun _ : ι ↦ μ) i ν)) := by rfl

@[grind =]
theorem expectedMixedPayoff_apply [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (i : ι) (ν μ : Measure ℝ) :
    expectedMixedPayoff C g i ν μ =
      ∫ α, macPayoff C g i α ∂(Measure.pi (Function.update (fun _ : ι ↦ μ) i ν)) := by rfl

/-- Set-integral representation $F_i(\nu, \mu) = \int_{\mathcal{C}} u_i(\alpha)\, d(\nu \otimes
\bigotimes_{j \ne i} \mu)$. -/
theorem expectedMixedPayoff_eq_setIntegral_capacityRegion [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (i : ι) (ν μ : Measure ℝ) :
    expectedMixedPayoff C g i ν μ =
      ∫ α in capacityRegion C, macPayoff C g i α
        ∂(Measure.pi (Function.update (fun _ : ι ↦ μ) i ν)) := by
  rw [expectedMixedPayoff, ← integral_indicator (isClosed_capacityRegion C).measurableSet]
  congr 1; ext α
  by_cases hα : α ∈ capacityRegion C
  · rw [Set.indicator_of_mem hα]
  · rw [Set.indicator_of_notMem hα, macPayoff_of_notMem hα]

/-- Assembles a full rate profile from user $i$'s rate $a$ and opponents' rates $b$. -/
def insertOpponentRate [DecidableEq ι] (i : ι) (a : ℝ) (b : {j : ι // j ≠ i} → ℝ) : ι → ℝ :=
  fun k ↦ if hk : k = i then a else b ⟨k, hk⟩

theorem insertOpponentRate_def [DecidableEq ι] (i : ι) (a : ℝ) (b : {j : ι // j ≠ i} → ℝ) :
    insertOpponentRate i a b = fun k ↦ if hk : k = i then a else b ⟨k, hk⟩ := by rfl

@[grind =]
theorem insertOpponentRate_apply [DecidableEq ι] (i : ι) (a : ℝ) (b : {j : ι // j ≠ i} → ℝ)
    (k : ι) : insertOpponentRate i a b k = if hk : k = i then a else b ⟨k, hk⟩ := by rfl

@[simp, grind =]
theorem insertOpponentRate_self [DecidableEq ι] (i : ι) (a : ℝ) (b : {j : ι // j ≠ i} → ℝ) :
    insertOpponentRate i a b i = a := by simp [insertOpponentRate]

@[simp, grind =]
theorem insertOpponentRate_ne [DecidableEq ι] {i k : ι} (hk : k ≠ i) (a : ℝ)
    (b : {j : ι // j ≠ i} → ℝ) : insertOpponentRate i a b k = b ⟨k, hk⟩ := by
  simp [insertOpponentRate, hk]

@[simp, grind =]
theorem update_insertOpponentRate [DecidableEq ι] (i : ι) (a a' : ℝ) (b : {j : ι // j ≠ i} → ℝ) :
    Function.update (insertOpponentRate i a b) i a' = insertOpponentRate i a' b := by
  ext k; by_cases hk : k = i <;> simp [hk]

private lemma continuous_insertOpponentRate [DecidableEq ι] (i : ι) (a : ℝ) :
    Continuous (insertOpponentRate i a) :=
  continuous_pi fun k ↦ by
    by_cases hk : k = i
    · subst hk; simpa [insertOpponentRate] using continuous_const
    · simpa [insertOpponentRate, hk] using continuous_apply (⟨k, hk⟩ : {j : ι // j ≠ i})

/-- Opponent feasible slice $\mathcal{D}_a = \{b \mid (a, b) \in \mathcal{C}\}$. -/
def opponentFeasibleSlice [DecidableEq ι] (C : Finset ι → ℝ) (i : ι) (a : ℝ) :
    Set ({j : ι // j ≠ i} → ℝ) := {b | insertOpponentRate i a b ∈ capacityRegion C}

@[simp, grind =]
theorem mem_opponentFeasibleSlice_iff [DecidableEq ι] {C : Finset ι → ℝ} {i : ι} {a : ℝ}
    {b : {j : ι // j ≠ i} → ℝ} :
    b ∈ opponentFeasibleSlice C i a ↔ insertOpponentRate i a b ∈ capacityRegion C :=
  by exact Iff.rfl

/-- Residual coalition capacity $D^a_\Omega = C_\Omega - a \mathbf{1}_{i \in \Omega}$. -/
def residualCoalitionCap [DecidableEq ι] (C : Finset ι → ℝ) (i : ι) (a : ℝ) (Ω : Finset ι) : ℝ :=
  C Ω - if i ∈ Ω then a else 0

theorem residualCoalitionCap_def [DecidableEq ι] (C : Finset ι → ℝ) (i : ι) (a : ℝ)
    (Ω : Finset ι) :
    residualCoalitionCap C i a Ω = C Ω - if i ∈ Ω then a else 0 :=
  by rfl

/-- Residual-capacity characterization of $\mathcal{D}_a$ for $a \ge 0$. -/
theorem opponentFeasibleSlice_eq_residual [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {i : ι} {a : ℝ} (ha : 0 ≤ a) :
    opponentFeasibleSlice C i a = {b | (∀ j : {j : ι // j ≠ i}, 0 ≤ b j) ∧
      ∀ Ω : Finset ι, Ω.Nonempty →
        (∑ j : {j : ι // j ≠ i}, if (j : ι) ∈ Ω then b j else 0) ≤
          residualCoalitionCap C i a Ω} := by
  ext b; rw [mem_opponentFeasibleSlice_iff, mem_capacityRegion_iff]
  have hsum (Ω : Finset ι) : ∑ k ∈ Ω, insertOpponentRate i a b k =
      (if i ∈ Ω then a else 0) + ∑ j : {j : ι // j ≠ i}, if (j : ι) ∈ Ω then b j else 0 := by
    have hflt : Finset.univ.filter (fun k ↦ k ∈ Ω) = Ω := by ext k; simp
    conv_lhs => rw [← hflt, Finset.sum_filter]
    rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun k ↦ if k ∈ Ω then insertOpponentRate i a b k else 0) i, insertOpponentRate_self]
    exact congrArg _ (Finset.sum_congr rfl fun (j : {j : ι // j ≠ i}) _ ↦ by simp [j.2])
  refine ⟨fun ⟨hb0, hΩ⟩ ↦ ⟨fun j ↦ by simpa [j.2] using hb0 j.1, fun Ω hne ↦ ?_⟩,
    fun ⟨hb0, hΩ⟩ ↦ ⟨fun k ↦ ?_, fun Ω hne ↦ ?_⟩⟩
  · have hle := hΩ Ω hne; rw [hsum Ω] at hle; rw [residualCoalitionCap]; linarith
  · by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [hk] using hb0 ⟨k, hk⟩
  · have hle := hΩ Ω hne; rw [residualCoalitionCap] at hle; rw [hsum Ω]; linarith

/-- The opponent feasible slice $\mathcal{D}_a$ is closed. -/
theorem isClosed_opponentFeasibleSlice [DecidableEq ι] (C : Finset ι → ℝ) (i : ι) (a : ℝ) :
    IsClosed (opponentFeasibleSlice C i a) :=
  (isClosed_capacityRegion C).preimage (continuous_insertOpponentRate i a)

/-- The opponent feasible slice $\mathcal{D}_a$ is Borel measurable. -/
theorem measurableSet_opponentFeasibleSlice [Countable ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (i : ι) (a : ℝ) : MeasurableSet (opponentFeasibleSlice C i a) :=
  (isClosed_opponentFeasibleSlice C i a).measurableSet

/-- For $a < 0$, $\mathcal{D}_a = \emptyset$. -/
theorem opponentFeasibleSlice_eq_empty_of_lt_zero [DecidableEq ι] (C : Finset ι → ℝ) (i : ι)
    {a : ℝ} (ha : a < 0) : opponentFeasibleSlice C i a = ∅ := by
  ext b; simp only [mem_opponentFeasibleSlice_iff, Set.mem_empty_iff_false, iff_false]
  exact fun hmem ↦ by linarith [insertOpponentRate_self i a b ▸ hmem.1 i]

/-- For $a > C_{\{i\}}$, $\mathcal{D}_a = \emptyset$. -/
theorem opponentFeasibleSlice_eq_empty_of_gt_singleton [DecidableEq ι] (C : Finset ι → ℝ) (i : ι)
    {a : ℝ} (ha : C {i} < a) : opponentFeasibleSlice C i a = ∅ := by
  ext b; simp only [mem_opponentFeasibleSlice_iff, Set.mem_empty_iff_false, iff_false]
  exact fun hmem ↦ by
    linarith [insertOpponentRate_self i a b ▸ le_singleton_of_mem_capacityRegion hmem i]

/-- Antitonicity $0 \le a_1 \le a_2 \implies \mathcal{D}_{a_2} \subseteq \mathcal{D}_{a_1}$. -/
theorem opponentFeasibleSlice_anti [DecidableEq ι] {C : Finset ι → ℝ} {i : ι} {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hle : a₁ ≤ a₂) :
    opponentFeasibleSlice C i a₂ ⊆ opponentFeasibleSlice C i a₁ := fun b hb ↦ by
  refine mem_capacityRegion_of_le (fun k ↦ ?_) (fun k ↦ ?_) hb
  · by_cases hk : k = i
    · subst hk; simpa using ha₁
    · simpa [hk] using hb.1 k
  · by_cases hk : k = i
    · subst hk; simpa using hle
    · simp [hk]

/-- On $[0, r_{i,\mathcal{N}}]$, the AWGN opponent feasible slice $\mathcal{D}_a$ equals
$\mathcal{D}_0$. -/
theorem opponentFeasibleSlice_eq_of_le_minGuaranteedRate [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {i : ι} {a : ℝ} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k)
    (hh : ∀ k, 0 ≤ h k) (ha0 : 0 ≤ a) (ha_le : a ≤ minGuaranteedRate P h σ₀sq i Finset.univ) :
    opponentFeasibleSlice (subsetCapacity P h σ₀sq) i a =
      opponentFeasibleSlice (subsetCapacity P h σ₀sq) i 0 := by
  refine Set.Subset.antisymm (opponentFeasibleSlice_anti le_rfl ha0) fun b hb ↦ ?_
  have h0 : Function.update (insertOpponentRate i 0 b) i 0 ∈ awgnCapacityRegion P h σ₀sq := by
    rwa [update_insertOpponentRate]
  have hmem : a ∈ coupledActionSet (subsetCapacity P h σ₀sq) i (insertOpponentRate i 0 b) := by
    rw [coupledActionSet_eq_Icc h0]
    exact ⟨ha0, le_trans ha_le (minGuaranteedRate_univ_le_maxFeasibleRate hσ hP hh h0)⟩
  have hupd := (mem_coupledActionSet_iff.mp hmem).2; rwa [update_insertOpponentRate] at hupd

/-- Symmetric expected payoff $F(a, \mu) = \int u_i(a, b)\, d\nu_{N - 1}(b)$. -/
noncomputable def symmetricActionPayoff [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (a : ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ b, macPayoff C (fun _ ↦ g) i (insertOpponentRate i a b)
    ∂(Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ)

/-- Closed-form mixed action payoff $F(a, \mu) = g(a) \nu_{N - 1}(\mathcal{D}_a) =
\mathbf{1}_{[0, C_{\{i\}}]}(a) g(a) \nu_{N - 1}(\mathcal{D}_a)$. -/
theorem lem_symmetricActionPayoff_eq [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (a : ℝ) (μ : Measure ℝ) :
    symmetricActionPayoff C g i a μ =
        g a * (Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ).real (opponentFeasibleSlice C i a) ∧
      symmetricActionPayoff C g i a μ =
        (Set.Icc 0 (C {i})).indicator (fun x ↦ g x *
          (Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ).real (opponentFeasibleSlice C i x)) a := by
  have hind : (fun b : {j : ι // j ≠ i} → ℝ ↦ macPayoff C (fun _ ↦ g) i (insertOpponentRate i a b))
      = (opponentFeasibleSlice C i a).indicator (fun _ ↦ g a) := by
    ext b; by_cases hb : b ∈ opponentFeasibleSlice C i a
    · rw [Set.indicator_of_mem hb, macPayoff_of_mem hb, insertOpponentRate_self]
    · rw [Set.indicator_of_notMem hb, macPayoff_of_notMem hb]
  have h1 : symmetricActionPayoff C g i a μ =
      g a * (Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ).real (opponentFeasibleSlice C i a) := by
    rw [symmetricActionPayoff, hind,
      integral_indicator_const (g a) (measurableSet_opponentFeasibleSlice C i a),
      smul_eq_mul, mul_comm]
  refine ⟨h1, ?_⟩; rw [h1]
  by_cases ha : a ∈ Set.Icc 0 (C {i})
  · rw [Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha]
    rcases not_and_or.mp ha with ha_lt | ha_gt
    · rw [opponentFeasibleSlice_eq_empty_of_lt_zero C i (not_le.mp ha_lt), measureReal_empty,
        mul_zero]
    · rw [opponentFeasibleSlice_eq_empty_of_gt_singleton C i (not_le.mp ha_gt), measureReal_empty,
        mul_zero]

/-- When $\mu$ is $\sigma$-finite, $F(a, \mu) = F_i(\delta_a, \mu)$. -/
theorem symmetricActionPayoff_eq_expectedMixedPayoff_dirac [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (a : ℝ) (μ : Measure ℝ) [SigmaFinite μ] :
    symmetricActionPayoff C g i a μ =
      expectedMixedPayoff C (fun _ ↦ g) i (Measure.dirac a) μ := by
  let ν : ι → Measure ℝ := Function.update (fun _ : ι ↦ μ) i (Measure.dirac a)
  let _ : ∀ k, SigmaFinite (ν k) := fun k ↦ by
    by_cases hk : k = i <;> [subst hk; skip] <;>
      dsimp only [ν] <;> [rw [Function.update_self]; rw [Function.update_of_ne hk]] <;>
      infer_instance
  have hmap : Measure.map (insertOpponentRate i a) (Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ) =
      Measure.pi ν := by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (continuous_insertOpponentRate i a).measurable (MeasurableSet.univ_pi hs),
      Fintype.prod_eq_mul_prod_subtype_ne (fun k ↦ ν k (s k)) i]
    have hp : (∏ j : {j : ι // j ≠ i}, ν j.1 (s j.1)) = ∏ j : {j : ι // j ≠ i}, μ (s j.1) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [ν, j.2]
    rw [hp]; dsimp only [ν]; rw [Function.update_self]
    by_cases ha : a ∈ s i
    · have hpre : insertOpponentRate i a ⁻¹' Set.univ.pi s =
          Set.univ.pi fun j : {j : ι // j ≠ i} ↦ s j.1 := by
        ext b; simp only [Set.mem_preimage, Set.mem_univ_pi]
        refine ⟨fun h j ↦ by simpa [j.2] using h j.1, fun h k ↦ ?_⟩
        by_cases hk : k = i
        · subst hk; simpa using ha
        · simpa [hk] using h ⟨k, hk⟩
      simp [hpre, Measure.pi_pi, Measure.dirac_apply' a (hs i), ha]
    · have hpre : insertOpponentRate i a ⁻¹' Set.univ.pi s = ∅ := by
        ext b; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ ha (by simpa using h i)
      simp [hpre, Measure.dirac_apply' a (hs i), ha]
  have hae : (fun α ↦ macPayoff C (fun _ ↦ g) i α) =ᵐ[Measure.pi ν]
      (capacityRegion C).indicator (fun _ ↦ g a) := by
    have hm : MeasurableSet {α : ι → ℝ | α i ≠ a} :=
      (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl.measurableSet
    have hnull : (Measure.pi ν) {α : ι → ℝ | α i ≠ a} = 0 := by
      rw [← hmap, Measure.map_apply (continuous_insertOpponentRate i a).measurable hm]; simp
    refine (ae_iff.mpr hnull).mono fun α (hα : α i = a) ↦ ?_
    dsimp only
    by_cases hmem : α ∈ capacityRegion C
    · rw [macPayoff_of_mem hmem, Set.indicator_of_mem hmem, hα]
    · rw [macPayoff_of_notMem hmem, Set.indicator_of_notMem hmem]
  rw [(lem_symmetricActionPayoff_eq C g i a μ).1, expectedMixedPayoff, integral_congr_ae hae,
    integral_indicator_const (g a) (isClosed_capacityRegion C).measurableSet, smul_eq_mul,
    mul_comm, Measure.real, Measure.real, ← hmap,
    Measure.map_apply (continuous_insertOpponentRate i a).measurable
      (isClosed_capacityRegion C).measurableSet]
  rfl

/-- Whenever $a \le C_{\mathcal{N}} - (|\iota| - 1)\mathbb{E}[\mu]$, $F(a, \mu)$ agrees with the
$[0, C_{\mathcal{N}} - (|\iota| - 1)\mathbb{E}[\mu]]$ indicator formula. -/
theorem lem_symmetricActionPayoff_eq_meanBound_indicator [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) {a : ℝ} (μ : Measure ℝ)
    (ha : a ≤ C Finset.univ - ((Fintype.card ι : ℝ) - 1) * ∫ x, x ∂μ) :
    symmetricActionPayoff C g i a μ =
      (Set.Icc 0 (C Finset.univ - ((Fintype.card ι : ℝ) - 1) * ∫ x, x ∂μ)).indicator
        (fun x ↦ g x *
          (Measure.pi fun _ : {j : ι // j ≠ i} ↦ μ).real (opponentFeasibleSlice C i x)) a := by
  rw [(lem_symmetricActionPayoff_eq C g i a μ).1]
  by_cases ha0 : 0 ≤ a
  · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ha0, ha⟩)]
  · rw [Set.indicator_of_notMem fun h ↦ ha0 (Set.mem_Icc.mp h).1,
      opponentFeasibleSlice_eq_empty_of_lt_zero C i (not_le.mp ha0), measureReal_empty, mul_zero]

private lemma update_const_sum_univ [Fintype ι] [DecidableEq ι] (r a : ℝ) (i : ι) :
    ∑ k : ι, Function.update (fun _ : ι ↦ r) i a k = a + ((Fintype.card ι : ℝ) - 1) * r := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, add_comm,
    Finset.sum_congr rfl fun k hk ↦
      Function.update_of_ne (Finset.ne_of_mem_erase hk) a (fun _ : ι ↦ r),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]

/-- For any Dirac opponent state $\mu = \delta_r$, $F(a, \delta_r)$ equals both
$u_i(a, r, \ldots, r)$ and the mean-rate indicator formula for all $a \in \mathbb{R}$. -/
theorem lem_symmetricActionPayoff_dirac_eq_meanBound_indicator [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ℝ → ℝ) (i : ι) (a r : ℝ) :
    symmetricActionPayoff C g i a (Measure.dirac r) =
        macPayoff C (fun _ ↦ g) i (Function.update (fun _ : ι ↦ r) i a) ∧
      symmetricActionPayoff C g i a (Measure.dirac r) =
        (Set.Icc 0 (C Finset.univ - ((Fintype.card ι : ℝ) - 1) * ∫ x, x ∂Measure.dirac r)).indicator
          (fun x ↦ g x * (Measure.pi fun _ : {j : ι // j ≠ i} ↦ Measure.dirac r).real
            (opponentFeasibleSlice C i x)) a := by
  have hins : insertOpponentRate i a (fun _ : {j : ι // j ≠ i} ↦ r) =
      Function.update (fun _ : ι ↦ r) i a := by ext k; by_cases hk : k = i <;> simp [hk]
  have h1 : symmetricActionPayoff C g i a (Measure.dirac r) =
      macPayoff C (fun _ ↦ g) i (Function.update (fun _ : ι ↦ r) i a) := by
    rw [symmetricActionPayoff, measure_pi_dirac, integral_dirac, hins]
  refine ⟨h1, ?_⟩
  by_cases ha : a ≤ C Finset.univ - ((Fintype.card ι : ℝ) - 1) * ∫ x, x ∂Measure.dirac r
  · exact lem_symmetricActionPayoff_eq_meanBound_indicator C g i (Measure.dirac r) ha
  · push Not at ha; rw [integral_dirac] at ha ⊢
    rw [Set.indicator_of_notMem fun h ↦ not_le_of_gt ha (Set.mem_Icc.mp h).2, h1]
    refine macPayoff_of_notMem fun hmem ↦ ?_
    have huniv := hmem.2 Finset.univ ⟨i, Finset.mem_univ i⟩
    rw [update_const_sum_univ] at huniv; linarith

/-- On $\iota = \mathrm{Fin}\,2$ ($P = 3, h = \sigma_0^2 = 1, g(x) = x + 1$), the feasible mixed
state $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{\log 4}$ and rate $a = \log 4$ satisfy
$F(a, \mu) = (\log 4 + 1) / 2 > 0$ whereas the $[0, C_{\mathcal{N}} - \mathbb{E}[\mu]]$ indicator
is $0$. -/
theorem counterexample_lem_mixedPayoff_indicator :
    let C := subsetCapacity (fun _ : Fin 2 ↦ (3 : ℝ)) (fun _ ↦ 1) 1
    let g : ℝ → ℝ := fun x ↦ x + 1
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.log 4)
    let a : ℝ := Real.log 4
    let ind : ℝ :=
      (Set.Icc 0 (C Finset.univ - ((Fintype.card (Fin 2) : ℝ) - 1) * ∫ x, x ∂μ)).indicator
        (fun x ↦ g x *
          (Measure.pi fun _ : {j : Fin 2 // j ≠ 0} ↦ μ).real (opponentFeasibleSlice C 0 x)) a
    (fun _ : Fin 2 ↦ μ) ∈ mixedCapacityRegion C ∧ a ∈ Set.Icc 0 (C {0}) ∧
      symmetricActionPayoff C g 0 a μ = (Real.log 4 + 1) / 2 ∧
      0 < symmetricActionPayoff C g 0 a μ ∧ ind = 0 ∧ symmetricActionPayoff C g 0 a μ ≠ ind := by
  dsimp only
  set C := subsetCapacity (fun _ : Fin 2 ↦ (3 : ℝ)) (fun _ ↦ 1) 1
  set g : ℝ → ℝ := fun x ↦ x + 1
  set μ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.log 4)
  have hC0 : C {0} = Real.log 4 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
  have hCuniv : C Finset.univ = Real.log 7 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hIio : μ (Set.Iio 0) = 0 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio]
    have h4 : Real.log 4 ∉ Set.Iio (0 : ℝ) := by simp [hlog4_pos.le]
    simp [h4]
  have hi1 : Integrable id ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hi2 : Integrable id ((1 / 2 : ℝ≥0∞) • Measure.dirac (Real.log 4)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hmean : ∫ x, x ∂μ = Real.log 4 / 2 := by
    change ∫ x, id x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.log 4)) = Real.log 4 / 2
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; simp [smul_eq_mul]; ring
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have hmem_mixed : (fun _ : Fin 2 ↦ μ) ∈ mixedCapacityRegion C := by
    rw [const_mem_mixedCapacityRegion_awgn_iff one_pos (by norm_num) zero_le_one]
    refine ⟨hprob, hIio, hi1.add_measure hi2, by linarith, ?_⟩
    rw [hmean, symmetricEqRate_def, hcard]
    have h4_7 := Real.log_lt_log (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (4 : ℝ) < 1 + 2 * (3 * 1 / 1))
    linarith
  let _ : Unique {j : Fin 2 // j ≠ 0} :=
    ⟨⟨⟨1, by decide⟩⟩, fun ⟨k, hk⟩ ↦ by fin_cases k <;> [contradiction; rfl]⟩
  have hmp := (measurePreserving_funUnique μ {j : Fin 2 // j ≠ 0}).symm
  let S : Set ℝ := (MeasurableEquiv.funUnique {j : Fin 2 // j ≠ 0} ℝ).symm ⁻¹'
    opponentFeasibleSlice C 0 (Real.log 4)
  have hS_meas : MeasurableSet S := (MeasurableEquiv.funUnique _ _).symm.measurable
    (measurableSet_opponentFeasibleSlice C 0 (Real.log 4))
  have h0_S : (0 : ℝ) ∈ S := by
    refine ⟨fun k ↦ by fin_cases k <;> simp [insertOpponentRate, hlog4_pos.le], fun Ω hne ↦ ?_⟩
    have hcases : Ω = ∅ ∨ Ω = {0} ∨ Ω = {1} ∨ Ω = Finset.univ := by fin_cases Ω <;> decide
    rcases hcases with rfl | rfl | rfl | rfl
    · simp at hne
    · rw [Finset.sum_singleton, hC0]; simp [insertOpponentRate]
    · have hC1 : C {1} = Real.log 4 := by dsimp [C]; rw [subsetCapacity_const]; norm_num
      rw [Finset.sum_singleton, hC1]; simpa [insertOpponentRate] using hlog4_pos.le
    · rw [Fin.sum_univ_two, hCuniv]; simp only [insertOpponentRate, Fin.isValue, ↓reduceDIte,
        one_ne_zero]; exact le_trans (by simp; rfl) (Real.log_le_log (by norm_num) (by norm_num))
  have h4_not_S : Real.log 4 ∉ S := fun h ↦ by
    have huniv := h.2 Finset.univ ⟨0, Finset.mem_univ 0⟩
    rw [Fin.sum_univ_two, hCuniv] at huniv
    change Real.log 4 + Real.log 4 ≤ Real.log 7 at huniv
    have h16 : 2 * Real.log 4 = Real.log 16 := by
      rw [(by norm_num : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ)), Real.log_pow]; norm_num
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) < 16)]
  have hpi_slice : (Measure.pi fun _ : {j : Fin 2 // j ≠ 0} ↦ μ).real
      (opponentFeasibleSlice C 0 (Real.log 4)) = 1 / 2 := by
    have hmeq : (Measure.pi fun _ : {j : Fin 2 // j ≠ 0} ↦ μ)
        (opponentFeasibleSlice C 0 (Real.log 4)) = μ S :=
      (congrArg (fun ν ↦ ν (opponentFeasibleSlice C 0 (Real.log 4))) hmp.map_eq.symm).trans
        (Measure.map_apply hmp.measurable (measurableSet_opponentFeasibleSlice C 0 (Real.log 4)))
    rw [Measure.real, hmeq]
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas,
      h0_S, h4_not_S, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
      Pi.one_apply, mul_one, mul_zero, add_zero]; norm_num
  have hpay_val : symmetricActionPayoff C g 0 (Real.log 4) μ = (Real.log 4 + 1) / 2 := by
    rw [(lem_symmetricActionPayoff_eq C g 0 (Real.log 4) μ).1, hpi_slice]; dsimp [g]; ring
  have hnot_ind : Real.log 4 ∉
      Set.Icc 0 (C Finset.univ - ((Fintype.card (Fin 2) : ℝ) - 1) * ∫ x, x ∂μ) := fun hmem ↦ by
    rw [hCuniv, hmean, hcard] at hmem
    have h49 : 2 * Real.log 7 = Real.log 49 := by
      rw [(by norm_num : (49 : ℝ) = (7 : ℝ) ^ (2 : ℕ)), Real.log_pow]; norm_num
    have h64 : 3 * Real.log 4 = Real.log 64 := by
      rw [(by norm_num : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ)), Real.log_pow]; norm_num
    linarith [hmem.2, h49, h64,
      Real.log_lt_log (by norm_num : (0 : ℝ) < 49) (by norm_num : (49 : ℝ) < 64)]
  have hind_zero :
      (Set.Icc 0 (C Finset.univ - ((Fintype.card (Fin 2) : ℝ) - 1) * ∫ x, x ∂μ)).indicator
        (fun x ↦ g x *
          (Measure.pi fun _ : {j : Fin 2 // j ≠ 0} ↦ μ).real (opponentFeasibleSlice C 0 x))
        (Real.log 4) = 0 := Set.indicator_of_notMem hnot_ind _
  exact ⟨hmem_mixed, by rw [hC0]; exact ⟨hlog4_pos.le, le_rfl⟩, hpay_val,
    by linarith [hpay_val], hind_zero, by linarith [hpay_val, hind_zero]⟩


end Papers.arxiv_1103_2496
