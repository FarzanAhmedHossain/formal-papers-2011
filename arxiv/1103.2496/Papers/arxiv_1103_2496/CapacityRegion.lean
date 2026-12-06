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

public import PaperLib.InformationTheory.ChannelCapacity.MultipleAccessChannel.CapacityRegion
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# AWGN Multiple Access Channel Capacity Region and Three-User Polytope

This module formalizes Section 2.1 of Quanyan Zhu, Hamidou Tembine, and Tamer Başar,
*Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`): the uplink additive white
Gaussian noise (AWGN) multiple access channel (MAC) coalition capacity function, minimum guaranteed
rates, polymatroid submodularity, polyhedral capacity region, maximal (dominant) face via
successive interference cancellation, and the three-user polyhedral capacity region example,
building directly on `PaperLib.InformationTheory.MultipleAccessChannel.CapacityRegion`.

## Main declarations

* `snrWeight`, `subsetCapacity`: SNR weights $w_i = P_i h_i / \sigma_0^2$ and coalition sum-rate
  capacity $C_\Omega = \log(1 + \sum_{i \in \Omega} P_i h_i / \sigma_0^2)$.
* `minGuaranteedRate`: Minimum guaranteed rate
  $r_{i,\Omega} = C_\Omega - C_{\Omega \setminus \{i\}}$ (equal to
  $\log(1 + P_i h_i / (\sigma_0^2 + \sum_{k \in \Omega \setminus \{i\}} P_k h_k))$ for
  $i \in \Omega$).
* `subsetCapacity_sub_erase_eq_minGuaranteedRate`: Marginal polymatroid identity
  $C_\Omega - C_{\Omega \setminus \{i\}} = r_{i,\Omega}$.
* `subsetCapacity_union_add_inter_le`: Submodularity
  $C(A \cup B) + C(A \cap B) \le C(A) + C(B)$.
* `capacityRegion`, `awgnCapacityRegion`, `capacityRegion_subsetCapacity_eq`: Polyhedral capacity
  region $\mathcal{C} \subseteq \mathbb{R}_+^N$ and its convexity, closedness, and compactness.
* `maxFace`, `awgnMaxFace`, `maxFace_subsetCapacity_eq`, `nonempty_maxFace_awgn`: Maximal face
  $\mathrm{Face}_{\max}(\mathcal{C}) = \{\alpha \in \mathcal{C} \mid
  \sum_i \alpha_i = C_{\mathcal{N}}\}$, characterization via minimum guaranteed rates, and
  nonemptiness.
* `exampleM3`, `exampleZeta3`, `awgnExampleZeta3`, `mem_capacityRegion_fin3_iff_exampleM3`,
  `mem_awgnCapacityRegion_fin3_iff`, `det_submatrix_exampleM3_rows345`: Three-user incidence
  matrix $M_3$, linear-inequality characterization, and subdeterminant classification.

## Source correspondence

* Section 2.1 (lines 183–245 of `ISDG2010v3.tex`,
  `arXiv:1103.2496v1`): `subsetCapacity`, `subsetCapacity_const`, `minGuaranteedRate`,
  `capacityRegion`, `awgnCapacityRegion`, `maxFace`, `awgnMaxFace`, `nonempty_maxFace_awgn`.
* Section 2.1, Example 1 and Figure 2 (three-user capacity region, lines 219–240):
  `exampleM3`, `exampleZeta3`, `awgnExampleZeta3`, `mem_capacityRegion_fin3_iff_exampleM3`,
  `mem_awgnCapacityRegion_fin3_iff`, `det_submatrix_exampleM3_mem_of_le_two`,
  `det_submatrix_exampleM3_rows345`, `det_submatrix_exampleM3_mem_of_not_rows345`,
  `det_submatrix_exampleM3_mem`, `example1_subsetCapacity_singleton`,
  `example1_subsetCapacity_pair`, `example1_subsetCapacity_univ`.

## Formalization Notes

* In Eq. (1) (lines 210–215), the general heterogeneous capacity constraint is printed with
  shorthand $|\Omega| \frac{P_i h_i}{\sigma_0^2}$; as shown on lines 242 and 275, the general
  heterogeneous coalition capacity is $\log(1 + \sum_{i \in \Omega} \frac{P_i h_i}{\sigma_0^2})$
  (`subsetCapacity`), specializing to $\log(1 + |\Omega| \frac{P h}{\sigma_0^2})$ when
  $P_i = P, h_i = h$ (`subsetCapacity_const`).
* In the three-user example (line 232), the text remarks that the $7 \times 3$ incidence matrix
  $M_3$ is totally unimodular. All $1 \times 1$ and $2 \times 2$ submatrices and all $3 \times 3$
  submatrices except permutations of the two-user rows $\{3, 4, 5\}$ have determinant in
  $\{-1, 0, 1\}$, whereas the $3 \times 3$ submatrix on rows $\{3, 4, 5\}$ has determinant $-2$
  (`det_submatrix_exampleM3_rows345`).
-/

public section

namespace Papers.arxiv_1103_2496

open scoped BigOperators Matrix
open PaperLib

/-! ### Section 2.1: AWGN Multiple Access Channel Capacities and Minimum Guaranteed Rates -/

section Capacities

variable {ι : Type*}

/-- Signal-to-noise ratio weight $w_i = P_i h_i / \sigma_0^2$ of sender $i$. -/
noncomputable abbrev snrWeight (P h : ι → ℝ) (σ₀sq : ℝ) : ι → ℝ :=
  fun i ↦ P i * h i / σ₀sq

private lemma snrWeight_nonneg {P h : ι → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 ≤ P i) (hh : ∀ i, 0 ≤ h i) :
    ∀ i, 0 ≤ snrWeight P h σ₀sq i :=
  fun i ↦ div_nonneg (mul_nonneg (hP i) (hh i)) hσ.le

/-- The AWGN multiple access channel capacity $C_\Omega = \log(1 + \sum_{i \in \Omega} P_i h_i /
\sigma_0^2)$ of a coalition $\Omega \subseteq \mathcal{N}$ of senders with transmit powers $P$,
channel gains $h$, and receiver noise variance $\sigma_0^2$. -/
noncomputable def subsetCapacity (P h : ι → ℝ) (σ₀sq : ℝ) (Ω : Finset ι) : ℝ :=
  InformationTheory.macCapacity (snrWeight P h σ₀sq) Ω

theorem subsetCapacity_def (P h : ι → ℝ) (σ₀sq : ℝ) (Ω : Finset ι) :
    subsetCapacity P h σ₀sq Ω = Real.log (1 + ∑ i ∈ Ω, P i * h i / σ₀sq) :=
  InformationTheory.macCapacity_def (snrWeight P h σ₀sq) Ω

@[simp, grind =]
theorem subsetCapacity_empty (P h : ι → ℝ) (σ₀sq : ℝ) :
    subsetCapacity P h σ₀sq ∅ = 0 :=
  InformationTheory.macCapacity_empty (snrWeight P h σ₀sq)

/-- In the homogeneous case $P_i = P$ and $h_i = h$, the coalition capacity equals
$\log(1 + |\Omega| \frac{P h}{\sigma_0^2})$. -/
theorem subsetCapacity_const (P h σ₀sq : ℝ) (Ω : Finset ι) :
    subsetCapacity (fun _ ↦ P) (fun _ ↦ h) σ₀sq Ω =
      Real.log (1 + (Ω.card : ℝ) * (P * h / σ₀sq)) := by
  have hcap : subsetCapacity (fun _ ↦ P) (fun _ ↦ h) σ₀sq Ω =
      InformationTheory.macCapacity (fun _ : Fin Ω.card ↦ P * h / σ₀sq) Finset.univ := by
    simp [subsetCapacity, InformationTheory.macCapacity_apply]
  rw [hcap, InformationTheory.macCapacity_const_eq_symmMacCapacity,
    InformationTheory.symmMacCapacity_apply, Finset.card_univ, Fintype.card_fin]

/-- The coalition capacity $C_\Omega$ is nonnegative whenever the noise variance $\sigma_0^2$ is
positive and transmit powers and channel gains on $\Omega$ are nonnegative. -/
theorem subsetCapacity_nonneg {P h : ι → ℝ} {σ₀sq : ℝ} {Ω : Finset ι}
    (hσ : 0 < σ₀sq) (hP : ∀ i ∈ Ω, 0 ≤ P i) (hh : ∀ i ∈ Ω, 0 ≤ h i) :
    0 ≤ subsetCapacity P h σ₀sq Ω := by
  classical
  let w' : ι → ℝ := fun i ↦ if i ∈ Ω then snrWeight P h σ₀sq i else 0
  have hw' : ∀ i, 0 ≤ w' i := fun i ↦ by
    by_cases hi : i ∈ Ω
    · simp only [w', hi, ↓reduceIte]
      exact div_nonneg (mul_nonneg (hP i hi) (hh i hi)) hσ.le
    · simp only [w', hi, ↓reduceIte, le_rfl]
  have heq : subsetCapacity P h σ₀sq Ω = InformationTheory.macCapacity w' Ω := by
    simp only [subsetCapacity, InformationTheory.macCapacity_apply]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
  rw [heq]
  exact InformationTheory.macCapacity_nonneg hw' Ω

/-- The coalition capacity $C_\Omega$ is strictly positive for any nonempty coalition $\Omega$ with
strictly positive powers, channel gains, and noise variance. -/
theorem subsetCapacity_pos {P h : ι → ℝ} {σ₀sq : ℝ} {Ω : Finset ι}
    (hσ : 0 < σ₀sq) (hP : ∀ i ∈ Ω, 0 < P i) (hh : ∀ i ∈ Ω, 0 < h i) (hΩ : Ω.Nonempty) :
    0 < subsetCapacity P h σ₀sq Ω := by
  classical
  let w' : ι → ℝ := fun i ↦ if i ∈ Ω then snrWeight P h σ₀sq i else 1
  have hw' : ∀ i, 0 < w' i := fun i ↦ by
    by_cases hi : i ∈ Ω
    · simp only [w', hi, ↓reduceIte]
      exact div_pos (mul_pos (hP i hi) (hh i hi)) hσ
    · simp only [w', hi, ↓reduceIte, zero_lt_one]
  have heq : subsetCapacity P h σ₀sq Ω = InformationTheory.macCapacity w' Ω := by
    simp only [subsetCapacity, InformationTheory.macCapacity_apply]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
  rw [heq]
  exact InformationTheory.macCapacity_pos hw' hΩ

/-- The coalition capacity $C_\Omega$ is monotone with respect to coalition inclusion
$\Omega_1 \subseteq \Omega_2$. -/
theorem subsetCapacity_mono {P h : ι → ℝ} {σ₀sq : ℝ} {Ω₁ Ω₂ : Finset ι}
    (hσ : 0 < σ₀sq) (hP : ∀ i ∈ Ω₂, 0 ≤ P i) (hh : ∀ i ∈ Ω₂, 0 ≤ h i) (hΩ : Ω₁ ⊆ Ω₂) :
    subsetCapacity P h σ₀sq Ω₁ ≤ subsetCapacity P h σ₀sq Ω₂ := by
  classical
  let w' : ι → ℝ := fun i ↦ if i ∈ Ω₂ then snrWeight P h σ₀sq i else 0
  have hw' : ∀ i, 0 ≤ w' i := fun i ↦ by
    by_cases hi : i ∈ Ω₂
    · simp only [w', hi, ↓reduceIte]
      exact div_nonneg (mul_nonneg (hP i hi) (hh i hi)) hσ.le
    · simp only [w', hi, ↓reduceIte, le_rfl]
  have heq₁ : subsetCapacity P h σ₀sq Ω₁ = InformationTheory.macCapacity w' Ω₁ := by
    simp only [subsetCapacity, InformationTheory.macCapacity_apply]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by simp [w', hΩ hi]
  have heq₂ : subsetCapacity P h σ₀sq Ω₂ = InformationTheory.macCapacity w' Ω₂ := by
    simp only [subsetCapacity, InformationTheory.macCapacity_apply]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
  rw [heq₁, heq₂]
  exact InformationTheory.macCapacity_mono hw' hΩ

/-- The coalition capacity $C_\Omega$ is strictly monotone with respect to strict coalition
inclusion $\Omega_1 \subset \Omega_2$ when powers and channel gains are strictly positive. -/
theorem subsetCapacity_strictMono {P h : ι → ℝ} {σ₀sq : ℝ} {Ω₁ Ω₂ : Finset ι}
    (hσ : 0 < σ₀sq) (hP : ∀ i ∈ Ω₂, 0 < P i) (hh : ∀ i ∈ Ω₂, 0 < h i) (hΩ : Ω₁ ⊂ Ω₂) :
    subsetCapacity P h σ₀sq Ω₁ < subsetCapacity P h σ₀sq Ω₂ := by
  classical
  rw [subsetCapacity_def, subsetCapacity_def]
  have h1 : 0 ≤ ∑ i ∈ Ω₁, snrWeight P h σ₀sq i :=
    Finset.sum_nonneg fun i hi ↦
      div_nonneg (mul_nonneg (hP i (hΩ.subset hi)).le (hh i (hΩ.subset hi)).le) hσ.le
  rcases Finset.exists_of_ssubset hΩ with ⟨x, hx₂, hx₁⟩
  have hlt : ∑ i ∈ Ω₁, snrWeight P h σ₀sq i < ∑ i ∈ Ω₂, snrWeight P h σ₀sq i :=
    Finset.sum_lt_sum_of_subset hΩ.subset hx₂ hx₁
      (div_pos (mul_pos (hP x hx₂) (hh x hx₂)) hσ)
      (fun i hi _ ↦ div_nonneg (mul_nonneg (hP i hi).le (hh i hi).le) hσ.le)
  exact Real.log_lt_log (by linarith) (by linarith)

/-- Submodularity of the AWGN multiple access channel capacity function:
$C(A \cup B) + C(A \cap B) \le C(A) + C(B)$ for all coalitions $A, B$. -/
theorem subsetCapacity_union_add_inter_le [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 ≤ P i) (hh : ∀ i, 0 ≤ h i) (A B : Finset ι) :
    subsetCapacity P h σ₀sq (A ∪ B) + subsetCapacity P h σ₀sq (A ∩ B) ≤
      subsetCapacity P h σ₀sq A + subsetCapacity P h σ₀sq B :=
  InformationTheory.macCapacity_submodular (snrWeight_nonneg hσ hP hh) A B

/-- The minimum guaranteed rate $r_{i,\Omega} = C_\Omega - C_{\Omega \setminus \{i\}}$ of user
$i$ when the signals of the remaining users in $\Omega \setminus \{i\}$ are treated as noise. -/
noncomputable def minGuaranteedRate [DecidableEq ι] (P h : ι → ℝ) (σ₀sq : ℝ)
    (i : ι) (Ω : Finset ι) : ℝ :=
  InformationTheory.macInterferenceRate (snrWeight P h σ₀sq) Ω i

theorem minGuaranteedRate_def [DecidableEq ι] (P h : ι → ℝ) (σ₀sq : ℝ)
    (i : ι) (Ω : Finset ι) :
    minGuaranteedRate P h σ₀sq i Ω =
      InformationTheory.macInterferenceRate (snrWeight P h σ₀sq) Ω i :=
  by rfl

/-- Explicit logarithmic SNR formula for `minGuaranteedRate P h σ₀sq i Ω` when $i \in \Omega$
and $\sigma_0^2 > 0$ with nonnegative powers and channel gains. -/
theorem minGuaranteedRate_eq_log [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ}
    {i : ι} {Ω : Finset ι} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hi : i ∈ Ω) :
    minGuaranteedRate P h σ₀sq i Ω =
      Real.log (1 + P i * h i / (σ₀sq + ∑ k ∈ Ω.erase i, P k * h k)) := by
  rw [minGuaranteedRate_def,
    InformationTheory.macInterferenceRate_eq_log (snrWeight_nonneg hσ hP hh) hi]
  congr 2
  have hS : 0 ≤ ∑ k ∈ Ω.erase i, P k * h k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (hh k)
  have hsum_div : ∑ k ∈ Ω.erase i, snrWeight P h σ₀sq k =
      (∑ k ∈ Ω.erase i, P k * h k) / σ₀sq := by
    simp only [snrWeight, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_div]
  have hσ_ne : σ₀sq ≠ 0 := hσ.ne'
  have hden_ne : σ₀sq + ∑ k ∈ Ω.erase i, P k * h k ≠ 0 := by linarith
  field_simp

@[simp, grind =]
theorem minGuaranteedRate_singleton [DecidableEq ι] (P h : ι → ℝ) (σ₀sq : ℝ) (i : ι) :
    minGuaranteedRate P h σ₀sq i {i} = subsetCapacity P h σ₀sq {i} := by
  simp [minGuaranteedRate, subsetCapacity, InformationTheory.macInterferenceRate_def,
    InformationTheory.macCapacity_empty]

/-- The minimum guaranteed rate $r_{i,\Omega}$ is nonnegative whenever $\sigma_0^2 > 0$ and powers
and channel gains are nonnegative. -/
theorem minGuaranteedRate_nonneg [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ} {i : ι} {Ω : Finset ι}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k) :
    0 ≤ minGuaranteedRate P h σ₀sq i Ω :=
  InformationTheory.macInterferenceRate_nonneg (snrWeight_nonneg hσ hP hh) Ω i

/-- The minimum guaranteed rate $r_{i,\Omega}$ is strictly positive when $i \in \Omega$,
$\sigma_0^2 > 0$, $P_i > 0$, $h_i > 0$, and all other powers and channel gains are nonnegative. -/
theorem minGuaranteedRate_pos [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ} {i : ι} {Ω : Finset ι}
    (hσ : 0 < σ₀sq) (hPi : 0 < P i) (hhi : 0 < h i) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hi : i ∈ Ω) :
    0 < minGuaranteedRate P h σ₀sq i Ω := by
  rw [minGuaranteedRate_eq_log hσ hP hh hi]
  have hsum : 0 ≤ ∑ k ∈ Ω.erase i, P k * h k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (hh k)
  exact Real.log_pos (by linarith [div_pos (mul_pos hPi hhi) (by linarith : 0 < σ₀sq + _)])

/-- Marginal polymatroid identity for the AWGN multiple access channel: for any $i \in \Omega$, the
marginal capacity contribution $C_\Omega - C_{\Omega \setminus \{i\}}$ equals the minimum
guaranteed rate $r_{i,\Omega}$. -/
theorem subsetCapacity_sub_erase_eq_minGuaranteedRate [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ}
    {i : ι} {Ω : Finset ι} (_hσ : 0 < σ₀sq) (_hP : ∀ k, 0 ≤ P k) (_hh : ∀ k, 0 ≤ h k)
    (_hi : i ∈ Ω) :
    subsetCapacity P h σ₀sq Ω - subsetCapacity P h σ₀sq (Ω.erase i) =
      minGuaranteedRate P h σ₀sq i Ω := by
  rw [minGuaranteedRate_def, InformationTheory.macInterferenceRate_def]
  rfl

/-- The minimum guaranteed rate $r_{i,\Omega}$ is antitone in the interfering coalition
$\Omega \ni i$: larger coalitions yield smaller or equal guaranteed rates when treated as noise. -/
theorem minGuaranteedRate_anti [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ} {i : ι}
    {Ω₁ Ω₂ : Finset ι} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k)
    (hΩ : Ω₁ ⊆ Ω₂) (hi : i ∈ Ω₁) :
    minGuaranteedRate P h σ₀sq i Ω₂ ≤ minGuaranteedRate P h σ₀sq i Ω₁ := by
  have hdim := (InformationTheory.isPolymatroidRank_macCapacity
    (snrWeight_nonneg hσ hP hh)).insert_sub_le_insert_sub
    (Finset.erase_subset_erase i hΩ) i
  rw [Finset.insert_erase hi, Finset.insert_erase (hΩ hi)] at hdim
  rw [minGuaranteedRate_def, minGuaranteedRate_def,
    InformationTheory.macInterferenceRate_def, InformationTheory.macInterferenceRate_def]
  exact hdim

/-- The grand-coalition minimum guaranteed rate $r_{i,\mathcal{N}}$ is a lower bound for
$r_{i,\Omega}$ over all coalitions $\Omega \subseteq \mathcal{N}$ containing $i$. -/
theorem minGuaranteedRate_univ_le [Fintype ι] [DecidableEq ι] {P h : ι → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k) (i : ι) (Ω : Finset ι)
    (hi : i ∈ Ω) :
    minGuaranteedRate P h σ₀sq i Finset.univ ≤ minGuaranteedRate P h σ₀sq i Ω :=
  minGuaranteedRate_anti hσ hP hh (Finset.subset_univ Ω) hi

end Capacities

/-! ### Section 2.1: Capacity Region and Maximal Face -/

section CapacityRegion

variable {ι : Type*}

/-- The multiple access channel capacity region $\mathcal{C} \subseteq \mathbb{R}_+^\iota$
associated with a coalition capacity function $C : \mathrm{Finset}\,\iota \to \mathbb{R}$, defined
by nonnegativity $\alpha_i \ge 0$ and the nonempty-coalition sum-rate bounds
$\sum_{i \in \Omega} \alpha_i \le C_\Omega$. -/
@[expose] def capacityRegion (C : Finset ι → ℝ) : Set (ι → ℝ) :=
  {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, α i ≤ C Ω}

theorem capacityRegion_def (C : Finset ι → ℝ) :
    capacityRegion C =
      {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, α i ≤ C Ω} :=
  by rfl

@[simp, grind =]
theorem mem_capacityRegion_iff {C : Finset ι → ℝ} {α : ι → ℝ} :
    α ∈ capacityRegion C ↔
      (∀ i, 0 ≤ α i) ∧ ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, α i ≤ C Ω :=
  by exact Iff.rfl

/-- The zero rate profile belongs to the capacity region whenever all nonempty coalition capacities
are nonnegative. -/
theorem zero_mem_capacityRegion {C : Finset ι → ℝ}
    (hC : ∀ Ω : Finset ι, Ω.Nonempty → 0 ≤ C Ω) :
    (0 : ι → ℝ) ∈ capacityRegion C := by
  refine ⟨fun _ ↦ le_rfl, fun Ω hΩ ↦ ?_⟩
  simpa using hC Ω hΩ

/-- Any rate profile $\alpha$ in the capacity region satisfies the individual rate bound
$\alpha_i \le C_{\{i\}}$. -/
theorem le_singleton_of_mem_capacityRegion {C : Finset ι → ℝ} {α : ι → ℝ}
    (hα : α ∈ capacityRegion C) (i : ι) :
    α i ≤ C {i} := by
  simpa using hα.2 {i} (Finset.singleton_nonempty i)

/-- Any rate profile $\alpha$ in the capacity region satisfies the total sum-rate bound
$\sum_i \alpha_i \le C_{\mathcal{N}}$ when the finite player set is nonempty. -/
theorem sum_univ_le_of_mem_capacityRegion [Fintype ι] [Nonempty ι] {C : Finset ι → ℝ} {α : ι → ℝ}
    (hα : α ∈ capacityRegion C) :
    ∑ i : ι, α i ≤ C Finset.univ :=
  hα.2 Finset.univ Finset.univ_nonempty

/-- For any coalition $\Omega$ (including the empty coalition when $0 \le C_\emptyset$), a profile
$\alpha \in \mathcal{C}$ satisfies $\sum_{i \in \Omega} \alpha_i \le C_\Omega$. -/
theorem sum_le_of_mem_capacityRegion {C : Finset ι → ℝ} {α : ι → ℝ}
    (hC0 : 0 ≤ C ∅) (hα : α ∈ capacityRegion C) (Ω : Finset ι) :
    ∑ i ∈ Ω, α i ≤ C Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simpa using hC0
  · exact hα.2 Ω hΩ

/-- The capacity region $\mathcal{C}$ is a convex subset of $\mathbb{R}^\iota$. -/
theorem convex_capacityRegion (C : Finset ι → ℝ) :
    Convex ℝ (capacityRegion C) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hα.1 i)) (mul_nonneg hb (hβ.1 i)), fun Ω hΩ ↦ ?_⟩
  calc
    ∑ i ∈ Ω, (a • α + b • β) i
      = a * ∑ i ∈ Ω, α i + b * ∑ i ∈ Ω, β i := by
        simp [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * C Ω + b * C Ω :=
        add_le_add (mul_le_mul_of_nonneg_left (hα.2 Ω hΩ) ha)
          (mul_le_mul_of_nonneg_left (hβ.2 Ω hΩ) hb)
    _ = (a + b) * C Ω := by ring
    _ = C Ω := by rw [hab, one_mul]

private lemma continuous_sum_apply (Ω : Finset ι) :
    Continuous (fun α : ι → ℝ ↦ ∑ i ∈ Ω, α i) := by
  classical
  induction Ω using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (continuous_apply i).add ih

/-- The capacity region $\mathcal{C}$ is a closed subset of $\mathbb{R}^\iota$. -/
theorem isClosed_capacityRegion (C : Finset ι → ℝ) :
    IsClosed (capacityRegion C) := by
  have h_eq : capacityRegion C =
      (⋂ i : ι, {α : ι → ℝ | 0 ≤ α i}) ∩
        ⋂ (Ω : Finset ι) (_ : Ω.Nonempty), {α : ι → ℝ | ∑ i ∈ Ω, α i ≤ C Ω} := by
    ext α
    simp [capacityRegion]
  rw [h_eq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_iInter fun Ω ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_sum_apply Ω) continuous_const

/-- The capacity region $\mathcal{C}$ is a compact subset of $\mathbb{R}^\iota$. -/
theorem isCompact_capacityRegion (C : Finset ι → ℝ) :
    IsCompact (capacityRegion C) := by
  have hbox : IsCompact (Set.pi Set.univ fun i : ι ↦ Set.Icc 0 (C {i})) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_capacityRegion C) ?_
  intro α hα i _
  exact ⟨hα.1 i, le_singleton_of_mem_capacityRegion hα i⟩

/-- The AWGN multiple access channel capacity region $\mathcal{C}(P, h, \sigma_0^2)$ defined by the
coalition capacities $C_\Omega = \log(1 + \sum_{i \in \Omega} P_i h_i / \sigma_0^2)$. -/
@[expose] noncomputable def awgnCapacityRegion (P h : ι → ℝ) (σ₀sq : ℝ) : Set (ι → ℝ) :=
  capacityRegion (subsetCapacity P h σ₀sq)

/-- Bridge equality between `capacityRegion (subsetCapacity P h σ₀sq)` and
`InformationTheory.macCapacityRegion (snrWeight P h σ₀sq)`. -/
theorem capacityRegion_subsetCapacity_eq (P h : ι → ℝ) (σ₀sq : ℝ) :
    capacityRegion (subsetCapacity P h σ₀sq) =
      InformationTheory.macCapacityRegion (snrWeight P h σ₀sq) := by
  ext α
  exact InformationTheory.mem_macCapacityRegion_iff_nonempty.symm

theorem awgnCapacityRegion_def (P h : ι → ℝ) (σ₀sq : ℝ) :
    awgnCapacityRegion P h σ₀sq = capacityRegion (subsetCapacity P h σ₀sq) :=
  by rfl

@[simp, grind =]
theorem mem_awgnCapacityRegion_iff {P h : ι → ℝ} {σ₀sq : ℝ} {α : ι → ℝ} :
    α ∈ awgnCapacityRegion P h σ₀sq ↔
      (∀ i, 0 ≤ α i) ∧
        ∀ Ω : Finset ι, Ω.Nonempty → ∑ i ∈ Ω, α i ≤ subsetCapacity P h σ₀sq Ω :=
  by exact Iff.rfl

/-- The AWGN capacity region is nonempty whenever $\sigma_0^2 > 0$ and transmit powers and channel
gains are nonnegative. -/
theorem nonempty_awgnCapacityRegion {P h : ι → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ i, 0 ≤ P i) (hh : ∀ i, 0 ≤ h i) :
    (awgnCapacityRegion P h σ₀sq).Nonempty :=
  ⟨0, zero_mem_capacityRegion fun Ω _ ↦
    InformationTheory.macCapacity_nonneg (snrWeight_nonneg hσ hP hh) Ω⟩

/-- The AWGN capacity region is convex. -/
theorem convex_awgnCapacityRegion (P h : ι → ℝ) (σ₀sq : ℝ) :
    Convex ℝ (awgnCapacityRegion P h σ₀sq) :=
  convex_capacityRegion (subsetCapacity P h σ₀sq)

/-- The AWGN capacity region is closed. -/
theorem isClosed_awgnCapacityRegion (P h : ι → ℝ) (σ₀sq : ℝ) :
    IsClosed (awgnCapacityRegion P h σ₀sq) :=
  isClosed_capacityRegion (subsetCapacity P h σ₀sq)

/-- The AWGN capacity region is compact. -/
theorem isCompact_awgnCapacityRegion (P h : ι → ℝ) (σ₀sq : ℝ) :
    IsCompact (awgnCapacityRegion P h σ₀sq) :=
  isCompact_capacityRegion (subsetCapacity P h σ₀sq)

/-- The maximal (dominant) face $\mathrm{Face}_{\max}(\mathcal{C})$ of the capacity region,
consisting of all feasible rate profiles achieving the grand-coalition sum capacity
$\sum_{i \in \mathcal{N}} \alpha_i = C_{\mathcal{N}}$. -/
@[expose] def maxFace [Fintype ι] (C : Finset ι → ℝ) : Set (ι → ℝ) :=
  {α ∈ capacityRegion C | ∑ i : ι, α i = C Finset.univ}

theorem maxFace_def [Fintype ι] (C : Finset ι → ℝ) :
    maxFace C = {α ∈ capacityRegion C | ∑ i : ι, α i = C Finset.univ} :=
  by rfl

@[simp, grind =]
theorem mem_maxFace_iff [Fintype ι] {C : Finset ι → ℝ} {α : ι → ℝ} :
    α ∈ maxFace C ↔ α ∈ capacityRegion C ∧ ∑ i : ι, α i = C Finset.univ :=
  by exact Iff.rfl

/-- The maximal face is a subset of the capacity region. -/
theorem maxFace_subset_capacityRegion [Fintype ι] (C : Finset ι → ℝ) :
    maxFace C ⊆ capacityRegion C :=
  fun _ hα ↦ hα.1

/-- The maximal face $\mathrm{Face}_{\max}(\mathcal{C})$ is convex. -/
theorem convex_maxFace [Fintype ι] (C : Finset ι → ℝ) :
    Convex ℝ (maxFace C) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨convex_capacityRegion C hα.1 hβ.1 ha hb hab, ?_⟩
  calc
    ∑ i : ι, (a • α + b • β) i
      = a * ∑ i : ι, α i + b * ∑ i : ι, β i := by
        simp [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = a * C Finset.univ + b * C Finset.univ := by rw [hα.2, hβ.2]
    _ = (a + b) * C Finset.univ := by ring
    _ = C Finset.univ := by rw [hab, one_mul]

/-- The maximal face $\mathrm{Face}_{\max}(\mathcal{C})$ is closed. -/
theorem isClosed_maxFace [Fintype ι] (C : Finset ι → ℝ) :
    IsClosed (maxFace C) :=
  (isClosed_capacityRegion C).inter
    (isClosed_eq (continuous_sum_apply Finset.univ) continuous_const)

/-- The maximal face $\mathrm{Face}_{\max}(\mathcal{C})$ is compact. -/
theorem isCompact_maxFace [Fintype ι] (C : Finset ι → ℝ) :
    IsCompact (maxFace C) :=
  (isCompact_capacityRegion C).of_isClosed_subset (isClosed_maxFace C)
    (maxFace_subset_capacityRegion C)

/-- Every rate profile $\alpha$ on the maximal face satisfies the marginal lower bound
$C_{\mathcal{N}} - C_{\mathcal{N} \setminus \{i\}} \le \alpha_i$ for each user $i$. -/
theorem le_of_mem_maxFace [Fintype ι] [DecidableEq ι] {C : Finset ι → ℝ} {α : ι → ℝ}
    (hC0 : 0 ≤ C ∅) (hα : α ∈ maxFace C) (i : ι) :
    C Finset.univ - C (Finset.univ.erase i) ≤ α i := by
  have hsum : ∑ k ∈ Finset.univ.erase i, α k + α i = C Finset.univ := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hα.2]
  have herase : ∑ k ∈ Finset.univ.erase i, α k ≤ C (Finset.univ.erase i) :=
    sum_le_of_mem_capacityRegion hC0 hα.1 (Finset.univ.erase i)
  linarith

/-- The maximal (dominant) face $\mathrm{Face}_{\max}(\mathcal{C}(P, h, \sigma_0^2))$ of the
AWGN capacity region. -/
@[expose] noncomputable def awgnMaxFace [Fintype ι] (P h : ι → ℝ) (σ₀sq : ℝ) : Set (ι → ℝ) :=
  maxFace (subsetCapacity P h σ₀sq)

theorem awgnMaxFace_def [Fintype ι] (P h : ι → ℝ) (σ₀sq : ℝ) :
    awgnMaxFace P h σ₀sq = maxFace (subsetCapacity P h σ₀sq) :=
  by rfl

@[simp, grind =]
theorem mem_awgnMaxFace_iff [Fintype ι] {P h : ι → ℝ} {σ₀sq : ℝ} {α : ι → ℝ} :
    α ∈ awgnMaxFace P h σ₀sq ↔
      α ∈ awgnCapacityRegion P h σ₀sq ∧
        ∑ i : ι, α i = subsetCapacity P h σ₀sq Finset.univ :=
  by exact Iff.rfl

/-- Bridge equality between `maxFace (subsetCapacity P h σ₀sq)` and
`InformationTheory.macMaximalFace (snrWeight P h σ₀sq)`. -/
theorem maxFace_subsetCapacity_eq [Fintype ι] (P h : ι → ℝ) (σ₀sq : ℝ) :
    maxFace (subsetCapacity P h σ₀sq) =
      InformationTheory.macMaximalFace (snrWeight P h σ₀sq) := by
  ext α
  simp only [mem_maxFace_iff, InformationTheory.mem_macMaximalFace_iff,
    InformationTheory.mem_macCapacityRegion_iff_nonempty]
  rfl

/-- On the maximal face of the AWGN capacity region, every user $i$ receives at least the minimum
guaranteed rate $r_{i,\mathcal{N}}$. -/
theorem minGuaranteedRate_le_of_mem_maxFace [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} {α : ι → ℝ}
    (_hσ : 0 < σ₀sq) (_hP : ∀ k, 0 ≤ P k) (_hh : ∀ k, 0 ≤ h k)
    (hα : α ∈ maxFace (subsetCapacity P h σ₀sq)) (i : ι) :
    minGuaranteedRate P h σ₀sq i Finset.univ ≤ α i := by
  rw [maxFace_subsetCapacity_eq] at hα
  exact InformationTheory.macInterferenceRate_le_of_mem_macMaximalFace hα i

/-- The maximal face of the AWGN capacity region coincides with the set of feasible profiles in
$\mathcal{C}$ satisfying $\alpha_i \ge r_{i,\mathcal{N}}$ for all $i$ and
$\sum_i \alpha_i = C_{\mathcal{N}}$. -/
theorem maxFace_awgn_eq_setOf_minGuaranteedRate_le [Fintype ι] [DecidableEq ι]
    {P h : ι → ℝ} {σ₀sq : ℝ} (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k) :
    maxFace (subsetCapacity P h σ₀sq) =
      {α ∈ awgnCapacityRegion P h σ₀sq |
        (∀ i, minGuaranteedRate P h σ₀sq i Finset.univ ≤ α i) ∧
          ∑ i : ι, α i = subsetCapacity P h σ₀sq Finset.univ} := by
  ext α
  simp only [Set.mem_ofPred_eq, mem_maxFace_iff, awgnCapacityRegion_def]
  exact ⟨fun hα ↦ ⟨hα.1, fun i ↦ minGuaranteedRate_le_of_mem_maxFace hσ hP hh hα i, hα.2⟩,
    fun ⟨hα1, _, hα2⟩ ↦ ⟨hα1, hα2⟩⟩

/-- The maximal face of the AWGN multiple access channel capacity region is nonempty whenever
$\sigma_0^2 > 0$ and transmit powers and channel gains are nonnegative (witnessed by greedy
completion from zero). -/
theorem nonempty_maxFace_awgn [Fintype ι] {P h : ι → ℝ} {σ₀sq : ℝ}
    (hσ : 0 < σ₀sq) (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k) :
    (maxFace (subsetCapacity P h σ₀sq)).Nonempty := by
  obtain ⟨β, hβ, -⟩ := InformationTheory.exists_le_mem_macMaximalFace
    (snrWeight_nonneg hσ hP hh)
    (InformationTheory.zero_mem_macCapacityRegion (snrWeight_nonneg hσ hP hh))
  rw [← maxFace_subsetCapacity_eq] at hβ
  exact ⟨β, hβ⟩

end CapacityRegion

/-! ### Section 2.1, Example 1: Three-User Capacity Region and Incidence Matrix $M_3$ -/

section Example1

/-- The $7 \times 3$ coalition incidence matrix $M_3 \in \mathbb{R}^{7 \times 3}$ for the
three-user capacity region, whose rows correspond to the seven nonempty coalitions
$\{1\}, \{2\}, \{3\}, \{1, 2\}, \{1, 3\}, \{2, 3\}, \{1, 2, 3\}$. -/
def exampleM3 : Matrix (Fin 7) (Fin 3) ℝ :=
  InformationTheory.threeUserMacMatrix

theorem exampleM3_def :
    exampleM3 = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1],
      ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleM3, InformationTheory.threeUserMacMatrix_def]

/-- The seven-component capacity bound vector $\zeta_3 =
[C_{\{1\}}, C_{\{2\}}, C_{\{3\}}, C_{\{1,2\}}, C_{\{1,3\}}, C_{\{2,3\}}, C_{\{1,2,3\}}]^T$ for a
general three-user coalition capacity function. -/
def exampleZeta3 (C : Finset (Fin 3) → ℝ) : Fin 7 → ℝ :=
  ![C {0}, C {1}, C {2}, C {0, 1}, C {0, 2}, C {1, 2}, C {0, 1, 2}]

theorem exampleZeta3_def (C : Finset (Fin 3) → ℝ) :
    exampleZeta3 C = ![C {0}, C {1}, C {2}, C {0, 1}, C {0, 2}, C {1, 2}, C {0, 1, 2}] :=
  by rfl

/-- The seven-component AWGN capacity bound vector $\zeta_3$ for three users with powers $P$,
channel gains $h$, and noise variance $\sigma_0^2$. -/
noncomputable def awgnExampleZeta3 (P h : Fin 3 → ℝ) (σ₀sq : ℝ) : Fin 7 → ℝ :=
  InformationTheory.threeUserMacRhs (snrWeight P h σ₀sq)

theorem exampleZeta3_subsetCapacity (P h : Fin 3 → ℝ) (σ₀sq : ℝ) :
    exampleZeta3 (subsetCapacity P h σ₀sq) = awgnExampleZeta3 P h σ₀sq := by
  rw [awgnExampleZeta3, InformationTheory.threeUserMacRhs_def]
  rfl

theorem awgnExampleZeta3_def (P h : Fin 3 → ℝ) (σ₀sq : ℝ) :
    awgnExampleZeta3 P h σ₀sq = exampleZeta3 (subsetCapacity P h σ₀sq) :=
  (exampleZeta3_subsetCapacity P h σ₀sq).symm

private lemma finset_fin3_cases (Ω : Finset (Fin 3)) :
    Ω = ∅ ∨ Ω = {0} ∨ Ω = {1} ∨ Ω = {2} ∨
      Ω = {0, 1} ∨ Ω = {0, 2} ∨ Ω = {1, 2} ∨ Ω = {0, 1, 2} := by
  fin_cases Ω <;> decide

/-- The three-user capacity region $\mathcal{C} \subseteq \mathbb{R}_+^3$ is equivalently
characterized by $\alpha \ge 0$ and the matrix inequality $M_3 \alpha \le \zeta_3$. -/
theorem mem_capacityRegion_fin3_iff_exampleM3 (C : Finset (Fin 3) → ℝ) (α : Fin 3 → ℝ) :
    α ∈ capacityRegion C ↔
      (∀ i, 0 ≤ α i) ∧
        ∀ r : Fin 7, ∑ c : Fin 3, exampleM3 r c * α c ≤ exampleZeta3 C r := by
  rw [mem_capacityRegion_iff]
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  refine and_congr_right fun _ ↦ ⟨fun h r ↦ ?_, fun h Ω hΩ ↦ ?_⟩
  · fin_cases r
    · simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h {0} (Finset.singleton_nonempty 0)
    · simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h {1} (Finset.singleton_nonempty 1)
    · simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h {2} (Finset.singleton_nonempty 2)
    · have h01 := h {0, 1} (by simp)
      rw [Finset.sum_pair (by decide)] at h01
      simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h01
    · have h02 := h {0, 2} (by simp)
      rw [Finset.sum_pair (by decide)] at h02
      simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h02
    · have h12 := h {1, 2} (by simp)
      rw [Finset.sum_pair (by decide)] at h12
      simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h12
    · have h012 := h {0, 1, 2} (by simp)
      rw [huniv, Fin.sum_univ_three] at h012
      simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three, huniv] using h012
  · rcases finset_fin3_cases Ω with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hΩ
    · simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h 0
    · simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h 1
    · simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h 2
    · rw [Finset.sum_pair (by decide)]
      simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h 3
    · rw [Finset.sum_pair (by decide)]
      simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h 4
    · rw [Finset.sum_pair (by decide)]
      simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three] using h 5
    · rw [huniv, Fin.sum_univ_three]
      simpa [exampleM3, InformationTheory.threeUserMacMatrix_def, exampleZeta3,
        Fin.sum_univ_three, huniv] using h 6

/-- The three-user AWGN capacity region $\mathcal{C}(P, h, \sigma_0^2) \subseteq \mathbb{R}_+^3$
is characterized by $\alpha \ge 0$ and $M_3 \alpha \le \zeta_3(P, h, \sigma_0^2)$. -/
theorem mem_awgnCapacityRegion_fin3_iff (P h : Fin 3 → ℝ) (σ₀sq : ℝ) (α : Fin 3 → ℝ) :
    α ∈ awgnCapacityRegion P h σ₀sq ↔
      (∀ i, 0 ≤ α i) ∧ Matrix.mulVec exampleM3 α ≤ awgnExampleZeta3 P h σ₀sq := by
  rw [awgnCapacityRegion_def, capacityRegion_subsetCapacity_eq]
  exact InformationTheory.mem_macCapacityRegion_fin_three_iff (snrWeight P h σ₀sq) α

private def exampleM3Int : Matrix (Fin 7) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

private lemma exampleM3_eq_map_int :
    exampleM3 = exampleM3Int.map (Int.castRingHom ℝ) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [exampleM3, exampleM3Int, InformationTheory.threeUserMacMatrix_def]

private lemma det_submatrix_exampleM3_eq_int {k : ℕ}
    (row : Fin k → Fin 7) (col : Fin k → Fin 3) :
    (exampleM3.submatrix row col).det =
      ((exampleM3Int.submatrix row col).det : ℝ) := by
  rw [exampleM3_eq_map_int]
  have hsub : (exampleM3Int.map (Int.castRingHom ℝ)).submatrix row col =
      (exampleM3Int.submatrix row col).map (Int.castRingHom ℝ) := by rfl
  rw [hsub]
  exact (RingHom.map_det (Int.castRingHom ℝ) (exampleM3Int.submatrix row col)).symm

private lemma exampleM3Int_entry_eq_zero_or_one (r : Fin 7) (c : Fin 3) :
    exampleM3Int r c = 0 ∨ exampleM3Int r c = 1 := by
  fin_cases r <;> fin_cases c <;> decide

/-- Every $k \times k$ square submatrix of $M_3$ of order $k \le 2$ has determinant in
$\{-1, 0, 1\}$. -/
theorem det_submatrix_exampleM3_mem_of_le_two {k : ℕ} (hk : k ≤ 2)
    (row : Fin k → Fin 7) (col : Fin k → Fin 3) :
    (exampleM3.submatrix row col).det ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [det_submatrix_exampleM3_eq_int]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp
  · rw [Matrix.det_fin_one]
    rcases exampleM3Int_entry_eq_zero_or_one (row 0) (col 0) with h | h <;> simp [h]
  · rw [Matrix.det_fin_two]
    rcases exampleM3Int_entry_eq_zero_or_one (row 0) (col 0) with h00 | h00 <;>
      rcases exampleM3Int_entry_eq_zero_or_one (row 0) (col 1) with h01 | h01 <;>
      rcases exampleM3Int_entry_eq_zero_or_one (row 1) (col 0) with h10 | h10 <;>
      rcases exampleM3Int_entry_eq_zero_or_one (row 1) (col 1) with h11 | h11 <;>
      simp [h00, h01, h10, h11]

/-- The $3 \times 3$ submatrix of $M_3$ formed by the three two-user rows $\{3, 4, 5\}$
(corresponding to $\{1, 2\}, \{1, 3\}, \{2, 3\}$) has determinant $-2$. -/
theorem det_submatrix_exampleM3_rows345 :
    (exampleM3.submatrix ![3, 4, 5] id).det = -2 :=
  InformationTheory.threeUserMacMatrix_submatrix_det_eq_neg_two

private lemma det_submatrix_exampleM3Int_fin3_id_cases (r0 r1 r2 : Fin 7) :
    ((exampleM3Int.submatrix ![r0, r1, r2] id).det ∈ ({-1, 0, 1} : Set ℤ)) ↔
      ({r0, r1, r2} : Finset (Fin 7)) ≠ {3, 4, 5} := by
  fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;> decide

private lemma det_submatrix_exampleM3Int_fin3_id_mem (r0 r1 r2 : Fin 7) :
    (exampleM3Int.submatrix ![r0, r1, r2] id).det ∈ ({-2, -1, 0, 1, 2} : Set ℤ) := by
  fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;> decide

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma det_submatrix_fin3_col (M : Matrix (Fin 3) (Fin 3) ℤ) (c0 c1 c2 : Fin 3)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    (M.submatrix id ![c0, c1, c2]).det = M.det ∨
      (M.submatrix id ![c0, c1, c2]).det = -M.det := by
  rcases fin3_cases c0 with rfl | rfl | rfl <;>
    rcases fin3_cases c1 with rfl | rfl | rfl <;>
    rcases fin3_cases c2 with rfl | rfl | rfl <;>
    try contradiction
  all_goals
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    first | (left; trivial) | (left; ring; done) | (right; ring)

private lemma det_submatrix_int_fin3_eq_zero_or_id
    (row : Fin 3 → Fin 7) (col : Fin 3 → Fin 3) :
    (exampleM3Int.submatrix row col).det = 0 ∨
      (exampleM3Int.submatrix row col).det =
        (exampleM3Int.submatrix ![row 0, row 1, row 2] id).det ∨
      (exampleM3Int.submatrix row col).det =
        -(exampleM3Int.submatrix ![row 0, row 1, row 2] id).det := by
  have hrow_eq : row = ![row 0, row 1, row 2] := by ext i; fin_cases i <;> rfl
  have hcol_eq : col = ![col 0, col 1, col 2] := by ext i; fin_cases i <;> rfl
  by_cases hcol01 : col 0 = col 1
  · exact Or.inl (Matrix.det_zero_of_column_eq (by decide : (0 : Fin 3) ≠ 1)
      (by intro i; simp [hcol01]))
  by_cases hcol02 : col 0 = col 2
  · exact Or.inl (Matrix.det_zero_of_column_eq (by decide : (0 : Fin 3) ≠ 2)
      (by intro i; simp [hcol02]))
  by_cases hcol12 : col 1 = col 2
  · exact Or.inl (Matrix.det_zero_of_column_eq (by decide : (1 : Fin 3) ≠ 2)
      (by intro i; simp [hcol12]))
  have hsub : exampleM3Int.submatrix row col =
      (exampleM3Int.submatrix ![row 0, row 1, row 2] id).submatrix id ![col 0, col 1, col 2] := by
    rw [← hrow_eq, ← hcol_eq]; rfl
  rw [hsub]
  exact Or.inr (det_submatrix_fin3_col (exampleM3Int.submatrix ![row 0, row 1, row 2] id)
    (col 0) (col 1) (col 2) hcol01 hcol02 hcol12)

/-- A $3 \times 3$ submatrix of $M_3$ has determinant in $\{-1, 0, 1\}$ whenever its selected row
set is not the triple $\{3, 4, 5\}$ of all three two-user coalitions. -/
theorem det_submatrix_exampleM3_mem_of_not_rows345 (row : Fin 3 → Fin 7) (col : Fin 3 → Fin 3)
    (hrow : ({row 0, row 1, row 2} : Finset (Fin 7)) ≠ {3, 4, 5}) :
    (exampleM3.submatrix row col).det ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [det_submatrix_exampleM3_eq_int]
  have hdet := (det_submatrix_exampleM3Int_fin3_id_cases (row 0) (row 1) (row 2)).mpr hrow
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdet ⊢
  rcases det_submatrix_int_fin3_eq_zero_or_id row col with hdet_eq | hdet_eq | hdet_eq <;>
    rw [hdet_eq]
  · simp
  · rcases hdet with hval | hval | hval <;> · rw [hval]; norm_num
  · rcases hdet with hval | hval | hval <;> · rw [hval]; norm_num

/-- Every square submatrix of $M_3$ of any order $k$ has determinant in $\{-2, -1, 0, 1, 2\}$. -/
theorem det_submatrix_exampleM3_mem {k : ℕ} (row : Fin k → Fin 7) (col : Fin k → Fin 3) :
    (exampleM3.submatrix row col).det ∈ ({-2, -1, 0, 1, 2} : Set ℝ) := by
  by_cases hk2 : k ≤ 2
  · have h := det_submatrix_exampleM3_mem_of_le_two hk2 row col
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    rcases h with hval | hval | hval <;> simp [hval]
  by_cases hk3 : k = 3
  · subst hk3
    rw [det_submatrix_exampleM3_eq_int]
    have hdet := det_submatrix_exampleM3Int_fin3_id_mem (row 0) (row 1) (row 2)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdet ⊢
    rcases det_submatrix_int_fin3_eq_zero_or_id row col with hdet_eq | hdet_eq | hdet_eq <;>
      rw [hdet_eq]
    · simp
    · rcases hdet with hval | hval | hval | hval | hval <;> · rw [hval]; norm_num
    · rcases hdet with hval | hval | hval | hval | hval <;> · rw [hval]; norm_num
  · have hnot_inj : ¬ Function.Injective col := fun hinj ↦ by
      have hcard := Fintype.card_le_of_injective col hinj
      simp only [Fintype.card_fin] at hcard; omega
    simp only [Function.Injective, not_forall] at hnot_inj
    rcases hnot_inj with ⟨j₁, j₂, heq, hne⟩
    have hzero : (exampleM3.submatrix row col).det = 0 :=
      Matrix.det_zero_of_column_eq hne (by intro i; simp [heq])
    simp [hzero]

/-- For the symmetric three-user AWGN MAC with $P_i = 25, h_i = 1, \sigma_0^2 = 1/10$, every
singleton capacity $C_{\{i\}}$ equals $\log 251$. -/
theorem example1_subsetCapacity_singleton (i : Fin 3) :
    subsetCapacity (fun _ : Fin 3 ↦ (25 : ℝ)) (fun _ ↦ 1) (1 / 10) {i} = Real.log 251 := by
  rw [subsetCapacity_const]
  norm_num

/-- For the symmetric three-user AWGN MAC with $P_i = 25, h_i = 1, \sigma_0^2 = 1/10$, every
two-user capacity $C_{\{i, j\}}$ ($i \ne j$) equals $\log 501$. -/
theorem example1_subsetCapacity_pair {i j : Fin 3} (hij : i ≠ j) :
    subsetCapacity (fun _ : Fin 3 ↦ (25 : ℝ)) (fun _ ↦ 1) (1 / 10) {i, j} = Real.log 501 := by
  rw [subsetCapacity_const, Finset.card_pair hij]
  norm_num

/-- For the symmetric three-user AWGN MAC with $P_i = 25, h_i = 1, \sigma_0^2 = 1/10$, the
three-user sum capacity $C_{\{1, 2, 3\}}$ equals $\log 751$. -/
theorem example1_subsetCapacity_univ :
    subsetCapacity (fun _ : Fin 3 ↦ (25 : ℝ)) (fun _ ↦ 1) (1 / 10) Finset.univ =
      Real.log 751 := by
  rw [subsetCapacity_const]
  norm_num

end Example1

end Papers.arxiv_1103_2496
