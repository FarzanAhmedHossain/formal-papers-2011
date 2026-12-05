module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Nevo,
   "A New Formula for the Natural Logarithm of a Natural Number",
   arXiv:1107.4731 (v1), https://arxiv.org/abs/1107.4731.
   Original paper copyright (c) 2011 Shahar Nevo, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Euler-Mascheroni Differences and Block-Harmonic Logarithm Series

This module formalizes Sections 1 and 2 (up to the positive-rational logarithm series) of
Shahar Nevo, *"A New Formula for the Natural Logarithm of a Natural Number"*, `arXiv:1107.4731v1`.

Starting from the harmonic-logarithm difference sequence `A_n = H_n - log n` (`harmonicLogDiff`,
with `A_0 = 0`), we prove its convergence to the Euler-Mascheroni constant `γ`, establish the
elementary Lagrange Mean Value Theorem representation and strict two-sided bounds
`-1 / (n (n + 1)) < A_{n+1} - A_n < 0` for `n ≥ 1`, and deduce summability and the telescoping sum
`∑_{n=0}^∞ (A_{n+1} - A_n) = γ`.

Comparing `A_{n T}` with `A_n` yields the block-harmonic series representations for `log T` for all
integers `T ≥ 1`, the specialization at `T = 2` to the grouped and ungrouped alternating harmonic
series for `log 2`, the realization of the block series for `log T` as an explicit bijection
rearrangement of the conditionally convergent series `1 - 1 + 1/2 - 1/2 + 1/3 - 1/3 + ⋯`, and the
resulting series for `log (M / L)` and `log Q` for any positive rational `Q`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_1107_4731`.

* `harmonicLogDiff`: the sequence `A_n = H_n - log n`, with `harmonicLogDiff_def`,
  `harmonicLogDiff_zero`, `harmonicLogDiff_one`, `harmonicLogDiff_eq_sum_Icc`,
  `harmonicLogDiff_eq_sum_range`, and `harmonicLogDiff_succ_sub`.
* `tendsto_harmonicLogDiff`: `A_n → γ` as `n → ∞`.
* `exists_theta_harmonicLogDiff_succ_sub`: Lagrange Mean Value Theorem representation
  `A_{n+1} - A_n = 1 / (n + 1) - 1 / (n + θ) = (θ - 1) / ((n + 1) (n + θ))` with `θ ∈ (0, 1)`.
* `harmonicLogDiff_succ_sub_lt_zero` and `neg_one_div_mul_lt_harmonicLogDiff_succ_sub`: strict
  inequalities `-1 / (n (n + 1)) < A_{n+1} - A_n < 0` for `1 ≤ n`.
* `summable_harmonicLogDiff_succ_sub` and `hasSum_harmonicLogDiff_succ_sub`: unconditional
  summability and `HasSum` evaluation `∑_{n=0}^∞ (A_{n+1} - A_n) = γ`.
* `harmonicLogDiff_mul_eq`, `tendsto_harmonicLogDiff_mul`, and `tendsto_sum_blockHarmonic_sub_inv`:
  block decomposition of `A_{n T}`, its limit `γ`, and convergence of the partial sums
  `∑_{k=0}^{n-1} (∑_{j=1}^T 1 / (k T + j) - 1 / (k + 1))` to `log T`.
* `hasSum_log_nat_blocks` and `log_nat_eq_tsum_blocks`: block-harmonic series for `log T` for
  `1 ≤ T`.
* `hasSum_log_nat` and `log_nat_eq_tsum`: numerator-zero-sum block series
  `log T = ∑_{k=0}^∞ (∑_{j=1}^{T-1} 1 / (k T + j) - (T - 1) / (k T + T))` for `1 ≤ T`.
* `hasSum_log_two_grouped` and `tendsto_sum_alternating_harmonic_log_two`: grouped and ungrouped
  alternating harmonic series for `log 2`.
* `pairedHarmonicTerm`: the sequence `1, -1, 1/2, -1/2, 1/3, -1/3, …` with `pairedHarmonicTerm_def`,
  `pairedHarmonicTerm_two_mul`, `pairedHarmonicTerm_two_mul_add_one`, conditional convergence
  `tendsto_sum_pairedHarmonicTerm` to `0`, and non-summability `not_summable_pairedHarmonicTerm`.
* `blockRearrangementEquiv`: explicit bijection `ℕ ≃ ℕ` rearranging `pairedHarmonicTerm` into
  blocks of `T` positive terms followed by `1` negative term, with `blockRearrangementEquiv_apply`,
  `blockRearrangementEquiv_mul_add_of_lt`, `blockRearrangementEquiv_mul_add_self`,
  `blockRearrangementEquiv_symm_apply`, `blockRearrangementEquiv_symm_two_mul_apply`,
  `blockRearrangementEquiv_symm_two_mul_add_one_apply`, and rearranged convergence
  `tendsto_sum_pairedHarmonicTerm_rearranged` to `log T`.
* `hasSum_log_div_nat` and `hasSum_log_pos_rat`: block-difference series for `log (M / L)`
  (`1 ≤ M`, `1 ≤ L`) and `log Q` (`0 < Q` in `ℚ`).

## Source correspondence

* Section 1 (`arXiv:1107.4731v1`, equation `(1)` and Lagrange Mean Value Theorem difference
  bounds): `harmonicLogDiff`, `tendsto_harmonicLogDiff`, `exists_theta_harmonicLogDiff_succ_sub`,
  `harmonicLogDiff_succ_sub_lt_zero`, `neg_one_div_mul_lt_harmonicLogDiff_succ_sub`,
  `summable_harmonicLogDiff_succ_sub`, and `hasSum_harmonicLogDiff_succ_sub`.
* Section 2 (`arXiv:1107.4731v1`, equations `(2)`, `(3)`, `(4)`, alternating harmonic
  specialization, conditional-rearrangement theorem, and positive-rational series):
  `harmonicLogDiff_mul_eq`, `tendsto_harmonicLogDiff_mul`, `tendsto_sum_blockHarmonic_sub_inv`,
  `hasSum_log_nat_blocks`, `log_nat_eq_tsum_blocks`, `hasSum_log_nat`, `log_nat_eq_tsum`,
  `hasSum_log_two_grouped`, `tendsto_sum_alternating_harmonic_log_two`, `pairedHarmonicTerm`,
  `tendsto_sum_pairedHarmonicTerm`, `not_summable_pairedHarmonicTerm`, `blockRearrangementEquiv`,
  `tendsto_sum_pairedHarmonicTerm_rearranged`, `hasSum_log_div_nat`, and `hasSum_log_pos_rat`.
-/

public section

namespace Papers.arxiv_1107_4731

/-! ### Harmonic-logarithm difference sequence -/

/-- The harmonic-logarithm difference sequence `A_n = H_n - log n`, satisfying `A_0 = 0` and
`A_n = ∑ k ∈ Finset.Icc 1 n, 1 / k - log n` for `1 ≤ n`. -/
noncomputable def harmonicLogDiff (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n

/-- Unfolding equation for `harmonicLogDiff`. -/
theorem harmonicLogDiff_def (n : ℕ) :
    harmonicLogDiff n = (harmonic n : ℝ) - Real.log n := by
  rfl

@[simp, grind =]
theorem harmonicLogDiff_zero : harmonicLogDiff 0 = 0 := by
  simp [harmonicLogDiff]

@[simp]
theorem harmonicLogDiff_one : harmonicLogDiff 1 = 1 := by
  simp [harmonicLogDiff, harmonic_succ]

/-- For `1 ≤ n`, `harmonicLogDiff n` equals `(∑ k ∈ Finset.Icc 1 n, 1 / k) - log n`. -/
theorem harmonicLogDiff_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    harmonicLogDiff n = (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) - Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [harmonicLogDiff_one]
  | succ m hm ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_right_of_le hm
    rw [harmonicLogDiff_def, harmonic_succ, Rat.cast_add, Finset.sum_Icc_succ_top hm1]
    have hsum : (harmonic m : ℝ) = ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / k := by
      linarith [ih, harmonicLogDiff_def m]
    rw [hsum]
    push_cast
    ring

/-- For every natural number `n`, `harmonicLogDiff n` equals
`(∑ k ∈ Finset.range n, 1 / (k + 1)) - log n`. -/
theorem harmonicLogDiff_eq_sum_range (n : ℕ) :
    harmonicLogDiff n = (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1 : ℕ)) - Real.log n := by
  rw [harmonicLogDiff_def, harmonic, Rat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [one_div]

/-- Forward difference identity `A_{n+1} - A_n = 1 / (n + 1) - log (n + 1) + log n` for `1 ≤ n`. -/
theorem harmonicLogDiff_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    harmonicLogDiff (n + 1) - harmonicLogDiff n =
      1 / ((n + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) + Real.log n := by
  have hn1 : 1 ≤ n + 1 := Nat.le_add_right_of_le hn
  rw [harmonicLogDiff_eq_sum_Icc hn1, harmonicLogDiff_eq_sum_Icc hn, Finset.sum_Icc_succ_top hn1]
  ring

/-! ### Convergence to the Euler-Mascheroni constant and Lagrange Mean Value Theorem bounds -/

/-- The sequence `harmonicLogDiff n` converges to `Real.eulerMascheroniConstant` as `n → ∞`. -/
theorem tendsto_harmonicLogDiff :
    Filter.Tendsto harmonicLogDiff Filter.atTop (nhds Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- By Lagrange's Mean Value Theorem applied to `log` on `[n, n + 1]` (`1 ≤ n`), there exists
`θ ∈ (0, 1)` such that
`A_{n+1} - A_n = 1 / (n + 1) - 1 / (n + θ) = (θ - 1) / ((n + 1) * (n + θ))`. -/
theorem exists_theta_harmonicLogDiff_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      harmonicLogDiff (n + 1) - harmonicLogDiff n =
        1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℝ) + θ) ∧
      1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℝ) + θ) =
        (θ - 1) / (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + θ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
  have hcont : ContinuousOn Real.log (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
    refine Real.continuousOn_log.mono fun x hx ↦ ?_
    exact ne_of_gt (lt_of_lt_of_le hn_pos hx.1)
  have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt Real.log x⁻¹ x := by
    intro x hx
    exact Real.hasDerivAt_log (ne_of_gt ( hn_pos.trans hx.1 ))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun x : ℝ ↦ x⁻¹) hlt hcont hderiv
  refine ⟨c - (n : ℝ), ⟨sub_pos.mpr hc.1, sub_lt_iff_lt_add'.mpr hc.2⟩, ?_, ?_⟩
  · have hc_eq : (n : ℝ) + (c - (n : ℝ)) = c := add_sub_cancel (n : ℝ) c
    have hlog : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = 1 / ((n : ℝ) + (c - (n : ℝ))) := by
      rw [hc_eq, one_div, hslope, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, div_one]
    linarith [harmonicLogDiff_succ_sub hn, hlog]
  · have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) + (c - (n : ℝ)) ≠ 0 := ne_of_gt (by linarith [hc.1])
    field_simp
    push_cast
    ring

/-- For `1 ≤ n`, the forward difference `harmonicLogDiff (n + 1) - harmonicLogDiff n` is strictly
negative. -/
theorem harmonicLogDiff_succ_sub_lt_zero {n : ℕ} (hn : 1 ≤ n) :
    harmonicLogDiff (n + 1) - harmonicLogDiff n < 0 := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hdiff, hfrac⟩ := exists_theta_harmonicLogDiff_succ_sub hn
  rw [hdiff, hfrac]
  have hnum : θ - 1 < 0 := sub_neg.mpr hθ1
  have hden : 0 < ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + θ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- For `1 ≤ n`, the forward difference `harmonicLogDiff (n + 1) - harmonicLogDiff n` is strictly
bounded below by `-1 / (n * (n + 1))`. -/
theorem neg_one_div_mul_lt_harmonicLogDiff_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    -1 / ((n : ℝ) * (n + 1)) < harmonicLogDiff (n + 1) - harmonicLogDiff n := by
  obtain ⟨θ, ⟨hθ0, _⟩, hdiff, hfrac⟩ := exists_theta_harmonicLogDiff_succ_sub hn
  rw [hdiff, hfrac]
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden1 : 0 < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have hden2 : 0 < ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + θ) := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hpos : 0 < θ * ((n : ℝ) + 1) ^ 2 := by positivity
  push_cast
  nlinarith

private lemma tendsto_one_div_natCast_succ :
    Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h

/-- Unconditional summability of the forward differences
`harmonicLogDiff (n + 1) - harmonicLogDiff n`, deduced by comparison with `1 / (n * (n + 1))`. -/
theorem summable_harmonicLogDiff_succ_sub :
    Summable (fun n : ℕ ↦ harmonicLogDiff (n + 1) - harmonicLogDiff n) := by
  rw [← summable_nat_add_iff 1]
  have hmaj_hasSum : HasSum (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1))) 1 := by
    have hnonneg : ∀ m : ℕ, 0 ≤ 1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) :=
      fun m ↦ by positivity
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    have htele : ∀ N : ℕ,
        (∑ m ∈ Finset.range N, 1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1))) =
          1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((N + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        push_cast
        ring
    simp_rw [htele]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_natCast_succ
  refine Summable.of_norm_bounded hmaj_hasSum.summable fun m ↦ ?_
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hlt0 := harmonicLogDiff_succ_sub_lt_zero hm1
  have hgt := neg_one_div_mul_lt_harmonicLogDiff_succ_sub hm1
  rw [neg_div] at hgt
  rw [Real.norm_eq_abs, abs_of_neg hlt0]
  linarith

/-- The telescoping series `∑_{n=0}^∞ (harmonicLogDiff (n + 1) - harmonicLogDiff n)` sums to
`Real.eulerMascheroniConstant`. -/
theorem hasSum_harmonicLogDiff_succ_sub :
    HasSum (fun n : ℕ ↦ harmonicLogDiff (n + 1) - harmonicLogDiff n)
      Real.eulerMascheroniConstant := by
  rw [summable_harmonicLogDiff_succ_sub.hasSum_iff_tendsto_nat]
  have htele : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (harmonicLogDiff (n + 1) - harmonicLogDiff n)) =
        harmonicLogDiff N := by
    intro N
    rw [Finset.sum_range_sub harmonicLogDiff N, harmonicLogDiff_zero, sub_zero]
  simp_rw [htele]
  exact tendsto_harmonicLogDiff

/-! ### Block-harmonic decompositions and logarithm series for natural numbers -/

private lemma sum_Icc_mul_eq_sum_range_sum_Icc (n T : ℕ) :
    (∑ m ∈ Finset.Icc 1 (n * T), (1 : ℝ) / m) =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_succ, ← ih]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have hunion : Finset.Icc 1 (n * T + T) =
          Finset.Icc 1 (n * T) ∪ Finset.Icc (n * T + 1) (n * T + T) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (n * T)) (Finset.Icc (n * T + 1) (n * T + T)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2
        omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_bij (fun m _ ↦ m - n * T) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro j hj
        refine ⟨n * T + j, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hadd : n * T + (m - n * T) = m := by omega
        rw [hadd]

/-- Block decomposition of `harmonicLogDiff (n * T)` into `n` blocks of length `T` for `1 ≤ n` and
`1 ≤ T`. -/
theorem harmonicLogDiff_mul_eq {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    harmonicLogDiff (n * T) =
      (∑ k ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) -
        Real.log ((n * T : ℕ) : ℝ) := by
  rw [harmonicLogDiff_eq_sum_Icc (Nat.mul_pos hn hT), sum_Icc_mul_eq_sum_range_sum_Icc]

/-- For `1 ≤ T`, the subsequence `n ↦ harmonicLogDiff (n * T)` converges to
`Real.eulerMascheroniConstant` as `n → ∞`. -/
theorem tendsto_harmonicLogDiff_mul {T : ℕ} (hT : 1 ≤ T) :
    Filter.Tendsto (fun n : ℕ ↦ harmonicLogDiff (n * T)) Filter.atTop
      (nhds Real.eulerMascheroniConstant) :=
  tendsto_harmonicLogDiff.comp
    (Filter.tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hT) Filter.tendsto_id)

/-- For `1 ≤ T`, the partial sums
`∑_{k=0}^{n-1} ((∑_{j=1}^T 1 / (k * T + j)) - 1 / (k + 1))` converge to `Real.log T` as
`n → ∞`. -/
theorem tendsto_sum_blockHarmonic_sub_inv {T : ℕ} (hT : 1 ≤ T) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
        ((∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) - 1 / ((k + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (Real.log T)) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (harmonicLogDiff (n * T) - harmonicLogDiff n) + Real.log T)
      Filter.atTop (nhds (Real.log T)) := by
    simpa using ((tendsto_harmonicLogDiff_mul hT).sub tendsto_harmonicLogDiff).add
      (tendsto_const_nhds (x := Real.log T))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [harmonicLogDiff_mul_eq hn hT, harmonicLogDiff_eq_sum_range n, Finset.sum_sub_distrib]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Real.log_mul hn_ne hT_ne]
  ring

private lemma blockHarmonic_sub_inv_nonneg {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    0 ≤ (∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) - 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [sub_nonneg]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hconst : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
      ∑ _j ∈ Finset.Icc 1 T, (1 : ℝ) / (((k + 1) * T : ℕ) : ℝ) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
    field_simp
  rw [hconst]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hpos : (0 : ℝ) < ((k * T + j : ℕ) : ℝ) := by
    have hj_pos : 0 < k * T + j := by omega
    exact Nat.cast_pos.mpr hj_pos
  have hle : ((k * T + j : ℕ) : ℝ) ≤ (((k + 1) * T : ℕ) : ℝ) := by
    exact_mod_cast (by rw [Nat.succ_mul]; omega : k * T + j ≤ (k + 1) * T)
  exact one_div_le_one_div_of_le hpos hle

/-- Block-harmonic series formula for `Real.log T` (`1 ≤ T`): the non-negative block differences
`(∑_{j=1}^T 1 / (k * T + j)) - 1 / (k + 1)` have `HasSum` equal to `Real.log T`. -/
theorem hasSum_log_nat_blocks {T : ℕ} (hT : 1 ≤ T) :
    HasSum
      (fun k : ℕ ↦ (∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) - 1 / ((k + 1 : ℕ) : ℝ))
      (Real.log T) :=
  (hasSum_iff_tendsto_nat_of_nonneg (blockHarmonic_sub_inv_nonneg hT) (Real.log T)).mpr
    (tendsto_sum_blockHarmonic_sub_inv hT)

/-- Infinite series (`tsum`) identity expressing `Real.log T` as the sum over `k : ℕ` of
`(∑_{j=1}^T 1 / (k * T + j)) - 1 / (k + 1)` for `1 ≤ T`. -/
theorem log_nat_eq_tsum_blocks {T : ℕ} (hT : 1 ≤ T) :
    Real.log T = ∑' k : ℕ,
      ((∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) - 1 / ((k + 1 : ℕ) : ℝ)) :=
  (hasSum_log_nat_blocks hT).tsum_eq.symm

private lemma blockHarmonic_sub_inv_eq_sub_last {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) - 1 / ((k + 1 : ℕ) : ℝ) =
      (∑ j ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / (k * T + j : ℕ)) -
        ((T - 1 : ℕ) : ℝ) / (k * T + T : ℕ) := by
  have hT_eq : (T - 1) + 1 = T := Nat.sub_add_cancel hT
  have hsplit : (∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) =
      (∑ j ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / (k * T + j : ℕ)) + (1 : ℝ) / (k * T + T : ℕ) := by
    conv_lhs => rw [← hT_eq]
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (T - 1)), hT_eq]
  rw [hsplit]
  have hkT : (k * T + T : ℕ) = (k + 1) * T := (Nat.succ_mul k T).symm
  rw [hkT, Nat.cast_sub hT]
  have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- Series formula for `Real.log T` (`1 ≤ T`) with zero-sum constant numerators:
`(∑_{j=1}^{T-1} 1 / (k * T + j)) - (T - 1) / (k * T + T)` sums to `Real.log T`. -/
theorem hasSum_log_nat {T : ℕ} (hT : 1 ≤ T) :
    HasSum
      (fun k : ℕ ↦
        (∑ j ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / (k * T + j : ℕ)) -
          ((T - 1 : ℕ) : ℝ) / (k * T + T : ℕ))
      (Real.log T) := by
  simpa only [blockHarmonic_sub_inv_eq_sub_last hT] using hasSum_log_nat_blocks hT

/-- Infinite series (`tsum`) identity
`Real.log T = ∑' k, ((∑_{j=1}^{T-1} 1 / (k * T + j)) - (T - 1) / (k * T + T))` for `1 ≤ T`. -/
theorem log_nat_eq_tsum {T : ℕ} (hT : 1 ≤ T) :
    Real.log T = ∑' k : ℕ,
      ((∑ j ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / (k * T + j : ℕ)) -
        ((T - 1 : ℕ) : ℝ) / (k * T + T : ℕ)) :=
  (hasSum_log_nat hT).tsum_eq.symm

/-! ### Specialization at `T = 2`: alternating harmonic series for `log 2` -/

/-- Grouped alternating harmonic series `∑_{k=0}^∞ (1 / (2k + 1) - 1 / (2k + 2)) = log 2`,
obtained as the `T = 2` specialization of `hasSum_log_nat`. -/
theorem hasSum_log_two_grouped :
    HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2)) (Real.log 2) := by
  have h2 := hasSum_log_nat (T := 2) (by decide)
  convert h2 using 1
  ext k
  simp only [Finset.Icc_self, Finset.sum_singleton]
  push_cast
  ring

/-- The partial sums `∑_{m=0}^{N-1} (-1)^m / (m + 1)` of the alternating harmonic series converge
to `Real.log 2` as `N → ∞`. -/
theorem tendsto_sum_alternating_harmonic_log_two :
    Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (m + 1 : ℝ))
      Filter.atTop (nhds (Real.log 2)) := by
  let S : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (m + 1 : ℝ)
  have heven : ∀ n : ℕ,
      S (2 * n) = ∑ k ∈ Finset.range n, (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2)) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have hmul : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      dsimp only [S]
      rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      change S (2 * n) + (-1 : ℝ) ^ (2 * n) / ((2 * n : ℕ) + 1 : ℝ) +
          (-1 : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) + 1 : ℝ) =
        (∑ k ∈ Finset.range n, (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2))) +
          (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 2))
      rw [ih, pow_add, Even.neg_one_pow ⟨n, by ring⟩]
      push_cast
      ring
  have hdiv : Filter.Tendsto (fun N : ℕ ↦ N / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun N hN ↦ by omega⟩
  have hbase : Filter.Tendsto (fun N : ℕ ↦ S (2 * (N / 2))) Filter.atTop (nhds (Real.log 2)) := by
    have h1 := hasSum_log_two_grouped.tendsto_sum_nat
    simp_rw [← heven] at h1
    exact h1.comp hdiv
  have hrem_nonneg : ∀ N : ℕ, 0 ≤ S N - S (2 * (N / 2)) := by
    intro N
    rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
    · have hN : N = 2 * (N / 2) := by omega
      nth_rw 1 [hN]
      rw [sub_self]
    · have hN : N = 2 * (N / 2) + 1 := by omega
      nth_rw 1 [hN]
      dsimp only [S]
      rw [Finset.sum_range_succ, Even.neg_one_pow ⟨N / 2, by ring⟩, add_sub_cancel_left]
      positivity
  have hrem_le : ∀ N : ℕ, S N - S (2 * (N / 2)) ≤ 1 / ((N / 2 + 1 : ℕ) : ℝ) := by
    intro N
    rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
    · have hN : N = 2 * (N / 2) := by omega
      nth_rw 1 [hN]
      rw [sub_self]
      positivity
    · have hN : N = 2 * (N / 2) + 1 := by omega
      nth_rw 1 [hN]
      dsimp only [S]
      rw [Finset.sum_range_succ, Even.neg_one_pow ⟨N / 2, by ring⟩, add_sub_cancel_left]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith
  have hrem_zero : Filter.Tendsto (fun N : ℕ ↦ S N - S (2 * (N / 2))) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_natCast_succ.comp hdiv) hrem_nonneg hrem_le
  have hsum := hbase.add hrem_zero
  simpa [S, add_zero] using hsum

/-! ### Conditional-convergence rearrangement of `1 - 1 + 1/2 - 1/2 + 1/3 - 1/3 + ⋯` -/

/-- The `n`-th term of the paired alternating harmonic series
`1 - 1 + 1/2 - 1/2 + 1/3 - 1/3 + ⋯`, equal to `1 / (k + 1)` at `n = 2k` and `-1 / (k + 1)` at
`n = 2k + 1`. -/
noncomputable def pairedHarmonicTerm (n : ℕ) : ℝ :=
  if n % 2 = 0 then 1 / ((n / 2 + 1 : ℕ) : ℝ) else -1 / ((n / 2 + 1 : ℕ) : ℝ)

/-- Unfolding equation for `pairedHarmonicTerm`. -/
theorem pairedHarmonicTerm_def (n : ℕ) :
    pairedHarmonicTerm n =
      if n % 2 = 0 then 1 / ((n / 2 + 1 : ℕ) : ℝ) else -1 / ((n / 2 + 1 : ℕ) : ℝ) := by
  rfl

@[simp, grind =]
theorem pairedHarmonicTerm_two_mul (k : ℕ) :
    pairedHarmonicTerm (2 * k) = 1 / ((k + 1 : ℕ) : ℝ) := by
  simp [pairedHarmonicTerm]

@[simp, grind =]
theorem pairedHarmonicTerm_two_mul_add_one (k : ℕ) :
    pairedHarmonicTerm (2 * k + 1) = -1 / ((k + 1 : ℕ) : ℝ) := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [pairedHarmonicTerm, hmod, hdiv]

/-- The partial sums `∑_{n=0}^{N-1} pairedHarmonicTerm n` of
`1 - 1 + 1/2 - 1/2 + 1/3 - 1/3 + ⋯` converge to `0` as `N → ∞`. -/
theorem tendsto_sum_pairedHarmonicTerm :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, pairedHarmonicTerm n)
      Filter.atTop (nhds 0) := by
  have heven : ∀ k : ℕ, (∑ n ∈ Finset.range (2 * k), pairedHarmonicTerm n) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [pairedHarmonicTerm_two_mul, pairedHarmonicTerm_two_mul_add_one]
      ring
  have hdiv : Filter.Tendsto (fun N : ℕ ↦ N / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun N hN ↦ by omega⟩
  have hnonneg : ∀ N : ℕ, 0 ≤ ∑ n ∈ Finset.range N, pairedHarmonicTerm n := by
    intro N
    rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
    · have hN : N = 2 * (N / 2) := by omega
      rw [hN, heven]
    · have hN : N = 2 * (N / 2) + 1 := by omega
      rw [hN, Finset.sum_range_succ, heven, zero_add, pairedHarmonicTerm_two_mul]
      positivity
  have hle : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, pairedHarmonicTerm n) ≤ 1 / ((N / 2 + 1 : ℕ) : ℝ) := by
    intro N
    rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
    · have hN : N = 2 * (N / 2) := by omega
      nth_rw 1 [hN]
      rw [heven]
      positivity
    · have hN : N = 2 * (N / 2) + 1 := by omega
      nth_rw 1 [hN]
      rw [Finset.sum_range_succ, heven, zero_add, pairedHarmonicTerm_two_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_natCast_succ.comp hdiv) hnonneg hle

/-- The sequence `pairedHarmonicTerm` is not unconditionally (absolutely) summable in `ℝ`, since
its even-index subsequence is the harmonic series `1 / (k + 1)`. -/
theorem not_summable_pairedHarmonicTerm : ¬ Summable pairedHarmonicTerm := by
  intro hsum
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    fun a b (hab : 2 * a = 2 * b) ↦ by omega
  have heven : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have hcomp := hsum.comp_injective hinj
    rwa [Function.comp_def, funext pairedHarmonicTerm_two_mul] at hcomp
  obtain ⟨s, hs⟩ := heven
  have hpart : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) = (harmonic n : ℝ) := by
    intro n
    simp [harmonic, one_div]
  have htendsto_s : Filter.Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) Filter.atTop (nhds s) := by
    have ht := hs.tendsto_sum_nat
    rwa [funext hpart] at ht
  have htendsto_top : Filter.Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono log_add_one_le_harmonic ?_
    exact Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  exact not_tendsto_nhds_of_tendsto_atTop htendsto_top s htendsto_s

/-- Explicit bijection `ℕ ≃ ℕ` rearranging the indices of `pairedHarmonicTerm` into blocks of
length `T + 1` (`1 ≤ T`): writing `n = k * (T + 1) + r` with `0 ≤ r ≤ T`, it sends `r < T` to the
even index `2 * (k * T + r)` (`T` consecutive positive harmonic terms) and `r = T` to the odd
index `2 * k + 1` (`1` negative harmonic term). -/
def blockRearrangementEquiv (T : ℕ) (hT : 1 ≤ T) : ℕ ≃ ℕ where
  toFun n :=
    if n % (T + 1) < T then
      2 * (n / (T + 1) * T + n % (T + 1))
    else
      2 * (n / (T + 1)) + 1
  invFun m :=
    if m % 2 = 0 then
      m / 2 / T * (T + 1) + m / 2 % T
    else
      m / 2 * (T + 1) + T
  left_inv n := by
    dsimp only
    have hdiv_mod : n / (T + 1) * (T + 1) + n % (T + 1) = n := Nat.div_add_mod' n (T + 1)
    have hrem_lt : n % (T + 1) < T + 1 := Nat.mod_lt n (Nat.succ_pos T)
    by_cases hr : n % (T + 1) < T
    · simp only [hr, ↓reduceIte]
      have hmod2 : 2 * (n / (T + 1) * T + n % (T + 1)) % 2 = 0 := by omega
      have hdiv2 : 2 * (n / (T + 1) * T + n % (T + 1)) / 2 = n / (T + 1) * T + n % (T + 1) := by
        omega
      have hq_div : (n / (T + 1) * T + n % (T + 1)) / T = n / (T + 1) := by
        rw [mul_comm (n / (T + 1)) T, Nat.mul_add_div hT, Nat.div_eq_of_lt hr, add_zero]
      have hq_mod : (n / (T + 1) * T + n % (T + 1)) % T = n % (T + 1) := by
        rw [mul_comm (n / (T + 1)) T, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp only [hmod2, ↓reduceIte]
      rw [hdiv2, hq_div, hq_mod, hdiv_mod]
    · simp only [hr, ↓reduceIte]
      have : n % (T + 1) = T := by omega
      have hmod2 : (2 * (n / (T + 1)) + 1) % 2 = 1 := by omega
      have hdiv2 : (2 * (n / (T + 1)) + 1) / 2 = n / (T + 1) := by omega
      simp only [hmod2, one_ne_zero, ↓reduceIte]
      rw [hdiv2]
      omega
  right_inv m := by
    dsimp only
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte]
      have hqm : 2 * (m / 2) = m := by omega
      have hq_lt : m / 2 % T < T := Nat.mod_lt (m / 2) hT
      have hq_lt1 : m / 2 % T < T + 1 := Nat.lt_succ_of_lt hq_lt
      have hn_div : (m / 2 / T * (T + 1) + m / 2 % T) / (T + 1) = m / 2 / T := by
        rw [mul_comm (m / 2 / T) (T + 1), Nat.mul_add_div (Nat.succ_pos T),
          Nat.div_eq_of_lt hq_lt1, add_zero]
      have hn_mod : (m / 2 / T * (T + 1) + m / 2 % T) % (T + 1) = m / 2 % T := by
        rw [mul_comm (m / 2 / T) (T + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hq_lt1]
      simp only [hn_mod, hq_lt, ↓reduceIte]
      rw [hn_div, Nat.div_add_mod' (m / 2) T, hqm]
    · simp only [hm, ↓reduceIte]
      have hkm : 2 * (m / 2) + 1 = m := by omega
      have hT_lt1 : T < T + 1 := Nat.lt_succ_self T
      have hn_div : (m / 2 * (T + 1) + T) / (T + 1) = m / 2 := by
        rw [mul_comm (m / 2) (T + 1), Nat.mul_add_div (Nat.succ_pos T),
          Nat.div_eq_of_lt hT_lt1, add_zero]
      have hn_mod : (m / 2 * (T + 1) + T) % (T + 1) = T := by
        rw [mul_comm (m / 2) (T + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hT_lt1]
      simp only [hn_mod, lt_self_iff_false, ↓reduceIte]
      rw [hn_div, hkm]

/-- Explicit formula for `blockRearrangementEquiv` on an arbitrary index `n : ℕ`. -/
theorem blockRearrangementEquiv_apply (T : ℕ) (hT : 1 ≤ T) (n : ℕ) :
    blockRearrangementEquiv T hT n =
      if n % (T + 1) < T then
        2 * (n / (T + 1) * T + n % (T + 1))
      else
        2 * (n / (T + 1)) + 1 := by
  rfl

@[simp]
theorem blockRearrangementEquiv_mul_add_of_lt (T : ℕ) (hT : 1 ≤ T) (k : ℕ) {r : ℕ} (hr : r < T) :
    blockRearrangementEquiv T hT (k * (T + 1) + r) = 2 * (k * T + r) := by
  have hr1 : r < T + 1 := Nat.lt_succ_of_lt hr
  have hdiv : (k * (T + 1) + r) / (T + 1) = k := by
    rw [mul_comm k (T + 1), Nat.mul_add_div (Nat.succ_pos T), Nat.div_eq_of_lt hr1, add_zero]
  have hmod : (k * (T + 1) + r) % (T + 1) = r := by
    rw [mul_comm k (T + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
  simp [blockRearrangementEquiv_apply, hdiv, hmod, hr]

@[simp]
theorem blockRearrangementEquiv_mul_add_self (T : ℕ) (hT : 1 ≤ T) (k : ℕ) :
    blockRearrangementEquiv T hT (k * (T + 1) + T) = 2 * k + 1 := by
  have hT1 : T < T + 1 := Nat.lt_succ_self T
  have hdiv : (k * (T + 1) + T) / (T + 1) = k := by
    rw [mul_comm k (T + 1), Nat.mul_add_div (Nat.succ_pos T), Nat.div_eq_of_lt hT1, add_zero]
  have hmod : (k * (T + 1) + T) % (T + 1) = T := by
    rw [mul_comm k (T + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hT1]
  simp [blockRearrangementEquiv_apply, hdiv, hmod]

/-- Explicit formula for the inverse `(blockRearrangementEquiv T hT).symm` on `m : ℕ`. -/
theorem blockRearrangementEquiv_symm_apply (T : ℕ) (hT : 1 ≤ T) (m : ℕ) :
    (blockRearrangementEquiv T hT).symm m =
      if m % 2 = 0 then
        m / 2 / T * (T + 1) + m / 2 % T
      else
        m / 2 * (T + 1) + T := by
  rfl

@[simp]
theorem blockRearrangementEquiv_symm_two_mul_apply (T : ℕ) (hT : 1 ≤ T) (q : ℕ) :
    (blockRearrangementEquiv T hT).symm (2 * q) = q / T * (T + 1) + q % T := by
  simp [blockRearrangementEquiv_symm_apply]

@[simp]
theorem blockRearrangementEquiv_symm_two_mul_add_one_apply (T : ℕ) (hT : 1 ≤ T) (k : ℕ) :
    (blockRearrangementEquiv T hT).symm (2 * k + 1) = k * (T + 1) + T := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [blockRearrangementEquiv_symm_apply, hmod, hdiv]

private lemma sum_range_add_paired_rearranged {T : ℕ} (hT : 1 ≤ T) (k s : ℕ) :
    (∑ n ∈ Finset.range (k * (T + 1) + s),
        pairedHarmonicTerm (blockRearrangementEquiv T hT n)) =
      (∑ n ∈ Finset.range (k * (T + 1)),
        pairedHarmonicTerm (blockRearrangementEquiv T hT n)) +
      ∑ r ∈ Finset.range s,
        pairedHarmonicTerm (blockRearrangementEquiv T hT (k * (T + 1) + r)) :=
  Finset.sum_range_add _ (k * (T + 1)) s

private lemma sum_block_paired_rearranged {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    (∑ r ∈ Finset.range (T + 1),
        pairedHarmonicTerm (blockRearrangementEquiv T hT (k * (T + 1) + r))) =
      (∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) - 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [Finset.sum_range_succ, blockRearrangementEquiv_mul_add_self,
    pairedHarmonicTerm_two_mul_add_one, sub_eq_add_neg, neg_div]
  congr 1
  have hpos_terms :
      (∑ r ∈ Finset.range T,
          pairedHarmonicTerm (blockRearrangementEquiv T hT (k * (T + 1) + r))) =
        ∑ r ∈ Finset.range T, (1 : ℝ) / (k * T + r + 1 : ℕ) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [blockRearrangementEquiv_mul_add_of_lt T hT k hr, pairedHarmonicTerm_two_mul]
  rw [hpos_terms]
  refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_range] at hr
    simp only [Finset.mem_Icc]
    omega
  · intro r₁ _ r₂ _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    rw [Nat.add_assoc]

/-- Rearranging `1 - 1 + 1/2 - 1/2 + 1/3 - 1/3 + ⋯` via `blockRearrangementEquiv T hT`
(`1 ≤ T`) yields partial sums converging to `Real.log T` as `N → ∞`. -/
theorem tendsto_sum_pairedHarmonicTerm_rearranged {T : ℕ} (hT : 1 ≤ T) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, pairedHarmonicTerm (blockRearrangementEquiv T hT n))
      Filter.atTop (nhds (Real.log T)) := by
  let P : ℕ → ℝ := fun N ↦
    ∑ n ∈ Finset.range N, pairedHarmonicTerm (blockRearrangementEquiv T hT n)
  have hblocks : ∀ m : ℕ, P (m * (T + 1)) =
      ∑ k ∈ Finset.range m,
        ((∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (k * T + j : ℕ)) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp [P]
    | succ m ih =>
      dsimp only [P]
      rw [Nat.succ_mul, sum_range_add_paired_rearranged hT m (T + 1)]
      change P (m * (T + 1)) +
          (∑ r ∈ Finset.range (T + 1),
            pairedHarmonicTerm (blockRearrangementEquiv T hT (m * (T + 1) + r))) = _
      rw [ih, sum_block_paired_rearranged hT m, Finset.sum_range_succ]
  have hdiv : Filter.Tendsto (fun N : ℕ ↦ N / (T + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * (T + 1), fun N hN ↦ by
        have := Nat.div_le_div_right (c := T + 1) hN
        rwa [Nat.mul_div_cancel _ (Nat.succ_pos T)] at this⟩
  have hbase : Filter.Tendsto (fun N : ℕ ↦ P (N / (T + 1) * (T + 1))) Filter.atTop
      (nhds (Real.log T)) := by
    have h1 := tendsto_sum_blockHarmonic_sub_inv hT
    simp_rw [← hblocks] at h1
    exact h1.comp hdiv
  have hrem_eq : ∀ N : ℕ, P N - P (N / (T + 1) * (T + 1)) =
      ∑ r ∈ Finset.range (N % (T + 1)),
        (1 : ℝ) / (N / (T + 1) * T + r + 1 : ℕ) := by
    intro N
    have hN : N / (T + 1) * (T + 1) + N % (T + 1) = N := Nat.div_add_mod' N (T + 1)
    have hmod_le : N % (T + 1) ≤ T := Nat.le_of_lt_succ (Nat.mod_lt N (Nat.succ_pos T))
    nth_rw 1 [← hN]
    dsimp only [P]
    rw [sum_range_add_paired_rearranged hT (N / (T + 1)) (N % (T + 1)), add_sub_cancel_left]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hrT : r < T := lt_of_lt_of_le hr hmod_le
    rw [blockRearrangementEquiv_mul_add_of_lt T hT (N / (T + 1)) hrT, pairedHarmonicTerm_two_mul]
  have hrem_nonneg : ∀ N : ℕ, 0 ≤ P N - P (N / (T + 1) * (T + 1)) := by
    intro N
    rw [hrem_eq]
    exact Finset.sum_nonneg fun r _ ↦ by positivity
  have hrem_le : ∀ N : ℕ,
      P N - P (N / (T + 1) * (T + 1)) ≤ (T : ℝ) * (1 / ((N / (T + 1) + 1 : ℕ) : ℝ)) := by
    intro N
    rw [hrem_eq]
    have hmod_le : N % (T + 1) ≤ T := Nat.le_of_lt_succ (Nat.mod_lt N (Nat.succ_pos T))
    calc
      (∑ r ∈ Finset.range (N % (T + 1)), (1 : ℝ) / (N / (T + 1) * T + r + 1 : ℕ))
        ≤ ∑ _r ∈ Finset.range (N % (T + 1)), 1 / ((N / (T + 1) + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hle : N / (T + 1) + 1 ≤ N / (T + 1) * T + r + 1 := by
            have hmul : N / (T + 1) * 1 ≤ N / (T + 1) * T := Nat.mul_le_mul_left _ hT
            omega
          exact_mod_cast hle
      _ = ((N % (T + 1) : ℕ) : ℝ) * (1 / ((N / (T + 1) + 1 : ℕ) : ℝ)) := by
          simp
      _ ≤ (T : ℝ) * (1 / ((N / (T + 1) + 1 : ℕ) : ℝ)) := by
          gcongr
  have hmaj_zero : Filter.Tendsto
      (fun N : ℕ ↦ (T : ℝ) * (1 / ((N / (T + 1) + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (T : ℝ))).mul
      (tendsto_one_div_natCast_succ.comp hdiv)
  have hrem_zero : Filter.Tendsto
      (fun N : ℕ ↦ P N - P (N / (T + 1) * (T + 1))) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj_zero hrem_nonneg hrem_le
  have hsum := hbase.add hrem_zero
  simpa [P, add_zero] using hsum

/-! ### Block-harmonic series for positive rational numbers -/

/-- For positive natural numbers `1 ≤ M` and `1 ≤ L`, the series with `k`-th term
`(∑_{j=1}^M 1 / (k * M + j)) - (∑_{j=1}^L 1 / (k * L + j))` sums to `Real.log (M / L)`. -/
theorem hasSum_log_div_nat {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    HasSum
      (fun k : ℕ ↦
        (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (k * M + j : ℕ)) -
          ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / (k * L + j : ℕ))
      (Real.log ((M : ℝ) / L)) := by
  have hsub := (hasSum_log_nat_blocks hM).sub (hasSum_log_nat_blocks hL)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.log_div hM_ne hL_ne] at hsub
  convert hsub using 1
  ext k
  ring

/-- For every positive rational `0 < Q`, the series with `k`-th term
`(∑_{j=1}^{|Q.num|} 1 / (k * |Q.num| + j)) - (∑_{j=1}^{Q.den} 1 / (k * Q.den + j))` sums to
`Real.log Q`. -/
theorem hasSum_log_pos_rat {Q : ℚ} (hQ : 0 < Q) :
    HasSum
      (fun k : ℕ ↦
        (∑ j ∈ Finset.Icc 1 Q.num.natAbs, (1 : ℝ) / (k * Q.num.natAbs + j : ℕ)) -
          ∑ j ∈ Finset.Icc 1 Q.den, (1 : ℝ) / (k * Q.den + j : ℕ))
      (Real.log Q) := by
  have hnum_pos : 0 < Q.num := Rat.num_pos.mpr hQ
  have hM : 1 ≤ Q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  have hL : 1 ≤ Q.den := Q.den_pos
  have hcast : (Q : ℝ) = ((Q.num.natAbs : ℕ) : ℝ) / (Q.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have hnat : ((Q.num.natAbs : ℕ) : ℤ) = Q.num := Int.natAbs_of_nonneg hnum_pos.le
    calc
      (Q.num : ℝ) = (((Q.num.natAbs : ℕ) : ℤ) : ℝ) := by rw [hnat]
      _ = ((Q.num.natAbs : ℕ) : ℝ) := Int.cast_natCast Q.num.natAbs
  rw [hcast]
  exact hasSum_log_div_nat hM hL

end Papers.arxiv_1107_4731
