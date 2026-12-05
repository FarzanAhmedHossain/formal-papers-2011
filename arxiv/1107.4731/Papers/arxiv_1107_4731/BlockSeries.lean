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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic

import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parameterized Block-Harmonic Series and Coefficient Subspaces

This module develops the parameterized block-harmonic series
$$S_T(a_1, \dots, a_T) = \sum_{k=0}^{\infty} \sum_{i=0}^{T-1} \frac{a_i}{k T + (i + 1)}$$
over an `RCLike` scalar field `𝕜` (simultaneously covering `ℝ` and `ℂ`), proves that both
unconditional summability and convergence of partial sums for `1 ≤ T` hold if and only if
`∑ i, a i = 0`, constructs canonical coefficient tuples and block-repetition operations, and
organizes the values of convergent block-harmonic series with coefficients in a subfield `K` into
the `K`-linear subspace `Σ(T)` of dimension at most `T - 1` spanned by the `T - 1` adjacent
difference series. It also defines the intermediate fields of real and complex algebraic numbers
over `ℚ`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_1107_4731`.

- `harmonicBlockTerm`, `harmonicBlockTerm_def`: the `k`-th block term
  `∑ i : Fin T, a i / (k * T + (i + 1))` of a block-harmonic series.
- `harmonicBlockSeries`, `harmonicBlockSeries_def`: the infinite block-harmonic
  series `S_T(a_1, …, a_T) = ∑' k, harmonicBlockTerm T a k`.
- `harmonicBlockTerm_zero`, `harmonicBlockSeries_zero`, `harmonicBlockTerm_add`,
  `harmonicBlockTerm_sub`, `harmonicBlockTerm_neg`, `harmonicBlockTerm_smul`,
  `harmonicBlockTerm_algebraMap`, `harmonicBlockTerm_ofReal`, `harmonicBlockSeries_ofReal`:
  algebraic and scalar-cast evaluation lemmas for block terms and series.
- `summable_harmonicBlockTerm_iff`, `exists_tendsto_sum_harmonicBlockTerm_iff`,
  `summable_harmonicBlockTerm_of_sum_eq_zero`, `hasSum_harmonicBlockTerm`,
  `tendsto_sum_range_harmonicBlockTerm`: characterization of summability and partial-sum
  convergence by the zero-sum condition `∑ i, a i = 0`.
- `harmonicBlockSeries_add`, `harmonicBlockSeries_sub`, `harmonicBlockSeries_neg`,
  `harmonicBlockSeries_smul`: linearity of `harmonicBlockSeries` on zero-sum coefficient tuples.
- `logBlockVec`, `logBlockVec_def`, `logBlockVec_apply`, `sum_logBlockVec`,
  `harmonicBlockTerm_logBlockVec`: the zero-sum logarithm coefficient tuple `(1, …, 1, 1 - T)`.
- `uneditedLogBlockVec`, `uneditedLogBlockVec_def`, `uneditedLogBlockVec_apply`,
  `sum_uneditedLogBlockVec`: the literal unedited coefficient tuple `(1, …, 1, T - 1)` and its
  coefficient sum `2 * (T - 1)`.
- `adjacentDiffVec`, `adjacentDiffVec_def`, `adjacentDiffVec_apply`, `sum_adjacentDiffVec`,
  `harmonicBlockTerm_adjacentDiffVec`: the `T - 1` adjacent difference tuples
  `(0, …, 1, -1, …, 0)`.
- `repeatBlockVec`, `repeatBlockVec_def`, `repeatBlockVec_apply`, `sum_repeatBlockVec`,
  `harmonicBlockTerm_repeatBlockVec`, `harmonicBlockSeries_repeatBlockVec`: `m`-fold periodic
  repetition of a length-`d` block tuple and invariance of `harmonicBlockSeries`.
- `zeroSumTupleSubmodule`, `mem_zeroSumTupleSubmodule_iff`, `finrank_zeroSumTupleSubmodule`: the
  `K`-submodule of zero-sum `T`-tuples and its dimension `T - 1`.
- `harmonicBlockLinearMap`, `harmonicBlockLinearMap_def`, `harmonicBlockLinearMap_apply`: the
  `K`-linear evaluation map from zero-sum tuples to `𝕜`.
- `harmonicSeriesSubspace`, `harmonicSeriesSubspace_def`, `mem_harmonicSeriesSubspace_iff`,
  `instModuleFiniteHarmonicSeriesSubspace`: the `K`-linear space `Σ(T)` of convergent
  `K`-coefficient block-harmonic series in `𝕜`.
- `span_adjacentDiffSeries_eq`, `finrank_harmonicSeriesSubspace_le`,
  `harmonicSeriesSubspace_le_of_dvd`: spanning of `Σ(T)` by the `T - 1` adjacent difference series,
  the dimension bound `dim_K Σ(T) ≤ T - 1`, and monotonicity under divisibility `d ∣ T`.
- `realAlgebraicIntermediateField`, `realAlgebraicIntermediateField_def`,
  `mem_realAlgebraicIntermediateField_iff`, `complexAlgebraicIntermediateField`,
  `complexAlgebraicIntermediateField_def`, `mem_complexAlgebraicIntermediateField_iff`: the
  intermediate fields of real and complex algebraic numbers over `ℚ`.

## Source correspondence

- Section 2, equation `(5)`: `harmonicBlockTerm`, `harmonicBlockSeries`,
  `summable_harmonicBlockTerm_iff`, and `exists_tendsto_sum_harmonicBlockTerm_iff` formalize
  `S_T(a_1, …, a_T)` and prove that it converges if and only if `a_1 + ⋯ + a_T = 0` in
  `arXiv:1107.4731v1`.
- Section 2, linear space `Σ(T)` over `ℚ` and over algebraic numbers, spanning set of `T - 1`
  elements, and `dim Σ(T) ≤ T - 1`: `harmonicSeriesSubspace`, `span_adjacentDiffSeries_eq`,
  `finrank_harmonicSeriesSubspace_le`, `harmonicSeriesSubspace_le_of_dvd`,
  `realAlgebraicIntermediateField`, and `complexAlgebraicIntermediateField` formalize the subspace
  structure, spanning family, and dimension bound of `arXiv:1107.4731v1`.
-/

public section

namespace Papers.arxiv_1107_4731

/-- The `k`-th block term `∑ i : Fin T, a i / (k * T + (i + 1))` of the parameterized
block-harmonic series associated to a `T`-tuple `a : Fin T → 𝕜`. -/
noncomputable def harmonicBlockTerm {𝕜 : Type*} [RCLike 𝕜] (T : ℕ) (a : Fin T → 𝕜) (k : ℕ) : 𝕜 :=
  ∑ i : Fin T, a i / ((k * T + (i.1 + 1) : ℕ) : 𝕜)

/-- Explicit sum formula for `harmonicBlockTerm`. -/
theorem harmonicBlockTerm_def {𝕜 : Type*} [RCLike 𝕜] (T : ℕ) (a : Fin T → 𝕜) (k : ℕ) :
    harmonicBlockTerm T a k = ∑ i : Fin T, a i / ((k * T + (i.1 + 1) : ℕ) : 𝕜) := by
  rfl

/-- The parameterized block-harmonic series `∑' k : ℕ, harmonicBlockTerm T a k` associated to a
`T`-tuple `a : Fin T → 𝕜`. -/
noncomputable def harmonicBlockSeries {𝕜 : Type*} [RCLike 𝕜] (T : ℕ) (a : Fin T → 𝕜) : 𝕜 :=
  ∑' k : ℕ, harmonicBlockTerm T a k

/-- Explicit `tsum` formula for `harmonicBlockSeries`. -/
theorem harmonicBlockSeries_def {𝕜 : Type*} [RCLike 𝕜] (T : ℕ) (a : Fin T → 𝕜) :
    harmonicBlockSeries T a = ∑' k : ℕ, harmonicBlockTerm T a k := by
  rfl

section BlockSeries

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp, grind =]
theorem harmonicBlockTerm_zero (T : ℕ) (k : ℕ) :
    harmonicBlockTerm T (0 : Fin T → 𝕜) k = 0 := by
  simp [harmonicBlockTerm_def]

@[simp, grind =]
theorem harmonicBlockSeries_zero (T : ℕ) :
    harmonicBlockSeries T (0 : Fin T → 𝕜) = 0 := by
  simp [harmonicBlockSeries_def]

@[simp, grind =]
theorem harmonicBlockTerm_add {T : ℕ} (a b : Fin T → 𝕜) (k : ℕ) :
    harmonicBlockTerm T (a + b) k = harmonicBlockTerm T a k + harmonicBlockTerm T b k := by
  simp [harmonicBlockTerm_def, add_div, Finset.sum_add_distrib]

@[simp, grind =]
theorem harmonicBlockTerm_sub {T : ℕ} (a b : Fin T → 𝕜) (k : ℕ) :
    harmonicBlockTerm T (a - b) k = harmonicBlockTerm T a k - harmonicBlockTerm T b k := by
  simp [harmonicBlockTerm_def, sub_div, Finset.sum_sub_distrib]

@[simp, grind =]
theorem harmonicBlockTerm_neg {T : ℕ} (a : Fin T → 𝕜) (k : ℕ) :
    harmonicBlockTerm T (-a) k = -harmonicBlockTerm T a k := by
  simp [harmonicBlockTerm_def, neg_div, Finset.sum_neg_distrib]

@[simp, grind =]
theorem harmonicBlockTerm_smul {K : Type*} [Field K] [Algebra K 𝕜] {T : ℕ}
    (c : K) (a : Fin T → 𝕜) (k : ℕ) :
    harmonicBlockTerm T (c • a) k = c • harmonicBlockTerm T a k := by
  simp_rw [harmonicBlockTerm_def, Pi.smul_apply, Algebra.smul_def, mul_div_assoc, Finset.mul_sum]

/-- Applying `algebraMap K 𝕜` to the coefficients of a block-harmonic term pulls outside the
finite block sum. -/
theorem harmonicBlockTerm_algebraMap {K : Type*} [Field K] [Algebra K 𝕜] {T : ℕ}
    (a : Fin T → K) (k : ℕ) :
    harmonicBlockTerm T (fun i ↦ algebraMap K 𝕜 (a i)) k =
      algebraMap K 𝕜 (∑ i : Fin T, a i / ((k * T + (i.1 + 1) : ℕ) : K)) := by
  simp [harmonicBlockTerm_def]

/-- Coercing real coefficients into `𝕜` commutes with `harmonicBlockTerm`. -/
theorem harmonicBlockTerm_ofReal {T : ℕ} (a : Fin T → ℝ) (k : ℕ) :
    harmonicBlockTerm T (fun i ↦ (a i : 𝕜)) k = RCLike.ofReal (harmonicBlockTerm T a k) := by
  simp [harmonicBlockTerm_def]

/-- Coercing real coefficients into `𝕜` commutes with `harmonicBlockSeries`. -/
theorem harmonicBlockSeries_ofReal {T : ℕ} (a : Fin T → ℝ) :
    harmonicBlockSeries T (fun i ↦ (a i : 𝕜)) = RCLike.ofReal (harmonicBlockSeries T a) := by
  simp_rw [harmonicBlockSeries_def, harmonicBlockTerm_ofReal]
  exact (RCLike.ofReal_tsum 𝕜 (harmonicBlockTerm (𝕜 := ℝ) T a)).symm

private noncomputable def harmonicBlockRem (T : ℕ) (a : Fin T → 𝕜) (k : ℕ) : 𝕜 :=
  ∑ i : Fin T, a i * (1 / ((k * T + (i.1 + 1) : ℕ) : 𝕜) - 1 / (((k + 1) * T : ℕ) : 𝕜))

private lemma harmonicBlockTerm_eq_div_add_rem {T : ℕ} (a : Fin T → 𝕜) (k : ℕ) :
    harmonicBlockTerm T a k =
      (∑ i : Fin T, a i) / (((k + 1) * T : ℕ) : 𝕜) + harmonicBlockRem T a k := by
  rw [harmonicBlockTerm_def, harmonicBlockRem, div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma summable_real_inv_diff {T : ℕ} (hT : 1 ≤ T) (i : Fin T) :
    Summable fun k : ℕ ↦
      (1 : ℝ) / (k * T + (i.1 + 1) : ℕ) - (1 : ℝ) / ((k + 1) * T : ℕ) := by
  have hsq : Summable fun k : ℕ ↦ (T : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact ((_root_.summable_nat_add_iff 1).mpr hp).mul_left (T : ℝ)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsq
  · have hpos : (0 : ℝ) < (k * T + (i.1 + 1) : ℕ) := by positivity
    have hle : ((k * T + (i.1 + 1) : ℕ) : ℝ) ≤ (((k + 1) * T : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by have := i.2; nlinarith)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos hle)
  · set d₁ : ℝ := ((k * T + (i.1 + 1) : ℕ) : ℝ)
    set d₂ : ℝ := (((k + 1) * T : ℕ) : ℝ)
    have hd₁_ge : ((k + 1 : ℕ) : ℝ) ≤ d₁ :=
      Nat.cast_le.mpr (by nlinarith)
    have hd₂_ge : ((k + 1 : ℕ) : ℝ) ≤ d₂ :=
      Nat.cast_le.mpr (by nlinarith)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hk1_pos hd₁_ge
    have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hk1_pos hd₂_ge
    have hnum : d₂ - d₁ ≤ (T : ℝ) := by
      have hsub : ((k + 1) * T : ℝ) - (k * T + (i.1 + 1) : ℝ) ≤ T := by linarith
      simpa [d₁, d₂] using hsub
    have hden : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ d₁ * d₂ := by
      rw [sq]
      exact mul_le_mul hd₁_ge hd₂_ge hk1_pos.le hd₁_pos.le
    calc
      1 / d₁ - 1 / d₂ = (d₂ - d₁) / (d₁ * d₂) := by
        rw [div_sub_div _ _ hd₁_pos.ne' hd₂_pos.ne', one_mul, mul_one]
      _ ≤ (T : ℝ) / (d₁ * d₂) :=
        div_le_div_of_nonneg_right hnum (mul_pos hd₁_pos hd₂_pos).le
      _ ≤ (T : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg T) (pow_pos hk1_pos 2) hden
      _ = (T : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring

private lemma summable_harmonicBlockRem {T : ℕ} (hT : 1 ≤ T) (a : Fin T → 𝕜) :
    Summable (harmonicBlockRem T a) := by
  refine summable_sum fun i _ ↦ ?_
  have hreal := (RCLike.summable_ofReal 𝕜).mpr (summable_real_inv_diff hT i)
  refine (hreal.mul_left (a i)).congr fun k ↦ ?_
  push_cast
  rfl

private lemma sum_eq_zero_of_exists_tendsto_sum_harmonicBlockTerm {T : ℕ} (hT : 1 ≤ T)
    (a : Fin T → 𝕜)
    (hconv : ∃ L : 𝕜, Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, harmonicBlockTerm T a k) Filter.atTop (nhds L)) :
    ∑ i : Fin T, a i = 0 := by
  rcases hconv with ⟨L, hL⟩
  have hrem := (summable_harmonicBlockRem hT a).hasSum.tendsto_sum_nat
  have hdiff : Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N,
        ((∑ i : Fin T, a i) / (T : 𝕜)) * (1 / ((k + 1 : ℕ) : 𝕜)))
      Filter.atTop (nhds (L - ∑' k, harmonicBlockRem T a k)) := by
    refine (hL.sub hrem).congr fun N ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [harmonicBlockTerm_eq_div_add_rem a k, add_sub_cancel_right, Nat.mul_comm (k + 1) T,
      Nat.cast_mul, div_mul_eq_div_mul_one_div]
  by_contra hc
  have hT_ne : (T : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : (∑ i : Fin T, a i) / (T : 𝕜) ≠ 0 := div_ne_zero hc hT_ne
  have hmul : Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : 𝕜)))
      Filter.atTop
      (nhds (((∑ i : Fin T, a i) / (T : 𝕜))⁻¹ * (L - ∑' k, harmonicBlockRem T a k))) := by
    refine (hdiff.const_mul ((∑ i : Fin T, a i) / (T : 𝕜))⁻¹).congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact inv_mul_cancel_left₀ hw_ne _
  have hre : Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, (1 / (k + 1 : ℝ)))
      Filter.atTop
      (nhds (RCLike.re (((∑ i : Fin T, a i) / (T : 𝕜))⁻¹ *
        (L - ∑' k, harmonicBlockRem T a k)))) := by
    refine ((RCLike.continuous_re.tendsto _).comp hmul).congr fun N ↦ ?_
    have hcast : (∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : 𝕜))) =
        ((∑ k ∈ Finset.range N, (1 / (k + 1 : ℝ)) : ℝ) : 𝕜) := by
      push_cast
      rfl
    dsimp only [Function.comp_apply]
    rw [hcast, RCLike.ofReal_re]
  exact not_tendsto_nhds_of_tendsto_atTop
    Real.tendsto_sum_range_one_div_nat_succ_atTop _ hre

/-- For `1 ≤ T`, the block-harmonic terms `harmonicBlockTerm T a` are unconditionally summable in
`𝕜` if and only if the coefficient tuple satisfies `∑ i, a i = 0`. -/
theorem summable_harmonicBlockTerm_iff {T : ℕ} (hT : 1 ≤ T) (a : Fin T → 𝕜) :
    Summable (harmonicBlockTerm T a) ↔ ∑ i : Fin T, a i = 0 := by
  refine ⟨fun hs ↦ sum_eq_zero_of_exists_tendsto_sum_harmonicBlockTerm hT a
    ⟨_, hs.hasSum.tendsto_sum_nat⟩, fun ha ↦ ?_⟩
  refine (summable_harmonicBlockRem hT a).congr fun k ↦ ?_
  rw [harmonicBlockTerm_eq_div_add_rem a k, ha, zero_div, zero_add]

/-- For `1 ≤ T`, the partial sums `∑ k ∈ Finset.range N, harmonicBlockTerm T a k` converge in `𝕜`
as `N → ∞` if and only if the coefficient tuple satisfies `∑ i, a i = 0`. -/
theorem exists_tendsto_sum_harmonicBlockTerm_iff {T : ℕ} (hT : 1 ≤ T) (a : Fin T → 𝕜) :
    (∃ L : 𝕜, Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, harmonicBlockTerm T a k) Filter.atTop (nhds L)) ↔
      ∑ i : Fin T, a i = 0 := by
  refine ⟨sum_eq_zero_of_exists_tendsto_sum_harmonicBlockTerm hT a, fun ha ↦ ?_⟩
  exact ⟨_, ((summable_harmonicBlockTerm_iff hT a).mpr ha).hasSum.tendsto_sum_nat⟩

/-- Every zero-sum `T`-tuple `a : Fin T → 𝕜` defines a summable block-harmonic series, for any
`T : ℕ` (including `T = 0`). -/
theorem summable_harmonicBlockTerm_of_sum_eq_zero {T : ℕ} {a : Fin T → 𝕜}
    (ha : ∑ i : Fin T, a i = 0) :
    Summable (harmonicBlockTerm T a) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact summable_zero.congr fun k ↦ by simp [harmonicBlockTerm_def]
  · exact (summable_harmonicBlockTerm_iff hT a).mpr ha

/-- For any zero-sum `T`-tuple `a : Fin T → 𝕜`, `harmonicBlockTerm T a` has infinite sum
`harmonicBlockSeries T a`. -/
theorem hasSum_harmonicBlockTerm {T : ℕ} {a : Fin T → 𝕜} (ha : ∑ i : Fin T, a i = 0) :
    HasSum (harmonicBlockTerm T a) (harmonicBlockSeries T a) := by
  rw [harmonicBlockSeries_def]
  exact (summable_harmonicBlockTerm_of_sum_eq_zero ha).hasSum

/-- For any zero-sum `T`-tuple `a : Fin T → 𝕜`, the partial sums over `Finset.range N` converge
to `harmonicBlockSeries T a`. -/
theorem tendsto_sum_range_harmonicBlockTerm {T : ℕ} {a : Fin T → 𝕜}
    (ha : ∑ i : Fin T, a i = 0) :
    Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, harmonicBlockTerm T a k)
      Filter.atTop (nhds (harmonicBlockSeries T a)) :=
  (hasSum_harmonicBlockTerm ha).tendsto_sum_nat

/-- `harmonicBlockSeries T` is additive on zero-sum `T`-tuples. -/
theorem harmonicBlockSeries_add {T : ℕ} {a b : Fin T → 𝕜}
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    harmonicBlockSeries T (a + b) = harmonicBlockSeries T a + harmonicBlockSeries T b := by
  simp only [harmonicBlockSeries_def, harmonicBlockTerm_add]
  exact (summable_harmonicBlockTerm_of_sum_eq_zero ha).tsum_add
    (summable_harmonicBlockTerm_of_sum_eq_zero hb)

/-- `harmonicBlockSeries T` preserves subtraction on zero-sum `T`-tuples. -/
theorem harmonicBlockSeries_sub {T : ℕ} {a b : Fin T → 𝕜}
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    harmonicBlockSeries T (a - b) = harmonicBlockSeries T a - harmonicBlockSeries T b := by
  simp only [harmonicBlockSeries_def, harmonicBlockTerm_sub]
  exact (summable_harmonicBlockTerm_of_sum_eq_zero ha).tsum_sub
    (summable_harmonicBlockTerm_of_sum_eq_zero hb)

/-- `harmonicBlockSeries T` commutes with negation for every `T`-tuple `a : Fin T → 𝕜`. -/
theorem harmonicBlockSeries_neg {T : ℕ} (a : Fin T → 𝕜) :
    harmonicBlockSeries T (-a) = -harmonicBlockSeries T a := by
  simp [harmonicBlockSeries_def, tsum_neg]

/-- `harmonicBlockSeries T` commutes with `K`-scalar multiplication for any subfield/algebra `K`
over which `𝕜` is an algebra. -/
theorem harmonicBlockSeries_smul {K : Type*} [Field K] [Algebra K 𝕜] {T : ℕ}
    (c : K) (a : Fin T → 𝕜) :
    harmonicBlockSeries T (c • a) = c • harmonicBlockSeries T a := by
  simp_rw [harmonicBlockSeries_def, harmonicBlockTerm_smul, Algebra.smul_def]
  exact tsum_mul_left

end BlockSeries

section CanonicalTuples

/-- The canonical zero-sum logarithm coefficient tuple `(1, …, 1, 1 - T)` in `Fin T → K`. -/
def logBlockVec (K : Type*) [Ring K] (T : ℕ) : Fin T → K :=
  fun i ↦ if i.1 + 1 < T then 1 else 1 - (T : K)

/-- Explicit function formula for `logBlockVec`. -/
theorem logBlockVec_def (K : Type*) [Ring K] (T : ℕ) :
    logBlockVec K T = fun i ↦ if i.1 + 1 < T then 1 else 1 - (T : K) := by
  rfl

@[simp, grind =]
theorem logBlockVec_apply {K : Type*} [Ring K] {T : ℕ} (i : Fin T) :
    logBlockVec K T i = if i.1 + 1 < T then 1 else 1 - (T : K) := by
  rfl

/-- For `1 ≤ T`, the entries of `logBlockVec K T` sum to `0`. -/
theorem sum_logBlockVec {K : Type*} [Ring K] {T : ℕ} (hT : 1 ≤ T) :
    ∑ i : Fin T, logBlockVec K T i = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT)
  rw [Fin.sum_univ_castSucc]
  have hinit : ∑ i : Fin n, logBlockVec K (n + 1) i.castSucc = (n : K) := by
    trans ∑ _i : Fin n, (1 : K)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 + 1 < n + 1 := Nat.add_lt_add_right i.2 1
      simp [logBlockVec_apply, hi]
    · simp
  have hlast : logBlockVec K (n + 1) (Fin.last n) = 1 - ((n + 1 : ℕ) : K) := by
    simp [logBlockVec_apply]
  rw [hinit, hlast]
  push_cast
  abel

/-- For `1 ≤ T`, the `k`-th block term for `logBlockVec 𝕜 T` equals the `k`-th harmonic block sum
minus `1 / (k + 1)`. -/
theorem harmonicBlockTerm_logBlockVec {𝕜 : Type*} [RCLike 𝕜] {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    harmonicBlockTerm T (logBlockVec 𝕜 T) k =
      (∑ i : Fin T, (1 : 𝕜) / ((k * T + (i.1 + 1) : ℕ) : 𝕜)) - 1 / ((k + 1 : ℕ) : 𝕜) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT)
  rw [harmonicBlockTerm_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hinit :
      ∑ i : Fin n, logBlockVec 𝕜 (n + 1) i.castSucc /
          ((k * (n + 1) + (i.castSucc.1 + 1) : ℕ) : 𝕜) =
        ∑ i : Fin n, (1 : 𝕜) / ((k * (n + 1) + (i.castSucc.1 + 1) : ℕ) : 𝕜) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 + 1 < n + 1 := Nat.add_lt_add_right i.2 1
    simp [logBlockVec_apply, hi]
  rw [hinit]
  simp only [Nat.succ_eq_add_one, logBlockVec_apply, Fin.val_last, lt_irrefl, ↓reduceIte]
  have hn1 : ((n + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenom : ((k * (n + 1) + (n + 1) : ℕ) : 𝕜) = ((k + 1 : ℕ) : 𝕜) * ((n + 1 : ℕ) : 𝕜) := by
    push_cast
    ring
  have hcancel : ((n + 1 : ℕ) : 𝕜) / (((k + 1 : ℕ) : 𝕜) * ((n + 1 : ℕ) : 𝕜)) =
      1 / ((k + 1 : ℕ) : 𝕜) := by
    simpa only [one_mul] using mul_div_mul_right (1 : 𝕜) ((k + 1 : ℕ) : 𝕜) hn1
  rw [hdenom, sub_div, hcancel]
  ring

/-- The literal unedited tuple `(1, …, 1, T - 1)` in `Fin T → K`. -/
def uneditedLogBlockVec (K : Type*) [Ring K] (T : ℕ) : Fin T → K :=
  fun i ↦ if i.1 + 1 < T then 1 else (T : K) - 1

/-- Explicit function formula for `uneditedLogBlockVec`. -/
theorem uneditedLogBlockVec_def (K : Type*) [Ring K] (T : ℕ) :
    uneditedLogBlockVec K T = fun i ↦ if i.1 + 1 < T then 1 else (T : K) - 1 := by
  rfl

@[simp, grind =]
theorem uneditedLogBlockVec_apply {K : Type*} [Ring K] {T : ℕ} (i : Fin T) :
    uneditedLogBlockVec K T i = if i.1 + 1 < T then 1 else (T : K) - 1 := by
  rfl

/-- For `1 ≤ T`, the entries of `uneditedLogBlockVec K T` sum to `2 * (T - 1)`. -/
theorem sum_uneditedLogBlockVec {K : Type*} [Ring K] {T : ℕ} (hT : 1 ≤ T) :
    ∑ i : Fin T, uneditedLogBlockVec K T i = 2 * ((T : K) - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT)
  rw [Fin.sum_univ_castSucc]
  have hinit : ∑ i : Fin n, uneditedLogBlockVec K (n + 1) i.castSucc = (n : K) := by
    trans ∑ _i : Fin n, (1 : K)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 + 1 < n + 1 := Nat.add_lt_add_right i.2 1
      simp [uneditedLogBlockVec_apply, hi]
    · simp
  have hlast : uneditedLogBlockVec K (n + 1) (Fin.last n) = ((n + 1 : ℕ) : K) - 1 := by
    simp [uneditedLogBlockVec_apply]
  rw [hinit, hlast, two_mul]
  push_cast
  abel

/-- The `j`-th adjacent difference tuple `(0, …, 1, -1, …, 0)` in `Fin T → K`, with `1` at
position `j` and `-1` at position `j + 1`, for `j : Fin (T - 1)`. -/
def adjacentDiffVec (K : Type*) [Ring K] (T : ℕ) (j : Fin (T - 1)) : Fin T → K :=
  fun i ↦ if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0

/-- Explicit function formula for `adjacentDiffVec`. -/
theorem adjacentDiffVec_def (K : Type*) [Ring K] (T : ℕ) (j : Fin (T - 1)) :
    adjacentDiffVec K T j =
      fun i ↦ if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0 := by
  rfl

@[simp, grind =]
theorem adjacentDiffVec_apply {K : Type*} [Ring K] {T : ℕ} (j : Fin (T - 1)) (i : Fin T) :
    adjacentDiffVec K T j i =
      if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0 := by
  rfl

private lemma adjacentDiffVec_eq_ite_add_ite {K : Type*} [Ring K] {T : ℕ} (hT : 2 ≤ T)
    (j : Fin (T - 1)) (i : Fin T) :
    adjacentDiffVec K T j i =
      (if i = ⟨j.1, by omega⟩ then (1 : K) else 0) +
        (if i = ⟨j.1 + 1, by omega⟩ then (-1 : K) else 0) := by
  rw [adjacentDiffVec_apply]
  by_cases h0 : i = ⟨j.1, by omega⟩
  · subst h0
    have hne : (⟨j.1, by omega⟩ : Fin T) ≠ ⟨j.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    simp [hne]
  · have h0' : i.1 ≠ j.1 := fun h ↦ h0 (Fin.ext h)
    by_cases h1 : i = ⟨j.1 + 1, by omega⟩
    · subst h1
      simp
    · have h1' : i.1 ≠ j.1 + 1 := fun h ↦ h1 (Fin.ext h)
      simp [h0, h0', h1, h1']

/-- For `2 ≤ T`, every adjacent difference tuple `adjacentDiffVec K T j` has zero sum. -/
theorem sum_adjacentDiffVec {K : Type*} [Ring K] {T : ℕ} (hT : 2 ≤ T) (j : Fin (T - 1)) :
    ∑ i : Fin T, adjacentDiffVec K T j i = 0 := by
  simp_rw [adjacentDiffVec_eq_ite_add_ite hT j]
  rw [Finset.sum_add_distrib]
  simp

/-- For `2 ≤ T`, the `k`-th block term of `adjacentDiffVec 𝕜 T j` is the two-term difference
`1 / (k * T + (j + 1)) - 1 / (k * T + (j + 2))`. -/
theorem harmonicBlockTerm_adjacentDiffVec {𝕜 : Type*} [RCLike 𝕜] {T : ℕ} (hT : 2 ≤ T)
    (j : Fin (T - 1)) (k : ℕ) :
    harmonicBlockTerm T (adjacentDiffVec 𝕜 T j) k =
      1 / ((k * T + (j.1 + 1) : ℕ) : 𝕜) - 1 / ((k * T + (j.1 + 2) : ℕ) : 𝕜) := by
  rw [harmonicBlockTerm_def]
  simp_rw [adjacentDiffVec_eq_ite_add_ite hT j, add_div]
  rw [Finset.sum_add_distrib]
  simp only [ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Periodic `m`-fold repetition of a length-`d` coefficient block `b : Fin d → K` into a tuple of
length `d * m`. -/
def repeatBlockVec {K : Type*} {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (b : Fin d → K) :
    Fin (d * m) → K :=
  fun i ↦ b ⟨i.1 % d, Nat.mod_lt i.1 hd⟩

/-- Explicit function formula for `repeatBlockVec`. -/
theorem repeatBlockVec_def {K : Type*} {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (b : Fin d → K) :
    repeatBlockVec hd m b = fun i ↦ b ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ := by
  rfl

@[simp, grind =]
theorem repeatBlockVec_apply {K : Type*} {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (b : Fin d → K)
    (i : Fin (d * m)) :
    repeatBlockVec hd m b i = b ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ := by
  rfl

private def blockIndexEquiv {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : Fin m × Fin d ≃ Fin (d * m) where
  toFun p := ⟨p.1.1 * d + p.2.1, by
    calc
      p.1.1 * d + p.2.1 < p.1.1 * d + d := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.1 + 1) * d := by ring
      _ ≤ m * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt p.1.2)
      _ = d * m := Nat.mul_comm m d⟩
  invFun i :=
    (⟨i.1 / d, Nat.div_lt_of_lt_mul (by simp)⟩,
      ⟨i.1 % d, Nat.mod_lt i.1 hd⟩)
  left_inv p := by
    rcases p with ⟨r, j⟩
    ext
    · dsimp
      rw [Nat.mul_comm r.1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt j.2, add_zero]
    · dsimp
      rw [Nat.mul_comm r.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  right_inv i := by
    ext
    dsimp
    rw [Nat.mul_comm (i.1 / d) d, Nat.div_add_mod]

/-- The sum of the `m`-fold block repetition `repeatBlockVec hd m b` is `m` times the sum of `b`. -/
theorem sum_repeatBlockVec {K : Type*} [AddCommMonoid K] {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (b : Fin d → K) :
    ∑ i : Fin (d * m), repeatBlockVec hd m b i = m • ∑ i : Fin d, b i := by
  rw [← (blockIndexEquiv hd m).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ r : Fin m,
      ∑ j : Fin d, repeatBlockVec hd m b (blockIndexEquiv hd m (r, j)) = ∑ j : Fin d, b j := by
    intro r
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [repeatBlockVec_apply, blockIndexEquiv, Equiv.coe_fn_mk]
    congr 1
    ext
    dsimp
    rw [Nat.mul_comm r.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  simp_rw [hinner]
  simp

/-- Grouping `d * m` consecutive denominators into `m` sub-blocks of length `d` expresses the
`k`-th block term of `repeatBlockVec hd m b` as the sum of `m` consecutive length-`d` block
terms. -/
theorem harmonicBlockTerm_repeatBlockVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (b : Fin d → 𝕜) (k : ℕ) :
    harmonicBlockTerm (d * m) (repeatBlockVec hd m b) k =
      ∑ r ∈ Finset.range m, harmonicBlockTerm d b (k * m + r) := by
  rw [harmonicBlockTerm_def, ← (blockIndexEquiv hd m).sum_comp, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [harmonicBlockTerm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [repeatBlockVec_apply, blockIndexEquiv, Equiv.coe_fn_mk]
  have hmod : (r.1 * d + j.1) % d = j.1 := by
    rw [Nat.mul_comm r.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hidx : (⟨(r.1 * d + j.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = j := by
    ext
    exact hmod
  have hden : k * (d * m) + ((r.1 * d + j.1) + 1) = (k * m + r.1) * d + (j.1 + 1) := by ring
  rw [hidx, hden]

private lemma sum_range_mul_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∀ N : ℕ, (∑ k ∈ Finset.range N, ∑ r ∈ Finset.range m, f (k * m + r)) =
      ∑ n ∈ Finset.range (N * m), f n
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_range_mul_eq_sum_range f m N, Nat.succ_mul,
      Finset.sum_range_add]

/-- Repeating a zero-sum length-`d` block `m ≥ 1` times leaves the infinite block-harmonic series
value unchanged. -/
theorem harmonicBlockSeries_repeatBlockVec {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {b : Fin d → 𝕜} (hb : ∑ i, b i = 0) :
    harmonicBlockSeries (d * m) (repeatBlockVec hd m b) = harmonicBlockSeries d b := by
  have hrep_sum : ∑ i : Fin (d * m), repeatBlockVec hd m b i = 0 := by
    rw [sum_repeatBlockVec hd m b, hb, smul_zero]
  have hconv₁ := tendsto_sum_range_harmonicBlockTerm hrep_sum
  have hconv₂ := (tendsto_sum_range_harmonicBlockTerm hb).comp
    (Filter.tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_right N hm) Filter.tendsto_id)
  have heq : (fun N ↦ ∑ k ∈ Finset.range N, harmonicBlockTerm (d * m) (repeatBlockVec hd m b) k) =
      (fun N ↦ ∑ n ∈ Finset.range (N * m), harmonicBlockTerm d b n) := by
    ext N
    simp_rw [harmonicBlockTerm_repeatBlockVec hd m b]
    exact sum_range_mul_eq_sum_range (harmonicBlockTerm d b) m N
  rw [heq] at hconv₁
  exact tendsto_nhds_unique hconv₁ hconv₂

end CanonicalTuples

section SeriesSubspace

/-- The `K`-submodule of `Fin T → K` consisting of `T`-tuples whose entries sum to `0`. -/
def zeroSumTupleSubmodule (K : Type*) [CommRing K] (T : ℕ) : Submodule K (Fin T → K) where
  carrier := {a | ∑ i : Fin T, a i = 0}
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Finset.sum_add_distrib, ha, hb]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    simp [← Finset.mul_sum, ha]

@[simp, grind =]
theorem mem_zeroSumTupleSubmodule_iff {K : Type*} [CommRing K] {T : ℕ} {a : Fin T → K} :
    a ∈ zeroSumTupleSubmodule K T ↔ ∑ i : Fin T, a i = 0 :=
  Iff.rfl

/-- Over a field `K`, the zero-sum submodule of `Fin T → K` has dimension `T - 1` whenever
`1 ≤ T`. -/
theorem finrank_zeroSumTupleSubmodule (K : Type*) [Field K] {T : ℕ} (hT : 1 ≤ T) :
    Module.finrank K (zeroSumTupleSubmodule K T) = T - 1 := by
  let sumLM : (Fin T → K) →ₗ[K] K :=
    { toFun := fun a ↦ ∑ i : Fin T, a i
      map_add' := fun a b ↦ Finset.sum_add_distrib
      map_smul' := fun c a ↦ by simp [Finset.mul_sum] }
  have hker : LinearMap.ker sumLM = zeroSumTupleSubmodule K T := by
    ext a
    rfl
  have hrange : LinearMap.range sumLM = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨Pi.single ⟨0, hT⟩ c, ?_⟩
    simp [sumLM]
  have hrn := LinearMap.finrank_range_add_finrank_ker sumLM
  rw [hrange, hker, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  omega

/-- The `K`-linear evaluation map sending a zero-sum `T`-tuple over `K` to the value of its
block-harmonic series in `𝕜`. -/
noncomputable def harmonicBlockLinearMap (K : Type*) [Field K] (𝕜 : Type*) [RCLike 𝕜]
    [Algebra K 𝕜] (T : ℕ) : zeroSumTupleSubmodule K T →ₗ[K] 𝕜 where
  toFun a := harmonicBlockSeries T (fun i ↦ algebraMap K 𝕜 (a.1 i))
  map_add' a b := by
    have ha : ∑ i : Fin T, algebraMap K 𝕜 (a.1 i) = 0 := by
      rw [← map_sum, a.2, map_zero]
    have hb : ∑ i : Fin T, algebraMap K 𝕜 (b.1 i) = 0 := by
      rw [← map_sum, b.2, map_zero]
    have hfun : (fun i : Fin T ↦ algebraMap K 𝕜 ((a + b).1 i)) =
        (fun i ↦ algebraMap K 𝕜 (a.1 i)) + (fun i ↦ algebraMap K 𝕜 (b.1 i)) := by
      ext i
      exact map_add (algebraMap K 𝕜) (a.1 i) (b.1 i)
    rw [hfun, harmonicBlockSeries_add ha hb]
  map_smul' c a := by
    have hfun : (fun i : Fin T ↦ algebraMap K 𝕜 ((c • a).1 i)) =
        c • (fun i ↦ algebraMap K 𝕜 (a.1 i)) := by
      ext i
      simp [Algebra.smul_def]
    rw [hfun, harmonicBlockSeries_smul, RingHom.id_apply]

/-- Explicit definition of `harmonicBlockLinearMap`. -/
theorem harmonicBlockLinearMap_def (K : Type*) [Field K] (𝕜 : Type*) [RCLike 𝕜]
    [Algebra K 𝕜] (T : ℕ) (a : zeroSumTupleSubmodule K T) :
    harmonicBlockLinearMap K 𝕜 T a =
      harmonicBlockSeries T (fun i ↦ algebraMap K 𝕜 (a.1 i)) := by
  rfl

@[simp, grind =]
theorem harmonicBlockLinearMap_apply {K : Type*} [Field K] {𝕜 : Type*} [RCLike 𝕜]
    [Algebra K 𝕜] {T : ℕ} (a : zeroSumTupleSubmodule K T) :
    harmonicBlockLinearMap K 𝕜 T a =
      harmonicBlockSeries T (fun i ↦ algebraMap K 𝕜 (a.1 i)) := by
  rfl

/-- The `K`-linear subspace `Σ(T) ≤ 𝕜` of all convergent block-harmonic series values with
coefficients in `K`. -/
noncomputable def harmonicSeriesSubspace (K : Type*) [Field K] (𝕜 : Type*) [RCLike 𝕜]
    [Algebra K 𝕜] (T : ℕ) : Submodule K 𝕜 :=
  LinearMap.range (harmonicBlockLinearMap K 𝕜 T)

/-- Explicit range definition of `harmonicSeriesSubspace`. -/
theorem harmonicSeriesSubspace_def (K : Type*) [Field K] (𝕜 : Type*) [RCLike 𝕜]
    [Algebra K 𝕜] (T : ℕ) :
    harmonicSeriesSubspace K 𝕜 T = LinearMap.range (harmonicBlockLinearMap K 𝕜 T) := by
  rfl

@[simp, grind =]
theorem mem_harmonicSeriesSubspace_iff {K : Type*} [Field K] {𝕜 : Type*} [RCLike 𝕜]
    [Algebra K 𝕜] {T : ℕ} {x : 𝕜} :
    x ∈ harmonicSeriesSubspace K 𝕜 T ↔
      ∃ a : Fin T → K, (∑ i, a i = 0) ∧
        harmonicBlockSeries T (fun i ↦ algebraMap K 𝕜 (a i)) = x := by
  rw [harmonicSeriesSubspace_def, LinearMap.mem_range, Subtype.exists]
  simp

/-- `harmonicSeriesSubspace K 𝕜 T` is finite-dimensional over `K`. -/
instance instModuleFiniteHarmonicSeriesSubspace (K : Type*) [Field K] (𝕜 : Type*) [RCLike 𝕜]
    [Algebra K 𝕜] (T : ℕ) : Module.Finite K (harmonicSeriesSubspace K 𝕜 T) := by
  rw [harmonicSeriesSubspace_def]
  infer_instance

private lemma sum_ge_adjacentDiffVec {K : Type*} [Ring K] {T : ℕ} (hT : 2 ≤ T)
    (r i : Fin T) :
    (∑ j : Fin (T - 1), if r.1 ≤ j.1 then adjacentDiffVec K T j i else 0) =
      (if i = r then (1 : K) else 0) - (if i.1 = T - 1 then (1 : K) else 0) := by
  have hsplit : ∀ j : Fin (T - 1),
      (if r.1 ≤ j.1 then adjacentDiffVec K T j i else 0) =
        (if r.1 ≤ j.1 ∧ i.1 = j.1 then (1 : K) else 0) +
          (if r.1 ≤ j.1 ∧ i.1 = j.1 + 1 then (-1 : K) else 0) := by
    intro j
    rw [adjacentDiffVec_eq_ite_add_ite hT j i]
    by_cases hr : r.1 ≤ j.1 <;> simp [hr, Fin.ext_iff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hsum1 : (∑ j : Fin (T - 1), if r.1 ≤ j.1 ∧ i.1 = j.1 then (1 : K) else 0) =
      if r.1 ≤ i.1 ∧ i.1 < T - 1 then 1 else 0 := by
    by_cases hi : i.1 < T - 1
    · have heq : ∀ j : Fin (T - 1),
          (r.1 ≤ j.1 ∧ i.1 = j.1) ↔ j = ⟨i.1, hi⟩ ∧ r.1 ≤ i.1 := by
        intro j
        rw [Fin.ext_iff]
        dsimp
        omega
      simp_rw [heq]
      by_cases hri : r.1 ≤ i.1 <;> simp [hri, hi]
    · have hfalse : ∀ j : Fin (T - 1), ¬(r.1 ≤ j.1 ∧ i.1 = j.1) := by
        intro j hj
        exact hi (hj.2 ▸ j.2)
      simp [hfalse, hi]
  have hsum2 : (∑ j : Fin (T - 1), if r.1 ≤ j.1 ∧ i.1 = j.1 + 1 then (-1 : K) else 0) =
      if r.1 + 1 ≤ i.1 then -1 else 0 := by
    by_cases hi1 : 1 ≤ i.1
    · have hlt : i.1 - 1 < T - 1 := by
        have := i.2
        omega
      have heq : ∀ j : Fin (T - 1),
          (r.1 ≤ j.1 ∧ i.1 = j.1 + 1) ↔ j = ⟨i.1 - 1, hlt⟩ ∧ r.1 + 1 ≤ i.1 := by
        intro j
        rw [Fin.ext_iff]
        dsimp
        omega
      simp_rw [heq]
      by_cases hri : r.1 + 1 ≤ i.1 <;> simp [hri]
    · have hfalse : ∀ j : Fin (T - 1), ¬(r.1 ≤ j.1 ∧ i.1 = j.1 + 1) := by
        intro j hj
        omega
      have hfalse' : ¬(r.1 + 1 ≤ i.1) := by omega
      simp [hfalse, hfalse']
  rw [hsum1, hsum2]
  simp only [Fin.ext_iff]
  have hiT : i.1 < T := i.2
  have hrT : r.1 < T := r.2
  rcases lt_trichotomy i.1 r.1 with hlt | heq | hgt
  · have h_nle : ¬(r.1 ≤ i.1) := by omega
    have h_nle1 : ¬(r.1 + 1 ≤ i.1) := by omega
    have h_ne : i.1 ≠ r.1 := by omega
    have h_neT : i.1 ≠ T - 1 := by omega
    simp [h_nle, h_nle1, h_ne, h_neT]
  · rw [heq]
    by_cases hr_last : r.1 = T - 1
    · simp [hr_last]
    · have h_nle1 : ¬(r.1 + 1 ≤ r.1) := by omega
      have h_lt : r.1 < T - 1 := by omega
      simp [h_nle1, hr_last, h_lt]
  · by_cases hi_last : i.1 = T - 1
    · have hr_lt : r.1 < T - 1 := by omega
      have hr_ne : T - 1 ≠ r.1 := by omega
      simp [hi_last, hr_lt, hr_ne]
    · have h_le : r.1 ≤ i.1 := by omega
      have h_le1 : r.1 + 1 ≤ i.1 := by omega
      have h_ne : i.1 ≠ r.1 := by omega
      have h_lt : i.1 < T - 1 := by omega
      simp [h_le, h_le1, h_ne, hi_last, h_lt]

private lemma eq_sum_smul_adjacentDiffVec {K : Type*} [CommRing K] {T : ℕ} (hT : 2 ≤ T)
    {a : Fin T → K} (ha : ∑ i : Fin T, a i = 0) :
    a = ∑ j : Fin (T - 1),
      (∑ r : Fin T, if r.1 ≤ j.1 then a r else 0) • adjacentDiffVec K T j := by
  ext i
  rw [Finset.sum_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin T,
      (∑ j : Fin (T - 1), (if r.1 ≤ j.1 then a r else 0) * adjacentDiffVec K T j i) =
        a r * ((if i = r then (1 : K) else 0) - (if i.1 = T - 1 then (1 : K) else 0)) := by
    intro r
    rw [← sum_ge_adjacentDiffVec hT r i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hr : r.1 ≤ j.1 <;> simp [hr]
  simp_rw [hinner, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ha, zero_mul, sub_zero]
  have hite : ∀ r : Fin T, a r * (if i = r then (1 : K) else 0) = if r = i then a r else 0 := by
    intro r
    by_cases hr : r = i
    · subst hr
      simp
    · have hne : i ≠ r := Ne.symm hr
      simp [hr, hne]
  simp_rw [hite]
  simp

/-- For `2 ≤ T`, the `K`-subspace `harmonicSeriesSubspace K 𝕜 T` is spanned over `K` by the `T - 1`
adjacent difference series `harmonicBlockSeries T (adjacentDiffVec 𝕜 T j)`. -/
theorem span_adjacentDiffSeries_eq {K : Type*} [Field K] {𝕜 : Type*} [RCLike 𝕜]
    [Algebra K 𝕜] {T : ℕ} (hT : 2 ≤ T) :
    Submodule.span K
        (Set.range (fun j : Fin (T - 1) ↦ harmonicBlockSeries T (adjacentDiffVec 𝕜 T j))) =
      harmonicSeriesSubspace K 𝕜 T := by
  let u : Fin (T - 1) → zeroSumTupleSubmodule K T :=
    fun j ↦ ⟨adjacentDiffVec K T j, sum_adjacentDiffVec hT j⟩
  have hspan_top : Submodule.span K (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, ha⟩ _
    have heq : (⟨a, ha⟩ : zeroSumTupleSubmodule K T) =
        ∑ j : Fin (T - 1), (∑ r : Fin T, if r.1 ≤ j.1 then a r else 0) • u j := by
      ext i
      simpa [u] using congr_fun (eq_sum_smul_adjacentDiffVec hT ha) i
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmap : harmonicBlockLinearMap K 𝕜 T '' Set.range u =
      Set.range (fun j : Fin (T - 1) ↦ harmonicBlockSeries T (adjacentDiffVec 𝕜 T j)) := by
    rw [← Set.range_comp]
    refine congr_arg Set.range (funext fun j ↦ ?_)
    simp only [Function.comp_apply, harmonicBlockLinearMap_apply, u]
    congr 1
    ext i
    simp [adjacentDiffVec_apply]
    split_ifs <;> simp
  rw [← hmap, ← Submodule.map_span, hspan_top, Submodule.map_top, harmonicSeriesSubspace_def]

/-- Over any field `K` and `RCLike` `K`-algebra `𝕜`, the subspace `harmonicSeriesSubspace K 𝕜 T`
has `K`-dimension at most `T - 1`. -/
theorem finrank_harmonicSeriesSubspace_le (K : Type*) [Field K] (𝕜 : Type*) [RCLike 𝕜]
    [Algebra K 𝕜] (T : ℕ) :
    Module.finrank K (harmonicSeriesSubspace K 𝕜 T) ≤ T - 1 := by
  rw [harmonicSeriesSubspace_def]
  refine (LinearMap.finrank_range_le (harmonicBlockLinearMap K 𝕜 T)).trans ?_
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [Module.finrank_zero_of_subsingleton]
  · rw [finrank_zeroSumTupleSubmodule K hT]

/-- If `d ∣ T` with `1 ≤ d` and `1 ≤ T`, then `harmonicSeriesSubspace K 𝕜 d` is contained in
`harmonicSeriesSubspace K 𝕜 T`. -/
theorem harmonicSeriesSubspace_le_of_dvd (K : Type*) [Field K] (𝕜 : Type*) [RCLike 𝕜]
    [Algebra K 𝕜] {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hdvd : d ∣ T) :
    harmonicSeriesSubspace K 𝕜 d ≤ harmonicSeriesSubspace K 𝕜 T := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_left hT
  intro x hx
  rw [mem_harmonicSeriesSubspace_iff] at hx ⊢
  rcases hx with ⟨b, hb, rfl⟩
  refine ⟨repeatBlockVec hd m b, ?_, ?_⟩
  · rw [sum_repeatBlockVec hd m b, hb, smul_zero]
  · have hmap : (fun i : Fin (d * m) ↦ algebraMap K 𝕜 (repeatBlockVec hd m b i)) =
        repeatBlockVec hd m (fun j : Fin d ↦ algebraMap K 𝕜 (b j)) := rfl
    have hb_map : ∑ j : Fin d, algebraMap K 𝕜 (b j) = 0 := by
      rw [← map_sum, hb, map_zero]
    rw [hmap, harmonicBlockSeries_repeatBlockVec hd hm hb_map]

end SeriesSubspace

/-- The intermediate field `ℚ̄ ∩ ℝ` of real algebraic numbers over `ℚ`. -/
noncomputable def realAlgebraicIntermediateField : IntermediateField ℚ ℝ :=
  Algebra.IsAlgebraic.toIntermediateField (integralClosure ℚ ℝ)

/-- Explicit `integralClosure` definition of `realAlgebraicIntermediateField`. -/
theorem realAlgebraicIntermediateField_def :
    realAlgebraicIntermediateField =
      Algebra.IsAlgebraic.toIntermediateField (integralClosure ℚ ℝ) := by
  rfl

@[simp, grind =]
theorem mem_realAlgebraicIntermediateField_iff {x : ℝ} :
    x ∈ realAlgebraicIntermediateField ↔ IsAlgebraic ℚ x :=
  isAlgebraic_iff_isIntegral.symm

/-- The intermediate field `ℚ̄` of complex algebraic numbers over `ℚ`. -/
noncomputable def complexAlgebraicIntermediateField : IntermediateField ℚ ℂ :=
  Algebra.IsAlgebraic.toIntermediateField (integralClosure ℚ ℂ)

/-- Explicit `integralClosure` definition of `complexAlgebraicIntermediateField`. -/
theorem complexAlgebraicIntermediateField_def :
    complexAlgebraicIntermediateField =
      Algebra.IsAlgebraic.toIntermediateField (integralClosure ℚ ℂ) := by
  rfl

@[simp, grind =]
theorem mem_complexAlgebraicIntermediateField_iff {z : ℂ} :
    z ∈ complexAlgebraicIntermediateField ↔ IsAlgebraic ℚ z :=
  isAlgebraic_iff_isIntegral.symm

end Papers.arxiv_1107_4731
