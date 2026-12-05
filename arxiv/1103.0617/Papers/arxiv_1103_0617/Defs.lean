module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: H. S. Özarslan and T. Arı,
"On the absolute matrix summability factors", arXiv:1103.0617 (v1),
https://arxiv.org/abs/1103.0617. Original paper copyright (c) 2011 the author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SequenceSpace.BKSpace
public import PaperLib.Analysis.SequenceSpace.WeightedLp

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absolute Matrix Summability $|A|_k$, Auxiliary Matrices $\bar{A}, \hat{A}$, and BK-Space Domains

Core definitions, matrix identities, Banach coordinate (BK-space) structures, and test-sequence
estimates for H. S. Özarslan and T. Arı, *On the absolute matrix summability factors*
(`arXiv:1103.0617v1`).

## Main declarations

* **Partial sums and differences**: `Papers.«arxiv-1103.0617».partialSum`,
  `Papers.«arxiv-1103.0617».barDelta`, and `Papers.«arxiv-1103.0617».fwdDelta`, with
  `barDelta_partialSum`, `partialSum_barDelta`, and linearity.
* **Positive normal matrices and auxiliary transforms**:
  `Papers.«arxiv-1103.0617».IsPositiveNormalMatrix`, `Papers.«arxiv-1103.0617».seriesToSeqMatrix`
  ($\bar{A}$), `Papers.«arxiv-1103.0617».seriesToSeriesMatrix` ($\hat{A}$),
  `IsLowerTriangularMatrix.matrixTransform_partialSum_eq`, and
  `IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq`.
* **Normal inverse identities and factor decomposition**: inverse formulas for $\hat{A}$ via
  `SequenceSpace.triMatrixInv`, `IsTriangleMatrix.eq_matrixTransform_triMatrixInv_barDelta`,
  `IsTriangleMatrix.seriesToSeries_inv_pair_eq`, `Papers.«arxiv-1103.0617».factorDecompTerm1`,
  `Papers.«arxiv-1103.0617».factorDecompTerm2`,
  `Papers.«arxiv-1103.0617».barDelta_mul_series_decomp`, and
  `Papers.«arxiv-1103.0617».barDelta_mul_series_decomp_of_row_one`.
* **Absolute matrix summability $|A|_k$ and BK-spaces**:
  `Papers.«arxiv-1103.0617».IsAbsMatrixSummable`, `Papers.«arxiv-1103.0617».absSummableWeight`,
  `Papers.«arxiv-1103.0617».weightedLpToSeqLM`,
  `Papers.«arxiv-1103.0617».isBKSpace_weightedLp_absSummable`,
  `Papers.«arxiv-1103.0617».AbsSummableBKSpace`,
  `Papers.«arxiv-1103.0617».isBKSpace_absSummableBKSpace`,
  `Papers.«arxiv-1103.0617».range_absSummableBKSpace`,
  `Papers.«arxiv-1103.0617».norm_absSummableBKSpace_one`, and
  `Papers.«arxiv-1103.0617».norm_absSummableBKSpace_eq`.
* **Necessity test-sequence identities and bounds**: exact evaluations on
  `unitSeq v - unitSeq (v + 1)` and `unitSeq (v + 1)`, column nonnegativity
  `Papers.«arxiv-1103.0617».seriesToSeriesMatrix_nonneg_of_mono_row_one`, and the summability and
  $\ell^1$ bounds `Papers.«arxiv-1103.0617».isAbsMatrixSummable_sub_unitSeq`,
  `Papers.«arxiv-1103.0617».tsum_abs_barDelta_sub_unitSeq_le`,
  `Papers.«arxiv-1103.0617».isAbsMatrixSummable_unitSeq_succ`, and
  `Papers.«arxiv-1103.0617».tsum_abs_barDelta_unitSeq_succ_le_one`.

## Source correspondence

* `main.tex` (`arXiv:1103.0617v1`):
  - Section 1, eqs. (1)–(2): `partialSum`, `barDelta`, `IsAbsMatrixSummable`,
    `isAbsMatrixSummable_iff_subtype`, `isAbsMatrixSummable_one_iff_memL1Seq`.
  - Section 2, eqs. (5)–(8), (17): `IsPositiveNormalMatrix`, `seriesToSeqMatrix`,
    `seriesToSeriesMatrix`, `IsLowerTriangularMatrix.matrixTransform_partialSum_eq`,
    `IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq`.
  - Section 2, Necessity, eqs. (18)–(20) and test sequences: `absSummableWeight`,
    `weightedLpToSeqLM`, `AbsSummableBKSpace`, `isBKSpace_absSummableBKSpace`,
    `range_absSummableBKSpace`, `norm_absSummableBKSpace_one`, `norm_absSummableBKSpace_eq`,
    `IsLowerTriangularMatrix.barDelta_sub_unitSeq_eq`,
    `IsLowerTriangularMatrix.barDelta_sub_unitSeq_mul_eq`,
    `IsLowerTriangularMatrix.barDelta_unitSeq_succ_eq`,
    `IsLowerTriangularMatrix.barDelta_unitSeq_succ_mul_eq`, `isAbsMatrixSummable_sub_unitSeq`,
    `tsum_abs_barDelta_sub_unitSeq_le`, `seriesToSeriesMatrix_nonneg_of_mono_row_one`,
    `isAbsMatrixSummable_unitSeq_succ`, `tsum_abs_barDelta_unitSeq_succ_le_one`.
  - Section 2, Sufficiency, eqs. (21)–(23):
    `IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_isTriangleMatrix`,
    `IsTriangleMatrix.eq_matrixTransform_triMatrixInv_barDelta`,
    `IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_zero_col_of_row_one`,
    `IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_diag`,
    `IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_subdiag`,
    `IsTriangleMatrix.seriesToSeries_inv_pair_eq`, `factorDecompTerm1`, `factorDecompTerm2`,
    `barDelta_mul_series_decomp`, `barDelta_mul_series_decomp_of_row_one`.

## Formalization Notes

* In equation (19) of `arXiv:1103.0617v1`, the $|B|_k$ norm sum begins at $n = 0$ with weight
  $0^{k-1}$, which vanishes for $k > 1$ and would fail definiteness when $\bar{\Delta} y_0 \ne 0$.
  Assigning unit weight at $n = 0$ (`absSummableWeight k 0 = 1`) yields a genuine Banach BK-space
  norm agreeing with equation (18) at $k = 1$ and with equation (19) on all sequences supported on
  indices $\ge 1$.
* In equation (23) of `arXiv:1103.0617v1` (`main.tex` lines 301–307), re-indexing the subdiagonal
  sum omits the $v = 1$ boundary term $\hat{b}_{n,1} \lambda_1 \hat{a}'_{1,0} \bar{\Delta} x_0$;
  under the theorem's standing hypothesis $\bar{a}_{m,0} = 1$, one has $\hat{a}'_{1,0} = 0$, so
  this term vanishes (`barDelta_mul_series_decomp` and `barDelta_mul_series_decomp_of_row_one`).
-/

public section

open SequenceSpace
open scoped ENNReal BigOperators

namespace Papers.arxiv_1103_0617

/-! ### Section 1: Sequence partial-sum and difference primitives -/

/-- The `n`-th partial sum `s_n = ∑_{i=0}^n a_i` of a real sequence `a`. -/
def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), a i

theorem partialSum_def (a : ℕ → ℝ) (n : ℕ) :
    partialSum a n = ∑ i ∈ Finset.range (n + 1), a i := (rfl)
@[simp, grind =] theorem partialSum_zero (a : ℕ → ℝ) : partialSum a 0 = a 0 := by
  simp [partialSum]
@[simp, grind =] theorem partialSum_succ (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := Finset.sum_range_succ a (n + 1)

/-- `partialSum` preserves pointwise addition of sequences. -/
theorem partialSum_add (a b : ℕ → ℝ) : partialSum (a + b) = partialSum a + partialSum b := by
  ext n; simp [partialSum_def, Finset.sum_add_distrib]

/-- `partialSum` preserves pointwise subtraction of sequences. -/
theorem partialSum_sub (a b : ℕ → ℝ) : partialSum (a - b) = partialSum a - partialSum b := by
  ext n; simp [partialSum_def, Finset.sum_sub_distrib]

/-- `partialSum` commutes with scalar multiplication. -/
theorem partialSum_smul (c : ℝ) (a : ℕ → ℝ) : partialSum (c • a) = c • partialSum a := by
  ext n; simp [partialSum_def, Finset.mul_sum]

/-- The backward difference operator `barDelta x` (`x_{-1} = 0`):
`barDelta x 0 = x 0` and `barDelta x (n + 1) = x (n + 1) - x n`. -/
def barDelta (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n + 1 => x (n + 1) - x n

theorem barDelta_def (x : ℕ → ℝ) (n : ℕ) :
    barDelta x n = if n = 0 then x 0 else x n - x (n - 1) := by cases n <;> rfl
@[simp, grind =] theorem barDelta_zero (x : ℕ → ℝ) : barDelta x 0 = x 0 := (rfl)
@[simp, grind =] theorem barDelta_succ (x : ℕ → ℝ) (n : ℕ) :
    barDelta x (n + 1) = x (n + 1) - x n := (rfl)

/-- For `1 ≤ n`, `barDelta x n = x n - x (n - 1)`. -/
theorem barDelta_of_one_le (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    barDelta x n = x n - x (n - 1) := by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

@[simp] theorem barDelta_partialSum (a : ℕ → ℝ) : barDelta (partialSum a) = a := by
  ext n; cases n <;> simp

@[simp] theorem partialSum_barDelta (x : ℕ → ℝ) : partialSum (barDelta x) = x := by
  ext n; induction n with
  | zero => simp
  | succ m ih => rw [partialSum_succ, ih, barDelta_succ, add_sub_cancel]

/-- `barDelta` is additive. -/
theorem barDelta_add (x y : ℕ → ℝ) : barDelta (x + y) = barDelta x + barDelta y := by
  ext n; cases n with
  | zero => simp
  | succ _ => simp only [barDelta_succ, Pi.add_apply]; ring

/-- `barDelta` preserves subtraction. -/
theorem barDelta_sub (x y : ℕ → ℝ) : barDelta (x - y) = barDelta x - barDelta y := by
  ext n; cases n with
  | zero => simp
  | succ _ => simp only [barDelta_succ, Pi.sub_apply]; ring

/-- `barDelta` commutes with scalar multiplication. -/
theorem barDelta_smul (c : ℝ) (x : ℕ → ℝ) : barDelta (c • x) = c • barDelta x := by
  ext n; cases n with
  | zero => simp
  | succ _ => simp only [barDelta_succ, Pi.smul_apply, smul_eq_mul]; ring

/-- The forward difference operator `Δ f v = f v - f (v + 1)`. -/
def fwdDelta (f : ℕ → ℝ) : ℕ → ℝ := fun v ↦ f v - f (v + 1)

theorem fwdDelta_def (f : ℕ → ℝ) : fwdDelta f = fun v ↦ f v - f (v + 1) := (rfl)
@[simp, grind =] theorem fwdDelta_apply (f : ℕ → ℝ) (v : ℕ) :
    fwdDelta f v = f v - f (v + 1) := (rfl)

/-! ### Section 2: Positive normal matrices, auxiliary matrices $\bar{A}, \hat{A}$, and inverses -/

/-- A positive normal infinite matrix: lower-triangular with `A n v > 0` for all `v ≤ n`. -/
def IsPositiveNormalMatrix (A : ℕ → ℕ → ℝ) : Prop :=
  IsLowerTriangularMatrix A ∧ ∀ n v, v ≤ n → 0 < A n v

theorem isPositiveNormalMatrix_def (A : ℕ → ℕ → ℝ) :
    IsPositiveNormalMatrix A ↔ IsLowerTriangularMatrix A ∧ ∀ n v, v ≤ n → 0 < A n v := Iff.rfl

/-- Every positive normal matrix is lower-triangular. -/
theorem IsPositiveNormalMatrix.isLowerTriangular {A : ℕ → ℕ → ℝ}
    (hA : IsPositiveNormalMatrix A) : IsLowerTriangularMatrix A := hA.1

/-- Entries on or below the diagonal of a positive normal matrix are strictly positive. -/
theorem IsPositiveNormalMatrix.pos_of_le {A : ℕ → ℕ → ℝ} (hA : IsPositiveNormalMatrix A)
    {n v : ℕ} (h : v ≤ n) : 0 < A n v := hA.2 n v h

/-- Diagonal entries of a positive normal matrix are strictly positive. -/
theorem IsPositiveNormalMatrix.diag_pos {A : ℕ → ℕ → ℝ} (hA : IsPositiveNormalMatrix A)
    (n : ℕ) : 0 < A n n := hA.pos_of_le le_rfl

/-- Every entry of a positive normal matrix is nonnegative. -/
theorem IsPositiveNormalMatrix.nonneg {A : ℕ → ℕ → ℝ} (hA : IsPositiveNormalMatrix A)
    (n v : ℕ) : 0 ≤ A n v := by
  by_cases h : v ≤ n
  · exact (hA.pos_of_le h).le
  · rw [((isLowerTriangularMatrix_def A).1 hA.isLowerTriangular) n v (not_le.1 h)]

/-- Every positive normal matrix is a triangle (normal) matrix. -/
theorem IsPositiveNormalMatrix.isTriangleMatrix {A : ℕ → ℕ → ℝ}
    (hA : IsPositiveNormalMatrix A) : IsTriangleMatrix A :=
  (isTriangleMatrix_def A).2 ⟨hA.isLowerTriangular, fun n ↦ (hA.diag_pos n).ne'⟩

/-- The associated series-to-sequence matrix `Ā_{n,v} = ∑_{i=v}^n A_{n,i}`. -/
def seriesToSeqMatrix (A : ℕ → ℕ → ℝ) (n v : ℕ) : ℝ := ∑ i ∈ Finset.Icc v n, A n i

theorem seriesToSeqMatrix_def (A : ℕ → ℕ → ℝ) (n v : ℕ) :
    seriesToSeqMatrix A n v = ∑ i ∈ Finset.Icc v n, A n i := (rfl)
@[simp] theorem seriesToSeqMatrix_diag (A : ℕ → ℕ → ℝ) (n : ℕ) :
    seriesToSeqMatrix A n n = A n n := by simp [seriesToSeqMatrix_def]

/-- Above the main diagonal (`n < v`), `seriesToSeqMatrix A n v = 0`. -/
theorem seriesToSeqMatrix_of_gt (A : ℕ → ℕ → ℝ) {n v : ℕ} (h : n < v) :
    seriesToSeqMatrix A n v = 0 := by
  rw [seriesToSeqMatrix_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- `seriesToSeqMatrix A` is always lower-triangular. -/
theorem isLowerTriangularMatrix_seriesToSeqMatrix (A : ℕ → ℕ → ℝ) :
    IsLowerTriangularMatrix (seriesToSeqMatrix A) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ seriesToSeqMatrix_of_gt A h

/-- Forward column difference of `seriesToSeqMatrix`: for `v ≤ n`, `Ā_{n,v} - Ā_{n,v+1} = A_{n,v}`.
-/
theorem seriesToSeqMatrix_sub_succ (A : ℕ → ℕ → ℝ) {n v : ℕ} (h : v ≤ n) :
    seriesToSeqMatrix A n v - seriesToSeqMatrix A n (v + 1) = A n v := by
  rw [seriesToSeqMatrix_def, seriesToSeqMatrix_def, ← Finset.insert_Icc_add_one_left_eq_Icc h,
    Finset.sum_insert (by simp), add_sub_cancel_right]

/-- The associated series-to-series matrix `Â_{n,v}`, given by `Ā_{0,v}` at `n = 0` and
`Ā_{n+1,v} - Ā_{n,v}` at row `n + 1`. -/
def seriesToSeriesMatrix (A : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, v => seriesToSeqMatrix A 0 v
  | n + 1, v => seriesToSeqMatrix A (n + 1) v - seriesToSeqMatrix A n v

theorem seriesToSeriesMatrix_def (A : ℕ → ℕ → ℝ) (n v : ℕ) :
    seriesToSeriesMatrix A n v = barDelta (fun m ↦ seriesToSeqMatrix A m v) n := by cases n <;> rfl
@[simp, grind =] theorem seriesToSeriesMatrix_zero (A : ℕ → ℕ → ℝ) (v : ℕ) :
    seriesToSeriesMatrix A 0 v = seriesToSeqMatrix A 0 v := (rfl)
@[simp, grind =] theorem seriesToSeriesMatrix_succ (A : ℕ → ℕ → ℝ) (n v : ℕ) :
    seriesToSeriesMatrix A (n + 1) v =
      seriesToSeqMatrix A (n + 1) v - seriesToSeqMatrix A n v := (rfl)

/-- Above the main diagonal (`n < v`), `seriesToSeriesMatrix A n v = 0`. -/
theorem seriesToSeriesMatrix_of_lt (A : ℕ → ℕ → ℝ) {n v : ℕ} (h : n < v) :
    seriesToSeriesMatrix A n v = 0 := by
  cases n with
  | zero => exact seriesToSeqMatrix_of_gt A h
  | succ m =>
    rw [seriesToSeriesMatrix_succ, seriesToSeqMatrix_of_gt A h,
      seriesToSeqMatrix_of_gt A (Nat.lt_of_succ_lt h), sub_zero]

@[simp] theorem seriesToSeriesMatrix_diag (A : ℕ → ℕ → ℝ) (n : ℕ) :
    seriesToSeriesMatrix A n n = A n n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [seriesToSeriesMatrix_succ, seriesToSeqMatrix_diag,
      seriesToSeqMatrix_of_gt A (Nat.lt_succ_self m), sub_zero]

/-- `seriesToSeriesMatrix A` is always lower-triangular. -/
theorem isLowerTriangularMatrix_seriesToSeriesMatrix (A : ℕ → ℕ → ℝ) :
    IsLowerTriangularMatrix (seriesToSeriesMatrix A) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ seriesToSeriesMatrix_of_lt A h

/-- If `A` is a triangle (normal) matrix, then `seriesToSeriesMatrix A` is also a triangle matrix.
-/
theorem IsTriangleMatrix.seriesToSeriesMatrix {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A) :
    IsTriangleMatrix (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) :=
  (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_seriesToSeriesMatrix A, fun n ↦ by
    rw [seriesToSeriesMatrix_diag]; exact ((isTriangleMatrix_def A).1 hA).2 n⟩

/-- Telescoping column sum: for `v ≤ N`, `∑_{n=v}^N Â_{n,v} = Ā_{N,v}`. -/
theorem sum_seriesToSeriesMatrix_Icc (A : ℕ → ℕ → ℝ) {v N : ℕ} (h : v ≤ N) :
    ∑ n ∈ Finset.Icc v N, seriesToSeriesMatrix A n v = seriesToSeqMatrix A N v := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ m hvm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hvm), ih, seriesToSeriesMatrix_succ,
      add_sub_cancel]

/-- Forward column difference of `seriesToSeriesMatrix`: for `v + 1 ≤ n`,
`Δ_v Â_{n,v} = A_{n,v} - A_{n-1,v}`. -/
theorem fwdDelta_seriesToSeriesMatrix_eq (A : ℕ → ℕ → ℝ) {n v : ℕ} (h : v + 1 ≤ n) :
    fwdDelta (seriesToSeriesMatrix A n) v = A n v - A (n - 1) v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt h)
  have hvm : v ≤ m := by omega
  have hsub : seriesToSeriesMatrix A (m + 1) v - seriesToSeriesMatrix A (m + 1) (v + 1) =
      (seriesToSeqMatrix A (m + 1) v - seriesToSeqMatrix A (m + 1) (v + 1)) -
        (seriesToSeqMatrix A m v - seriesToSeqMatrix A m (v + 1)) := by
    simp only [seriesToSeriesMatrix_succ]; ring
  rw [fwdDelta_apply, hsub, seriesToSeqMatrix_sub_succ A (Nat.le_succ_of_le hvm),
    seriesToSeqMatrix_sub_succ A hvm, Nat.add_sub_cancel]

/-- When all row sums `Ā_{n,0}` equal `1`, column `0` of `Â` vanishes for every `n ≥ 1`. -/
theorem seriesToSeriesMatrix_zero_col_of_row_one {A : ℕ → ℕ → ℝ}
    (h : ∀ n, seriesToSeqMatrix A n 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    seriesToSeriesMatrix A n 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [seriesToSeriesMatrix_succ, h (m + 1), h m, sub_self]

/-- Series-to-sequence summation by parts: for a lower-triangular matrix `A`,
`A_n(s) = ∑_{i=0}^n Ā_{n,i} a_i`. -/
theorem IsLowerTriangularMatrix.matrixTransform_partialSum_eq {A : ℕ → ℕ → ℝ}
    (hA : IsLowerTriangularMatrix A) (a : ℕ → ℝ) (n : ℕ) :
    matrixTransform A (partialSum a) n =
      ∑ i ∈ Finset.range (n + 1), seriesToSeqMatrix A n i * a i := by
  rw [hA.matrixTransform_apply]; simp only [partialSum_def, Finset.mul_sum]
  have hpad : ∀ v ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (v + 1), A n v * a i =
      ∑ i ∈ Finset.range (n + 1), if i ≤ v then A n v * a i else 0 := fun v hv ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    have := Finset.mem_range.1 hv; ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [seriesToSeqMatrix_def, Finset.sum_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  have := Finset.mem_range.1 hi
  ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

/-- Equality of transforms `A(partialSum a) = Ā a` for a lower-triangular matrix `A`. -/
theorem IsLowerTriangularMatrix.matrixTransform_partialSum {A : ℕ → ℕ → ℝ}
    (hA : IsLowerTriangularMatrix A) (a : ℕ → ℝ) :
    matrixTransform A (partialSum a) = matrixTransform (seriesToSeqMatrix A) a := by
  ext n
  rw [IsLowerTriangularMatrix.matrixTransform_partialSum_eq hA,
    (isLowerTriangularMatrix_seriesToSeqMatrix A).matrixTransform_apply]

/-- Series-to-series identity: for a lower-triangular matrix `A`,
`barDelta (A(partialSum a))_n = ∑_{i=0}^n Â_{n,i} a_i`. -/
theorem IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq {A : ℕ → ℕ → ℝ}
    (hA : IsLowerTriangularMatrix A) (a : ℕ → ℝ) (n : ℕ) :
    barDelta (matrixTransform A (partialSum a)) n =
      ∑ i ∈ Finset.range (n + 1), seriesToSeriesMatrix A n i * a i := by
  cases n with
  | zero =>
    rw [barDelta_zero, IsLowerTriangularMatrix.matrixTransform_partialSum_eq hA]; simp
  | succ m =>
    rw [barDelta_succ, IsLowerTriangularMatrix.matrixTransform_partialSum_eq hA,
      IsLowerTriangularMatrix.matrixTransform_partialSum_eq hA,
      Finset.sum_range_succ, Finset.sum_range_succ _ (m + 1), seriesToSeqMatrix_diag,
      seriesToSeriesMatrix_diag, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [seriesToSeriesMatrix_succ, sub_mul]

/-- Equality of transforms `barDelta (A(partialSum a)) = Â a` for a lower-triangular matrix `A`. -/
theorem IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum {A : ℕ → ℕ → ℝ}
    (hA : IsLowerTriangularMatrix A) (a : ℕ → ℝ) :
    barDelta (matrixTransform A (partialSum a)) =
      matrixTransform (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) a := by
  ext n
  rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq hA,
    (isLowerTriangularMatrix_seriesToSeriesMatrix A).matrixTransform_apply]

/-- For any triangle (normal) matrix `A`, `triMatrixInv (seriesToSeriesMatrix A)` is again a
triangle matrix. -/
theorem IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_isTriangleMatrix {A : ℕ → ℕ → ℝ}
    (hA : IsTriangleMatrix A) :
    IsTriangleMatrix (triMatrixInv (Papers.arxiv_1103_0617.seriesToSeriesMatrix A)) :=
  (IsTriangleMatrix.seriesToSeriesMatrix hA).triMatrixInv_isTriangleMatrix

/-- Recovery of `a` from `barDelta (A(partialSum a))` via the normal inverse `Â'`:
`a = Â' (barDelta (A(partialSum a)))`. -/
theorem IsTriangleMatrix.eq_matrixTransform_triMatrixInv_barDelta {A : ℕ → ℕ → ℝ}
    (hA : IsTriangleMatrix A) (a : ℕ → ℝ) :
    a = matrixTransform (triMatrixInv (Papers.arxiv_1103_0617.seriesToSeriesMatrix A))
      (barDelta (matrixTransform A (partialSum a))) := by
  rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum ((isTriangleMatrix_def A).1 hA).1,
    (IsTriangleMatrix.seriesToSeriesMatrix hA).matrixTransform_triMatrixInv_left]

/-- Coordinatewise recovery `a_v = ∑_{r=0}^v Â'_{v,r} barDelta x_r` for a triangle matrix `A`. -/
theorem IsTriangleMatrix.eq_sum_triMatrixInv_barDelta {A : ℕ → ℕ → ℝ}
    (hA : IsTriangleMatrix A) (a : ℕ → ℝ) (v : ℕ) :
    a v = ∑ r ∈ Finset.range (v + 1),
      triMatrixInv (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) v r *
        barDelta (matrixTransform A (partialSum a)) r := by
  conv_lhs => rw [IsTriangleMatrix.eq_matrixTransform_triMatrixInv_barDelta hA a]
  exact (((isTriangleMatrix_def _).1
    (IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_isTriangleMatrix
      hA)).1).matrixTransform_apply _ v

/-- When `A` is a triangle matrix with unit row sums `Ā_{n,0} = 1`, column `0` of `Â'` vanishes
for all `v ≥ 1`. -/
theorem IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_zero_col_of_row_one {A : ℕ → ℕ → ℝ}
    (hA : IsTriangleMatrix A) (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) {v : ℕ} (hv : 1 ≤ v) :
    triMatrixInv (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) v 0 = 0 := by
  have hmul := congrFun (congrFun
    (IsTriangleMatrix.seriesToSeriesMatrix hA).triMatrixMul_triMatrixInv_left v) 0
  rw [triMatrixMul_apply, idMatrix_apply, ite_eq_right (by omega), Finset.sum_eq_single 0] at hmul
  · rwa [seriesToSeriesMatrix_zero, hA_row 0, mul_one] at hmul
  · intro j _ hj0
    rw [seriesToSeriesMatrix_zero_col_of_row_one hA_row (Nat.one_le_iff_ne_zero.2 hj0), mul_zero]
  · intro h0; exact (h0 (Finset.mem_range.2 (Nat.succ_pos v))).elim

/-- Diagonal entry of `Â'`: `Â'_{v,v} = (A_{v,v})⁻¹`. -/
theorem IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_diag {A : ℕ → ℕ → ℝ}
    (hA : IsTriangleMatrix A) (v : ℕ) :
    triMatrixInv (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) v v = (A v v)⁻¹ := by
  have hmul := congrFun (congrFun
    (IsTriangleMatrix.seriesToSeriesMatrix hA).triMatrixMul_triMatrixInv_left v) v
  rw [triMatrixMul_apply, idMatrix_apply, ite_eq_left rfl, Finset.sum_eq_single v] at hmul
  · rw [seriesToSeriesMatrix_diag] at hmul; exact eq_inv_of_mul_eq_one_left hmul
  · intro j hj hjv
    rw [seriesToSeriesMatrix_of_lt A (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
      hjv), mul_zero]
  · intro hv; exact (hv (Finset.mem_range.2 (Nat.lt_succ_self v))).elim

/-- Subdiagonal entry of `Â'`: `Â'_{v+1,v} = -Â_{v+1,v} / (A_{v,v} * A_{v+1,v+1})`. -/
theorem IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_subdiag {A : ℕ → ℕ → ℝ}
    (hA : IsTriangleMatrix A) (v : ℕ) :
    triMatrixInv (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) (v + 1) v =
      -Papers.arxiv_1103_0617.seriesToSeriesMatrix A (v + 1) v /
        (A v v * A (v + 1) (v + 1)) := by
  have hvv : A v v ≠ 0 := ((isTriangleMatrix_def A).1 hA).2 v
  have hsucc : A (v + 1) (v + 1) ≠ 0 := ((isTriangleMatrix_def A).1 hA).2 (v + 1)
  have hmul := congrFun (congrFun
    (IsTriangleMatrix.seriesToSeriesMatrix hA).triMatrixMul_triMatrixInv_left (v + 1)) v
  rw [triMatrixMul_apply, idMatrix_apply, ite_eq_right (Nat.succ_ne_self v),
    Finset.sum_range_succ, Finset.sum_eq_single v] at hmul
  · rw [seriesToSeriesMatrix_diag, triMatrixInv_diag, seriesToSeriesMatrix_diag] at hmul
    field_simp [hvv, hsucc] at hmul ⊢; linarith
  · intro j hj hjv
    rw [seriesToSeriesMatrix_of_lt A (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
      hjv), mul_zero]
  · intro hv; exact (hv (Finset.mem_range.2 (Nat.lt_succ_self v))).elim

/-- Diagonal-subdiagonal pairing identity for `Â'`:
`b_v Â'_{v,v} + b_{v+1} Â'_{v+1,v} = (b_v - b_{v+1}) / A_{v,v} +
  b_{v+1} (A_{v,v} - A_{v+1,v}) / (A_{v,v} A_{v+1,v+1})`. -/
theorem IsTriangleMatrix.seriesToSeries_inv_pair_eq {A : ℕ → ℕ → ℝ}
    (hA : IsTriangleMatrix A) (b_hat_v b_hat_succ : ℝ) (v : ℕ) :
    b_hat_v * triMatrixInv (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) v v +
      b_hat_succ * triMatrixInv (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) (v + 1) v =
    (b_hat_v - b_hat_succ) / A v v +
      b_hat_succ * ((A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1))) := by
  have hvv : A v v ≠ 0 := ((isTriangleMatrix_def A).1 hA).2 v
  have hsucc : A (v + 1) (v + 1) ≠ 0 := ((isTriangleMatrix_def A).1 hA).2 (v + 1)
  have hIcc : seriesToSeqMatrix A (v + 1) v = A (v + 1) v + A (v + 1) (v + 1) := by
    have hsub := seriesToSeqMatrix_sub_succ A (Nat.le_succ v)
    rw [seriesToSeqMatrix_diag] at hsub; linarith
  rw [IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_diag hA,
    IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_subdiag hA,
    seriesToSeriesMatrix_succ, hIcc, seriesToSeqMatrix_diag]
  field_simp [hvv, hsucc]; ring

/-- First grouped summand `T_n(1)` in the factored series difference decomposition:
the diagonal term plus the `1 ≤ v < n` forward-difference and row-decrement sums. -/
noncomputable def factorDecompTerm1 (A B : ℕ → ℕ → ℝ) (a μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (B n n * μ n / A n n) * barDelta (matrixTransform A (partialSum a)) n +
    (∑ v ∈ Finset.Ico 1 n, (fwdDelta (fun j ↦ seriesToSeriesMatrix B n j * μ j) v / A v v) *
      barDelta (matrixTransform A (partialSum a)) v) +
    ∑ v ∈ Finset.Ico 1 n, seriesToSeriesMatrix B n (v + 1) * μ (v + 1) *
      ((A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1))) *
      barDelta (matrixTransform A (partialSum a)) v

theorem factorDecompTerm1_def (A B : ℕ → ℕ → ℝ) (a μ : ℕ → ℝ) (n : ℕ) :
    factorDecompTerm1 A B a μ n =
      (B n n * μ n / A n n) * barDelta (matrixTransform A (partialSum a)) n +
        (∑ v ∈ Finset.Ico 1 n, (fwdDelta (fun j ↦ seriesToSeriesMatrix B n j * μ j) v / A v v) *
          barDelta (matrixTransform A (partialSum a)) v) +
        ∑ v ∈ Finset.Ico 1 n, seriesToSeriesMatrix B n (v + 1) * μ (v + 1) *
          ((A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1))) *
          barDelta (matrixTransform A (partialSum a)) v := (rfl)

/-- Second grouped summand `T_n(2)` in the factored series difference decomposition:
the strictly below-subdiagonal double sum over `0 ≤ r ≤ n - 2` and `r + 2 ≤ v ≤ n`. -/
noncomputable def factorDecompTerm2 (A B : ℕ → ℕ → ℝ) (a μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (n - 1), barDelta (matrixTransform A (partialSum a)) r *
    ∑ v ∈ Finset.Icc (r + 2) n,
      seriesToSeriesMatrix B n v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r

theorem factorDecompTerm2_def (A B : ℕ → ℕ → ℝ) (a μ : ℕ → ℝ) (n : ℕ) :
    factorDecompTerm2 A B a μ n =
      ∑ r ∈ Finset.range (n - 1), barDelta (matrixTransform A (partialSum a)) r *
        ∑ v ∈ Finset.Icc (r + 2) n,
          seriesToSeriesMatrix B n v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r := (rfl)
@[simp] theorem factorDecompTerm2_one (A B : ℕ → ℕ → ℝ) (a μ : ℕ → ℝ) :
    factorDecompTerm2 A B a μ 1 = 0 := by simp [factorDecompTerm2_def]

/-- Exact decomposition of `barDelta (B(partialSum (a * μ))) n` for `n ≥ 1` when `A` is a triangle
matrix and `B` is lower-triangular with unit row sums `B̄_{m,0} = 1`, retaining the `r = 0, v = 1`
boundary term `B̂_{n,1} μ_1 Â'_{1,0} barDelta x_0`. -/
theorem barDelta_mul_series_decomp {A B : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (hB : IsLowerTriangularMatrix B) (hB_row : ∀ m, seriesToSeqMatrix B m 0 = 1)
    (a μ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) n =
      seriesToSeriesMatrix B n 1 * μ 1 * triMatrixInv (seriesToSeriesMatrix A) 1 0 *
        barDelta (matrixTransform A (partialSum a)) 0 +
      factorDecompTerm1 A B a μ n + factorDecompTerm2 A B a μ n := by
  let dx : ℕ → ℝ := barDelta (matrixTransform A (partialSum a))
  let c : ℕ → ℝ := fun v ↦ seriesToSeriesMatrix B n v * μ v
  let A' : ℕ → ℕ → ℝ := triMatrixInv (seriesToSeriesMatrix A)
  have hlhs : barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) n =
      ∑ r ∈ Finset.range (n + 1), dx r * ∑ v ∈ Finset.Icc 1 n, c v * A' v r := by
    rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq hB]
    have hsplit0 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    conv_lhs => rw [hsplit0, Finset.sum_insert (by simp),
      seriesToSeriesMatrix_zero_col_of_row_one hB_row hn, zero_mul, zero_add]
    have hstep : ∀ v ∈ Finset.Icc 1 n, seriesToSeriesMatrix B n v * (a v * μ v) =
        ∑ r ∈ Finset.range (n + 1), dx r * (c v * A' v r) := fun v hv ↦ by
      have hvn : v ≤ n := (Finset.mem_Icc.1 hv).2
      rw [show seriesToSeriesMatrix B n v * (a v * μ v) = c v * a v by dsimp [c]; ring,
        IsTriangleMatrix.eq_sum_triMatrixInv_barDelta hA a v, Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hvn 1))]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [dx, A']; ring
      · intro r _ hr
        dsimp [A']; rw [triMatrixInv_of_lt _ (by simp only [Finset.mem_range, not_lt] at hr; omega),
          mul_zero, mul_zero]
    rw [Finset.sum_congr (rfl : Finset.Icc 1 n = Finset.Icc 1 n) hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hlhs, Finset.sum_range_succ]
  have hrn : dx n * (∑ v ∈ Finset.Icc 1 n, c v * A' v n) = (B n n * μ n / A n n) * dx n := by
    rw [Finset.sum_eq_single n]
    · dsimp [c, A']; rw [seriesToSeriesMatrix_diag, triMatrixInv_diag, seriesToSeriesMatrix_diag]
      ring
    · intro v hv hvn
      dsimp [A']; rw [triMatrixInv_of_lt _ (lt_of_le_of_ne (Finset.mem_Icc.1 hv).2 hvn), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)).elim
  have hrange_n : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrn, hrange_n, Finset.sum_insert (by simp)]
  have hr0 : dx 0 * (∑ v ∈ Finset.Icc 1 n, c v * A' v 0) =
      c 1 * A' 1 0 * dx 0 + dx 0 * ∑ v ∈ Finset.Icc 2 n, c v * A' v 0 := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hn, Finset.sum_insert (by simp)]
    change dx 0 * (c 1 * A' 1 0 + ∑ v ∈ Finset.Icc 2 n, c v * A' v 0) = _; ring
  have hIco : ∀ r ∈ Finset.Ico 1 n, dx r * (∑ v ∈ Finset.Icc 1 n, c v * A' v r) =
      ((fwdDelta c r / A r r) * dx r +
        c (r + 1) * ((A r r - A (r + 1) r) / (A r r * A (r + 1) (r + 1))) * dx r) +
      dx r * ∑ v ∈ Finset.Icc (r + 2) n, c v * A' v r := fun r hr ↦ by
    obtain ⟨hr1, hrn_lt⟩ := Finset.mem_Ico.1 hr
    have hr1_le : r + 1 ≤ n := hrn_lt
    have hsub1 : ∑ v ∈ Finset.Icc 1 n, c v * A' v r = ∑ v ∈ Finset.Icc r n, c v * A' v r := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_left hr1) fun v hv hvr ↦ ?_).symm
      dsimp [A']
      rw [triMatrixInv_of_lt _ (by simp only [Finset.mem_Icc] at hv hvr; omega), mul_zero]
    rw [hsub1, ← Finset.insert_Icc_add_one_left_eq_Icc hrn_lt.le, Finset.sum_insert (by simp),
      ← Finset.insert_Icc_add_one_left_eq_Icc hr1_le, Finset.sum_insert (by simp), ← add_assoc,
      show r + 1 + 1 = r + 2 from rfl]
    dsimp [A']
    rw [IsTriangleMatrix.seriesToSeries_inv_pair_eq hA (c r) (c (r + 1)) r, ← fwdDelta_apply]; ring
  rw [hr0, Finset.sum_congr (rfl : Finset.Ico 1 n = Finset.Ico 1 n) hIco,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have htail : dx 0 * (∑ v ∈ Finset.Icc 2 n, c v * A' v 0) +
      (∑ r ∈ Finset.Ico 1 n, dx r * ∑ v ∈ Finset.Icc (r + 2) n, c v * A' v r) =
      factorDecompTerm2 A B a μ n := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [factorDecompTerm2_def]
    · have hsplit2 : Finset.range (n - 1) = insert 0 (Finset.Ico 1 (n - 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hIco_drop : ∑ r ∈ Finset.Ico 1 n, dx r * (∑ v ∈ Finset.Icc (r + 2) n, c v * A' v r) =
          ∑ r ∈ Finset.Ico 1 (n - 1), dx r * ∑ v ∈ Finset.Icc (r + 2) n, c v * A' v r := by
        refine (Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.sub_le n 1))
          fun r hr hr' ↦ ?_).symm
        have hr_eq : r = n - 1 := by simp only [Finset.mem_Ico] at hr hr'; omega
        subst hr_eq; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
      rw [hIco_drop, factorDecompTerm2_def, hsplit2, Finset.sum_insert (by simp)]
  rw [factorDecompTerm1_def]; dsimp only [dx, c, A'] at htail ⊢; linarith

/-- Under the standing row-sum hypotheses `Ā_{m,0} = 1` and `B̄_{m,0} = 1`, the `barDelta x_0`
boundary term vanishes and `barDelta (B(partialSum (a * μ))) n = T_n(1) + T_n(2)` for `n ≥ 1`. -/
theorem barDelta_mul_series_decomp_of_row_one {A B : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (hA_row : ∀ m, seriesToSeqMatrix A m 0 = 1) (hB : IsLowerTriangularMatrix B)
    (hB_row : ∀ m, seriesToSeqMatrix B m 0 = 1) (a μ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) n =
      factorDecompTerm1 A B a μ n + factorDecompTerm2 A B a μ n := by
  rw [barDelta_mul_series_decomp hA hB hB_row a μ hn,
    IsTriangleMatrix.triMatrixInv_seriesToSeriesMatrix_zero_col_of_row_one hA hA_row le_rfl,
    mul_zero, zero_mul, zero_add]

/-! ### Section 3: Absolute matrix summability $|A|_k$ and Banach BK-space structure -/

/-- Absolute matrix summability `|A|_k` of an infinite series `∑ a_n`:
`∑_{n=1}^∞ n^{k-1} |barDelta A_n(s)|^k < ∞` (indexed via `n + 1` for `n : ℕ`). -/
def IsAbsMatrixSummable (A : ℕ → ℕ → ℝ) (k : ℝ) (a : ℕ → ℝ) : Prop :=
  Summable fun n : ℕ ↦
    ((n + 1 : ℕ) : ℝ) ^ (k - 1) * |barDelta (matrixTransform A (partialSum a)) (n + 1)| ^ k

theorem isAbsMatrixSummable_def (A : ℕ → ℕ → ℝ) (k : ℝ) (a : ℕ → ℝ) :
    IsAbsMatrixSummable A k a ↔ Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ (k - 1) * |barDelta (matrixTransform A (partialSum a)) (n + 1)| ^ k :=
  Iff.rfl

/-- Reformulation of `IsAbsMatrixSummable A k a` over the positive indices `{n : ℕ // 1 ≤ n}`. -/
theorem isAbsMatrixSummable_iff_subtype (A : ℕ → ℕ → ℝ) (k : ℝ) (a : ℕ → ℝ) :
    IsAbsMatrixSummable A k a ↔ Summable fun n : {n : ℕ // 1 ≤ n} ↦
      ((n : ℕ) : ℝ) ^ (k - 1) * |barDelta (matrixTransform A (partialSum a)) n| ^ k := by
  let e : ℕ ≃ {n : ℕ // 1 ≤ n} :=
    { toFun n := ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n)⟩
      invFun m := m.1 - 1
      left_inv _ := rfl
      right_inv m := Subtype.ext (Nat.sub_add_cancel m.2) }
  rw [isAbsMatrixSummable_def]
  exact Equiv.summable_iff (f := fun n : {n : ℕ // 1 ≤ n} ↦
    ((n : ℕ) : ℝ) ^ (k - 1) * |barDelta (matrixTransform A (partialSum a)) n| ^ k) e

/-- At `k = 1`, `|A|_1` summability is equivalent to `barDelta (A(partialSum a)) ∈ ℓ_1`. -/
theorem isAbsMatrixSummable_one_iff_memL1Seq (A : ℕ → ℕ → ℝ) (a : ℕ → ℝ) :
    IsAbsMatrixSummable A 1 a ↔ MemL1Seq (barDelta (matrixTransform A (partialSum a))) := by
  let f : ℕ → ℝ := fun n ↦ ‖barDelta (matrixTransform A (partialSum a)) n‖
  have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
      |barDelta (matrixTransform A (partialSum a)) (n + 1)| ^ (1 : ℝ)) = fun n ↦ f (n + 1) := by
    ext n; dsimp [f]; rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
  rw [isAbsMatrixSummable_def, memL1Seq_def, heq]; exact summable_nat_add_iff 1

/-- For a lower-triangular matrix `A`, `|A|_1` summability is equivalent to `Â a ∈ ℓ_1`. -/
theorem IsLowerTriangularMatrix.isAbsMatrixSummable_one_iff_memL1Seq {A : ℕ → ℕ → ℝ}
    (hA : IsLowerTriangularMatrix A) (a : ℕ → ℝ) :
    IsAbsMatrixSummable A 1 a ↔
      MemL1Seq (matrixTransform (Papers.arxiv_1103_0617.seriesToSeriesMatrix A) a) := by
  rw [Papers.arxiv_1103_0617.isAbsMatrixSummable_one_iff_memL1Seq,
    IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum hA]

/-- Positive sequence weight `w_k(0) = 1` and `w_k(n + 1) = (n + 1)^{1 - 1/k}` realizing the
`|A|_k` summability space as a weighted `ℓ^k` matrix domain. -/
noncomputable def absSummableWeight (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / k)

theorem absSummableWeight_def (k : ℝ) (n : ℕ) :
    absSummableWeight k n = if n = 0 then 1 else (n : ℝ) ^ (1 - 1 / k) := by cases n <;> rfl
@[simp, grind =] theorem absSummableWeight_zero (k : ℝ) : absSummableWeight k 0 = 1 := (rfl)
@[simp, grind =] theorem absSummableWeight_succ (k : ℝ) (n : ℕ) :
    absSummableWeight k (n + 1) = ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / k) := (rfl)
@[simp] theorem absSummableWeight_one (n : ℕ) : absSummableWeight 1 n = 1 := by cases n <;> simp

/-- `absSummableWeight k n` is strictly positive for all `k : ℝ` and `n : ℕ`. -/
theorem absSummableWeight_pos (k : ℝ) (n : ℕ) : 0 < absSummableWeight k n := by
  cases n with
  | zero => exact zero_lt_one
  | succ m => exact Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.succ_pos m)) _

/-- Convenience constructor supplying `Fact (1 ≤ ENNReal.ofReal k)` from `1 ≤ k`. -/
theorem fact_one_le_ennreal_ofReal {k : ℝ} (hk : 1 ≤ k) : Fact (1 ≤ ENNReal.ofReal k) :=
  ⟨ENNReal.one_le_ofReal.2 hk⟩

/-- Linear sequence embedding of the weighted `ℓ^k` space associated with `absSummableWeight k`
into `ℕ → ℝ`. -/
noncomputable def weightedLpToSeqLM (k : ℝ) :
    WeightedLp (ENNReal.ofReal k) (absSummableWeight k) (absSummableWeight_pos k) ℝ →ₗ[ℝ]
      (ℕ → ℝ) where
  toFun f := ⇑f
  map_add' f g := WeightedLp.coe_add f g
  map_smul' c f := WeightedLp.coe_smul c f

@[simp, grind =] theorem weightedLpToSeqLM_apply (k : ℝ)
    (f : WeightedLp (ENNReal.ofReal k) (absSummableWeight k) (absSummableWeight_pos k) ℝ)
    (n : ℕ) : weightedLpToSeqLM k f n = f n := (rfl)

/-- `weightedLpToSeqLM k` is injective. -/
theorem weightedLpToSeqLM_injective (k : ℝ) : Function.Injective (weightedLpToSeqLM k) :=
  fun _ _ h ↦ DFunLike.coe_injective h

/-- For `1 ≤ ENNReal.ofReal k`, `WeightedLp (ENNReal.ofReal k) (absSummableWeight k) ... ℝ` is a
Banach BK-space under `weightedLpToSeqLM k`. -/
theorem isBKSpace_weightedLp_absSummable (k : ℝ) [Fact (1 ≤ ENNReal.ofReal k)] :
    IsBKSpace (weightedLpToSeqLM k) where
  injective := weightedLpToSeqLM_injective k
  continuous_coord n := (WeightedLp.evalCLM ℝ n).continuous

private lemma absSummableWeight_mul_norm_rpow_zero (k u : ℝ) :
    (absSummableWeight k 0 * ‖u‖) ^ k = |u| ^ k := by
  rw [absSummableWeight_zero, one_mul, Real.norm_eq_abs]

private lemma absSummableWeight_mul_norm_rpow_succ {k : ℝ} (hk : 1 ≤ k) (n : ℕ) (u : ℝ) :
    (absSummableWeight k (n + 1) * ‖u‖) ^ k = ((n + 1 : ℕ) : ℝ) ^ (k - 1) * |u| ^ k := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  rw [absSummableWeight_succ, Real.norm_eq_abs,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg u),
    ← Real.rpow_mul (Nat.cast_nonneg _), show (1 - 1 / k) * k = k - 1 by field_simp [hk0]]

/-- For `1 ≤ k`, `Set.range (weightedLpToSeqLM k)` consists precisely of sequences `z : ℕ → ℝ`
such that `∑_{n=0}^∞ (n + 1)^{k - 1} |z_{n+1}|^k < ∞`. -/
theorem range_weightedLpToSeqLM {k : ℝ} (hk : 1 ≤ k) :
    Set.range (weightedLpToSeqLM k) =
      {z : ℕ → ℝ | Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k - 1) * |z (n + 1)| ^ k} := by
  have hk_eq : (ENNReal.ofReal k).toReal = k := ENNReal.toReal_ofReal (zero_le_one.trans hk)
  have hk_pos : 0 < (ENNReal.ofReal k).toReal := by rw [hk_eq]; exact zero_lt_one.trans_le hk
  ext z; constructor
  · rintro ⟨f, rfl⟩
    have hsum := WeightedLp.summable_mul_norm_rpow hk_pos f
    rw [hk_eq, ← summable_nat_add_iff 1] at hsum
    exact hsum.congr fun n ↦ absSummableWeight_mul_norm_rpow_succ hk n (f (n + 1))
  · intro hz
    have hsum0 : Summable fun m : ℕ ↦
        (absSummableWeight k m * ‖z m‖) ^ (ENNReal.ofReal k).toReal := by
      rw [hk_eq, ← summable_nat_add_iff 1]
      exact hz.congr fun n ↦ (absSummableWeight_mul_norm_rpow_succ hk n (z (n + 1))).symm
    refine ⟨WeightedLp.ofSummableRpow z hk_pos hsum0, ?_⟩; ext m; simp

/-- The Banach BK-space of `|A|_k`-summable series for a triangle matrix `A`, realized as the
matrix domain of `seriesToSeriesMatrix A` (`Â`) in the weighted `ℓ^k` space. -/
abbrev AbsSummableBKSpace (A : ℕ → ℕ → ℝ) (hA : IsTriangleMatrix A) (k : ℝ) : Type :=
  MatrixDomain (seriesToSeriesMatrix A) (IsTriangleMatrix.seriesToSeriesMatrix hA)
    (weightedLpToSeqLM k)

/-- For a triangle matrix `A` and `1 ≤ ENNReal.ofReal k`, `AbsSummableBKSpace A hA k` is a Banach
BK-space under `matrixDomainToSeqLM`. -/
theorem isBKSpace_absSummableBKSpace {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (k : ℝ) [Fact (1 ≤ ENNReal.ofReal k)] :
    IsBKSpace (matrixDomainToSeqLM (seriesToSeriesMatrix A)
      (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM k)) :=
  isBKSpace_matrixDomain (IsTriangleMatrix.seriesToSeriesMatrix hA)
    (isBKSpace_weightedLp_absSummable k)

/-- For `1 ≤ k` and a triangle matrix `A`, the sequence-embedding range of
`AbsSummableBKSpace A hA k` is `{a | IsAbsMatrixSummable A k a}`. -/
theorem range_absSummableBKSpace {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A) {k : ℝ} (hk : 1 ≤ k) :
    Set.range (matrixDomainToSeqLM (seriesToSeriesMatrix A)
      (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM k)) =
      {a | IsAbsMatrixSummable A k a} := by
  rw [range_matrixDomainToSeqLM, range_weightedLpToSeqLM hk]; ext a; rw [mem_matrixDomain_iff]
  simp only [(isLowerTriangularMatrix_seriesToSeriesMatrix A).memCSSeq_mul, forall_const, true_and,
    Set.mem_ofPred_eq,
    ← IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum ((isTriangleMatrix_def A).1 hA).1,
    isAbsMatrixSummable_def]

/-- Canonical constructor lifting an `|A|_k`-summable sequence `a` (`1 ≤ k`) into
`AbsSummableBKSpace A hA k`. -/
noncomputable def AbsSummableBKSpace.ofSummable {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    {k : ℝ} (hk : 1 ≤ k) {a : ℕ → ℝ} (ha : IsAbsMatrixSummable A k a) :
    AbsSummableBKSpace A hA k := by
  have hk_eq : (ENNReal.ofReal k).toReal = k := ENNReal.toReal_ofReal (zero_le_one.trans hk)
  have hk_pos : 0 < (ENNReal.ofReal k).toReal := by rw [hk_eq]; exact zero_lt_one.trans_le hk
  let z : ℕ → ℝ := matrixTransform (seriesToSeriesMatrix A) a
  have hz : Summable fun m : ℕ ↦ (absSummableWeight k m * ‖z m‖) ^ (ENNReal.ofReal k).toReal := by
    rw [hk_eq, ← summable_nat_add_iff 1]; refine ha.congr fun n ↦ ?_; dsimp [z]
    rw [← IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum
        ((isTriangleMatrix_def A).1 hA).1,
      (absSummableWeight_mul_norm_rpow_succ hk n _).symm, Real.norm_eq_abs]
  exact ⟨WeightedLp.ofSummableRpow z hk_pos hz⟩

@[simp] theorem matrixDomainToSeqLM_ofSummable {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    {k : ℝ} (hk : 1 ≤ k) {a : ℕ → ℝ} (ha : IsAbsMatrixSummable A k a) :
    matrixDomainToSeqLM (seriesToSeriesMatrix A) (IsTriangleMatrix.seriesToSeriesMatrix hA)
      (weightedLpToSeqLM k) (AbsSummableBKSpace.ofSummable hA hk ha) = a := by
  rw [matrixDomainToSeqLM_apply]
  have hto : weightedLpToSeqLM k (AbsSummableBKSpace.ofSummable hA hk ha).toTarget =
      matrixTransform (seriesToSeriesMatrix A) a := by ext m; simp [AbsSummableBKSpace.ofSummable]
  rw [hto, (IsTriangleMatrix.seriesToSeriesMatrix hA).matrixTransform_triMatrixInv_left]

/-- Exact BK-space norm formula for `|A|_k` (`1 ≤ k`):
`‖Y‖ = (|barDelta y_0|^k + ∑' n, (n + 1)^{k-1} |barDelta y_{n+1}|^k)^{1/k}`,
where `y = A(partialSum a)` is the `A`-transform of the series represented by `Y`. -/
theorem norm_absSummableBKSpace_eq {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    {k : ℝ} (hk : 1 ≤ k) (Y : AbsSummableBKSpace A hA k) :
    ‖Y‖ = (|barDelta (matrixTransform A (partialSum (matrixDomainToSeqLM (seriesToSeriesMatrix A)
        (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM k) Y))) 0| ^ k +
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k - 1) * |barDelta (matrixTransform A (partialSum
        (matrixDomainToSeqLM (seriesToSeriesMatrix A) (IsTriangleMatrix.seriesToSeriesMatrix hA)
          (weightedLpToSeqLM k) Y))) (n + 1)| ^ k) ^ (1 / k) := by
  have hk_eq : (ENNReal.ofReal k).toReal = k := ENNReal.toReal_ofReal (zero_le_one.trans hk)
  have hk_pos : 0 < (ENNReal.ofReal k).toReal := by rw [hk_eq]; exact zero_lt_one.trans_le hk
  have hbar : barDelta (matrixTransform A (partialSum (matrixDomainToSeqLM (seriesToSeriesMatrix A)
      (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM k) Y))) = ⇑Y.toTarget := by
    rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum
        ((isTriangleMatrix_def A).1 hA).1,
      matrixTransform_matrixDomainToSeqLM]; rfl
  rw [MatrixDomain.norm_def, WeightedLp.norm_eq_tsum_rpow_mul hk_pos]
  have hsum := WeightedLp.summable_mul_norm_rpow hk_pos Y.toTarget
  rw [hk_eq] at hsum ⊢; rw [hsum.tsum_eq_zero_add, hbar, absSummableWeight_mul_norm_rpow_zero]
  congr 2; exact tsum_congr fun n ↦ absSummableWeight_mul_norm_rpow_succ hk n (Y.toTarget (n + 1))

/-- `k`-th power of the `AbsSummableBKSpace` norm for `1 ≤ k`:
`‖Y‖^k = |barDelta y_0|^k + ∑' n, (n + 1)^{k-1} |barDelta y_{n+1}|^k`. -/
theorem norm_absSummableBKSpace_rpow_eq {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    {k : ℝ} (hk : 1 ≤ k) (Y : AbsSummableBKSpace A hA k) :
    ‖Y‖ ^ k = |barDelta (matrixTransform A (partialSum (matrixDomainToSeqLM
        (seriesToSeriesMatrix A) (IsTriangleMatrix.seriesToSeriesMatrix hA)
        (weightedLpToSeqLM k) Y))) 0| ^ k +
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k - 1) * |barDelta (matrixTransform A (partialSum
        (matrixDomainToSeqLM (seriesToSeriesMatrix A) (IsTriangleMatrix.seriesToSeriesMatrix hA)
          (weightedLpToSeqLM k) Y))) (n + 1)| ^ k := by
  let y := matrixTransform A (partialSum (matrixDomainToSeqLM (seriesToSeriesMatrix A)
    (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM k) Y))
  have hnn : 0 ≤ |barDelta y 0| ^ k +
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k - 1) * |barDelta y (n + 1)| ^ k :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (tsum_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  rw [norm_absSummableBKSpace_eq hA hk Y, ← Real.rpow_mul hnn,
    one_div_mul_cancel (zero_lt_one.trans_le hk).ne', Real.rpow_one]

/-- Exact BK-space norm formula for `|A|_1`: `‖X‖ = ∑' n, |barDelta x_n|`, where
`x = A(partialSum a)` is the `A`-transform of the series represented by `X`. -/
theorem norm_absSummableBKSpace_one {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (X : AbsSummableBKSpace A hA 1) :
    ‖X‖ = ∑' n : ℕ, |barDelta (matrixTransform A (partialSum (matrixDomainToSeqLM
      (seriesToSeriesMatrix A) (IsTriangleMatrix.seriesToSeriesMatrix hA)
      (weightedLpToSeqLM 1) X))) n| := by
  have ha : IsAbsMatrixSummable A 1 (matrixDomainToSeqLM (seriesToSeriesMatrix A)
      (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM 1) X) := by
    have hmem : matrixDomainToSeqLM (seriesToSeriesMatrix A)
        (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM 1) X ∈
        Set.range (matrixDomainToSeqLM (seriesToSeriesMatrix A)
          (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM 1)) := ⟨X, rfl⟩
    rwa [range_absSummableBKSpace hA le_rfl] at hmem
  have hl1 : Summable fun n : ℕ ↦ |barDelta (matrixTransform A (partialSum (matrixDomainToSeqLM
      (seriesToSeriesMatrix A) (IsTriangleMatrix.seriesToSeriesMatrix hA)
      (weightedLpToSeqLM 1) X))) n| := by
    simpa [memL1Seq_def, Real.norm_eq_abs] using (isAbsMatrixSummable_one_iff_memL1Seq A _).1 ha
  rw [norm_absSummableBKSpace_eq hA le_rfl X, hl1.tsum_eq_zero_add]; simp

/-! ### Section 4: Necessity test-sequence evaluations and $\ell^1$ bounds -/

private lemma sum_seriesToSeriesMatrix_unitSeq_mul (B : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (k n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), seriesToSeriesMatrix B n i * (unitSeq k i * μ i) =
      if k ≤ n then seriesToSeriesMatrix B n k * μ k else 0 := by
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [unitSeq_ne hik]
    · intro hk; exact (hk (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))).elim
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [unitSeq_ne (show i ≠ k by have := Finset.mem_range.1 hi; omega)]

/-- Exact evaluation of `barDelta (B(partialSum ((e_v - e_{v+1}) * μ)))` for a lower-triangular
matrix `B`. -/
theorem IsLowerTriangularMatrix.barDelta_sub_unitSeq_mul_eq {B : ℕ → ℕ → ℝ}
    (hB : IsLowerTriangularMatrix B) (μ : ℕ → ℝ) (v n : ℕ) :
    barDelta (matrixTransform B (partialSum fun i ↦ (unitSeq v i - unitSeq (v + 1) i) * μ i)) n =
      if n < v then 0 else if n = v then B v v * μ v
      else fwdDelta (fun j ↦ seriesToSeriesMatrix B n j * μ j) v := by
  rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq hB,
    show (∑ i ∈ Finset.range (n + 1),
      seriesToSeriesMatrix B n i * ((unitSeq v i - unitSeq (v + 1) i) * μ i)) =
      (∑ i ∈ Finset.range (n + 1), seriesToSeriesMatrix B n i * (unitSeq v i * μ i)) -
      ∑ i ∈ Finset.range (n + 1), seriesToSeriesMatrix B n i * (unitSeq (v + 1) i * μ i) by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_seriesToSeriesMatrix_unitSeq_mul, sum_seriesToSeriesMatrix_unitSeq_mul]
  rcases lt_trichotomy n v with hlt | rfl | hgt
  · simp [hlt, show ¬ v ≤ n by omega, show ¬ v + 1 ≤ n by omega]
  · simp
  · simp [show ¬ n < v by omega, show n ≠ v by omega, show v ≤ n by omega, show v + 1 ≤ n by omega]

/-- Exact evaluation of `barDelta (A(partialSum (e_v - e_{v+1})))` for a lower-triangular matrix
`A`. -/
theorem IsLowerTriangularMatrix.barDelta_sub_unitSeq_eq {A : ℕ → ℕ → ℝ}
    (hA : IsLowerTriangularMatrix A) (v n : ℕ) :
    barDelta (matrixTransform A (partialSum (unitSeq v - unitSeq (v + 1)))) n =
      if n < v then 0 else if n = v then A v v else fwdDelta (seriesToSeriesMatrix A n) v := by
  have h := IsLowerTriangularMatrix.barDelta_sub_unitSeq_mul_eq hA (fun _ ↦ 1) v n
  simp only [mul_one] at h; exact h

/-- Exact evaluation of `barDelta (B(partialSum (e_{v+1} * μ)))` for a lower-triangular matrix `B`.
-/
theorem IsLowerTriangularMatrix.barDelta_unitSeq_succ_mul_eq {B : ℕ → ℕ → ℝ}
    (hB : IsLowerTriangularMatrix B) (μ : ℕ → ℝ) (v n : ℕ) :
    barDelta (matrixTransform B (partialSum fun i ↦ unitSeq (v + 1) i * μ i)) n =
      if n ≤ v then 0 else seriesToSeriesMatrix B n (v + 1) * μ (v + 1) := by
  rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq hB,
    sum_seriesToSeriesMatrix_unitSeq_mul]
  by_cases hnv : n ≤ v <;> simp [hnv, show v + 1 ≤ n ↔ ¬ n ≤ v by omega]

/-- Exact evaluation of `barDelta (A(partialSum e_{v+1}))` for a lower-triangular matrix `A`. -/
theorem IsLowerTriangularMatrix.barDelta_unitSeq_succ_eq {A : ℕ → ℕ → ℝ}
    (hA : IsLowerTriangularMatrix A) (v n : ℕ) :
    barDelta (matrixTransform A (partialSum (unitSeq (v + 1)))) n =
      if n ≤ v then 0 else seriesToSeriesMatrix A n (v + 1) := by
  have h := IsLowerTriangularMatrix.barDelta_unitSeq_succ_mul_eq hA (fun _ ↦ 1) v n
  simp only [mul_one] at h; exact h

private lemma sum_tail_abs_barDelta_sub_unitSeq_le {A : ℕ → ℕ → ℝ}
    (hA : IsPositiveNormalMatrix A) (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (v M : ℕ) :
    ∑ m ∈ Finset.range M,
      |barDelta (matrixTransform A (partialSum (unitSeq v - unitSeq (v + 1)))) (m + (v + 1))| ≤
        A v v := by
  have hterm : ∀ m,
      |barDelta (matrixTransform A (partialSum (unitSeq v - unitSeq (v + 1)))) (m + (v + 1))| =
        A (v + m) v - A (v + (m + 1)) v := fun m ↦ by
    rw [IsLowerTriangularMatrix.barDelta_sub_unitSeq_eq hA.isLowerTriangular,
      ite_eq_right (by omega), ite_eq_right (by omega),
      fwdDelta_seriesToSeriesMatrix_eq A (by omega),
      show m + (v + 1) - 1 = v + m by omega, show m + (v + 1) = v + (m + 1) by omega]
    have hle : A (v + (m + 1)) v ≤ A (v + m) v := by
      simpa [show v + (m + 1) - 1 = v + m by omega] using hA_mono (v + (m + 1)) v (by omega)
    rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun m ↦ A (v + m) v) M, add_zero]
  linarith [hA.nonneg (v + M) v]

/-- For a positive normal matrix `A` with nonincreasing columns below the diagonal
(`A n v ≤ A (n - 1) v` for `n ≥ v + 1`), the test sequence `e_v - e_{v+1}` is `|A|_1`-summable. -/
theorem isAbsMatrixSummable_sub_unitSeq {A : ℕ → ℕ → ℝ} (hA : IsPositiveNormalMatrix A)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v) (v : ℕ) :
    IsAbsMatrixSummable A 1 (unitSeq v - unitSeq (v + 1)) := by
  rw [isAbsMatrixSummable_one_iff_memL1Seq, memL1Seq_def, ← summable_nat_add_iff (v + 1)]
  simp only [Real.norm_eq_abs]
  exact summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
    (sum_tail_abs_barDelta_sub_unitSeq_le hA hA_mono v)

/-- Under `IsPositiveNormalMatrix A` and column monotonicity `A n v ≤ A (n - 1) v` (`n ≥ v + 1`),
the `|A|_1` norm of `e_v - e_{v+1}` satisfies `∑' n, |barDelta x_n| ≤ 2 * A_{v,v}`. -/
theorem tsum_abs_barDelta_sub_unitSeq_le {A : ℕ → ℕ → ℝ} (hA : IsPositiveNormalMatrix A)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v) (v : ℕ) :
    (∑' n, |barDelta (matrixTransform A (partialSum (unitSeq v - unitSeq (v + 1)))) n|) ≤
      2 * A v v := by
  have hsum_all : Summable fun n ↦
      |barDelta (matrixTransform A (partialSum (unitSeq v - unitSeq (v + 1)))) n| := by
    simpa [memL1Seq_def, Real.norm_eq_abs] using
      (isAbsMatrixSummable_one_iff_memL1Seq A _).1 (isAbsMatrixSummable_sub_unitSeq hA hA_mono v)
  rw [← hsum_all.sum_add_tsum_nat_add (v + 1)]
  have hprefix : ∑ n ∈ Finset.range (v + 1),
      |barDelta (matrixTransform A (partialSum (unitSeq v - unitSeq (v + 1)))) n| = A v v := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [zero_add, IsLowerTriangularMatrix.barDelta_sub_unitSeq_eq hA.isLowerTriangular]
      simp [abs_of_pos (hA.diag_pos v)]
    · intro n hn
      rw [IsLowerTriangularMatrix.barDelta_sub_unitSeq_eq hA.isLowerTriangular,
        ite_eq_left (Finset.mem_range.1 hn), abs_zero]
  have htail := ((summable_nat_add_iff (v + 1)).2 hsum_all).tsum_le_of_sum_range_le
    (sum_tail_abs_barDelta_sub_unitSeq_le hA hA_mono v)
  linarith

private lemma seriesToSeqMatrix_eq_one_sub_sum_range {A : ℕ → ℕ → ℝ}
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) {r j : ℕ} (hjr : j ≤ r + 1) :
    seriesToSeqMatrix A r j = 1 - ∑ i ∈ Finset.range j, A r i := by
  have hsplit : Finset.Icc 0 r = Finset.range j ∪ Finset.Icc j r := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_range]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Icc j r) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    have := Finset.mem_range.1 hi1; have := (Finset.mem_Icc.1 hi2).1; omega
  have h0 := hA_row r
  rw [seriesToSeqMatrix_def, hsplit, Finset.sum_union hdisj, ← seriesToSeqMatrix_def] at h0
  linarith

/-- When columns of `A` are nonincreasing (`A n v ≤ A (n - 1) v` for `n ≥ v + 1`) and all row sums
`Ā_{n,0}` equal `1`, every entry `Â_{n,j}` of `seriesToSeriesMatrix A` is nonnegative. -/
theorem seriesToSeriesMatrix_nonneg_of_mono_row_one {A : ℕ → ℕ → ℝ}
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) (n j : ℕ) :
    0 ≤ seriesToSeriesMatrix A n j := by
  cases n with
  | zero =>
    cases j with
    | zero => rw [seriesToSeriesMatrix_zero, hA_row 0]; exact zero_le_one
    | succ k => rw [seriesToSeriesMatrix_of_lt A (Nat.succ_pos k)]
  | succ m =>
    by_cases hlt : m + 1 < j
    · rw [seriesToSeriesMatrix_of_lt A hlt]
    · have hjm : j ≤ m + 1 := not_lt.1 hlt
      rw [seriesToSeriesMatrix_succ,
        seriesToSeqMatrix_eq_one_sub_sum_range hA_row (hjm.trans (Nat.le_succ _)),
        seriesToSeqMatrix_eq_one_sub_sum_range hA_row hjm, sub_sub_sub_cancel_left,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hle := hA_mono (m + 1) i (lt_of_lt_of_le (Finset.mem_range.1 hi) hjm)
      rw [Nat.add_sub_cancel] at hle; linarith

private lemma sum_range_abs_barDelta_unitSeq_succ_le_one {A : ℕ → ℕ → ℝ}
    (hA : IsPositiveNormalMatrix A) (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) (v N : ℕ) :
    ∑ n ∈ Finset.range N, |barDelta (matrixTransform A (partialSum (unitSeq (v + 1)))) n| ≤ 1 := by
  by_cases hNv : N ≤ v + 1
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro n hn
      rw [IsLowerTriangularMatrix.barDelta_unitSeq_succ_eq hA.isLowerTriangular,
        ite_eq_left (by have := Finset.mem_range.1 hn; omega), abs_zero]
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
    have hvM : v + 1 ≤ M := by omega
    have hsub : Finset.Icc (v + 1) M ⊆ Finset.range (M + 1) := fun n hn ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hn).2)
    rw [← Finset.sum_subset hsub fun n hnr hn ↦ by
      rw [IsLowerTriangularMatrix.barDelta_unitSeq_succ_eq hA.isLowerTriangular,
        ite_eq_left (by have := Finset.mem_range.1 hnr; simp only [Finset.mem_Icc] at hn; omega),
        abs_zero]]
    have hIcc : ∑ n ∈ Finset.Icc (v + 1) M,
        |barDelta (matrixTransform A (partialSum (unitSeq (v + 1)))) n| =
          seriesToSeqMatrix A M (v + 1) := by
      rw [← sum_seriesToSeriesMatrix_Icc A hvM]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [IsLowerTriangularMatrix.barDelta_unitSeq_succ_eq hA.isLowerTriangular,
        ite_eq_right (by have := (Finset.mem_Icc.1 hn).1; omega),
        abs_of_nonneg (seriesToSeriesMatrix_nonneg_of_mono_row_one hA_mono hA_row n (v + 1))]
    rw [hIcc, seriesToSeqMatrix_eq_one_sub_sum_range hA_row (hvM.trans (Nat.le_succ M))]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (v + 1)) ↦ hA.nonneg M i]

/-- For a positive normal matrix `A` satisfying `A n v ≤ A (n - 1) v` (`n ≥ v + 1`) and
`Ā_{n,0} = 1`, every coordinate sequence `e_{v+1}` is `|A|_1`-summable. -/
theorem isAbsMatrixSummable_unitSeq_succ {A : ℕ → ℕ → ℝ} (hA : IsPositiveNormalMatrix A)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) (v : ℕ) :
    IsAbsMatrixSummable A 1 (unitSeq (v + 1)) := by
  rw [isAbsMatrixSummable_one_iff_memL1Seq, memL1Seq_def]
  simp only [Real.norm_eq_abs]
  exact summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
    (sum_range_abs_barDelta_unitSeq_succ_le_one hA hA_mono hA_row v)

/-- Under `IsPositiveNormalMatrix A`, `A n v ≤ A (n - 1) v` (`n ≥ v + 1`), and `Ā_{n,0} = 1`,
the `|A|_1` norm of `e_{v+1}` satisfies `∑' n, |barDelta x_n| ≤ 1`. -/
theorem tsum_abs_barDelta_unitSeq_succ_le_one {A : ℕ → ℕ → ℝ} (hA : IsPositiveNormalMatrix A)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) (v : ℕ) :
    (∑' n, |barDelta (matrixTransform A (partialSum (unitSeq (v + 1)))) n|) ≤ 1 := by
  have hsum : Summable fun n ↦
      |barDelta (matrixTransform A (partialSum (unitSeq (v + 1)))) n| := by
    simpa [memL1Seq_def, Real.norm_eq_abs] using
      (isAbsMatrixSummable_one_iff_memL1Seq A _).1
        (isAbsMatrixSummable_unitSeq_succ hA hA_mono hA_row v)
  exact hsum.tsum_le_of_sum_range_le
    (sum_range_abs_barDelta_unitSeq_succ_le_one hA hA_mono hA_row v)

end Papers.arxiv_1103_0617
