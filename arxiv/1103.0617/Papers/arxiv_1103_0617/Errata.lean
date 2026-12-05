module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: H. S. Özarslan and T. Arı,
"On the absolute matrix summability factors", arXiv:1103.0617 (v1),
https://arxiv.org/abs/1103.0617. Original paper copyright (c) 2011 the author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1103_0617.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexample to Sufficiency Under Conditions (9)–(16) and Equation (19) Weight Note

This module formalizes an explicit counterexample on genuine positive normal matrices to the
sufficiency direction as stated in Section 2 of H. S. Özarslan and T. Arı, *On the absolute matrix
summability factors* (`arXiv:1103.0617v1`), together with a formalization note on the $n = 0$
weight in equation (19).

In the sufficiency argument (`arXiv:1103.0617v1`, equations (26)–(27)), the lower-triangular
auxiliary operator $d_{n,r} = n^{1 - 1/k} b_{n,n} \lambda_n / a_{n,n}$ ($0 \le r \le n - 2$) is
asserted to have uniformly bounded column $\ell^k$-sums $\sum_{n=r+2}^\infty |d_{n,r}|^k = O(1)$
solely from the pointwise bound $n^{1 - 1/k} b_{n,n} |\lambda_n| / a_{n,n} = O(1)$ provided by
condition (9). Setting $k = 1$ and $\lambda_n = 1$ (`constOneSeq`), we construct:

* a positive normal matrix `errataMatrixA` with unit row sums, nonincreasing columns below the
  diagonal, diagonal $d_n = \frac{1}{6} + \frac{1}{6 \cdot 2^n}$ ($n \ge 1$), row-decrement bound
  $|a_{n,n} - a_{n+1,n}| \le a_{n,n} a_{n+1,n+1}$, and normal series-to-series inverse bounded
  uniformly by $6$;
* the positive normal Riesz matrix `errataMatrixB` with weights $q_v = 4^v$ and cumulative weights
  $Q_n = (4^{n+1} - 1) / 3 \to \infty$, satisfying unit row sums and nonincreasing columns; and
* an $|A|_1$-summable series `errataSeries` ($a_0 = 0$, $a_v = 4 (-1)^{v-1}$ for $v \ge 1$, with
  $\bar{\Delta} A(s) = e^{(1)}$) whose factored series $a_n \lambda_n$ satisfies
  $|\bar{\Delta} B_n(s)| \ge 5 / 3$ for all $n \ge 2$ and is therefore not $|B|_1$-summable,
  even though conditions (9)–(16) all hold simultaneously.

## Main declarations

* **Counterexample matrix `A`**: `Papers.«arxiv-1103.0617».errataDiag`,
  `Papers.«arxiv-1103.0617».errataBarA`, `Papers.«arxiv-1103.0617».errataMatrixA`,
  `Papers.«arxiv-1103.0617».seriesToSeqMatrix_errataMatrixA`,
  `Papers.«arxiv-1103.0617».isPositiveNormalMatrix_errataMatrixA`,
  `Papers.«arxiv-1103.0617».errataMatrixA_col_antitone`,
  `Papers.«arxiv-1103.0617».seriesToSeqMatrix_errataMatrixA_zero`,
  `Papers.«arxiv-1103.0617».errataMatrixA_diag_sub_succ_le`,
  `Papers.«arxiv-1103.0617».errataMatrixA_diag_sub_succ_bound`,
  `Papers.«arxiv-1103.0617».seriesToSeriesMatrix_errataMatrixA_eq`,
  `Papers.«arxiv-1103.0617».triMatrixInv_seriesToSeriesMatrix_errataMatrixA_zero_zero`,
  `Papers.«arxiv-1103.0617».triMatrixInv_seriesToSeriesMatrix_errataMatrixA_zero_of_one_le`,
  `Papers.«arxiv-1103.0617».triMatrixInv_seriesToSeriesMatrix_errataMatrixA_of_one_le`, and
  `Papers.«arxiv-1103.0617».abs_triMatrixInv_seriesToSeriesMatrix_errataMatrixA_le`.
* **Counterexample matrix `B` and conditions (9)–(11), (14), (16)**:
  `Papers.«arxiv-1103.0617».errataMatrixB`,
  `Papers.«arxiv-1103.0617».isPositiveNormalMatrix_errataMatrixB`,
  `Papers.«arxiv-1103.0617».errataMatrixB_col_antitone`,
  `Papers.«arxiv-1103.0617».seriesToSeqMatrix_errataMatrixB_zero`,
  `Papers.«arxiv-1103.0617».errataMatrixB_diag_bounds`,
  `Papers.«arxiv-1103.0617».errata_cond9`,
  `Papers.«arxiv-1103.0617».errata_cond10_summable`,
  `Papers.«arxiv-1103.0617».errata_cond10_bound`,
  `Papers.«arxiv-1103.0617».errata_cond11_summable`,
  `Papers.«arxiv-1103.0617».errata_cond11_bound`, and
  `Papers.«arxiv-1103.0617».errata_cond16_bound`.
* **Witness series and sufficiency disproof**: `Papers.«arxiv-1103.0617».errataSeries`,
  `Papers.«arxiv-1103.0617».errataSeries_eq_matrixTransform`,
  `Papers.«arxiv-1103.0617».barDelta_errataMatrixA_errataSeries`,
  `Papers.«arxiv-1103.0617».isAbsMatrixSummable_errataSeries`,
  `Papers.«arxiv-1103.0617».five_div_three_le_abs_barDelta_errataSeries_B`,
  `Papers.«arxiv-1103.0617».not_isAbsMatrixSummable_errataSeries_B`,
  `Papers.«arxiv-1103.0617».exists_errata_counterexample_eqs_9_to_16`, and
  `Papers.«arxiv-1103.0617».not_absMatrixSummable_factors_of_eqs_9_to_16`.
* **Equation (19) $n = 0$ weight note**:
  `Papers.«arxiv-1103.0617».errata_eq19_zero_weight_not_definite`.

## Source correspondence

* `main.tex` (`arXiv:1103.0617v1`):
  - Section 2, main theorem statement and sufficiency step (lines 120–148, 390–425):
    `exists_errata_counterexample_eqs_9_to_16`, `not_absMatrixSummable_factors_of_eqs_9_to_16`.
  - Section 2, Necessity, eq. (19) (lines 174–177): `errata_eq19_zero_weight_not_definite`.

## Formalization Notes

* **Statement discrepancy in the sufficiency direction (`arXiv:1103.0617v1`, Section 2, lines
  137–148 and eqs. (26)–(27))**: Conditions (9)–(16) give pointwise boundedness
  $n^{1 - 1/k} b_{n,n} |\lambda_n| / a_{n,n} = O(1)$ rather than the column $\ell^k$-summability
  $\sum_{n=r+2}^\infty |n^{1 - 1/k} b_{n,n} \lambda_n / a_{n,n}|^k = O(1)$ used in equation (27).
  The theorem `not_absMatrixSummable_factors_of_eqs_9_to_16` exhibits positive normal matrices
  `errataMatrixA`, `errataMatrixB`, constant multiplier `constOneSeq`, and `errataSeries` at
  $k = 1$ satisfying all of (9)–(16) for which $|A|_1$ summability fails to imply $|B|_1$
  summability.
* **Formalization note on equation (19) (`arXiv:1103.0617v1`, Section 2, lines 174–177)**:
  Starting $\sum_{n=0}^\infty n^{k-1} |\bar{\Delta} y_n|^k$ at $n = 0$ multiplies $|\bar{\Delta}
  y_0|^k$ by $0^{k-1} = 0$ when $k > 1$ (`errata_eq19_zero_weight_not_definite`), motivating the
  positive weight `absSummableWeight k 0 = 1` in `Papers.«arxiv-1103.0617».Defs`.
-/

public section

open Filter Topology SequenceSpace
open scoped BigOperators

namespace Papers.arxiv_1103_0617

/-! ### Section 1: Matrix `A`, its series-to-sequence / series-to-series transforms, and `Â'` -/

/-- Strictly decreasing positive sequence `d_m = 1/6 + 1/(6 · 2^m)` used for the diagonal and
subdiagonal profile of `errataBarA`. -/
noncomputable def errataDiag (m : ℕ) : ℝ := 1 / 6 + 1 / (6 * (2 : ℝ) ^ m)

theorem errataDiag_def (m : ℕ) : errataDiag m = 1 / 6 + 1 / (6 * (2 : ℝ) ^ m) := (rfl)

private lemma errataDiag_zero : errataDiag 0 = 1 / 3 := by norm_num [errataDiag_def]

private lemma errataDiag_one : errataDiag 1 = 1 / 4 := by norm_num [errataDiag_def]

private lemma errataDiag_two : errataDiag 2 = 5 / 24 := by norm_num [errataDiag_def]

private lemma one_div_six_lt_errataDiag (m : ℕ) : 1 / 6 < errataDiag m := by
  rw [errataDiag_def]
  have hpos : (0 : ℝ) < 1 / (6 * (2 : ℝ) ^ m) := by positivity
  linarith

private lemma errataDiag_pos (m : ℕ) : 0 < errataDiag m :=
  (by norm_num : (0 : ℝ) < 1 / 6).trans (one_div_six_lt_errataDiag m)

private lemma errataDiag_le_one_div_three (m : ℕ) : errataDiag m ≤ 1 / 3 := by
  rw [errataDiag_def]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hdiv : 1 / (6 * (2 : ℝ) ^ m) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma errataDiag_succ_lt (m : ℕ) : errataDiag (m + 1) < errataDiag m := by
  rw [errataDiag_def, errataDiag_def, pow_succ]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv : 1 / (6 * ((2 : ℝ) ^ m * 2)) < 1 / (6 * (2 : ℝ) ^ m) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- Lower-triangular series-to-sequence profile `Ā` for `errataMatrixA`, equal to `1` on column `0`,
`errataDiag v` on the diagonal `v = n ≥ 1`, and `errataDiag v + errataDiag (v + 1)` for
`1 ≤ v < n`. -/
noncomputable def errataBarA (n v : ℕ) : ℝ :=
  if n < v then 0
  else if v = 0 then 1
  else if v = n then errataDiag v
  else errataDiag v + errataDiag (v + 1)

theorem errataBarA_def (n v : ℕ) :
    errataBarA n v =
      if n < v then 0
      else if v = 0 then 1
      else if v = n then errataDiag v
      else errataDiag v + errataDiag (v + 1) := (rfl)

/-- Positive normal counterexample matrix `A`, defined on and below the diagonal by the column
differences `errataBarA n v - errataBarA n (v + 1)`. -/
noncomputable def errataMatrixA (n v : ℕ) : ℝ :=
  if v ≤ n then errataBarA n v - errataBarA n (v + 1) else 0

theorem errataMatrixA_def (n v : ℕ) :
    errataMatrixA n v = if v ≤ n then errataBarA n v - errataBarA n (v + 1) else 0 := (rfl)

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {v n : ℕ} (h : v ≤ n) :
    ∑ i ∈ Finset.Icc v n, (f i - f (i + 1)) = f v - f (n + 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ m hvm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hvm), ih]
    ring

/-- The series-to-sequence matrix associated with `errataMatrixA` is `errataBarA`. -/
@[simp]
theorem seriesToSeqMatrix_errataMatrixA : seriesToSeqMatrix errataMatrixA = errataBarA := by
  ext n v
  rw [seriesToSeqMatrix_def]
  by_cases hlt : n < v
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, errataBarA_def, ite_eq_left hlt]
  · have hvn : v ≤ n := not_lt.1 hlt
    have hcongr : ∑ i ∈ Finset.Icc v n, errataMatrixA n i =
        ∑ i ∈ Finset.Icc v n, (errataBarA n i - errataBarA n (i + 1)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [errataMatrixA_def, ite_eq_left (Finset.mem_Icc.1 hi).2]
    rw [hcongr, sum_Icc_sub_succ _ hvn, errataBarA_def n (n + 1), ite_eq_left (Nat.lt_succ_self n),
      sub_zero]

private lemma errataMatrixA_zero_col_eq (n : ℕ) :
    errataMatrixA n 0 = if n = 0 then 1 else if n = 1 then 3 / 4 else 13 / 24 := by
  rw [errataMatrixA_def, ite_eq_left (Nat.zero_le n), errataBarA_def n 0, errataBarA_def n 1]
  rcases n with _ | _ | m
  · simp
  · simp [errataDiag_one]; norm_num
  · simp [errataDiag_one, errataDiag_two]; norm_num

private lemma errataMatrixA_pos_col_eq {n v : ℕ} (hv : 1 ≤ v) (hvn : v ≤ n) :
    errataMatrixA n v =
      if v = n then errataDiag v
      else if v + 1 = n then errataDiag v
      else errataDiag v - errataDiag (v + 2) := by
  have hv0 : v ≠ 0 := by omega
  have hv10 : v + 1 ≠ 0 := by omega
  rw [errataMatrixA_def, ite_eq_left hvn, errataBarA_def n v, errataBarA_def n (v + 1),
    ite_eq_right (by omega), ite_eq_right hv0]
  rcases eq_or_lt_of_le hvn with rfl | hlt
  · simp
  · rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne, ite_eq_right (by omega), ite_eq_right hv10]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt2
    · simp
    · rw [ite_eq_right hlt2.ne, ite_eq_right hlt2.ne, show v + 1 + 1 = v + 2 from rfl]
      ring

private lemma errataMatrixA_diag_eq (n : ℕ) :
    errataMatrixA n n = if n = 0 then 1 else errataDiag n := by
  rw [← seriesToSeqMatrix_diag errataMatrixA n, seriesToSeqMatrix_errataMatrixA, errataBarA_def]
  cases n <;> simp

private lemma one_div_six_le_errataMatrixA_diag (n : ℕ) : 1 / 6 ≤ errataMatrixA n n := by
  rw [errataMatrixA_diag_eq]
  split_ifs
  · norm_num
  · exact (one_div_six_lt_errataDiag n).le

/-- `errataMatrixA` is a positive normal matrix: lower-triangular with strictly positive entries
on and below the main diagonal. -/
theorem isPositiveNormalMatrix_errataMatrixA : IsPositiveNormalMatrix errataMatrixA := by
  rw [isPositiveNormalMatrix_def]
  refine ⟨(isLowerTriangularMatrix_def _).2 fun n v h ↦ by
    rw [errataMatrixA_def, ite_eq_right (not_le.2 h)], fun n v hvn ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [errataMatrixA_zero_col_eq]
    split_ifs <;> norm_num
  · rw [errataMatrixA_pos_col_eq (Nat.one_le_iff_ne_zero.2 hv0) hvn]
    split_ifs
    · exact errataDiag_pos v
    · exact errataDiag_pos v
    · linarith [errataDiag_succ_lt (v + 1), errataDiag_succ_lt v]

/-- Below the main diagonal, every column of `errataMatrixA` is nonincreasing. -/
theorem errataMatrixA_col_antitone (n v : ℕ) (h : v + 1 ≤ n) :
    errataMatrixA n v ≤ errataMatrixA (n - 1) v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [errataMatrixA_zero_col_eq n, errataMatrixA_zero_col_eq (n - 1)]
    rcases n with _ | _ | _ | m
    · omega
    · norm_num
    · norm_num
    · simp
  · have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.2 hv0
    rw [errataMatrixA_pos_col_eq hv1 (by omega), errataMatrixA_pos_col_eq hv1 (by omega)]
    by_cases h1 : v + 1 = n
    · subst h1; simp
    · by_cases h2 : v + 2 = n
      · subst h2
        simp only [show v ≠ v + 2 by omega, show v + 1 ≠ v + 2 by omega,
          show v + 2 - 1 = v + 1 by omega, show v ≠ v + 1 by omega, ↓reduceIte]
        linarith [errataDiag_pos (v + 2)]
      · simp [show v ≠ n by omega, h1, show v ≠ n - 1 by omega,
          show v + 1 ≠ n - 1 by omega]

/-- Every row of `errataMatrixA` has unit sum `Ā_{n,0} = 1`. -/
theorem seriesToSeqMatrix_errataMatrixA_zero (n : ℕ) :
    seriesToSeqMatrix errataMatrixA n 0 = 1 := by
  rw [seriesToSeqMatrix_errataMatrixA, errataBarA_def]
  simp

/-- Nonnegativity of the diagonal-subdiagonal difference `A_{n,n} - A_{n+1,n}` for `errataMatrixA`.
-/
theorem errataMatrixA_diag_sub_succ_nonneg (n : ℕ) :
    0 ≤ errataMatrixA n n - errataMatrixA (n + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [errataMatrixA_zero_col_eq 0, errataMatrixA_zero_col_eq 1]; norm_num
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    rw [errataMatrixA_diag_eq n, ite_eq_right hn0, errataMatrixA_pos_col_eq hn1 (Nat.le_succ n),
      ite_eq_right (by omega), ite_eq_left rfl, sub_self]

/-- Without absolute values, `A_{n,n} - A_{n+1,n} ≤ 1 * (A_{n,n} * A_{n+1,n+1})` for all `n`. -/
theorem errataMatrixA_diag_sub_succ_le (n : ℕ) :
    errataMatrixA n n - errataMatrixA (n + 1) n ≤
      1 * (errataMatrixA n n * errataMatrixA (n + 1) (n + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [errataMatrixA_zero_col_eq 0, errataMatrixA_zero_col_eq 1, errataMatrixA_diag_eq 1,
      ite_eq_right one_ne_zero, errataDiag_one]
    norm_num
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    rw [errataMatrixA_diag_eq n, ite_eq_right hn0, errataMatrixA_pos_col_eq hn1 (Nat.le_succ n),
      ite_eq_right (by omega), ite_eq_left rfl, sub_self, one_mul]
    exact mul_nonneg (errataDiag_pos n).le
      (isPositiveNormalMatrix_errataMatrixA.nonneg (n + 1) (n + 1))

/-- Absolute diagonal-subdiagonal bound `|A_{n,n} - A_{n+1,n}| ≤ 1 * (A_{n,n} * A_{n+1,n+1})`. -/
theorem errataMatrixA_diag_sub_succ_bound (n : ℕ) :
    |errataMatrixA n n - errataMatrixA (n + 1) n| ≤
      1 * (errataMatrixA n n * errataMatrixA (n + 1) (n + 1)) := by
  rw [abs_of_nonneg (errataMatrixA_diag_sub_succ_nonneg n)]
  exact errataMatrixA_diag_sub_succ_le n

/-- Closed-form entries of the series-to-series matrix `Â = seriesToSeriesMatrix errataMatrixA`:
bidiagonal with entries `errataDiag n` in columns `n - 1` and `n` for `n ≥ 2`. -/
theorem seriesToSeriesMatrix_errataMatrixA_eq (n v : ℕ) :
    seriesToSeriesMatrix errataMatrixA n v =
      if n = 0 then (if v = 0 then 1 else 0)
      else if n = 1 then (if v = 1 then errataDiag 1 else 0)
      else if v = n - 1 ∨ v = n then errataDiag n
      else 0 := by
  rcases n with _ | _ | m
  · rw [seriesToSeriesMatrix_zero, seriesToSeqMatrix_errataMatrixA, errataBarA_def]
    rcases v with _ | k <;> simp
  · rw [seriesToSeriesMatrix_succ, seriesToSeqMatrix_errataMatrixA, errataBarA_def, errataBarA_def]
    rcases v with _ | _ | k <;> simp
  · rw [seriesToSeriesMatrix_succ, seriesToSeqMatrix_errataMatrixA, errataBarA_def, errataBarA_def]
    simp only [Nat.succ_ne_zero, show m + 2 ≠ 1 by omega, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · rcases lt_trichotomy v (m + 1) with hlt | rfl | hgt
      · simp [show ¬ m + 2 < v by omega, show ¬ m + 1 < v by omega, hv0,
          show v ≠ m + 2 by omega, show v ≠ m + 1 by omega]
      · simp
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
        · simp
        · simp [show m + 2 < v by omega, show m + 1 < v by omega,
            show v ≠ m + 1 by omega, show v ≠ m + 2 by omega]

private noncomputable def errataHatInv (v r : ℕ) : ℝ :=
  if v < r then 0
  else if r = 0 then (if v = 0 then 1 else 0)
  else (-1 : ℝ) ^ (v - r) / errataDiag r

private lemma isLowerTriangularMatrix_errataHatInv : IsLowerTriangularMatrix errataHatInv :=
  (isLowerTriangularMatrix_def _).2 fun v r h ↦ by simp [errataHatInv, h]

private lemma triMatrixMul_errataHatInv :
    triMatrixMul (seriesToSeriesMatrix errataMatrixA) errataHatInv = idMatrix := by
  ext n r
  rw [triMatrixMul_apply, idMatrix_apply]
  rcases n with _ | _ | m
  · rw [Finset.sum_range_one, seriesToSeriesMatrix_errataMatrixA_eq]
    rcases r with _ | r <;> simp [errataHatInv]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, seriesToSeriesMatrix_errataMatrixA_eq,
      seriesToSeriesMatrix_errataMatrixA_eq]
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    rcases lt_trichotomy r 1 with hr0 | rfl | hrgt
    · obtain rfl : r = 0 := by omega
      simp [errataHatInv]
    · simp [errataHatInv, mul_inv_cancel₀ (errataDiag_pos 1).ne']
    · simp [errataHatInv, hrgt, show (1 : ℕ) ≠ r by omega]
  · have hsum : ∑ j ∈ Finset.range (m + 3),
        seriesToSeriesMatrix errataMatrixA (m + 2) j * errataHatInv j r =
        errataDiag (m + 2) * (errataHatInv (m + 1) r + errataHatInv (m + 2) r) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
      · rw [zero_add, seriesToSeriesMatrix_errataMatrixA_eq (m + 2) (m + 1),
          seriesToSeriesMatrix_errataMatrixA_eq (m + 2) (m + 2)]
        simp [show m + 2 ≠ 1 by omega, mul_add]
      · intro j hj
        have hjm : j < m + 1 := Finset.mem_range.1 hj
        rw [seriesToSeriesMatrix_errataMatrixA_eq]
        simp [show m + 2 ≠ 1 by omega, show j ≠ m + 1 by omega, show j ≠ m + 2 by omega]
    rw [hsum]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [errataHatInv]
    · rcases lt_trichotomy (m + 2) r with hlt | rfl | hgt
      · simp [errataHatInv, hlt, show m + 1 < r by omega, hlt.ne]
      · simp [errataHatInv, mul_inv_cancel₀ (errataDiag_pos (m + 2)).ne']
      · have hexp : m + 2 - r = (m + 1 - r) + 1 := by omega
        dsimp only [errataHatInv]
        rw [ite_eq_right hgt.ne', ite_eq_right (show ¬ m + 1 < r by omega),
          ite_eq_right (show ¬ m + 2 < r by omega), ite_eq_right hr0, ite_eq_right hr0,
          hexp, pow_succ]
        ring

private lemma triMatrixInv_seriesToSeriesMatrix_errataMatrixA_eq_aux :
    triMatrixInv (seriesToSeriesMatrix errataMatrixA) = errataHatInv := by
  symm
  have hT := IsTriangleMatrix.seriesToSeriesMatrix
    isPositiveNormalMatrix_errataMatrixA.isTriangleMatrix
  refine hT.eq_triMatrixInv_of_matrixTransform_right fun x ↦ ?_
  rw [(isLowerTriangularMatrix_seriesToSeriesMatrix errataMatrixA).matrixTransform_comp
    isLowerTriangularMatrix_errataHatInv, triMatrixMul_errataHatInv, matrixTransform_idMatrix]

/-- Top-left entry `(0, 0)` of the normal inverse `Â'` for `errataMatrixA` equals `1`. -/
theorem triMatrixInv_seriesToSeriesMatrix_errataMatrixA_zero_zero :
    triMatrixInv (seriesToSeriesMatrix errataMatrixA) 0 0 = 1 := by
  rw [triMatrixInv_seriesToSeriesMatrix_errataMatrixA_eq_aux]
  simp [errataHatInv]

/-- Column `0` of the normal inverse `Â'` for `errataMatrixA` vanishes at every row `v ≥ 1`. -/
theorem triMatrixInv_seriesToSeriesMatrix_errataMatrixA_zero_of_one_le {v : ℕ} (hv : 1 ≤ v) :
    triMatrixInv (seriesToSeriesMatrix errataMatrixA) v 0 = 0 := by
  rw [triMatrixInv_seriesToSeriesMatrix_errataMatrixA_eq_aux]
  simp [errataHatInv, show v ≠ 0 by omega]

/-- Exact formula for `Â'_{v,r}` of `errataMatrixA` in columns `r ≥ 1` on and below the diagonal:
`Â'_{v,r} = (-1)^{v - r} / errataDiag r`. -/
theorem triMatrixInv_seriesToSeriesMatrix_errataMatrixA_of_one_le {v r : ℕ}
    (hr : 1 ≤ r) (hrv : r ≤ v) :
    triMatrixInv (seriesToSeriesMatrix errataMatrixA) v r =
      (-1 : ℝ) ^ (v - r) / errataDiag r := by
  rw [triMatrixInv_seriesToSeriesMatrix_errataMatrixA_eq_aux]
  simp [errataHatInv, not_lt.2 hrv, show r ≠ 0 by omega]

/-- Uniform entrywise bound `|Â'_{v,r}| ≤ 6` for the normal inverse associated with `errataMatrixA`.
-/
theorem abs_triMatrixInv_seriesToSeriesMatrix_errataMatrixA_le (v r : ℕ) :
    |triMatrixInv (seriesToSeriesMatrix errataMatrixA) v r| ≤ 6 := by
  rw [triMatrixInv_seriesToSeriesMatrix_errataMatrixA_eq_aux]
  dsimp only [errataHatInv]
  split_ifs with hlt hr0 hv0
  · norm_num
  · norm_num
  · norm_num
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (errataDiag_pos r)]
    have hgt := one_div_six_lt_errataDiag r
    have hle : 1 / errataDiag r ≤ 1 / (1 / 6 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hgt.le
    linarith [show (1 / (1 / 6 : ℝ)) = 6 by norm_num]

/-! ### Section 2: Matrix `B` and verification of hypotheses (9)–(11), (14), and (16) -/

/-- Positive normal Riesz matrix `B` with positive geometric weights `q_v = 4^v` and diverging
partial sums `Q_n = (4^{n+1} - 1) / 3`. -/
noncomputable def errataMatrixB (n v : ℕ) : ℝ :=
  if v ≤ n then 3 * (4 : ℝ) ^ v / ((4 : ℝ) ^ (n + 1) - 1) else 0

theorem errataMatrixB_def (n v : ℕ) :
    errataMatrixB n v = if v ≤ n then 3 * (4 : ℝ) ^ v / ((4 : ℝ) ^ (n + 1) - 1) else 0 := (rfl)

private lemma four_pow_sub_one_pos {m : ℕ} (hm : 1 ≤ m) : 0 < (4 : ℝ) ^ m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

private lemma three_mul_sum_four_pow_range (m : ℕ) :
    3 * (∑ i ∈ Finset.range m, (4 : ℝ) ^ i) = (4 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- `errataMatrixB` is a positive normal matrix. -/
theorem isPositiveNormalMatrix_errataMatrixB : IsPositiveNormalMatrix errataMatrixB := by
  rw [isPositiveNormalMatrix_def]
  refine ⟨(isLowerTriangularMatrix_def _).2 fun n v h ↦ by
    rw [errataMatrixB_def, ite_eq_right (not_le.2 h)], fun n v hvn ↦ ?_⟩
  rw [errataMatrixB_def, ite_eq_left hvn]
  exact div_pos (by positivity) (four_pow_sub_one_pos (Nat.succ_pos n))

/-- Columns of `errataMatrixB` are nonincreasing below the main diagonal. -/
theorem errataMatrixB_col_antitone (n v : ℕ) (h : v + 1 ≤ n) :
    errataMatrixB n v ≤ errataMatrixB (n - 1) v := by
  rw [errataMatrixB_def, errataMatrixB_def, ite_eq_left (by omega), ite_eq_left (by omega),
    show n - 1 + 1 = n by omega]
  have hden_pos : 0 < (4 : ℝ) ^ n - 1 := four_pow_sub_one_pos (by omega)
  have hden_le : (4 : ℝ) ^ n - 1 ≤ (4 : ℝ) ^ (n + 1) - 1 := by
    rw [pow_succ]
    have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    linarith
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

private lemma seriesToSeqMatrix_errataMatrixB_of_le {n v : ℕ} (h : v ≤ n) :
    seriesToSeqMatrix errataMatrixB n v =
      ((4 : ℝ) ^ (n + 1) - (4 : ℝ) ^ v) / ((4 : ℝ) ^ (n + 1) - 1) := by
  rw [seriesToSeqMatrix_def]
  have hcongr : ∑ i ∈ Finset.Icc v n, errataMatrixB n i =
      (3 * ∑ i ∈ Finset.Icc v n, (4 : ℝ) ^ i) / ((4 : ℝ) ^ (n + 1) - 1) := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [errataMatrixB_def, ite_eq_left (Finset.mem_Icc.1 hi).2]
  have hsplit : Finset.range v ∪ Finset.Icc v n = Finset.range (n + 1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range v) (Finset.Icc v n) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have := Finset.mem_range.1 hi1
    have := (Finset.mem_Icc.1 hi2).1
    omega
  have hsum_all := three_mul_sum_four_pow_range (n + 1)
  have hsum_pre := three_mul_sum_four_pow_range v
  rw [← hsplit, Finset.sum_union hdisj, mul_add, hsum_pre] at hsum_all
  rw [hcongr, show 3 * (∑ i ∈ Finset.Icc v n, (4 : ℝ) ^ i) =
    (4 : ℝ) ^ (n + 1) - (4 : ℝ) ^ v by linarith]

/-- Every row of `errataMatrixB` has unit sum `B̄_{n,0} = 1`. -/
theorem seriesToSeqMatrix_errataMatrixB_zero (n : ℕ) :
    seriesToSeqMatrix errataMatrixB n 0 = 1 := by
  rw [seriesToSeqMatrix_errataMatrixB_of_le (Nat.zero_le n), pow_zero,
    div_self (four_pow_sub_one_pos (Nat.succ_pos n)).ne']

private lemma seriesToSeriesMatrix_errataMatrixB_of_one_le {n v : ℕ}
    (hn : 1 ≤ n) (hvn : v ≤ n) :
    seriesToSeriesMatrix errataMatrixB n v =
      errataMatrixB n n * (((4 : ℝ) ^ v - 1) / ((4 : ℝ) ^ n - 1)) := by
  have hden_n : (4 : ℝ) ^ n - 1 ≠ 0 := (four_pow_sub_one_pos hn).ne'
  rcases eq_or_lt_of_le hvn with rfl | hlt
  · rw [seriesToSeriesMatrix_diag, div_self hden_n, mul_one]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hvm : v ≤ m := by omega
    have hden_m1 : (4 : ℝ) ^ (m + 1) - 1 ≠ 0 := (four_pow_sub_one_pos (Nat.succ_pos m)).ne'
    have hden_m2 : (4 : ℝ) ^ (m + 2) - 1 ≠ 0 := (four_pow_sub_one_pos (Nat.succ_pos (m + 1))).ne'
    rw [seriesToSeriesMatrix_succ, seriesToSeqMatrix_errataMatrixB_of_le (Nat.le_succ_of_le hvm),
      seriesToSeqMatrix_errataMatrixB_of_le hvm, errataMatrixB_def (m + 1) (m + 1),
      ite_eq_left le_rfl]
    field_simp [hden_m1, hden_m2]
    rw [show m + 1 + 1 = m + 2 from rfl, pow_succ (4 : ℝ) (m + 1)]
    ring

/-- The diagonal entries of `errataMatrixB` satisfy `3 / 4 ≤ B_{n,n} ≤ 1` for every `n`. -/
theorem errataMatrixB_diag_bounds (n : ℕ) :
    3 / 4 ≤ errataMatrixB n n ∧ errataMatrixB n n ≤ 1 := by
  rw [errataMatrixB_def, ite_eq_left le_rfl]
  have hden : 0 < (4 : ℝ) ^ (n + 1) - 1 := four_pow_sub_one_pos (Nat.succ_pos n)
  have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  refine ⟨(le_div_iff₀ hden).2 ?_, (div_le_one hden).2 ?_⟩ <;>
    { rw [pow_succ]; linarith }

/-- Pointwise diagonal ratio bound `|constOneSeq n| ≤ 6 * (n^{1/1 - 1} * (A_{n,n} / B_{n,n}))`
for `errataMatrixA` and `errataMatrixB`. -/
theorem errata_cond9 (n : ℕ) :
    |(constOneSeq : ℕ → ℝ) n| ≤
      6 * ((n : ℝ) ^ ((1 : ℝ) / 1 - 1) * (errataMatrixA n n / errataMatrixB n n)) := by
  rw [constOneSeq_apply, abs_one, div_one, sub_self, Real.rpow_zero, one_mul]
  have hBpos : 0 < errataMatrixB n n := isPositiveNormalMatrix_errataMatrixB.diag_pos n
  have hBle : errataMatrixB n n ≤ 1 := (errataMatrixB_diag_bounds n).2
  have hAge : 1 / 6 ≤ errataMatrixA n n := one_div_six_le_errataMatrixA_diag n
  rw [mul_div_assoc', le_div_iff₀ hBpos]
  linarith

private lemma barDelta_sub_unitSeq_errataMatrixB_shift_eq (v m : ℕ) :
    ((v + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix errataMatrixB (v + 1 + m) j *
          (constOneSeq : ℕ → ℝ) j) v| ^ (1 : ℝ) =
      |barDelta (matrixTransform errataMatrixB (partialSum (unitSeq v - unitSeq (v + 1))))
        (m + (v + 1))| := by
  have hfn : (fun j ↦ seriesToSeriesMatrix errataMatrixB (v + 1 + m) j *
      (constOneSeq : ℕ → ℝ) j) = seriesToSeriesMatrix errataMatrixB (m + (v + 1)) := by
    ext j; rw [constOneSeq_apply, mul_one, Nat.add_comm (v + 1) m]
  rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, hfn,
    IsLowerTriangularMatrix.barDelta_sub_unitSeq_eq
      isPositiveNormalMatrix_errataMatrixB.isLowerTriangular,
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Columnwise summability of the forward-difference series for `seriesToSeriesMatrix errataMatrixB`
at `k = 1` and `μ = constOneSeq`. -/
theorem errata_cond10_summable (v : ℕ) :
    Summable fun m : ℕ ↦
      ((v + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix errataMatrixB (v + 1 + m) j *
          (constOneSeq : ℕ → ℝ) j) v| ^ (1 : ℝ) := by
  have hsum : Summable fun n ↦
      |barDelta (matrixTransform errataMatrixB (partialSum (unitSeq v - unitSeq (v + 1)))) n| := by
    simpa [memL1Seq_def, Real.norm_eq_abs] using
      (isAbsMatrixSummable_one_iff_memL1Seq errataMatrixB _).1
        (isAbsMatrixSummable_sub_unitSeq isPositiveNormalMatrix_errataMatrixB
          errataMatrixB_col_antitone v)
  exact ((summable_nat_add_iff (v + 1)).2 hsum).congr fun m ↦
    (barDelta_sub_unitSeq_errataMatrixB_shift_eq v m).symm

/-- Uniform column bound `≤ 6 * (errataMatrixA v v)^1` on the forward-difference series for
`seriesToSeriesMatrix errataMatrixB` at `k = 1` and `μ = constOneSeq`. -/
theorem errata_cond10_bound (v : ℕ) :
    (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
      |fwdDelta (fun j ↦ seriesToSeriesMatrix errataMatrixB (v + 1 + m) j *
        (constOneSeq : ℕ → ℝ) j) v| ^ (1 : ℝ)) ≤
      6 * (errataMatrixA v v) ^ (1 : ℝ) := by
  let f : ℕ → ℝ := fun n ↦
    |barDelta (matrixTransform errataMatrixB (partialSum (unitSeq v - unitSeq (v + 1)))) n|
  have hf_sum : Summable f := by
    simpa [f, memL1Seq_def, Real.norm_eq_abs] using
      (isAbsMatrixSummable_one_iff_memL1Seq errataMatrixB _).1
        (isAbsMatrixSummable_sub_unitSeq isPositiveNormalMatrix_errataMatrixB
          errataMatrixB_col_antitone v)
  have htotal : (∑' n, f n) ≤ 2 * errataMatrixB v v :=
    tsum_abs_barDelta_sub_unitSeq_le isPositiveNormalMatrix_errataMatrixB
      errataMatrixB_col_antitone v
  have hsplit := hf_sum.sum_add_tsum_nat_add (v + 1)
  have hpre : ∑ n ∈ Finset.range (v + 1), f n = errataMatrixB v v := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · dsimp [f]
      rw [zero_add, IsLowerTriangularMatrix.barDelta_sub_unitSeq_eq
        isPositiveNormalMatrix_errataMatrixB.isLowerTriangular]
      simp [abs_of_pos (isPositiveNormalMatrix_errataMatrixB.diag_pos v)]
    · intro n hn
      dsimp [f]
      rw [IsLowerTriangularMatrix.barDelta_sub_unitSeq_eq
        isPositiveNormalMatrix_errataMatrixB.isLowerTriangular,
        ite_eq_left (Finset.mem_range.1 hn), abs_zero]
  have htail : (∑' m, f (m + (v + 1))) ≤ errataMatrixB v v := by linarith
  have hcongr : (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
      |fwdDelta (fun j ↦ seriesToSeriesMatrix errataMatrixB (v + 1 + m) j *
        (constOneSeq : ℕ → ℝ) j) v| ^ (1 : ℝ)) = ∑' m, f (m + (v + 1)) :=
    tsum_congr (barDelta_sub_unitSeq_errataMatrixB_shift_eq v)
  rw [hcongr, Real.rpow_one]
  linarith [(errataMatrixB_diag_bounds v).2, one_div_six_le_errataMatrixA_diag v]

private lemma barDelta_unitSeq_succ_errataMatrixB_shift_eq (v m : ℕ) :
    ((v + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
        |seriesToSeriesMatrix errataMatrixB (v + 1 + m) (v + 1) *
          (constOneSeq : ℕ → ℝ) (v + 1)| ^ (1 : ℝ) =
      |barDelta (matrixTransform errataMatrixB (partialSum (unitSeq (v + 1)))) (m + (v + 1))| := by
  rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, constOneSeq_apply, mul_one,
    Nat.add_comm (v + 1) m,
    IsLowerTriangularMatrix.barDelta_unitSeq_succ_eq
      isPositiveNormalMatrix_errataMatrixB.isLowerTriangular,
    ite_eq_right (by omega)]

/-- Columnwise summability of `seriesToSeriesMatrix errataMatrixB` in column `v + 1` at `k = 1`
and `μ = constOneSeq`. -/
theorem errata_cond11_summable (v : ℕ) :
    Summable fun m : ℕ ↦
      ((v + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
        |seriesToSeriesMatrix errataMatrixB (v + 1 + m) (v + 1) *
          (constOneSeq : ℕ → ℝ) (v + 1)| ^ (1 : ℝ) := by
  have hsum : Summable fun n ↦
      |barDelta (matrixTransform errataMatrixB (partialSum (unitSeq (v + 1)))) n| := by
    simpa [memL1Seq_def, Real.norm_eq_abs] using
      (isAbsMatrixSummable_one_iff_memL1Seq errataMatrixB _).1
        (isAbsMatrixSummable_unitSeq_succ isPositiveNormalMatrix_errataMatrixB
          errataMatrixB_col_antitone seriesToSeqMatrix_errataMatrixB_zero v)
  exact ((summable_nat_add_iff (v + 1)).2 hsum).congr fun m ↦
    (barDelta_unitSeq_succ_errataMatrixB_shift_eq v m).symm

/-- Uniform unit bound on the `(v + 1)`-st column sum of `seriesToSeriesMatrix errataMatrixB` at
`k = 1` and `μ = constOneSeq`. -/
theorem errata_cond11_bound (v : ℕ) :
    (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
      |seriesToSeriesMatrix errataMatrixB (v + 1 + m) (v + 1) *
        (constOneSeq : ℕ → ℝ) (v + 1)| ^ (1 : ℝ)) ≤ 1 := by
  let g : ℕ → ℝ := fun n ↦
    |barDelta (matrixTransform errataMatrixB (partialSum (unitSeq (v + 1)))) n|
  have hg_sum : Summable g := by
    simpa [g, memL1Seq_def, Real.norm_eq_abs] using
      (isAbsMatrixSummable_one_iff_memL1Seq errataMatrixB _).1
        (isAbsMatrixSummable_unitSeq_succ isPositiveNormalMatrix_errataMatrixB
          errataMatrixB_col_antitone seriesToSeqMatrix_errataMatrixB_zero v)
  have htotal : (∑' n, g n) ≤ 1 :=
    tsum_abs_barDelta_unitSeq_succ_le_one isPositiveNormalMatrix_errataMatrixB
      errataMatrixB_col_antitone seriesToSeqMatrix_errataMatrixB_zero v
  have hsplit := hg_sum.sum_add_tsum_nat_add (v + 1)
  have hpre_nonneg : 0 ≤ ∑ n ∈ Finset.range (v + 1), g n :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcongr : (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
      |seriesToSeriesMatrix errataMatrixB (v + 1 + m) (v + 1) *
        (constOneSeq : ℕ → ℝ) (v + 1)| ^ (1 : ℝ)) = ∑' m, g (m + (v + 1)) :=
    tsum_congr (barDelta_unitSeq_succ_errataMatrixB_shift_eq v)
  rw [hcongr]
  linarith

private lemma seriesToSeriesMatrix_errataMatrixB_le_pow_div {n v : ℕ}
    (hn : 1 ≤ n) (hvn : v ≤ n) :
    seriesToSeriesMatrix errataMatrixB n v ≤
      errataMatrixB n n * ((4 : ℝ) ^ v / (4 : ℝ) ^ n) := by
  rw [seriesToSeriesMatrix_errataMatrixB_of_one_le hn hvn]
  have hBnn : 0 ≤ errataMatrixB n n := isPositiveNormalMatrix_errataMatrixB.nonneg n n
  refine mul_le_mul_of_nonneg_left ?_ hBnn
  rw [div_le_div_iff₀ (four_pow_sub_one_pos hn) (by positivity)]
  have hpow_le : (4 : ℝ) ^ v ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hvn
  linarith

/-- Strictly below-subdiagonal convolution bound `≤ 4 * ((B_{n,n} / A_{n,n}) * |constOneSeq n|)`
over `v ∈ [r + 2, n]` for `errataMatrixA` and `errataMatrixB`. -/
theorem errata_cond16_bound (n r : ℕ) (h : r + 2 ≤ n) :
    (∑ v ∈ Finset.Icc (r + 2) n,
      |seriesToSeriesMatrix errataMatrixB n v| *
        |triMatrixInv (seriesToSeriesMatrix errataMatrixA) v r * (constOneSeq : ℕ → ℝ) v|) ≤
      4 * ((errataMatrixB n n / errataMatrixA n n) * |(constOneSeq : ℕ → ℝ) n|) := by
  have hn1 : 1 ≤ n := by omega
  have hBpos : 0 < errataMatrixB n n := isPositiveNormalMatrix_errataMatrixB.diag_pos n
  have hApos : 0 < errataMatrixA n n := isPositiveNormalMatrix_errataMatrixA.diag_pos n
  have hAle : errataMatrixA n n ≤ 1 / 3 := by
    rw [errataMatrixA_diag_eq, ite_eq_right (by omega)]
    exact errataDiag_le_one_div_three n
  have hterm : ∀ v ∈ Finset.Icc (r + 2) n,
      |seriesToSeriesMatrix errataMatrixB n v| *
          |triMatrixInv (seriesToSeriesMatrix errataMatrixA) v r * (constOneSeq : ℕ → ℝ) v| ≤
        6 * errataMatrixB n n * ((4 : ℝ) ^ v / (4 : ℝ) ^ n) := fun v hv ↦ by
    have hvn : v ≤ n := (Finset.mem_Icc.1 hv).2
    have hb_nonneg : 0 ≤ seriesToSeriesMatrix errataMatrixB n v :=
      seriesToSeriesMatrix_nonneg_of_mono_row_one errataMatrixB_col_antitone
        seriesToSeqMatrix_errataMatrixB_zero n v
    rw [abs_of_nonneg hb_nonneg, constOneSeq_apply, mul_one]
    calc seriesToSeriesMatrix errataMatrixB n v *
            |triMatrixInv (seriesToSeriesMatrix errataMatrixA) v r|
        ≤ (errataMatrixB n n * ((4 : ℝ) ^ v / (4 : ℝ) ^ n)) * 6 :=
          mul_le_mul (seriesToSeriesMatrix_errataMatrixB_le_pow_div hn1 hvn)
            (abs_triMatrixInv_seriesToSeriesMatrix_errataMatrixA_le v r)
            (abs_nonneg _) (by positivity)
      _ = 6 * errataMatrixB n n * ((4 : ℝ) ^ v / (4 : ℝ) ^ n) := by ring
  have hsub : Finset.Icc (r + 2) n ⊆ Finset.range (n + 1) := fun v hv ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hv).2)
  have hsum_le : (∑ v ∈ Finset.Icc (r + 2) n,
      6 * errataMatrixB n n * ((4 : ℝ) ^ v / (4 : ℝ) ^ n)) ≤ 8 * errataMatrixB n n := by
    calc ∑ v ∈ Finset.Icc (r + 2) n, 6 * errataMatrixB n n * ((4 : ℝ) ^ v / (4 : ℝ) ^ n)
        ≤ ∑ v ∈ Finset.range (n + 1), 6 * errataMatrixB n n * ((4 : ℝ) ^ v / (4 : ℝ) ^ n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (2 * errataMatrixB n n / (4 : ℝ) ^ n) *
            (3 * ∑ v ∈ Finset.range (n + 1), (4 : ℝ) ^ v) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          ring
      _ = (2 * errataMatrixB n n / (4 : ℝ) ^ n) * ((4 : ℝ) ^ (n + 1) - 1) := by
          rw [three_mul_sum_four_pow_range (n + 1)]
      _ ≤ (2 * errataMatrixB n n / (4 : ℝ) ^ n) * (4 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * errataMatrixB n n := by
          rw [pow_succ]
          have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h4n]
          ring
  have h3B : 3 * errataMatrixB n n ≤ errataMatrixB n n / errataMatrixA n n := by
    rw [le_div_iff₀ hApos]
    nlinarith
  rw [constOneSeq_apply, abs_one, mul_one]
  exact (Finset.sum_le_sum hterm).trans (hsum_le.trans (by linarith))

/-! ### Section 3: Witness series `errataSeries` and disproof of sufficiency -/

/-- Alternating series `a_0 = 0`, `a_v = 4 (-1)^{v-1}` (`v ≥ 1`), chosen so that
`Â a = e^{(1)}`. -/
def errataSeries (v : ℕ) : ℝ := if v = 0 then 0 else 4 * (-1 : ℝ) ^ (v - 1)

theorem errataSeries_def (v : ℕ) :
    errataSeries v = if v = 0 then 0 else 4 * (-1 : ℝ) ^ (v - 1) := (rfl)

/-- `errataSeries` equals column `1` of `triMatrixInv (seriesToSeriesMatrix errataMatrixA)` applied
to `unitSeq 1`. -/
theorem errataSeries_eq_matrixTransform :
    errataSeries =
      matrixTransform (triMatrixInv (seriesToSeriesMatrix errataMatrixA)) (unitSeq 1) := by
  ext v
  rw [matrixTransform_unitSeq, errataSeries_def]
  dsimp only
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [ite_eq_left rfl, triMatrixInv_of_lt _ zero_lt_one]
  · have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.2 hv0
    rw [ite_eq_right hv0, triMatrixInv_seriesToSeriesMatrix_errataMatrixA_of_one_le le_rfl hv1,
      errataDiag_one]
    ring

/-- The backward difference of the `errataMatrixA`-transform of `partialSum errataSeries` is the
single unit vector `unitSeq 1`. -/
theorem barDelta_errataMatrixA_errataSeries :
    barDelta (matrixTransform errataMatrixA (partialSum errataSeries)) = unitSeq 1 := by
  have hT := IsTriangleMatrix.seriesToSeriesMatrix
    isPositiveNormalMatrix_errataMatrixA.isTriangleMatrix
  rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum
      isPositiveNormalMatrix_errataMatrixA.isLowerTriangular,
    errataSeries_eq_matrixTransform, hT.matrixTransform_triMatrixInv_right]

/-- `errataSeries` is `|errataMatrixA|_1`-summable. -/
theorem isAbsMatrixSummable_errataSeries :
    IsAbsMatrixSummable errataMatrixA 1 errataSeries := by
  rw [isAbsMatrixSummable_one_iff_memL1Seq, barDelta_errataMatrixA_errataSeries]
  exact (memFinSeq_unitSeq 1).memL1Seq

private lemma abs_errataSeries_le_four (v : ℕ) : |errataSeries v| ≤ 4 := by
  rw [errataSeries_def]
  split_ifs
  · norm_num
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, abs_neg, abs_one, one_pow,
      mul_one]

/-- For every `n ≥ 2`, the `n`-th backward difference of the `errataMatrixB`-transform of the
factored series `errataSeries * constOneSeq` has absolute value at least `5 / 3`. -/
theorem five_div_three_le_abs_barDelta_errataSeries_B {n : ℕ} (hn : 2 ≤ n) :
    5 / 3 ≤ |barDelta (matrixTransform errataMatrixB
      (partialSum fun i ↦ errataSeries i * (constOneSeq : ℕ → ℝ) i)) n| := by
  have hn1 : 1 ≤ n := by omega
  have hB_lt := isPositiveNormalMatrix_errataMatrixB.isLowerTriangular
  have hfn : (fun i ↦ errataSeries i * (constOneSeq : ℕ → ℝ) i) = errataSeries := by
    ext i; rw [constOneSeq_apply, mul_one]
  rw [hfn, IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq hB_lt,
    Finset.sum_range_succ]
  let S : ℝ := ∑ v ∈ Finset.range n, seriesToSeriesMatrix errataMatrixB n v * errataSeries v
  let D : ℝ := seriesToSeriesMatrix errataMatrixB n n * errataSeries n
  change 5 / 3 ≤ |S + D|
  have hD_ge : 3 ≤ |D| := by
    dsimp [D]
    rw [seriesToSeriesMatrix_diag, errataSeries_def, ite_eq_right (by omega), abs_mul, abs_mul,
      abs_of_pos (isPositiveNormalMatrix_errataMatrixB.diag_pos n),
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, abs_neg, abs_one, one_pow, mul_one]
    linarith [(errataMatrixB_diag_bounds n).1]
  have hS_le : |S| ≤ 4 / 3 := by
    have hden_pos : 0 < (4 : ℝ) ^ n - 1 := four_pow_sub_one_pos hn1
    have hterm : ∀ v ∈ Finset.range n,
        |seriesToSeriesMatrix errataMatrixB n v * errataSeries v| ≤
          4 * ((4 : ℝ) ^ v / ((4 : ℝ) ^ n - 1)) := fun v hv ↦ by
      have hvn : v ≤ n := (Finset.mem_range.1 hv).le
      have hb_nonneg : 0 ≤ seriesToSeriesMatrix errataMatrixB n v :=
        seriesToSeriesMatrix_nonneg_of_mono_row_one errataMatrixB_col_antitone
          seriesToSeqMatrix_errataMatrixB_zero n v
      have hb_le : seriesToSeriesMatrix errataMatrixB n v ≤
          (4 : ℝ) ^ v / ((4 : ℝ) ^ n - 1) := by
        rw [seriesToSeriesMatrix_errataMatrixB_of_one_le hn1 hvn]
        calc errataMatrixB n n * (((4 : ℝ) ^ v - 1) / ((4 : ℝ) ^ n - 1))
            ≤ 1 * (((4 : ℝ) ^ v - 1) / ((4 : ℝ) ^ n - 1)) := by
              refine mul_le_mul_of_nonneg_right (errataMatrixB_diag_bounds n).2 ?_
              exact div_nonneg (sub_nonneg.2 (one_le_pow₀ (by norm_num))) hden_pos.le
          _ ≤ (4 : ℝ) ^ v / ((4 : ℝ) ^ n - 1) := by
              rw [one_mul]
              exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      rw [abs_mul, abs_of_nonneg hb_nonneg]
      calc seriesToSeriesMatrix errataMatrixB n v * |errataSeries v|
          ≤ ((4 : ℝ) ^ v / ((4 : ℝ) ^ n - 1)) * 4 :=
            mul_le_mul hb_le (abs_errataSeries_le_four v) (abs_nonneg _)
              (div_nonneg (by positivity) hden_pos.le)
        _ = 4 * ((4 : ℝ) ^ v / ((4 : ℝ) ^ n - 1)) := mul_comm _ _
    calc |S|
        ≤ ∑ v ∈ Finset.range n,
            |seriesToSeriesMatrix errataMatrixB n v * errataSeries v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.range n, 4 * ((4 : ℝ) ^ v / ((4 : ℝ) ^ n - 1)) :=
          Finset.sum_le_sum hterm
      _ = 4 * (∑ v ∈ Finset.range n, (4 : ℝ) ^ v) / ((4 : ℝ) ^ n - 1) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      _ = 4 / 3 := by
          have h3 := three_mul_sum_four_pow_range n
          field_simp [hden_pos.ne']
          linarith
  have htri : |D| ≤ |S + D| + |S| := by
    have h := abs_add_le (S + D) (-S)
    have hD_eq : S + D + -S = D := by ring
    rw [hD_eq, abs_neg] at h
    exact h
  linarith

/-- The factored series `fun i ↦ errataSeries i * constOneSeq i` fails `|errataMatrixB|_1`
summability. -/
theorem not_isAbsMatrixSummable_errataSeries_B :
    ¬ IsAbsMatrixSummable errataMatrixB 1
        (fun i ↦ errataSeries i * (constOneSeq : ℕ → ℝ) i) := by
  intro hsum
  have hl1 : Summable fun n : ℕ ↦
      ‖barDelta (matrixTransform errataMatrixB
        (partialSum fun i ↦ errataSeries i * (constOneSeq : ℕ → ℝ) i)) n‖ :=
    (memL1Seq_def _).1 ((isAbsMatrixSummable_one_iff_memL1Seq _ _).1 hsum)
  have htend := hl1.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (tendsto_order.1 htend).2 (5 / 3) (by norm_num) |>.exists_forall_of_atTop
  have hlt := hN (max N 2) (le_max_left N 2)
  rw [Real.norm_eq_abs] at hlt
  linarith [five_div_three_le_abs_barDelta_errataSeries_B (le_max_right N 2)]

/-- Constructive counterexample bundle exhibiting positive normal matrices `A, B`, multiplier `μ`,
exponent `k = 1 ≥ 1`, and an `|A|_1`-summable series `a` satisfying all eight standing and
sufficiency bounds simultaneously while `fun n ↦ a n * μ n` fails `|B|_k` summability. -/
theorem exists_errata_counterexample_eqs_9_to_16 :
    ∃ (A B : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (k : ℝ),
      1 ≤ k ∧
      IsPositiveNormalMatrix A ∧
      IsPositiveNormalMatrix B ∧
      (∃ C₉ > 0, ∀ n, 1 ≤ n → |μ n| ≤ C₉ * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n))) ∧
      (∃ C₁₀ > 0, ∀ v,
        (Summable fun m : ℕ ↦
          ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
        (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
          C₁₀ * (A v v) ^ k) ∧
      (∃ C₁₁ > 0, ∀ v,
        (Summable fun m : ℕ ↦
          ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
        (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C₁₁) ∧
      (∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v) ∧
      (∀ n, seriesToSeqMatrix A n 0 = 1) ∧
      (∀ n, seriesToSeqMatrix B n 0 = 1) ∧
      (∃ C₁₅ > 0, ∀ n, |A n n - A (n + 1) n| ≤ C₁₅ * (A n n * A (n + 1) (n + 1))) ∧
      (∃ C₁₆ > 0, ∀ n r, r + 2 ≤ n →
        (∑ v ∈ Finset.Icc (r + 2) n,
          |seriesToSeriesMatrix B n v| * |triMatrixInv (seriesToSeriesMatrix A) v r * μ v|) ≤
          C₁₆ * ((B n n / A n n) * |μ n|)) ∧
      ∃ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a ∧ ¬ IsAbsMatrixSummable B k (fun n ↦ a n * μ n) :=
  ⟨errataMatrixA, errataMatrixB, constOneSeq, 1, le_rfl,
    isPositiveNormalMatrix_errataMatrixA,
    isPositiveNormalMatrix_errataMatrixB,
    ⟨6, by norm_num, fun n _ ↦ errata_cond9 n⟩,
    ⟨6, by norm_num, fun v ↦ ⟨errata_cond10_summable v, errata_cond10_bound v⟩⟩,
    ⟨1, by norm_num, fun v ↦ ⟨errata_cond11_summable v, errata_cond11_bound v⟩⟩,
    errataMatrixA_col_antitone,
    seriesToSeqMatrix_errataMatrixA_zero,
    seriesToSeqMatrix_errataMatrixB_zero,
    ⟨1, by norm_num, errataMatrixA_diag_sub_succ_bound⟩,
    ⟨4, by norm_num, errata_cond16_bound⟩,
    errataSeries, isAbsMatrixSummable_errataSeries, not_isAbsMatrixSummable_errataSeries_B⟩

/-- The eight diagonal, column-sum, monotonicity, unit-row-sum, row-decrement, and inverse-tail
hypotheses on positive normal matrices `A, B` (`1 ≤ k`) do not imply in general that every
`|A|_1`-summable series `∑ a_n` has `|B|_k`-summable factored series `∑ a_n μ_n`. -/
theorem not_absMatrixSummable_factors_of_eqs_9_to_16 :
    ¬ ∀ (A B : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (k : ℝ),
      1 ≤ k →
      IsPositiveNormalMatrix A →
      IsPositiveNormalMatrix B →
      (∃ C₉ > 0, ∀ n, 1 ≤ n → |μ n| ≤ C₉ * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n))) →
      (∃ C₁₀ > 0, ∀ v,
        (Summable fun m : ℕ ↦
          ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
        (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
          C₁₀ * (A v v) ^ k) →
      (∃ C₁₁ > 0, ∀ v,
        (Summable fun m : ℕ ↦
          ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
        (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C₁₁) →
      (∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v) →
      (∀ n, seriesToSeqMatrix A n 0 = 1) →
      (∀ n, seriesToSeqMatrix B n 0 = 1) →
      (∃ C₁₅ > 0, ∀ n, |A n n - A (n + 1) n| ≤ C₁₅ * (A n n * A (n + 1) (n + 1))) →
      (∃ C₁₆ > 0, ∀ n r, r + 2 ≤ n →
        (∑ v ∈ Finset.Icc (r + 2) n,
          |seriesToSeriesMatrix B n v| * |triMatrixInv (seriesToSeriesMatrix A) v r * μ v|) ≤
          C₁₆ * ((B n n / A n n) * |μ n|)) →
      ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n) := by
  intro hall
  obtain ⟨A, B, μ, k, hk, hA, hB, h9, h10, h11, h12, h13, h14, h15, h16, a, ha, hnotB⟩ :=
    exists_errata_counterexample_eqs_9_to_16
  exact hnotB (hall A B μ k hk hA hB h9 h10 h11 h12 h13 h14 h15 h16 a ha)

/-! ### Section 4: Formalization note on the `n = 0` weight in equation (19) -/

/-- At `k = 2`, the power weight `(n : ℝ) ^ (2 - 1)` vanishes at `n = 0`, so the unweighted-at-zero
series `∑' n : ℕ, (n : ℝ) ^ (2 - 1) * |barDelta y_n| ^ 2` evaluates to `0` on the nonzero sequence
`unitSeq 0` under `idMatrix` and under `errataMatrixB`. -/
theorem errata_eq19_zero_weight_not_definite :
    (unitSeq 0 : ℕ → ℝ) ≠ 0 ∧
    ((0 : ℕ) : ℝ) ^ ((2 : ℝ) - 1) = 0 ∧
    (∑' n : ℕ, ((n : ℕ) : ℝ) ^ ((2 : ℝ) - 1) *
      |barDelta (matrixTransform idMatrix (partialSum (unitSeq 0))) n| ^ (2 : ℝ)) = 0 ∧
    (∑' n : ℕ, ((n : ℕ) : ℝ) ^ ((2 : ℝ) - 1) *
      |barDelta (matrixTransform errataMatrixB (partialSum (unitSeq 0))) n| ^ (2 : ℝ)) = 0 := by
  refine ⟨fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h 0), by norm_num, ?_, ?_⟩
  · convert tsum_zero with n
    rw [matrixTransform_idMatrix, barDelta_partialSum]
    rcases n with _ | m
    · norm_num
    · simp
  · convert tsum_zero with n
    rcases n with _ | m
    · norm_num
    · have hB_lt := isPositiveNormalMatrix_errataMatrixB.isLowerTriangular
      rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum_eq hB_lt,
        Finset.sum_eq_zero fun i _ ↦ ?_]
      · norm_num
      · rcases eq_or_ne i 0 with rfl | hi0
        · rw [seriesToSeriesMatrix_zero_col_of_row_one seriesToSeqMatrix_errataMatrixB_zero
            (Nat.succ_pos m), zero_mul]
        · rw [unitSeq_ne hi0, mul_zero]

end Papers.arxiv_1103_0617
