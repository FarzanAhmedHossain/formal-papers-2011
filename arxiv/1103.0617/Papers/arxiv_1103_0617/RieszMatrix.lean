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

/-!
# Riesz Matrix $(R, p_n)$, Absolute Riesz Summability $|R, p_n|_k$, and Sarıgöl's Weight Conditions

Formalization of the Riesz weighted-mean matrix $(R, p_n)$, absolute Riesz summability
$|R, p_n|_k$, the bidiagonal inverse of its series-to-series matrix $\hat{A}$, Sarıgöl's weight
sequence $W_n$ and factor conditions, the Cesàro $(C, 1)$ and harmonic-factor witness, and a
counterexample to the inverted diagonal-ratio factor printed in `arXiv:1103.0617v1`.

## Main declarations

* **Partial-sum monotonicity and positivity**: `Papers.«arxiv-1103.0617».partialSum_pos_of_pos`,
  `Papers.«arxiv-1103.0617».partialSum_mono_of_nonneg`,
  `Papers.«arxiv-1103.0617».partialSum_strictMono_of_pos`.
* **Riesz matrix and $|R, p_n|_k$ summability**: `Papers.«arxiv-1103.0617».rieszMatrix`,
  `Papers.«arxiv-1103.0617».IsAbsRieszSummable`, `Papers.«arxiv-1103.0617».rieszLagPartialSum`,
  `Papers.«arxiv-1103.0617».isPositiveNormalMatrix_rieszMatrix`,
  `Papers.«arxiv-1103.0617».rieszMatrix_col_antitone`,
  `Papers.«arxiv-1103.0617».seriesToSeqMatrix_rieszMatrix_zero`,
  `Papers.«arxiv-1103.0617».seriesToSeqMatrix_rieszMatrix_of_le`,
  `Papers.«arxiv-1103.0617».seriesToSeriesMatrix_rieszMatrix_eq`,
  `Papers.«arxiv-1103.0617».fwdDelta_seriesToSeriesMatrix_rieszMatrix_mul_eq`,
  `Papers.«arxiv-1103.0617».rieszMatrix_diag_sub_succ_eq`.
* **Exact bidiagonal inverse of $\hat{A}$**: `Papers.«arxiv-1103.0617».rieszSeriesInv`,
  `Papers.«arxiv-1103.0617».triMatrixMul_seriesToSeriesMatrix_rieszSeriesInv`,
  `Papers.«arxiv-1103.0617».triMatrixInv_seriesToSeriesMatrix_rieszMatrix_eq`,
  `Papers.«arxiv-1103.0617».triMatrixInv_seriesToSeriesMatrix_rieszMatrix_of_add_two_le`,
  `Papers.«arxiv-1103.0617».factorDecompTerm2_rieszMatrix_eq_zero`.
* **Sarıgöl's weight $W_n$ and equivalence of matrix and Riesz factor conditions**:
  `Papers.«arxiv-1103.0617».IsRieszWeightSummable`,
  `Papers.«arxiv-1103.0617».isRieszWeightSummable_one_of_pos`,
  `Papers.«arxiv-1103.0617».rieszWeightSeq`, `Papers.«arxiv-1103.0617».rieszWeightSeq_one_eq`,
  `Papers.«arxiv-1103.0617».rieszMatrix_diag_bound_iff`,
  `Papers.«arxiv-1103.0617».rieszMatrix_fwdDelta_bound_iff`,
  `Papers.«arxiv-1103.0617».rieszMatrix_succ_col_bound_iff`.
* **Intended-domain witness and printed-ratio refutation**:
  `Papers.«arxiv-1103.0617».cesaroWeight`,
  `Papers.«arxiv-1103.0617».isRieszWeightSummable_cesaroWeight`,
  `Papers.«arxiv-1103.0617».rieszWeightSeq_cesaroWeight_le`,
  `Papers.«arxiv-1103.0617».harmonicFactor`,
  `Papers.«arxiv-1103.0617».cesaro_harmonicFactor_witness`,
  `Papers.«arxiv-1103.0617».dyadicWeight`,
  `Papers.«arxiv-1103.0617».isAbsRieszSummable_cesaro_of_dyadic`,
  `Papers.«arxiv-1103.0617».dyadic_cesaro_constOne_counterexample_printed_ratio`.

## Source correspondence

* `main.tex` (`arXiv:1103.0617v1`):
  - Section 1, lines 33–52 ($(R, p_n)$, $P_n$, $P_{-1} = 0$, $|R, p_n|_k$):
    `partialSum_pos_of_pos`, `partialSum_mono_of_nonneg`, `partialSum_strictMono_of_pos`,
    `rieszMatrix`, `IsAbsRieszSummable`, `rieszLagPartialSum`, `isPositiveNormalMatrix_rieszMatrix`.
  - Section 1, Theorem A, lines 56–70 and Section 2, lines 149–150 (Sarıgöl's weight $W_n$ and
    specialization of conditions (9)–(15) to $A = (R, p_n)$, $B = (R, q_n)$):
    `rieszMatrix_col_antitone`, `seriesToSeqMatrix_rieszMatrix_zero`,
    `seriesToSeriesMatrix_rieszMatrix_eq`, `fwdDelta_seriesToSeriesMatrix_rieszMatrix_mul_eq`,
    `rieszMatrix_diag_sub_succ_eq`, `triMatrixInv_seriesToSeriesMatrix_rieszMatrix_of_add_two_le`,
    `factorDecompTerm2_rieszMatrix_eq_zero`, `IsRieszWeightSummable`, `rieszWeightSeq`,
    `rieszWeightSeq_one_eq`, `rieszMatrix_diag_bound_iff`, `rieszMatrix_fwdDelta_bound_iff`,
    `rieszMatrix_succ_col_bound_iff`.

## Formalization Notes

* In Section 1, Theorem A, condition **(a)** (`main.tex` line 59), the diagonal-ratio factor is
  printed as $\lambda_n = O\{n^{1/k - 1} \frac{q_n P_n}{p_n Q_n}\}$, inverting the true ratio
  $\frac{a_{nn}}{b_{nn}} = \frac{p_n Q_n}{q_n P_n}$ from condition (9) (`main.tex` line 123).
  `rieszMatrix_diag_bound_iff` proves the equivalence with $\frac{p_n Q_n}{q_n P_n}$, while
  `dyadic_cesaro_constOne_counterexample_printed_ratio` refutes the printed condition at $k = 1$,
  $p_n = 2^n$, $q_n = 1$, $\lambda_n = 1$.
-/

public section

open Filter Topology SequenceSpace
open scoped BigOperators

namespace Papers.arxiv_1103_0617

/-! ### Section 1: Monotonicity and positivity of `partialSum` -/

/-- If `p` is entrywise strictly positive, then every `partialSum p n` is strictly positive. -/
theorem partialSum_pos_of_pos {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (n : ℕ) : 0 < partialSum p n := by
  induction n with
  | zero => simpa using hp 0
  | succ m ih => rw [partialSum_succ]; linarith [hp (m + 1)]

/-- If `p` is entrywise nonnegative, then `partialSum p` is monotone. -/
theorem partialSum_mono_of_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) : Monotone (partialSum p) :=
  monotone_nat_of_le_succ fun n ↦ by rw [partialSum_succ]; linarith [hp (n + 1)]

/-- If `p` is entrywise strictly positive, then `partialSum p` is strictly monotone. -/
theorem partialSum_strictMono_of_pos {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) : StrictMono (partialSum p) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [partialSum_succ]; linarith [hp (n + 1)]

/-! ### Section 2: Riesz matrix `(R, p_n)`, `|R, p_n|_k` summability, and identities -/

/-- The Riesz weighted-mean infinite matrix `(R, p_n)` associated with a weight sequence `p`:
`rieszMatrix p n v = p v / partialSum p n` for `v ≤ n` and `0` for `n < v`. -/
noncomputable def rieszMatrix (p : ℕ → ℝ) (n v : ℕ) : ℝ :=
  if v ≤ n then p v / partialSum p n else 0

theorem rieszMatrix_def (p : ℕ → ℝ) (n v : ℕ) :
    rieszMatrix p n v = if v ≤ n then p v / partialSum p n else 0 := (rfl)
@[simp, grind =] theorem rieszMatrix_of_le (p : ℕ → ℝ) {n v : ℕ} (h : v ≤ n) :
    rieszMatrix p n v = p v / partialSum p n := ite_eq_left h
@[simp, grind =] theorem rieszMatrix_of_gt (p : ℕ → ℝ) {n v : ℕ} (h : n < v) :
    rieszMatrix p n v = 0 := ite_eq_right (not_le.2 h)
/-- Diagonal entry `(n, n)` of `rieszMatrix p` equals `p n / partialSum p n`. -/
@[grind =] theorem rieszMatrix_diag (p : ℕ → ℝ) (n : ℕ) :
    rieszMatrix p n n = p n / partialSum p n := rieszMatrix_of_le p le_rfl

/-- `rieszMatrix p` is always lower-triangular. -/
theorem isLowerTriangularMatrix_rieszMatrix (p : ℕ → ℝ) :
    IsLowerTriangularMatrix (rieszMatrix p) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ rieszMatrix_of_gt p h

/-- Absolute Riesz summability `|R, p_n|_k` of a series `∑ a_n`, defined as absolute matrix
summability `IsAbsMatrixSummable (rieszMatrix p) k a`. -/
def IsAbsRieszSummable (p : ℕ → ℝ) (k : ℝ) (a : ℕ → ℝ) : Prop :=
  IsAbsMatrixSummable (rieszMatrix p) k a

theorem isAbsRieszSummable_def (p : ℕ → ℝ) (k : ℝ) (a : ℕ → ℝ) :
    IsAbsRieszSummable p k a ↔ IsAbsMatrixSummable (rieszMatrix p) k a := Iff.rfl

/-- Shifted partial-sum sequence `P_{n-1}` with convention `P_{-1} = 0`:
`rieszLagPartialSum p 0 = 0` and `rieszLagPartialSum p (n + 1) = partialSum p n`. -/
def rieszLagPartialSum (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => partialSum p n

theorem rieszLagPartialSum_def (p : ℕ → ℝ) (n : ℕ) :
    rieszLagPartialSum p n = if n = 0 then 0 else partialSum p (n - 1) := by cases n <;> rfl
@[simp, grind =] theorem rieszLagPartialSum_zero (p : ℕ → ℝ) :
    rieszLagPartialSum p 0 = 0 := (rfl)
@[simp, grind =] theorem rieszLagPartialSum_succ (p : ℕ → ℝ) (n : ℕ) :
    rieszLagPartialSum p (n + 1) = partialSum p n := (rfl)

/-- Forward step of `rieszLagPartialSum`: `P_{v-1} + p_v = P_v`, i.e.,
`rieszLagPartialSum p (v + 1) - rieszLagPartialSum p v = p v`. -/
theorem rieszLagPartialSum_succ_sub (p : ℕ → ℝ) (v : ℕ) :
    rieszLagPartialSum p (v + 1) - rieszLagPartialSum p v = p v := by
  cases v with
  | zero => simp
  | succ m => rw [rieszLagPartialSum_succ, rieszLagPartialSum_succ, partialSum_succ]; ring

/-- For a strictly positive sequence `p`, `rieszMatrix p` is a positive normal matrix. -/
theorem isPositiveNormalMatrix_rieszMatrix {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) :
    IsPositiveNormalMatrix (rieszMatrix p) :=
  (isPositiveNormalMatrix_def _).2 ⟨isLowerTriangularMatrix_rieszMatrix p, fun n v hvn ↦ by
    rw [rieszMatrix_of_le p hvn]
    exact div_pos (hp v) (partialSum_pos_of_pos hp n)⟩

/-- Column monotonicity of `rieszMatrix p` below the diagonal: for `p > 0` and `v + 1 ≤ n`,
`rieszMatrix p n v ≤ rieszMatrix p (n - 1) v`. -/
theorem rieszMatrix_col_antitone {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) :
    ∀ n v, v + 1 ≤ n → rieszMatrix p n v ≤ rieszMatrix p (n - 1) v := by
  intro n v hvn
  rw [rieszMatrix_of_le p (by omega), rieszMatrix_of_le p (by omega)]
  exact div_le_div_of_nonneg_left (hp v).le (partialSum_pos_of_pos hp (n - 1))
    (partialSum_mono_of_nonneg (fun k ↦ (hp k).le) (Nat.sub_le n 1))

private lemma sum_Icc_eq_partialSum_sub_rieszLagPartialSum (p : ℕ → ℝ) {n v : ℕ} (h : v ≤ n) :
    ∑ i ∈ Finset.Icc v n, p i = partialSum p n - rieszLagPartialSum p v := by
  cases v with
  | zero =>
    rw [rieszLagPartialSum_zero, sub_zero, partialSum_def]
    exact Finset.sum_congr (by ext i; simp only [Finset.mem_Icc, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  | succ m =>
    rw [rieszLagPartialSum_succ, partialSum_def, partialSum_def,
      show Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Icc (m + 1) n by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega,
      Finset.sum_union (by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        have := Finset.mem_range.1 hi1; have := (Finset.mem_Icc.1 hi2).1; omega),
      add_sub_cancel_left]

/-- Closed form of `seriesToSeqMatrix (rieszMatrix p)` on and below the diagonal (`v ≤ n`):
`Ā_{n,v} = (P_n - P_{v-1}) / P_n`. -/
theorem seriesToSeqMatrix_rieszMatrix_of_le (p : ℕ → ℝ) {n v : ℕ} (h : v ≤ n) :
    seriesToSeqMatrix (rieszMatrix p) n v =
      (partialSum p n - rieszLagPartialSum p v) / partialSum p n := by
  rw [seriesToSeqMatrix_def,
    Finset.sum_congr rfl fun i hi ↦ rieszMatrix_of_le p (Finset.mem_Icc.1 hi).2,
    ← Finset.sum_div, sum_Icc_eq_partialSum_sub_rieszLagPartialSum p h]

/-- Every row of `rieszMatrix p` (`p > 0`) has unit sum:
`seriesToSeqMatrix (rieszMatrix p) n 0 = 1`. -/
theorem seriesToSeqMatrix_rieszMatrix_zero {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (n : ℕ) :
    seriesToSeqMatrix (rieszMatrix p) n 0 = 1 := by
  rw [seriesToSeqMatrix_rieszMatrix_of_le p (Nat.zero_le n), rieszLagPartialSum_zero, sub_zero,
    div_self (partialSum_pos_of_pos hp n).ne']

/-- Closed form of `seriesToSeriesMatrix (rieszMatrix p)` for `1 ≤ v` and `v ≤ n`:
`Â_{n,v} = p_n * P_{v-1} / (P_n * P_{n-1})`. -/
theorem seriesToSeriesMatrix_rieszMatrix_eq {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) {n v : ℕ}
    (hv : 1 ≤ v) (hvn : v ≤ n) : seriesToSeriesMatrix (rieszMatrix p) n v =
      p n * partialSum p (v - 1) / (partialSum p n * partialSum p (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hv.trans hvn)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hv
  simp only [Nat.add_sub_cancel]
  have hPm : partialSum p m ≠ 0 := (partialSum_pos_of_pos hp m).ne'
  have hPm1 : partialSum p (m + 1) ≠ 0 := (partialSum_pos_of_pos hp (m + 1)).ne'
  rcases eq_or_lt_of_le hvn with h_eq | hlt
  · obtain rfl : u = m := by omega
    rw [seriesToSeriesMatrix_diag, rieszMatrix_diag]; field_simp [hPm, hPm1]
  · rw [seriesToSeriesMatrix_succ, seriesToSeqMatrix_rieszMatrix_of_le p hvn,
      seriesToSeqMatrix_rieszMatrix_of_le p (by omega : u + 1 ≤ m), rieszLagPartialSum_succ]
    field_simp [hPm, hPm1]; rw [partialSum_succ]; ring

/-- Unified entry formula for `seriesToSeriesMatrix (rieszMatrix q)` across all `v ≤ n` (`n ≥ 1`),
including `v = 0`: `Â_{n,v} = q_n * rieszLagPartialSum q v / (Q_n * Q_{n-1})`. -/
theorem seriesToSeriesMatrix_rieszMatrix_eq_lag {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {n v : ℕ}
    (hn : 1 ≤ n) (hvn : v ≤ n) : seriesToSeriesMatrix (rieszMatrix q) n v =
      q n * rieszLagPartialSum q v / (partialSum q n * partialSum q (n - 1)) := by
  cases v with
  | zero =>
    rw [seriesToSeriesMatrix_zero_col_of_row_one (seriesToSeqMatrix_rieszMatrix_zero hq) hn,
      rieszLagPartialSum_zero, mul_zero, zero_div]
  | succ u =>
    rw [seriesToSeriesMatrix_rieszMatrix_eq hq (Nat.succ_pos u) hvn, rieszLagPartialSum_succ]; rfl

/-- Forward column difference of `j ↦ Â_{n,j} * μ_j` for `B = rieszMatrix q` and all `v + 1 ≤ n`:
`Δ_v (Â_{n,v} μ_v) = (q_n / (Q_n Q_{n-1})) * Δ_v (Q_{v-1} μ_v)`. -/
theorem fwdDelta_seriesToSeriesMatrix_rieszMatrix_mul_eq {q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    (μ : ℕ → ℝ) {n v : ℕ} (hvn : v + 1 ≤ n) :
    fwdDelta (fun j ↦ seriesToSeriesMatrix (rieszMatrix q) n j * μ j) v =
      (q n / (partialSum q n * partialSum q (n - 1))) *
        fwdDelta (fun j ↦ rieszLagPartialSum q j * μ j) v := by
  have hn : 1 ≤ n := by omega
  rw [fwdDelta_apply, fwdDelta_apply, seriesToSeriesMatrix_rieszMatrix_eq_lag hq hn (by omega),
    seriesToSeriesMatrix_rieszMatrix_eq_lag hq hn hvn]
  ring

/-- Exact diagonal-decrement identity for Riesz matrices (`p > 0`):
`a_{n,n} - a_{n+1,n} = a_{n,n} * a_{n+1,n+1}`. -/
theorem rieszMatrix_diag_sub_succ_eq {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (n : ℕ) :
    rieszMatrix p n n - rieszMatrix p (n + 1) n =
      rieszMatrix p n n * rieszMatrix p (n + 1) (n + 1) := by
  have hPn : partialSum p n ≠ 0 := (partialSum_pos_of_pos hp n).ne'
  have hPn1 : partialSum p (n + 1) ≠ 0 := (partialSum_pos_of_pos hp (n + 1)).ne'
  rw [rieszMatrix_diag, rieszMatrix_of_le p (Nat.le_succ n), rieszMatrix_diag]
  field_simp [hPn, hPn1]; rw [partialSum_succ]; ring

/-! ### Section 3: Exact bidiagonal inverse of `seriesToSeriesMatrix (rieszMatrix p)` -/

/-- Explicit lower-bidiagonal inverse matrix of `seriesToSeriesMatrix (rieszMatrix p)`:
`1` at `(0, 0)`, `P_r / p_r` at `(r, r)` (`r ≥ 1`), `-P_{r-1} / p_r` at `(r + 1, r)` (`r ≥ 1`),
and `0` elsewhere. -/
noncomputable def rieszSeriesInv (p : ℕ → ℝ) (v r : ℕ) : ℝ :=
  if v = 0 ∧ r = 0 then 1
  else if 1 ≤ r ∧ v = r then partialSum p r / p r
  else if 1 ≤ r ∧ v = r + 1 then -partialSum p (r - 1) / p r
  else 0

theorem rieszSeriesInv_def (p : ℕ → ℝ) (v r : ℕ) :
    rieszSeriesInv p v r = if v = 0 ∧ r = 0 then 1
      else if 1 ≤ r ∧ v = r then partialSum p r / p r
      else if 1 ≤ r ∧ v = r + 1 then -partialSum p (r - 1) / p r else 0 := (rfl)
@[simp] theorem rieszSeriesInv_zero_zero (p : ℕ → ℝ) : rieszSeriesInv p 0 0 = 1 := by
  simp [rieszSeriesInv_def]
theorem rieszSeriesInv_diag_of_one_le (p : ℕ → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    rieszSeriesInv p r r = partialSum p r / p r := by
  rw [rieszSeriesInv_def, ite_eq_right (by omega), ite_eq_left ⟨hr, rfl⟩]
theorem rieszSeriesInv_subdiag_of_one_le (p : ℕ → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    rieszSeriesInv p (r + 1) r = -partialSum p (r - 1) / p r := by
  rw [rieszSeriesInv_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hr, rfl⟩]
theorem rieszSeriesInv_of_lt (p : ℕ → ℝ) {v r : ℕ} (h : v < r) : rieszSeriesInv p v r = 0 := by
  rw [rieszSeriesInv_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem rieszSeriesInv_zero_col_of_one_le (p : ℕ → ℝ) {v : ℕ} (hv : 1 ≤ v) :
    rieszSeriesInv p v 0 = 0 := by
  rw [rieszSeriesInv_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem rieszSeriesInv_of_add_two_le (p : ℕ → ℝ) {v r : ℕ} (h : r + 2 ≤ v) :
    rieszSeriesInv p v r = 0 := by
  rw [rieszSeriesInv_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `rieszSeriesInv p` is lower-triangular. -/
theorem isLowerTriangularMatrix_rieszSeriesInv (p : ℕ → ℝ) :
    IsLowerTriangularMatrix (rieszSeriesInv p) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ rieszSeriesInv_of_lt p h

/-- Right-inverse identity `triMatrixMul (seriesToSeriesMatrix (rieszMatrix p)) (rieszSeriesInv p)
= idMatrix` for `p > 0`. -/
theorem triMatrixMul_seriesToSeriesMatrix_rieszSeriesInv {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) :
    triMatrixMul (seriesToSeriesMatrix (rieszMatrix p)) (rieszSeriesInv p) = idMatrix := by
  ext n r
  rw [triMatrixMul_apply, idMatrix_apply]
  rcases lt_trichotomy n r with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [rieszSeriesInv_of_lt p (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hlt),
      mul_zero]
  · rw [ite_eq_left rfl, Finset.sum_eq_single n]
    · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · rw [seriesToSeriesMatrix_diag, rieszMatrix_diag, partialSum_zero,
          div_self (hp 0).ne', rieszSeriesInv_zero_zero, mul_one]
      · rw [seriesToSeriesMatrix_diag, rieszMatrix_diag, rieszSeriesInv_diag_of_one_le p hn,
          div_mul_div_cancel₀ (partialSum_pos_of_pos hp n).ne', div_self (hp n).ne']
    · intro j hj hjn
      rw [rieszSeriesInv_of_lt p (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hjn),
        mul_zero]
    · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim
  · rw [ite_eq_right hgt.ne']
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
    · rw [Finset.sum_eq_single 0]
      · rw [seriesToSeriesMatrix_zero_col_of_row_one (seriesToSeqMatrix_rieszMatrix_zero hp) hgt,
          rieszSeriesInv_zero_zero, mul_one]
      · intro j _ hj0
        rw [rieszSeriesInv_zero_col_of_one_le p (Nat.one_le_iff_ne_zero.2 hj0), mul_zero]
      · intro h0; exact (h0 (Finset.mem_range.2 (Nat.succ_pos n))).elim
    · have hpair : ({r, r + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hpair]
      · have hpr : p r ≠ 0 := (hp r).ne'
        have hPn : partialSum p n ≠ 0 := (partialSum_pos_of_pos hp n).ne'
        have hPn1 : partialSum p (n - 1) ≠ 0 := (partialSum_pos_of_pos hp (n - 1)).ne'
        rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self r)),
          seriesToSeriesMatrix_rieszMatrix_eq hp hr hgt.le,
          rieszSeriesInv_diag_of_one_le p hr,
          seriesToSeriesMatrix_rieszMatrix_eq hp (Nat.succ_pos r) hgt,
          rieszSeriesInv_subdiag_of_one_le p hr, show (r + 1) - 1 = r by omega]
        field_simp [hpr, hPn, hPn1]; ring
      · intro j _ hj_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
        rcases lt_or_gt_of_ne hj_not.1 with hjlt | hjgt
        · rw [rieszSeriesInv_of_lt p hjlt, mul_zero]
        · rw [rieszSeriesInv_of_add_two_le p (by omega), mul_zero]

/-- For `p > 0`, the triangular inverse of `seriesToSeriesMatrix (rieszMatrix p)` equals the
explicit bidiagonal matrix `rieszSeriesInv p`. -/
theorem triMatrixInv_seriesToSeriesMatrix_rieszMatrix_eq {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) :
    triMatrixInv (seriesToSeriesMatrix (rieszMatrix p)) = rieszSeriesInv p := by
  have hT : IsTriangleMatrix (seriesToSeriesMatrix (rieszMatrix p)) :=
    IsTriangleMatrix.seriesToSeriesMatrix (isPositiveNormalMatrix_rieszMatrix hp).isTriangleMatrix
  calc triMatrixInv (seriesToSeriesMatrix (rieszMatrix p))
      = triMatrixMul (triMatrixInv (seriesToSeriesMatrix (rieszMatrix p))) idMatrix :=
        ((isTriangleMatrix_def _).1 hT.triMatrixInv_isTriangleMatrix).1.triMatrixMul_id_right.symm
    _ = triMatrixMul (triMatrixInv (seriesToSeriesMatrix (rieszMatrix p)))
          (triMatrixMul (seriesToSeriesMatrix (rieszMatrix p)) (rieszSeriesInv p)) := by
        rw [triMatrixMul_seriesToSeriesMatrix_rieszSeriesInv hp]
    _ = triMatrixMul (triMatrixMul (triMatrixInv (seriesToSeriesMatrix (rieszMatrix p)))
          (seriesToSeriesMatrix (rieszMatrix p))) (rieszSeriesInv p) :=
        (triMatrixMul_assoc (isLowerTriangularMatrix_seriesToSeriesMatrix (rieszMatrix p))).symm
    _ = triMatrixMul idMatrix (rieszSeriesInv p) := by rw [hT.triMatrixMul_triMatrixInv_left]
    _ = rieszSeriesInv p := triMatrixMul_id_left _

/-- All entries of `triMatrixInv (seriesToSeriesMatrix (rieszMatrix p))` strictly below the first
subdiagonal (`r + 2 ≤ v`) vanish when `p > 0`. -/
theorem triMatrixInv_seriesToSeriesMatrix_rieszMatrix_of_add_two_le {p : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) {v r : ℕ} (h : r + 2 ≤ v) :
    triMatrixInv (seriesToSeriesMatrix (rieszMatrix p)) v r = 0 := by
  rw [triMatrixInv_seriesToSeriesMatrix_rieszMatrix_eq hp]; exact rieszSeriesInv_of_add_two_le p h

/-- Because `triMatrixInv (seriesToSeriesMatrix (rieszMatrix p))` is bidiagonal for `p > 0`,
`factorDecompTerm2 (rieszMatrix p) B a μ n` (`T_n(2)`) vanishes identically. -/
@[simp] theorem factorDecompTerm2_rieszMatrix_eq_zero {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (B : ℕ → ℕ → ℝ) (a μ : ℕ → ℝ) (n : ℕ) : factorDecompTerm2 (rieszMatrix p) B a μ n = 0 := by
  rw [factorDecompTerm2_def]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [Finset.sum_eq_zero fun v hv ↦ ?_, mul_zero]
  rw [triMatrixInv_seriesToSeriesMatrix_rieszMatrix_of_add_two_le hp (Finset.mem_Icc.1 hv).1,
    mul_zero]

/-! ### Section 4: Sarıgöl's weight sequence `W_n` and Riesz factor conditions -/

/-- Summability of Sarıgöl's Riesz weight series for a sequence `q` at exponent `k`:
`∑_{m=0}^∞ (m + 1)^{k - 1} (q_{m+1} / (Q_{m+1} Q_m))^k < ∞`. -/
def IsRieszWeightSummable (q : ℕ → ℝ) (k : ℝ) : Prop :=
  Summable fun m : ℕ ↦
    ((m + 1 : ℕ) : ℝ) ^ (k - 1) * (q (m + 1) / (partialSum q (m + 1) * partialSum q m)) ^ k

theorem isRieszWeightSummable_def (q : ℕ → ℝ) (k : ℝ) :
    IsRieszWeightSummable q k ↔ Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) ^ (k - 1) * (q (m + 1) / (partialSum q (m + 1) * partialSum q m)) ^ k :=
  Iff.rfl

private lemma riesz_step_eq_one_div_sub_one_div {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) (m : ℕ) :
    q (m + 1) / (partialSum q (m + 1) * partialSum q m) =
      1 / partialSum q m - 1 / partialSum q (m + 1) := by
  have hQm : partialSum q m ≠ 0 := (partialSum_pos_of_pos hq m).ne'
  have hQm1 : partialSum q (m + 1) ≠ 0 := (partialSum_pos_of_pos hq (m + 1)).ne'
  field_simp [hQm, hQm1]; rw [partialSum_succ]; ring

private lemma sum_range_riesz_step_eq {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) (n N : ℕ) :
    ∑ m ∈ Finset.range N, q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m)) =
      1 / partialSum q n - 1 / partialSum q (n + N) := by
  have hterm : ∀ m, q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m)) =
      1 / partialSum q (n + m) - 1 / partialSum q (n + (m + 1)) := fun m ↦ by
    simpa only [Nat.add_right_comm n 1 m, Nat.add_assoc n m 1] using
      riesz_step_eq_one_div_sub_one_div hq (n + m)
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun m ↦ 1 / partialSum q (n + m)) N, Nat.add_zero]

/-- At `k = 1`, `IsRieszWeightSummable q 1` holds unconditionally for every strictly positive
sequence `q`, by telescoping `q_{m+1} / (Q_{m+1} Q_m) = 1 / Q_m - 1 / Q_{m+1}`. -/
theorem isRieszWeightSummable_one_of_pos {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) :
    IsRieszWeightSummable q 1 := by
  rw [isRieszWeightSummable_def, show (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
      (q (m + 1) / (partialSum q (m + 1) * partialSum q m)) ^ (1 : ℝ)) =
      fun m : ℕ ↦ q (m + 1) / (partialSum q (m + 1) * partialSum q m) by
    ext m; rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]]
  refine summable_of_sum_range_le (c := 1 / partialSum q 0) (fun m ↦ div_nonneg (hq (m + 1)).le
    (mul_nonneg (partialSum_pos_of_pos hq (m + 1)).le (partialSum_pos_of_pos hq m).le)) fun N ↦ ?_
  have hsum := sum_range_riesz_step_eq hq 0 N
  simp only [Nat.zero_add] at hsum; simp_rw [Nat.add_comm _ 1]; rw [hsum]
  linarith [div_nonneg zero_le_one (partialSum_pos_of_pos hq N).le]

/-- Sarıgöl's tail weight sequence `W_n`:
`W_n = (∑'_{m=0}^∞ (n + 1 + m)^{k - 1} (q_{n + 1 + m} / (Q_{n + 1 + m} Q_{n + m}))^k)^{1/k}`. -/
noncomputable def rieszWeightSeq (q : ℕ → ℝ) (k : ℝ) (n : ℕ) : ℝ :=
  (∑' m : ℕ, ((n + 1 + m : ℕ) : ℝ) ^ (k - 1) *
    (q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m))) ^ k) ^ (1 / k)

theorem rieszWeightSeq_def (q : ℕ → ℝ) (k : ℝ) (n : ℕ) : rieszWeightSeq q k n =
    (∑' m : ℕ, ((n + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      (q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m))) ^ k) ^ (1 / k) := (rfl)

private lemma riesz_weight_term_nonneg {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) (k : ℝ) (n m : ℕ) :
    0 ≤ ((n + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      (q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m))) ^ k :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (div_nonneg (hq _).le
      (mul_nonneg (partialSum_pos_of_pos hq _).le (partialSum_pos_of_pos hq _).le)) _)

/-- For `q > 0`, `rieszWeightSeq q k n` is nonnegative. -/
theorem rieszWeightSeq_nonneg {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) (k : ℝ) (n : ℕ) :
    0 ≤ rieszWeightSeq q k n := by
  rw [rieszWeightSeq_def]; exact Real.rpow_nonneg (tsum_nonneg (riesz_weight_term_nonneg hq k n)) _

/-- `k`-th power of `rieszWeightSeq q k n` when `0 < k` and `q > 0`. -/
theorem rieszWeightSeq_rpow_eq {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {k : ℝ} (hk : 0 < k) (n : ℕ) :
    rieszWeightSeq q k n ^ k = ∑' m : ℕ, ((n + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      (q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m))) ^ k := by
  rw [rieszWeightSeq_def, ← Real.rpow_mul (tsum_nonneg (riesz_weight_term_nonneg hq k n)),
    one_div_mul_cancel hk.ne', Real.rpow_one]

/-- Tail summability of `rieszWeightSeq` from `IsRieszWeightSummable q k`. -/
theorem IsRieszWeightSummable.summable_shift {q : ℕ → ℝ} {k : ℝ}
    (hW : IsRieszWeightSummable q k) (n : ℕ) :
    Summable fun m : ℕ ↦ ((n + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      (q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m))) ^ k :=
  (((isRieszWeightSummable_def q k).1 hW).comp_injective (add_left_injective n)).congr fun m ↦ by
    dsimp [Function.comp]; rw [show m + n + 1 = n + 1 + m by omega, show m + n = n + m by omega]

/-- At `k = 1`, when `q > 0` and `partialSum q` tends to `+∞`, Sarıgöl's weight sequence has the
exact closed form `rieszWeightSeq q 1 n = 1 / partialSum q n`. -/
theorem rieszWeightSeq_one_eq {q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    (hQ : Tendsto (partialSum q) atTop atTop) (n : ℕ) :
    rieszWeightSeq q 1 n = 1 / partialSum q n := by
  rw [rieszWeightSeq_def, div_self one_ne_zero, Real.rpow_one, show
    (fun m : ℕ ↦ ((n + 1 + m : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
      (q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m))) ^ (1 : ℝ)) =
      fun m : ℕ ↦ q (n + 1 + m) / (partialSum q (n + 1 + m) * partialSum q (n + m)) by
    ext m; rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]]
  refine HasSum.tsum_eq ((hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ div_nonneg (hq _).le
    (mul_nonneg (partialSum_pos_of_pos hq _).le (partialSum_pos_of_pos hq _).le))
    (1 / partialSum q n)).2 ?_)
  simp_rw [sum_range_riesz_step_eq hq n]
  have hinv : Tendsto (fun N : ℕ ↦ 1 / partialSum q (n + N)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (hQ.comp (tendsto_add_atTop_nat n))).congr fun N ↦ by
      dsimp [Function.comp]; rw [Nat.add_comm, one_div]
  simpa only [sub_zero] using tendsto_const_nhds.sub hinv

private lemma riesz_power_bound_iff {k : ℝ} (hk0 : 0 < k) {u b : ℕ → ℝ}
    (hu : ∀ v, 0 ≤ u v) (hb : ∀ v, 0 ≤ b v) :
    (∃ C : ℝ, ∀ v : ℕ, u v ^ k ≤ C * b v ^ k) ↔ ∃ C : ℝ, ∀ n : ℕ, u n ≤ C * b n := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 0 ^ (1 / k), fun n ↦ ?_⟩
    have hle : u n ^ k ≤ max C 0 * b n ^ k :=
      (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (hb n) k))
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hu n) k) hle (one_div_nonneg.2 hk0.le)
    rwa [← Real.rpow_mul (hu n), mul_one_div_cancel hk0.ne', Real.rpow_one,
      Real.mul_rpow (le_max_right C 0) (Real.rpow_nonneg (hb n) k), ← Real.rpow_mul (hb n),
      mul_one_div_cancel hk0.ne', Real.rpow_one] at hrpow
  · rintro ⟨C, hC⟩
    refine ⟨max C 0 ^ k, fun v ↦ ?_⟩
    rw [← Real.mul_rpow (le_max_right C 0) (hb v)]
    exact Real.rpow_le_rpow (hu v)
      ((hC v).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (hb v))) hk0.le

/-- Equivalence between the matrix diagonal-ratio bound
`|μ_n| ≤ C * n^{1/k - 1} * (A_{n,n} / B_{n,n})` for `A = rieszMatrix p`, `B = rieszMatrix q` and
the Riesz diagonal-ratio bound `|μ_n| ≤ C * n^{1/k - 1} * (p_n Q_n / (q_n P_n))`. -/
theorem rieszMatrix_diag_bound_iff {p q : ℕ → ℝ} (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (k : ℝ) (μ : ℕ → ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        |μ n| ≤ C * ((n : ℝ) ^ (1 / k - 1) * (rieszMatrix p n n / rieszMatrix q n n))) ↔
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        |μ n| ≤ C * ((n : ℝ) ^ (1 / k - 1) * (p n * partialSum q n / (q n * partialSum p n))) := by
  have hratio : ∀ n, rieszMatrix p n n / rieszMatrix q n n =
      p n * partialSum q n / (q n * partialSum p n) := fun n ↦ by
    have hPn : partialSum p n ≠ 0 := (partialSum_pos_of_pos hp n).ne'
    have hQn : partialSum q n ≠ 0 := (partialSum_pos_of_pos hq n).ne'
    have hqn : q n ≠ 0 := (hq n).ne'
    rw [rieszMatrix_diag, rieszMatrix_diag]; field_simp [hPn, hQn, hqn]
  simp_rw [hratio]

/-- Equivalence between the matrix column forward-difference bound (bundled with column
summability) for `A = rieszMatrix p`, `B = rieszMatrix q` and Sarıgöl's Riesz forward-difference
bound `W_n |Δ(Q_{n-1} μ_n)| ≤ C * (p_n / P_n)` for all `n : ℕ`. -/
theorem rieszMatrix_fwdDelta_bound_iff {p q : ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n) (hW : IsRieszWeightSummable q k) (μ : ℕ → ℝ) :
    ((∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) j * μ j) v| ^ k) ∧
      ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) j * μ j) v| ^ k) ≤
          C * rieszMatrix p v v ^ k) ↔
      ∃ C : ℝ, ∀ n : ℕ,
        rieszWeightSeq q k n * |fwdDelta (fun j ↦ rieszLagPartialSum q j * μ j) n| ≤
          C * (p n / partialSum p n) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hterm : ∀ v m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      |fwdDelta (fun j ↦ seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) j * μ j) v| ^ k =
      |fwdDelta (fun j ↦ rieszLagPartialSum q j * μ j) v| ^ k *
        (((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          (q (v + 1 + m) / (partialSum q (v + 1 + m) * partialSum q (v + m))) ^ k) := fun v m ↦ by
    have hpos : 0 < q (v + 1 + m) / (partialSum q (v + 1 + m) * partialSum q (v + m)) :=
      div_pos (hq _) (mul_pos (partialSum_pos_of_pos hq _) (partialSum_pos_of_pos hq _))
    rw [fwdDelta_seriesToSeriesMatrix_rieszMatrix_mul_eq hq μ (by omega),
      show v + 1 + m - 1 = v + m by omega, abs_mul, abs_of_pos hpos,
      Real.mul_rpow hpos.le (abs_nonneg _)]
    ring
  have hcol_sum : ∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      |fwdDelta (fun j ↦ seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) j * μ j) v| ^ k :=
    fun v ↦ ((hW.summable_shift v).mul_left _).congr fun m ↦ (hterm v m).symm
  have htsum : ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      |fwdDelta (fun j ↦ seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) j * μ j) v| ^ k) =
      (rieszWeightSeq q k v * |fwdDelta (fun j ↦ rieszLagPartialSum q j * μ j) v|) ^ k := fun v ↦ by
    simp_rw [hterm v]
    rw [tsum_mul_left, ← rieszWeightSeq_rpow_eq hq hk0 v,
      Real.mul_rpow (rieszWeightSeq_nonneg hq k v) (abs_nonneg _), mul_comm]
  simp_rw [htsum, rieszMatrix_diag, and_iff_right hcol_sum]
  exact riesz_power_bound_iff hk0
    (fun v ↦ mul_nonneg (rieszWeightSeq_nonneg hq k v) (abs_nonneg _))
    fun v ↦ div_nonneg (hp v).le (partialSum_pos_of_pos hp v).le

/-- Equivalence between the matrix shifted-column bound (bundled with column summability) for
`B = rieszMatrix q` and Sarıgöl's Riesz shifted-multiplier bound `Q_n |μ_{n+1}| W_n ≤ C` for all
`n : ℕ`. -/
theorem rieszMatrix_succ_col_bound_iff {q : ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hq : ∀ n, 0 < q n) (hW : IsRieszWeightSummable q k) (μ : ℕ → ℝ) :
    ((∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
      ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C) ↔
      ∃ C : ℝ, ∀ n : ℕ, partialSum q n * |μ (n + 1)| * rieszWeightSeq q k n ≤ C := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hterm : ∀ v m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      |seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) (v + 1) * μ (v + 1)| ^ k =
      (partialSum q v * |μ (v + 1)|) ^ k *
        (((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          (q (v + 1 + m) / (partialSum q (v + 1 + m) * partialSum q (v + m))) ^ k) := fun v m ↦ by
    have hpos : 0 < q (v + 1 + m) / (partialSum q (v + 1 + m) * partialSum q (v + m)) :=
      div_pos (hq _) (mul_pos (partialSum_pos_of_pos hq _) (partialSum_pos_of_pos hq _))
    have hQv : 0 ≤ partialSum q v := (partialSum_pos_of_pos hq v).le
    rw [seriesToSeriesMatrix_rieszMatrix_eq hq (Nat.succ_pos v) (by omega),
      show (v + 1) - 1 = v by omega, show v + 1 + m - 1 = v + m by omega,
      show q (v + 1 + m) * partialSum q v / (partialSum q (v + 1 + m) * partialSum q (v + m)) *
        μ (v + 1) = (q (v + 1 + m) / (partialSum q (v + 1 + m) * partialSum q (v + m))) *
          (partialSum q v * μ (v + 1)) by ring,
      abs_mul, abs_of_pos hpos, abs_mul, abs_of_nonneg hQv,
      Real.mul_rpow hpos.le (mul_nonneg hQv (abs_nonneg _))]
    ring
  have hcol_sum : ∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      |seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) (v + 1) * μ (v + 1)| ^ k :=
    fun v ↦ ((hW.summable_shift v).mul_left _).congr fun m ↦ (hterm v m).symm
  have htsum : ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      |seriesToSeriesMatrix (rieszMatrix q) (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) =
      (partialSum q v * |μ (v + 1)| * rieszWeightSeq q k v) ^ k := fun v ↦ by
    have hQv : 0 ≤ partialSum q v * |μ (v + 1)| :=
      mul_nonneg (partialSum_pos_of_pos hq v).le (abs_nonneg _)
    simp_rw [hterm v]
    rw [tsum_mul_left, ← rieszWeightSeq_rpow_eq hq hk0 v,
      Real.mul_rpow hQv (rieszWeightSeq_nonneg hq k v)]
  have hiff := riesz_power_bound_iff hk0 (u := fun v ↦ partialSum q v * |μ (v + 1)| *
      rieszWeightSeq q k v) (b := fun _ ↦ 1)
    (fun v ↦ mul_nonneg (mul_nonneg (partialSum_pos_of_pos hq v).le (abs_nonneg _))
      (rieszWeightSeq_nonneg hq k v))
    fun _ ↦ zero_le_one
  simp only [Real.one_rpow, mul_one] at hiff
  simp_rw [htsum, and_iff_right hcol_sum]
  exact hiff

/-! ### Section 5: Cesàro `(C, 1)` & harmonic-factor witness and printed-ratio refutation -/

/-- The Cesàro `(C, 1)` Riesz weight sequence `p_n = 1`. -/
def cesaroWeight : ℕ → ℝ := fun _ ↦ 1

theorem cesaroWeight_def : cesaroWeight = fun _ ↦ 1 := (rfl)
@[simp, grind =] theorem cesaroWeight_apply (n : ℕ) : cesaroWeight n = 1 := (rfl)

/-- Strict positivity of `cesaroWeight`. -/
theorem cesaroWeight_pos (n : ℕ) : 0 < cesaroWeight n := zero_lt_one

/-- Closed form `partialSum cesaroWeight n = n + 1`. -/
@[simp] theorem partialSum_cesaroWeight (n : ℕ) : partialSum cesaroWeight n = (n : ℝ) + 1 := by
  induction n with
  | zero => norm_num [partialSum_zero, cesaroWeight_apply]
  | succ m ih => rw [partialSum_succ, ih, cesaroWeight_apply]; push_cast; ring

/-- `partialSum cesaroWeight` diverges to `+∞`. -/
theorem tendsto_partialSum_cesaroWeight :
    Tendsto (partialSum cesaroWeight) atTop atTop :=
  (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).congr fun n ↦
    (partialSum_cesaroWeight n).symm

private lemma cesaro_weight_term_le_step {k : ℝ} (hk : 1 ≤ k) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) ^ (k - 1) *
      (cesaroWeight (j + 1) /
        (partialSum cesaroWeight (j + 1) * partialSum cesaroWeight j)) ^ k ≤
      1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hj2 : 0 < (j : ℝ) + 2 := by positivity
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hP1 : partialSum cesaroWeight (j + 1) = (j : ℝ) + 2 := by
    rw [partialSum_cesaroWeight]; push_cast; ring
  rw [cesaroWeight_apply, hP1, partialSum_cesaroWeight, hcast,
    Real.div_rpow zero_le_one (mul_nonneg hj2.le hj1.le), Real.one_rpow,
    Real.mul_rpow hj2.le hj1.le]
  have hrpow_split : ((j : ℝ) + 1) ^ (k - 1) / (((j : ℝ) + 2) ^ k * ((j : ℝ) + 1) ^ k) =
      1 / (((j : ℝ) + 1) * ((j : ℝ) + 2) ^ k) := by
    have hsub : ((j : ℝ) + 1) ^ k = ((j : ℝ) + 1) ^ (k - 1) * ((j : ℝ) + 1) := by
      rw [← Real.rpow_add_one hj1.ne', sub_add_cancel]
    rw [hsub]
    field_simp [(Real.rpow_pos_of_pos hj1 _).ne', hj1.ne', (Real.rpow_pos_of_pos hj2 k).ne']
  have hge : (j : ℝ) + 2 ≤ ((j : ℝ) + 2) ^ k := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (j : ℝ) + 2) hk
  have hstep : 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by field_simp [hj1.ne', hj2.ne']; ring
  rw [mul_one_div, hrpow_split, ← hstep]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hj1 hj2)
    (mul_le_mul_of_nonneg_left hge hj1.le)

private lemma sum_range_cesaro_weight_le {k : ℝ} (hk : 1 ≤ k) (n N : ℕ) :
    ∑ m ∈ Finset.range N, ((n + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      (cesaroWeight (n + 1 + m) /
        (partialSum cesaroWeight (n + 1 + m) * partialSum cesaroWeight (n + m))) ^ k ≤
      1 / ((n : ℝ) + 1) := by
  refine (Finset.sum_le_sum (g := fun m : ℕ ↦ 1 / (((n + m : ℕ) : ℝ) + 1) -
      1 / (((n + (m + 1) : ℕ) : ℝ) + 1)) fun m _ ↦ ?_).trans ?_
  · rw [show n + 1 + m = (n + m) + 1 by omega]
    convert cesaro_weight_term_le_step hk (n + m) using 2; push_cast; ring
  · rw [Finset.sum_range_sub' (fun m : ℕ ↦ 1 / (((n + m : ℕ) : ℝ) + 1)) N, Nat.add_zero]
    linarith [show (0 : ℝ) ≤ 1 / (((n + N : ℕ) : ℝ) + 1) by positivity]

/-- For every `1 ≤ k`, `cesaroWeight` satisfies `IsRieszWeightSummable cesaroWeight k`. -/
theorem isRieszWeightSummable_cesaroWeight {k : ℝ} (hk : 1 ≤ k) :
    IsRieszWeightSummable cesaroWeight k := by
  rw [isRieszWeightSummable_def]
  refine summable_of_sum_range_le (c := 1) (fun m ↦ by
      have h := riesz_weight_term_nonneg cesaroWeight_pos k 0 m
      rwa [Nat.zero_add, Nat.zero_add, Nat.add_comm 1 m] at h) fun N ↦ by
    have h := sum_range_cesaro_weight_le hk 0 N
    simp only [Nat.cast_zero, zero_add, div_one] at h
    exact (Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_comm m 1]).le.trans h

/-- Upper bound on Sarıgöl's weight sequence for `cesaroWeight`: for every `1 ≤ k` and `n : ℕ`,
`rieszWeightSeq cesaroWeight k n ≤ (1 / (n + 1)) ^ (1 / k)`. -/
theorem rieszWeightSeq_cesaroWeight_le {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    rieszWeightSeq cesaroWeight k n ≤ (1 / ((n : ℝ) + 1)) ^ (1 / k) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hsh := (isRieszWeightSummable_cesaroWeight hk).summable_shift n
  have htsum_le := hsh.tsum_le_of_sum_range_le (sum_range_cesaro_weight_le hk n)
  rw [rieszWeightSeq_def]
  exact Real.rpow_le_rpow (tsum_nonneg (riesz_weight_term_nonneg cesaroWeight_pos k n))
    htsum_le (one_div_nonneg.2 hk0.le)

/-- The harmonic summability-factor sequence `μ_n = 1 / (n + 1)`. -/
noncomputable def harmonicFactor (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem harmonicFactor_def (n : ℕ) : harmonicFactor n = 1 / ((n : ℝ) + 1) := (rfl)
@[simp, grind =] theorem harmonicFactor_apply (n : ℕ) : harmonicFactor n = 1 / ((n : ℝ) + 1) :=
  (rfl)

/-- Non-vacuity witness on the intended domain: for every `1 ≤ k`, `p = q = cesaroWeight` and
`μ = harmonicFactor` satisfy all standing Riesz hypotheses (`0 < p n`, `0 < q n`, `P_n → ∞`,
`Q_n → ∞`, `IsRieszWeightSummable q k`) together with Riesz factor conditions `(a)`, `(b)`, `(c)`.
-/
theorem cesaro_harmonicFactor_witness {k : ℝ} (hk : 1 ≤ k) :
    (∀ n, 0 < cesaroWeight n) ∧ Tendsto (partialSum cesaroWeight) atTop atTop ∧
      IsRieszWeightSummable cesaroWeight k ∧
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |harmonicFactor n| ≤ C * ((n : ℝ) ^ (1 / k - 1) *
        (cesaroWeight n * partialSum cesaroWeight n /
          (cesaroWeight n * partialSum cesaroWeight n)))) ∧
      (∃ C : ℝ, ∀ n : ℕ, rieszWeightSeq cesaroWeight k n *
        |fwdDelta (fun j ↦ rieszLagPartialSum cesaroWeight j * harmonicFactor j) n| ≤
          C * (cesaroWeight n / partialSum cesaroWeight n)) ∧
      (∃ C : ℝ, ∀ n : ℕ, partialSum cesaroWeight n * |harmonicFactor (n + 1)| *
        rieszWeightSeq cesaroWeight k n ≤ C) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hW_le1 : ∀ n : ℕ, rieszWeightSeq cesaroWeight k n ≤ 1 := fun n ↦
    (rieszWeightSeq_cesaroWeight_le hk n).trans (Real.rpow_le_one (by positivity)
      ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).2 (by linarith)) (by positivity))
  refine ⟨cesaroWeight_pos, tendsto_partialSum_cesaroWeight,
    isRieszWeightSummable_cesaroWeight hk, ?_, ?_, ?_⟩
  · refine ⟨1, fun n hn ↦ ?_⟩
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    rw [harmonicFactor_apply, abs_of_pos (div_pos zero_lt_one hn1), cesaroWeight_apply,
      partialSum_cesaroWeight]
    simp only [one_mul, div_self hn1.ne', mul_one]
    have hle_inv : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hle_inv.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn)
      (by linarith [show 0 ≤ 1 / k by positivity]))
  · refine ⟨1, fun n ↦ ?_⟩
    have hdelta : |fwdDelta (fun j ↦ rieszLagPartialSum cesaroWeight j * harmonicFactor j) n| ≤
        1 / ((n : ℝ) + 1) := by
      cases n with
      | zero =>
        rw [fwdDelta_apply, rieszLagPartialSum_zero, zero_mul, rieszLagPartialSum_succ,
          partialSum_cesaroWeight, harmonicFactor_apply]; norm_num
      | succ m =>
        have hm2 : 0 < (m : ℝ) + 2 := by positivity
        have hm3 : 0 < (m : ℝ) + 3 := by positivity
        have hval : fwdDelta (fun j ↦ rieszLagPartialSum cesaroWeight j * harmonicFactor j)
            (m + 1) = -1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
          rw [fwdDelta_apply, rieszLagPartialSum_succ, rieszLagPartialSum_succ,
            partialSum_cesaroWeight, partialSum_cesaroWeight, harmonicFactor_apply,
            harmonicFactor_apply]
          push_cast; field_simp [hm2.ne', hm3.ne']; ring
        rw [hval, abs_div, abs_neg, abs_one, abs_of_pos (mul_pos hm2 hm3)]; push_cast
        exact one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (m : ℝ) + 1 + 1) (by nlinarith)
    simpa only [cesaroWeight_apply, partialSum_cesaroWeight] using
      mul_le_mul (hW_le1 n) hdelta (abs_nonneg _) zero_le_one
  · refine ⟨1, fun n ↦ ?_⟩
    have hn2 : 0 < (n : ℝ) + 2 := by positivity
    have hprod_le : partialSum cesaroWeight n * |harmonicFactor (n + 1)| ≤ 1 := by
      rw [partialSum_cesaroWeight, harmonicFactor_apply]; push_cast
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, abs_of_pos (div_pos zero_lt_one hn2),
        mul_one_div]
      exact (div_le_one hn2).2 (by linarith)
    simpa only [one_mul] using mul_le_mul hprod_le (hW_le1 n)
      (rieszWeightSeq_nonneg cesaroWeight_pos k n) zero_le_one

/-- The dyadic Riesz weight sequence `p_n = 2^n`. -/
def dyadicWeight (n : ℕ) : ℝ := (2 : ℝ) ^ n
theorem dyadicWeight_def (n : ℕ) : dyadicWeight n = (2 : ℝ) ^ n := (rfl)
@[simp, grind =] theorem dyadicWeight_apply (n : ℕ) : dyadicWeight n = (2 : ℝ) ^ n := (rfl)
/-- Strict positivity of `dyadicWeight`. -/
theorem dyadicWeight_pos (n : ℕ) : 0 < dyadicWeight n := by rw [dyadicWeight_apply]; positivity
/-- Closed form `partialSum dyadicWeight n = 2^{n+1} - 1`. -/
@[simp] theorem partialSum_dyadicWeight (n : ℕ) :
    partialSum dyadicWeight n = (2 : ℝ) ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num [partialSum_zero, dyadicWeight_apply]
  | succ m ih => rw [partialSum_succ, ih, dyadicWeight_apply]; ring
/-- `partialSum dyadicWeight` diverges to `+∞`. -/
theorem tendsto_partialSum_dyadicWeight : Tendsto (partialSum dyadicWeight) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  rw [partialSum_dyadicWeight]
  induction n with
  | zero => norm_num
  | succ m ih =>
    push_cast; rw [pow_succ (2 : ℝ) (m + 1)]
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) from one_le_pow₀ (by norm_num)]

private lemma partialSum_dyadicWeight_pos (n : ℕ) : 0 < (2 : ℝ) ^ (n + 1) - 1 := by
  linarith [show (1 : ℝ) < (2 : ℝ) ^ (n + 1) from one_lt_pow₀ (by norm_num) (by omega)]
private lemma partialSum_dyadicWeight_div_le_two (n : ℕ) :
    ((2 : ℝ) ^ (n + 1) - 1) / (2 : ℝ) ^ n ≤ 2 := by
  rw [div_le_iff₀ (by positivity), pow_succ]; linarith

private lemma fwdDelta_rieszLagPartialSum_cesaroWeight (v : ℕ) :
    fwdDelta (fun j ↦ rieszLagPartialSum cesaroWeight j) v = -1 := by
  have hstep := rieszLagPartialSum_succ_sub cesaroWeight v
  rw [cesaroWeight_apply] at hstep
  rw [fwdDelta_apply, show rieszLagPartialSum cesaroWeight v -
    rieszLagPartialSum cesaroWeight (v + 1) =
    -(rieszLagPartialSum cesaroWeight (v + 1) - rieszLagPartialSum cesaroWeight v) by ring, hstep]

private lemma dyadic_cesaro_factorDecompTerm1_abs_le (a : ℕ → ℝ) (n : ℕ) :
    |factorDecompTerm1 (rieszMatrix dyadicWeight) (rieszMatrix cesaroWeight) a constOneSeq
        (n + 1)| ≤
      (2 / ((n : ℝ) + 2)) *
          |barDelta (matrixTransform (rieszMatrix dyadicWeight) (partialSum a)) (n + 1)| +
        ∑ v ∈ Finset.Ico 1 (n + 1), ((2 + ((v : ℝ) + 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 1))) *
          |barDelta (matrixTransform (rieszMatrix dyadicWeight) (partialSum a)) v| := by
  let dx : ℕ → ℝ := barDelta (matrixTransform (rieszMatrix dyadicWeight) (partialSum a))
  have hP := isPositiveNormalMatrix_rieszMatrix dyadicWeight_pos
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hn2 : 0 < (n : ℝ) + 2 := by positivity
  have hcast2 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have hdiag_le : |rieszMatrix cesaroWeight (n + 1) (n + 1) *
      (constOneSeq : ℕ → ℝ) (n + 1) / rieszMatrix dyadicWeight (n + 1) (n + 1)| ≤
      2 / ((n : ℝ) + 2) := by
    have hp_pos : 0 < (2 : ℝ) ^ (n + 1) := by positivity
    have hP_pos := partialSum_dyadicWeight_pos (n + 1)
    rw [rieszMatrix_diag, rieszMatrix_diag, cesaroWeight_apply, partialSum_cesaroWeight,
      dyadicWeight_apply, partialSum_dyadicWeight, constOneSeq_apply, mul_one, hcast2,
      abs_of_pos (div_pos (div_pos zero_lt_one hn2) (div_pos hp_pos hP_pos)),
      show (1 / ((n : ℝ) + 2)) / ((2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 2) - 1)) =
        (((2 : ℝ) ^ (n + 2) - 1) / (2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 2) by
        field_simp [hn2.ne', hp_pos.ne', hP_pos.ne']]
    exact div_le_div_of_nonneg_right (partialSum_dyadicWeight_div_le_two (n + 1)) hn2.le
  have hsum_combine : (∑ v ∈ Finset.Ico 1 (n + 1),
      (fwdDelta (fun j ↦ seriesToSeriesMatrix (rieszMatrix cesaroWeight) (n + 1) j *
        (constOneSeq : ℕ → ℝ) j) v / rieszMatrix dyadicWeight v v) * dx v) +
      (∑ v ∈ Finset.Ico 1 (n + 1),
        seriesToSeriesMatrix (rieszMatrix cesaroWeight) (n + 1) (v + 1) *
          (constOneSeq : ℕ → ℝ) (v + 1) *
          ((rieszMatrix dyadicWeight v v - rieszMatrix dyadicWeight (v + 1) v) /
            (rieszMatrix dyadicWeight v v * rieszMatrix dyadicWeight (v + 1) (v + 1))) * dx v) =
      ∑ v ∈ Finset.Ico 1 (n + 1),
        ((fwdDelta (fun j ↦ seriesToSeriesMatrix (rieszMatrix cesaroWeight) (n + 1) j) v /
            rieszMatrix dyadicWeight v v) +
          seriesToSeriesMatrix (rieszMatrix cesaroWeight) (n + 1) (v + 1)) * dx v := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hprod_ne := mul_ne_zero (hP.diag_pos v).ne' (hP.diag_pos (v + 1)).ne'
    simp only [constOneSeq_apply, mul_one]
    rw [rieszMatrix_diag_sub_succ_eq dyadicWeight_pos v, div_self hprod_ne, mul_one]; ring
  dsimp only [dx] at hsum_combine
  rw [factorDecompTerm1_def, add_assoc, hsum_combine]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdiag_le (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
    obtain ⟨_, hvn⟩ := Finset.mem_Ico.1 hv
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    have hf := fwdDelta_seriesToSeriesMatrix_rieszMatrix_mul_eq cesaroWeight_pos (fun _ ↦ 1) hvn
    simp only [mul_one, Nat.add_sub_cancel, fwdDelta_rieszLagPartialSum_cesaroWeight,
      cesaroWeight_apply, partialSum_cesaroWeight, hcast2] at hf
    have hb_exact : seriesToSeriesMatrix (rieszMatrix cesaroWeight) (n + 1) (v + 1) =
        ((v : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
      rw [seriesToSeriesMatrix_rieszMatrix_eq cesaroWeight_pos (Nat.succ_pos v) hvn,
        show (v + 1) - 1 = v by omega, Nat.add_sub_cancel, cesaroWeight_apply, one_mul,
        partialSum_cesaroWeight, partialSum_cesaroWeight, partialSum_cesaroWeight, hcast2]
    have hvv_inv : |1 / rieszMatrix dyadicWeight v v| ≤ 2 := by
      rw [rieszMatrix_diag, dyadicWeight_apply, partialSum_dyadicWeight, one_div_div,
        abs_of_pos (div_pos (partialSum_dyadicWeight_pos v) (by positivity))]
      exact partialSum_dyadicWeight_div_le_two v
    rw [hf, mul_neg_one, neg_div, abs_neg, div_eq_mul_one_div, abs_mul, abs_div, abs_one,
      abs_of_pos (mul_pos hn2 hn1), hb_exact,
      abs_of_pos (div_pos (by positivity) (mul_pos hn2 hn1))]
    have := mul_le_mul_of_nonneg_left hvv_inv (div_nonneg zero_le_one (mul_nonneg hn2.le hn1.le))
    linarith [show (1 / (((n : ℝ) + 2) * ((n : ℝ) + 1))) * 2 +
      ((v : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) =
      (2 + ((v : ℝ) + 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) by ring]

private lemma sum_Ico_cesaro_step_le_three {v N : ℕ} (hv1 : 1 ≤ v) :
    (2 + ((v : ℝ) + 1)) * (∑ n ∈ Finset.Ico v N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) ≤ 3 := by
  have hv_pos : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.2 hv1
  by_cases hvN : v < N
  · have hbij : ∑ n ∈ Finset.Ico v N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        ∑ m ∈ Finset.range (N - v),
          (1 / (((v + m : ℕ) : ℝ) + 1) - 1 / (((v + (m + 1) : ℕ) : ℝ) + 1)) :=
      Finset.sum_bij (fun n _ ↦ n - v)
        (fun _ hn ↦ by rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega)
        (fun _ ha _ hb h ↦ by rw [Finset.mem_Ico] at ha hb; omega)
        (fun m hm ↦ ⟨v + m, by rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega, by omega⟩)
        fun m hm ↦ by
          have hvm : v ≤ m := (Finset.mem_Ico.1 hm).1
          rw [Nat.add_sub_of_le hvm, show v + (m - v + 1) = m + 1 by omega]; push_cast; ring
    rw [hbij, Finset.sum_range_sub' (fun m : ℕ ↦ 1 / (((v + m : ℕ) : ℝ) + 1)) (N - v),
      Nat.add_zero]
    have htel : 1 / ((v : ℝ) + 1) - 1 / (((v + (N - v) : ℕ) : ℝ) + 1) ≤ 1 / ((v : ℝ) + 1) := by
      linarith [show (0 : ℝ) ≤ 1 / (((v + (N - v) : ℕ) : ℝ) + 1) by positivity]
    exact (mul_le_mul_of_nonneg_left htel (by positivity)).trans
      (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
  · rw [Finset.Ico_eq_empty hvN, Finset.sum_empty, mul_zero]; norm_num

/-- Direct inclusion `|R, 2^n|_1 ⊆ |R, 1|_1` (`IsAbsRieszSummable dyadicWeight 1 a →
IsAbsRieszSummable cesaroWeight 1 a`), showing that the constant factor `μ = constOneSeq` maps
every `|R, 2^n|_1`-summable series to a `|C, 1|_1`-summable series. -/
theorem isAbsRieszSummable_cesaro_of_dyadic {a : ℕ → ℝ}
    (ha : IsAbsRieszSummable dyadicWeight 1 a) : IsAbsRieszSummable cesaroWeight 1 a := by
  rw [isAbsRieszSummable_def] at ha ⊢
  have hP := isPositiveNormalMatrix_rieszMatrix dyadicWeight_pos
  have hQ := isPositiveNormalMatrix_rieszMatrix cesaroWeight_pos
  let dx : ℕ → ℝ := barDelta (matrixTransform (rieszMatrix dyadicWeight) (partialSum a))
  have hdx_sum : Summable fun r : ℕ ↦ |dx r| := by
    simpa [dx, memL1Seq_def, Real.norm_eq_abs] using
      (isAbsMatrixSummable_one_iff_memL1Seq (rieszMatrix dyadicWeight) a).1 ha
  let dy : ℕ → ℝ := barDelta (matrixTransform (rieszMatrix cesaroWeight) (partialSum a))
  have hdy_le : ∀ n : ℕ, |dy (n + 1)| ≤ (2 / ((n : ℝ) + 2)) * |dx (n + 1)| +
      ∑ v ∈ Finset.Ico 1 (n + 1),
        ((2 + ((v : ℝ) + 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 1))) * |dx v| := fun n ↦ by
    have hmul : (fun i ↦ a i * (constOneSeq : ℕ → ℝ) i) = a := by ext i; simp
    have hd := barDelta_mul_series_decomp_of_row_one hP.isTriangleMatrix
      (seriesToSeqMatrix_rieszMatrix_zero dyadicWeight_pos) hQ.isLowerTriangular
      (seriesToSeqMatrix_rieszMatrix_zero cesaroWeight_pos) a constOneSeq (Nat.succ_pos n)
    rw [hmul, factorDecompTerm2_rieszMatrix_eq_zero dyadicWeight_pos, add_zero] at hd
    dsimp only [dy, dx]; rw [hd]; exact dyadic_cesaro_factorDecompTerm1_abs_le a n
  rw [isAbsMatrixSummable_def, show (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) - 1) *
      |dy (n + 1)| ^ (1 : ℝ)) = fun n : ℕ ↦ |dy (n + 1)| by
    ext n; rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]]
  refine summable_of_sum_range_le (c := 5 * ∑' r : ℕ, |dx r|) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
  have hpart1 : ∑ n ∈ Finset.range N, (2 / ((n : ℝ) + 2)) * |dx (n + 1)| ≤
      2 * ∑' r : ℕ, |dx r| :=
    (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
      (div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)) (abs_nonneg _)).trans <| by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (((summable_nat_add_iff 1).2 hdx_sum).sum_le_tsum _
        fun _ _ ↦ abs_nonneg _) zero_le_two).trans
        (by rw [hdx_sum.tsum_eq_zero_add]; linarith [abs_nonneg (dx 0)])
  have hpart2 : ∑ n ∈ Finset.range N, ∑ v ∈ Finset.Ico 1 (n + 1),
      ((2 + ((v : ℝ) + 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 1))) * |dx v| ≤
      3 * ∑' r : ℕ, |dx r| := by
    have hpad : ∀ n ∈ Finset.range N, ∑ v ∈ Finset.Ico 1 (n + 1),
        ((2 + ((v : ℝ) + 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 1))) * |dx v| =
        ∑ v ∈ Finset.Ico 1 (N + 1), if v ≤ n then
          ((2 + ((v : ℝ) + 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 1))) * |dx v| else 0 := fun n hn ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      have := Finset.mem_range.1 hn; ext v; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun v ↦ |dx v| * 3) fun v hv ↦ ?_).trans ?_
    · rw [← Finset.sum_filter, show (Finset.range N).filter (fun n ↦ v ≤ n) = Finset.Ico v N by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
      have hstep : ∑ n ∈ Finset.Ico v N,
          ((2 + ((v : ℝ) + 1)) / (((n : ℝ) + 2) * ((n : ℝ) + 1))) * |dx v| =
          |dx v| * ((2 + ((v : ℝ) + 1)) *
            ∑ n ∈ Finset.Ico v N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0), (by positivity : ((n : ℝ) + 2) ≠ 0)]; ring
      rw [hstep]
      exact mul_le_mul_of_nonneg_left (sum_Ico_cesaro_step_le_three (Finset.mem_Ico.1 hv).1)
        (abs_nonneg _)
    · rw [show (∑ v ∈ Finset.Ico 1 (N + 1), |dx v| * 3) =
        3 * ∑ v ∈ Finset.Ico 1 (N + 1), |dx v| by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      exact mul_le_mul_of_nonneg_left (hdx_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _) (by norm_num)
  have htot := Finset.sum_le_sum (s := Finset.range N) fun n _ ↦ hdy_le n
  rw [Finset.sum_add_distrib] at htot; linarith

/-- Counterexample refuting the reciprocal Riesz diagonal-ratio bound
`|μ_n| = O(n^{1/k - 1} * q_n P_n / (p_n Q_n))`: at `k = 1`, for `p = dyadicWeight` (`p_n = 2^n`,
`P_n → ∞`), `q = cesaroWeight` (`q_n = 1`, `Q_n → ∞`), and `μ = constOneSeq` (`μ_n = 1`), all
standing Riesz hypotheses hold, every `|R, p_n|_1`-summable series `∑ a_n` produces an
`|R, q_n|_1`-summable series `∑ a_n μ_n`, and the true diagonal-ratio
`|μ_n| = O(n^{1/1 - 1} * p_n Q_n / (q_n P_n))`, forward-difference, and shifted-multiplier bounds
all hold, whereas `|μ_n| = O(n^{1/1 - 1} * q_n P_n / (p_n Q_n))` is false. -/
theorem dyadic_cesaro_constOne_counterexample_printed_ratio :
    (∀ n, 0 < dyadicWeight n) ∧ (∀ n, 0 < cesaroWeight n) ∧
      Tendsto (partialSum dyadicWeight) atTop atTop ∧
      Tendsto (partialSum cesaroWeight) atTop atTop ∧
      IsRieszWeightSummable cesaroWeight 1 ∧
      (∀ a : ℕ → ℝ, IsAbsRieszSummable dyadicWeight 1 a →
        IsAbsRieszSummable cesaroWeight 1 (fun n ↦ a n * (constOneSeq : ℕ → ℝ) n)) ∧
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(constOneSeq : ℕ → ℝ) n| ≤ C * ((n : ℝ) ^ ((1 : ℝ) / 1 - 1) *
        (dyadicWeight n * partialSum cesaroWeight n /
          (cesaroWeight n * partialSum dyadicWeight n)))) ∧
      (∃ C : ℝ, ∀ n : ℕ, rieszWeightSeq cesaroWeight 1 n *
        |fwdDelta (fun j ↦ rieszLagPartialSum cesaroWeight j * (constOneSeq : ℕ → ℝ) j) n| ≤
          C * (dyadicWeight n / partialSum dyadicWeight n)) ∧
      (∃ C : ℝ, ∀ n : ℕ, partialSum cesaroWeight n * |(constOneSeq : ℕ → ℝ) (n + 1)| *
        rieszWeightSeq cesaroWeight 1 n ≤ C) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(constOneSeq : ℕ → ℝ) n| ≤ C * ((n : ℝ) ^ ((1 : ℝ) / 1 - 1) *
        (cesaroWeight n * partialSum dyadicWeight n /
          (dyadicWeight n * partialSum cesaroWeight n))) := by
  refine ⟨dyadicWeight_pos, cesaroWeight_pos, tendsto_partialSum_dyadicWeight,
    tendsto_partialSum_cesaroWeight, isRieszWeightSummable_one_of_pos cesaroWeight_pos,
    fun a ha ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [constOneSeq_apply, mul_one] using isAbsRieszSummable_cesaro_of_dyadic ha
  · refine ⟨2, fun n _ ↦ ?_⟩
    rw [constOneSeq_apply, abs_one, div_self one_ne_zero, sub_self, Real.rpow_zero, one_mul,
      dyadicWeight_apply, partialSum_cesaroWeight, cesaroWeight_apply, one_mul,
      partialSum_dyadicWeight, ← mul_div_assoc, le_div_iff₀ (partialSum_dyadicWeight_pos n),
      pow_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) n,
      show (1 : ℝ) ≤ (2 : ℝ) ^ n from one_le_pow₀ (by norm_num)]
  · refine ⟨2, fun n ↦ ?_⟩
    simp only [rieszWeightSeq_one_eq cesaroWeight_pos tendsto_partialSum_cesaroWeight n,
      partialSum_cesaroWeight, constOneSeq_apply, mul_one, fwdDelta_rieszLagPartialSum_cesaroWeight,
      abs_neg, abs_one, dyadicWeight_apply, partialSum_dyadicWeight]
    exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans
      (by rw [← mul_div_assoc, le_div_iff₀ (partialSum_dyadicWeight_pos n), pow_succ]; linarith)
  · refine ⟨1, fun n ↦ ?_⟩
    rw [rieszWeightSeq_one_eq cesaroWeight_pos tendsto_partialSum_cesaroWeight n,
      constOneSeq_apply, abs_one, mul_one,
      mul_one_div_cancel (partialSum_pos_of_pos cesaroWeight_pos n).ne']
  · rintro ⟨C, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * C) 1)
    have hN1 : 1 ≤ N := by exact_mod_cast ((le_max_right (2 * C) 1).trans_lt hN).le
    have hN_gt : 2 * C < N := (le_max_left (2 * C) 1).trans_lt hN
    have hle := hC N hN1
    rw [constOneSeq_apply, abs_one, div_self one_ne_zero, sub_self, Real.rpow_zero, one_mul,
      cesaroWeight_apply, one_mul, partialSum_dyadicWeight, dyadicWeight_apply,
      partialSum_cesaroWeight] at hle
    have hp_pos : 0 < (2 : ℝ) ^ N := by positivity
    have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
    rcases le_or_gt C 0 with hC0 | hCpos
    · linarith [mul_nonpos_of_nonpos_of_nonneg hC0
        (div_nonneg (partialSum_dyadicWeight_pos N).le (mul_nonneg hp_pos.le hN1_pos.le))]
    · have hratio_le : ((2 : ℝ) ^ (N + 1) - 1) / ((2 : ℝ) ^ N * ((N : ℝ) + 1)) ≤
          2 / ((N : ℝ) + 1) := by
        rw [div_le_div_iff₀ (mul_pos hp_pos hN1_pos) hN1_pos, pow_succ]; nlinarith
      linarith [(mul_le_mul_of_nonneg_left hratio_le hCpos.le).trans_lt
        (by rw [show C * (2 / ((N : ℝ) + 1)) = (2 * C) / ((N : ℝ) + 1) by ring]
            exact (div_lt_one hN1_pos).2 (by linarith))]

end Papers.arxiv_1103_0617
