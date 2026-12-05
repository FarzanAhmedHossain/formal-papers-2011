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
public import Papers.arxiv_1103_0617.Errata
public import Papers.arxiv_1103_0617.MainTheorem
public import Papers.arxiv_1103_0617.RieszMatrix

/-!
# On the Absolute Matrix Summability Factors (`arXiv:1103.0617v1`)

Formalization under standard Lean axioms of H. S. Özarslan and T. Arı,
*On the absolute matrix summability factors* (`arXiv:1103.0617v1`, 2011).

## Mathematical scope and structure

Given an infinite series $\sum a_n$ with partial sums $(s_n)$, a lower-triangular normal matrix
$A = (a_{n,v})$, and a real exponent $k \ge 1$, the series $\sum a_n$ is summable $|A|_k$ when
$\sum_{n=1}^\infty n^{k-1} |\bar{\Delta} A_n(s)|^k < \infty$. This formalization develops the
functional-analytic BK-space domain theory, necessity, repaired sufficiency, sharp
$(\ell_1, \ell_k)$ characterizations, and Riesz weighted-mean specializations of the paper:

* `Papers.«arxiv-1103.0617».Defs`: sequence partial sums and backward/forward differences
  (`Papers.«arxiv-1103.0617».partialSum`, `Papers.«arxiv-1103.0617».barDelta`,
  `Papers.«arxiv-1103.0617».fwdDelta`), positive normal matrices
  (`Papers.«arxiv-1103.0617».IsPositiveNormalMatrix`), series-to-sequence and series-to-series
  matrices $\bar{A}$ and $\hat{A}$ (`Papers.«arxiv-1103.0617».seriesToSeqMatrix`,
  `Papers.«arxiv-1103.0617».seriesToSeriesMatrix`), normal inverse formulas via
  `SequenceSpace.triMatrixInv`, the factored-series difference decomposition
  (`Papers.«arxiv-1103.0617».factorDecompTerm1`, `Papers.«arxiv-1103.0617».factorDecompTerm2`,
  `Papers.«arxiv-1103.0617».barDelta_mul_series_decomp_of_row_one`), the Banach BK-space
  `Papers.«arxiv-1103.0617».AbsSummableBKSpace` of $|A|_k$-summable series, and test-sequence
  $\ell^1$ bounds.
* `Papers.«arxiv-1103.0617».MainTheorem`: Maddox's $(\ell_1, \ell_k)$ criterion for vanishing-row-0
  matrices (`Papers.«arxiv-1103.0617».memMatrixClass_l1_memLpSeq_iff_row_zero`), Closed-Graph
  continuity of multiplier operators between $|A|_1$ and $|B|_k$ BK-spaces
  (`Papers.«arxiv-1103.0617».absSummableFactorCLM`,
  `Papers.«arxiv-1103.0617».exists_norm_bound_of_absMatrixSummable_factor`), necessity of
  conditions (9)–(11) (`Papers.«arxiv-1103.0617».absMatrixSummable_factors_necessary`), repaired
  sufficiency under condition (16) with weighted $k$-th power summability of
  $b_{n,n} |\lambda_n| / a_{n,n}$
  (`Papers.«arxiv-1103.0617».absMatrixSummable_factors_sufficient_of_eq16_summable`), the sharp
  general equivalence via `Papers.«arxiv-1103.0617».factorTailMatrix`
  (`Papers.«arxiv-1103.0617».absMatrixSummable_factors_iff`), and the unconditional equivalence
  with conditions (9)–(11) when $\hat{A}'$ is bidiagonal
  (`Papers.«arxiv-1103.0617».absMatrixSummable_factors_iff_of_bidiag_inv`).
* `Papers.«arxiv-1103.0617».RieszMatrix`: Riesz weighted-mean matrices $(R, p_n)$ and $|R, p_n|_k$
  summability (`Papers.«arxiv-1103.0617».rieszMatrix`,
  `Papers.«arxiv-1103.0617».IsAbsRieszSummable`), closed-form bidiagonal inverse of $\hat{R}$
  (`Papers.«arxiv-1103.0617».triMatrixInv_seriesToSeriesMatrix_rieszMatrix_eq`), Sarıgöl's weight
  sequence $W_n$ (`Papers.«arxiv-1103.0617».rieszWeightSeq`), equivalence of conditions (9)–(11)
  with Riesz conditions (a)–(c), the Cesàro $(C, 1)$ and harmonic-factor non-vacuity witness
  (`Papers.«arxiv-1103.0617».cesaro_harmonicFactor_witness`), and a counterexample to the inverted
  diagonal ratio printed in Section 1
  (`Papers.«arxiv-1103.0617».dyadic_cesaro_constOne_counterexample_printed_ratio`).
* `Papers.«arxiv-1103.0617».Errata`: explicit counterexample on genuine positive normal matrices at
  $k = 1$, $\lambda_n = 1$ satisfying conditions (9)–(16) simultaneously while $|A|_1$ summability
  fails to imply $|B|_1$ summability
  (`Papers.«arxiv-1103.0617».not_absMatrixSummable_factors_of_eqs_9_to_16`), and a formalization
  note on the $n = 0$ weight in equation (19)
  (`Papers.«arxiv-1103.0617».errata_eq19_zero_weight_not_definite`).
* This umbrella module additionally combines `MainTheorem` and `RieszMatrix` to export Sarıgöl's
  necessary-and-sufficient characterization of $(|R, p_n|_1, |R, q_n|_k)$ summability factors
  (`Papers.«arxiv-1103.0617».sarigol_absRieszSummable_factors_iff`) and its concrete Cesàro $(C, 1)$
  specialization (`Papers.«arxiv-1103.0617».cesaro_harmonicFactor_isAbsRieszSummable`).

## Main declarations

* `Papers.«arxiv-1103.0617».sarigol_absRieszSummable_factors_iff`: Sarıgöl's characterization of
  multiplier sequences mapping $|R, p_n|_1$-summable series to $|R, q_n|_k$-summable series
  ($k \ge 1$).
* `Papers.«arxiv-1103.0617».cesaro_harmonicFactor_isAbsRieszSummable`: for every $k \ge 1$ and
  every $|C, 1|_1$-summable series $\sum a_n$, the factored series $\sum a_n / (n + 1)$ is
  $|C, 1|_k$-summable.

## Source correspondence

* `main.tex` (`arXiv:1103.0617v1`):
  - Section 1, eqs. (1)–(2) and Riesz definitions: `Papers.«arxiv-1103.0617».Defs`,
    `Papers.«arxiv-1103.0617».RieszMatrix`.
  - Section 1, Theorem A, eq. (3) and Section 2, lines 149–150:
    `Papers.«arxiv-1103.0617».sarigol_absRieszSummable_factors_iff`,
    `Papers.«arxiv-1103.0617».cesaro_harmonicFactor_isAbsRieszSummable`.
  - Section 1, Lemma, eq. (4): `PaperLib.Analysis.SequenceSpace.LpMatrixClass`,
    `Papers.«arxiv-1103.0617».memMatrixClass_l1_memLpSeq_iff_row_zero`.
  - Section 2, eqs. (5)–(27) and main Theorem: `Papers.«arxiv-1103.0617».Defs`,
    `Papers.«arxiv-1103.0617».MainTheorem`, `Papers.«arxiv-1103.0617».Errata`.

## Formalization Notes

* **Sufficiency in Section 2 (`arXiv:1103.0617v1`, lines 137–148 and eqs. (26)–(27))**: condition
  (9) bounds individual terms $n^{1 - 1/k} b_{n,n} |\lambda_n| / a_{n,n} = O(1)$ rather than the
  column series $\sum_{n=r+2}^\infty n^{k-1} (b_{n,n} |\lambda_n| / a_{n,n})^k$ in equation (27);
  refuted by `Papers.«arxiv-1103.0617».not_absMatrixSummable_factors_of_eqs_9_to_16` and repaired
  in `Papers.«arxiv-1103.0617».absMatrixSummable_factors_sufficient_of_eq16_summable`,
  `Papers.«arxiv-1103.0617».absMatrixSummable_factors_iff`, and
  `Papers.«arxiv-1103.0617».absMatrixSummable_factors_iff_of_bidiag_inv`.
* **Diagonal ratio in Section 1, Theorem A, condition (a) (`arXiv:1103.0617v1`, line 59)**:
  printed with inverted fraction $\frac{q_n P_n}{p_n Q_n}$ instead of
  $\frac{a_{n,n}}{b_{n,n}} = \frac{p_n Q_n}{q_n P_n}$; refuted by
  `Papers.«arxiv-1103.0617».dyadic_cesaro_constOne_counterexample_printed_ratio` and repaired in
  `Papers.«arxiv-1103.0617».sarigol_absRieszSummable_factors_iff`.
* See `Papers/arxiv-1103.0617/README.md` (`## Formalization Notes`) for full details and minor
  typographical notes.
-/

public section

open SequenceSpace

namespace Papers.arxiv_1103_0617

/-- **Sarıgöl's absolute Riesz summability-factor characterization**: for $k \ge 1$ and positive
weight sequences $p, q$ such that `IsRieszWeightSummable q k` holds ($W_n < \infty$), a multiplier
sequence $\mu$ maps every $|R, p_n|_1$-summable series $\sum a_n$ to an $|R, q_n|_k$-summable
series $\sum a_n \mu_n$ if and only if $|\mu_n| = O(n^{1/k - 1} p_n Q_n / (q_n P_n))$,
$W_n |\Delta(Q_{n-1} \mu_n)| = O(p_n / P_n)$, and $Q_n |\mu_{n+1}| W_n = O(1)$. -/
theorem sarigol_absRieszSummable_factors_iff {p q : ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n) (hW : IsRieszWeightSummable q k) (μ : ℕ → ℝ) :
    (∀ a : ℕ → ℝ, IsAbsRieszSummable p 1 a → IsAbsRieszSummable q k (fun n ↦ a n * μ n)) ↔
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        |μ n| ≤ C * ((n : ℝ) ^ (1 / k - 1) * (p n * partialSum q n / (q n * partialSum p n)))) ∧
      (∃ C : ℝ, ∀ n : ℕ,
        rieszWeightSeq q k n * |fwdDelta (fun j ↦ rieszLagPartialSum q j * μ j) n| ≤
          C * (p n / partialSum p n)) ∧
      (∃ C : ℝ, ∀ n : ℕ, partialSum q n * |μ (n + 1)| * rieszWeightSeq q k n ≤ C) := by
  simp_rw [isAbsRieszSummable_def]
  have hadj : ∃ C₁₅ : ℝ, ∀ n : ℕ,
      |rieszMatrix p n n - rieszMatrix p (n + 1) n| ≤
        C₁₅ * (rieszMatrix p n n * rieszMatrix p (n + 1) (n + 1)) := by
    refine ⟨1, fun n ↦ ?_⟩
    have hnn : 0 ≤ rieszMatrix p n n * rieszMatrix p (n + 1) (n + 1) :=
      mul_nonneg ((isPositiveNormalMatrix_rieszMatrix hp).diag_pos n).le
        ((isPositiveNormalMatrix_rieszMatrix hp).diag_pos (n + 1)).le
    rw [rieszMatrix_diag_sub_succ_eq hp n, abs_of_nonneg hnn, one_mul]
  rw [absMatrixSummable_factors_iff_of_bidiag_inv hk
    (isPositiveNormalMatrix_rieszMatrix hp) (isPositiveNormalMatrix_rieszMatrix hq)
    (rieszMatrix_col_antitone hp) (seriesToSeqMatrix_rieszMatrix_zero hp)
    (seriesToSeqMatrix_rieszMatrix_zero hq) hadj
    (fun v r hvr ↦ triMatrixInv_seriesToSeriesMatrix_rieszMatrix_of_add_two_le hp hvr) μ,
    rieszMatrix_diag_bound_iff hp hq k μ, rieszMatrix_fwdDelta_bound_iff hk hp hq hW μ,
    rieszMatrix_succ_col_bound_iff hk hq hW μ]

/-- Concrete intended-domain corollary: for every $k \ge 1$ and every $|C, 1|_1$-summable series
$\sum a_n$, the harmonically factored series $\sum a_n / (n + 1)$ is $|C, 1|_k$-summable. -/
theorem cesaro_harmonicFactor_isAbsRieszSummable {k : ℝ} (hk : 1 ≤ k) {a : ℕ → ℝ}
    (ha : IsAbsRieszSummable cesaroWeight 1 a) :
    IsAbsRieszSummable cesaroWeight k (fun n ↦ a n * harmonicFactor n) := by
  obtain ⟨hp, _, hW, ha', hb', hc'⟩ := cesaro_harmonicFactor_witness hk
  exact (sarigol_absRieszSummable_factors_iff hk hp hp hW harmonicFactor).2 ⟨ha', hb', hc'⟩ a ha

end Papers.arxiv_1103_0617
