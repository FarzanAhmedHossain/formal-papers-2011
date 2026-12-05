module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł J. Szabłowski, "Askey--Wilson
   Integral and its Generalizations", arXiv:1112.4830 (v3), https://arxiv.org/abs/1112.4830.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_4830.QHermite.Basic
public import Papers.arxiv_1112_4830.QHermite.SymmetricQPoly
public import Papers.arxiv_1112_4830.QHermite.ContinuousQHermite
public import Papers.arxiv_1112_4830.QHermite.CarlitzSeries
public import Papers.arxiv_1112_4830.QHermite.MehlerPoisson

/-!
# Continuous $q$-Hermite Polynomials, Symmetric $q$-Polynomials, and Carlitz Series

Re-export umbrella for the continuous $q$-Hermite, symmetric $q$-polynomial, and Carlitz
generating-series foundations of Paweł J. Szabłowski, *"Askey--Wilson Integral and its
Generalizations"* (`arXiv:1112.4830v3`), proved under standard Lean axioms:

1. `Papers.arxiv_1112_4830.QHermite.Basic`: $q$-binomial quotient formula, $q = 0$
   specializations, strict positivity on $(-1, 1)$ over $\mathbb{R}$, trinomial and absorption
   identities, uniform norm bounds, and Rogers--Szegő polynomials $w_n(x \mid q)$.
2. `Papers.arxiv_1112_4830.QHermite.SymmetricQPoly`: symmetric
   $q$-polynomials $S_n^{(k)}$, multi-index $q$-multinomial expansion, $q = 1$ specialization,
   bivariate shifts and recurrences, concatenation/splitting convolutions, permutation invariance,
   generating series, and supremum bounds.
3. `Papers.arxiv_1112_4830.QHermite.ContinuousQHermite`: continuous $q$-Hermite polynomials
   $h_n(x \mid q)$, trigonometric representation, $[-1, 1]$ uniform bound, Chebyshev $U_n$
   specialization at $q = 0$, $q \to 1^-$ Hermite limit, and Rogers--Carlitz linearization.
4. `Papers.arxiv_1112_4830.QHermite.CarlitzSeries`: Carlitz polynomials $\mu_n$,
   reciprocal inversions, homogeneous division-free single and double bivariate Carlitz generating
   series, and generating functions for $w_k(1 \mid q)$ and $w_k(1 \mid q)^2$.
5. `Papers.arxiv_1112_4830.QHermite.MehlerPoisson`: Poisson-kernel factors, Mehler--Poisson
   generating series, Carlitz shift polynomials $\zeta_{n, m}$ and $\lambda_{n, m}$, and the
   shifted Mehler--Carlitz generating series.

## Main declarations

* `Papers.arxiv_1112_4830.qBinom_eq_ite_qPochhammer_div`,
  `Papers.arxiv_1112_4830.qInt_zero_left`, `Papers.arxiv_1112_4830.qFactorial_zero_left`,
  `Papers.arxiv_1112_4830.qBinom_zero_left`, `Papers.arxiv_1112_4830.rogersSzegoPoly`,
  `Papers.arxiv_1112_4830.rogersSzego`.
* `Papers.arxiv_1112_4830.symQPoly`, `Papers.arxiv_1112_4830.symQPoly_eq_sum_multiIndex`,
  `Papers.arxiv_1112_4830.symQPoly_one_left`, `Papers.arxiv_1112_4830.symQPoly_split`,
  `Papers.arxiv_1112_4830.symQPoly_comp_perm`, `Papers.arxiv_1112_4830.hasSum_symQPoly`,
  `Papers.arxiv_1112_4830.not_hasSum_symQPoly_counterexample`,
  `Papers.arxiv_1112_4830.hasSum_symQPoly_one_left_real`,
  `Papers.arxiv_1112_4830.norm_symQPoly_le`, `Papers.arxiv_1112_4830.abs_symQPoly_le_sup'`.
* `Papers.arxiv_1112_4830.contQHermitePoly`, `Papers.arxiv_1112_4830.contQHermite`,
  `Papers.arxiv_1112_4830.contQHermite_cos_eq`,
  `Papers.arxiv_1112_4830.abs_contQHermite_le_rogersSzego_one`,
  `Papers.arxiv_1112_4830.contQHermitePoly_zero_eq_chebyshevU`,
  `Papers.arxiv_1112_4830.rescaledContQHermite`,
  `Papers.arxiv_1112_4830.tendsto_rescaledContQHermite_nhdsLT_one`,
  `Papers.arxiv_1112_4830.contQHermite_mul`.
* `Papers.arxiv_1112_4830.carlitzMu`, `Papers.arxiv_1112_4830.mul_carlitzMu_inv_eq`,
  `Papers.arxiv_1112_4830.rogersSzego_eq_sum_carlitzMu_inv`,
  `Papers.arxiv_1112_4830.hasSum_rogersSzego_one`,
  `Papers.arxiv_1112_4830.hasSum_rogersSzego_one_sq`,
  `Papers.arxiv_1112_4830.contQHermitePoissonFactor`,
  `Papers.arxiv_1112_4830.hasSum_contQHermite_poisson`,
  `Papers.arxiv_1112_4830.carlitzZeta`, `Papers.arxiv_1112_4830.carlitzLambda`.

## Source correspondence

Corresponds to Section 1.2 and the symmetric-polynomial part of Section 2 of `main.tex`
(`arXiv:1112.4830v3`):

* Eq. (1.1) and Remark 1: `qBinom_eq_ite_qPochhammer_div`,
  `qInt_zero_left`, `qFactorial_zero_left`, `qBinom_zero_left_of_le`, `qBinom_zero_left`.
* Eq. (1.2): `rogersSzegoPoly`, `rogersSzego`, `extendZero_rogersSzego_neg_one`.
* Eqs. (1.3)--(1.4) and uniform bound on $[-1, 1]$: `contQHermitePoly`,
  `contQHermite`, `contQHermite_succ_eq_extendZero`, `symQPoly_two_exp_I_eq_contQHermite`,
  `contQHermite_cos_eq`, `abs_contQHermite_le_rogersSzego_one`.
* Remark 2: `contQHermitePoly_zero_eq_chebyshevU`,
  `contQHermite_zero_left_eq_chebyshevU`, `rescaledContQHermite`, `rescaledContQHermite_succ_succ`,
  `tendsto_rescaledContQHermite_nhdsLT_one`.
* Eq. (1.5): `hasSum_rogersSzego_one`, `tsum_rogersSzego_one`,
  `hasSum_rogersSzego_one_sq`, `tsum_rogersSzego_one_sq`.
* Eq. (1.6): `contQHermitePoly_mul`, `contQHermite_mul`.
* Eqs. (1.7)--(1.11) and Proposition 1, Eqs. (1.12)--(1.13):
  `carlitzMu`, `carlitzMu_rev_eq_sum_rogersSzego`, `mul_carlitzMu_inv_eq`,
  `rogersSzego_eq_sum_carlitzMu_rev`, `rogersSzego_eq_sum_carlitzMu_inv`, `carlitzZeta`,
  `carlitzZeta_zero_zero`, `hasSum_symQPoly_two_shift_mul_carlitzZeta`, `carlitzLambda`,
  `carlitzLambda_zero_zero`, `hasSum_contQHermite_shift_mul`.
* Eq. (2.1), Remark 4, and Proposition 2, Eqs. (2.2)--(2.3): `symQPoly`,
  `symQPoly_eq_sum_multiIndex`, `symQPoly_one_left`, `symQPoly_append`, `symQPoly_split`,
  `symQPoly_comp_perm`, `hasSum_symQPoly`, `tsum_symQPoly`, `hasSum_symQPoly_one_left_real`,
  `norm_symQPoly_le`, `abs_symQPoly_le_sup'`.

## Formalization notes

* In `arXiv:1112.4830v3`, Proposition 2(i), Eq. (2.2) (lines 437--443), the generating series
  $\sum_{n \ge 0} \frac{t^n}{(q)_n} S_n^{(k)}(a_1, \ldots, a_k \mid q) =
  \prod_{j=1}^k \frac{1}{(a_j t)_\infty}$ is stated without the condition $|a_j t| < 1$ (the text
  places $|t| < 1$ at the start of item (ii), Eq. (2.3), and even $|t| < 1$ alone does not ensure
  convergence when $|a_j t| \ge 1$). This is witnessed on genuine carriers by
  `not_hasSum_symQPoly_counterexample` at $k = 1$, $q = 0 \in (-1, 1)$, $t = 1/2$, $a_1 = 4$, and
  repaired in `hasSum_symQPoly` and `tsum_symQPoly` under the sharp condition
  `∀ i, ‖a i * t‖ < 1`.
-/
