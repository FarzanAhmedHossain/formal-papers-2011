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

public import Papers.arxiv_1112_4830.SymmetricExpansions.Coefficients
public import Papers.arxiv_1112_4830.SymmetricExpansions.FreeCase
public import Papers.arxiv_1112_4830.SymmetricExpansions.KernelProducts

/-!
# Symmetric Kernel Expansions, Carlitz Series, $\sigma_n^{(3)}$, $\sigma_n^{(4)}$, and $q = 0$ Sums

Umbrella module re-exporting the symmetric kernel-expansion and generating-series theory for
Paweł J. Szabłowski, *"Askey--Wilson Integral and its Generalizations"* (`arXiv:1112.4830v3`),
proved under standard Lean axioms:

1. **Carlitz Rogers--Szegő generating series and expansion coefficients**
   (`SymmetricExpansions.Coefficients`): $\zeta_n(x \mid a, q)$, $\lambda_{n, m}(x, y \mid a, q)$,
   $\sigma_n^{(3)}(a, b, c \mid q)$ with $\mathfrak{S}_3$-symmetry and generating function,
   $\sigma_n^{(4)}(a, b, c, d \mid q)$, characteristic-free reduction from the double Carlitz
   triple sum, and $w_n(1 \mid q)$ majorant summability.
2. **Bilinear $q$-Hermite series engine and 2-, 3-, 4-factor products**
   (`SymmetricExpansions.KernelProducts`): master bilinear continuous $q$-Hermite series
   multiplication theorem on $[-1, 1]$ over $\mathbb{C}$ and $\mathbb{R}$, one-step Poisson-kernel
   multiplication, and closed-form two-, three-, and four-factor continuous $q$-Hermite
   generating-series products.
3. **Elementary symmetric polynomials and the $q = 0$ free case**
   (`SymmetricExpansions.FreeCase`): $\chi_j(a)$, $\mathfrak{S}_k$-invariance, closed-form
   $q = 0$ reduction of $\sigma_n^{(4)}(a_1, a_2, a_3, a_4 \mid 0)$, and the five-variable $q = 0$
   generating series evaluation in terms of $\chi_1$, $\chi_4$, and $\chi_5$.

## Main declarations

* `Papers.arxiv_1112_4830.rogersSzegoZeta`, `Papers.arxiv_1112_4830.rogersSzegoZeta_zero`,
  `Papers.arxiv_1112_4830.rogersSzegoZeta_eq`, `Papers.arxiv_1112_4830.rogersSzegoLambda`,
  `Papers.arxiv_1112_4830.rogersSzegoLambda_zero_zero`,
  `Papers.arxiv_1112_4830.rogersSzegoLambda_zero_zero_ne_zero`,
  `Papers.arxiv_1112_4830.rogersSzegoLambda_div_zero_zero`.
* `Papers.arxiv_1112_4830.sigma3`, `Papers.arxiv_1112_4830.sigma3_comp_perm`,
  `Papers.arxiv_1112_4830.hasSum_sigma3`, `Papers.arxiv_1112_4830.tsum_sigma3`,
  `Papers.arxiv_1112_4830.summable_abs_sigma3_mul_rogersSzego_one`.
* `Papers.arxiv_1112_4830.sigma4`, `Papers.arxiv_1112_4830.double_carlitz_sum_eq_sigma4`,
  `Papers.arxiv_1112_4830.summable_abs_sigma4_mul_rogersSzego_one`.
* `Papers.arxiv_1112_4830.contQHermiteBilinearCoeff`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_bilinear`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_two_complex`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_two_real`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_three`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_four`.
* `Papers.arxiv_1112_4830.elemSym`, `Papers.arxiv_1112_4830.elemSym_comp_perm`,
  `Papers.arxiv_1112_4830.sigma4_zero_left`,
  `Papers.arxiv_1112_4830.summable_pow_mul_sigma4_zero_left`,
  `Papers.arxiv_1112_4830.five_var_zero_sum_eq_elemSym`.

## Source correspondence

Corresponds to Section 1.2, Section 2, Section 3.1, and Section 4 of `main.tex`
(`arXiv:1112.4830v3`):

* Eqs. (1.7)--(1.11) (lines 299--336): `rogersSzegoZeta`,
  `rogersSzegoZeta_zero`, `rogersSzegoZeta_eq`, `rogersSzegoLambda`, `rogersSzegoLambda_zero_zero`,
  `rogersSzegoLambda_zero_zero_ne_zero`, `rogersSzegoLambda_div_zero_zero`.
* Lemma 1, Eq. (2.7) (lines 535--566): `tsum_contQHermite_mul_two_complex`,
  `tsum_contQHermite_mul_two_real`.
* Lemma 2, Eq. (2.10), Remark 7, and proof (lines 653--696 and 1099--1163): `sigma3`,
  `sigma3_comp_perm`, `hasSum_sigma3`, `tsum_sigma3`, `hasSum_sigma3_swap`,
  `tsum_sigma3_swap`, `summable_abs_sigma3_mul_rogersSzego_one`, `tsum_contQHermite_mul_three`.
* Theorem 1, Eqs. (2.11)--(2.12), and proof (lines 728--749 and 1165--1268): `sigma4`,
  `double_carlitz_sum_eq_sigma4`, `summable_abs_sigma4_mul_rogersSzego_one`,
  `tsum_contQHermite_mul_four`.
* Proposition 3 series engine (lines 1299--1343): `contQHermiteBilinearCoeff`,
  `summable_bilinear_coeff_mul_rogersSzego_one`, `tsum_contQHermite_bilinear`,
  `tsum_contQHermite_mul_step`.
* Remark 11, Eq. (3.4), Theorem 2, and proof (lines 931--983 and 1345--1373):
  `elemSym`, `elemSym_comp_perm`, `sigma4_zero_left`, `summable_pow_mul_sigma4_zero_left`,
  `five_var_zero_sum_eq_elemSym`.
-/
