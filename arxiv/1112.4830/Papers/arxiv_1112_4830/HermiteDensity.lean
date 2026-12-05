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

public import Papers.arxiv_1112_4830.HermiteDensity.KernelAndDensity
public import Papers.arxiv_1112_4830.HermiteDensity.Orthogonality
public import Papers.arxiv_1112_4830.HermiteDensity.BigQHermite

/-!
# Continuous $q$-Hermite Kernel, Orthogonality Density, and Big $q$-Hermite Polynomials

Umbrella module re-exporting the generating kernel $\varphi_h(x \mid t, q)$, continuous
$q$-Hermite orthogonalizing density $f_h(x \mid q)$, $q = 0$ and $q = 1$ specializations,
Jacobi-triple-product orthogonality and uniform-series moment uniqueness theorems, and the big
$q$-Hermite polynomials $h_n(x \mid a, q)$ and density $f_{bh}(x \mid a, q)$ for Paweł J.
Szabłowski, *"Askey--Wilson Integral and its Generalizations"* (`arXiv:1112.4830v3`), proved under
standard Lean axioms:

1. `Papers.arxiv_1112_4830.HermiteDensity.KernelAndDensity`: quadratic factors $v(x \mid t)$
   and $l(x \mid a)$, conjugate-exponential identities (Remark 5), generating kernel
   $\varphi_h(x \mid t, q)$, supremum bound Eq. (1.15), density $f_h(x \mid q)$ Eq. (1.16),
   density upper bound Eq. (1.17) on $0 \le q < 1$ with negative-$q$ witness, and $q = 0$ /
   $q = 1$ specializations (Remark 3).
2. `Papers.arxiv_1112_4830.HermiteDensity.Orthogonality`: orthogonality of $h_n(x \mid q)$
   against $f_h(x \mid q)$, normalization, uniform-series moment theorem, and coefficient
   uniqueness.
3. `Papers.arxiv_1112_4830.HermiteDensity.BigQHermite`: big $q$-Hermite density
   $f_{bh}(x \mid a, q)$, connection formula and three-term recurrence (`main.tex` lines 502--504),
   moment identities, and full $L^2$ orthogonality Eq. (2.5).

## Main declarations

* `Papers.arxiv_1112_4830.vFactor`, `Papers.arxiv_1112_4830.lFactor`,
  `Papers.arxiv_1112_4830.symQPoly_two_conj_exp_eq`,
  `Papers.arxiv_1112_4830.vFactor_mul_conj_exp_eq`,
  `Papers.arxiv_1112_4830.contQHermitePoissonFactor_eq_szablowski`.
* `Papers.arxiv_1112_4830.qHermiteKernel`, `Papers.arxiv_1112_4830.qHermiteKernelC`,
  `Papers.arxiv_1112_4830.qHermiteKernel_eq_inv_tprod`,
  `Papers.arxiv_1112_4830.qHermiteKernel_pos`,
  `Papers.arxiv_1112_4830.continuousOn_qHermiteKernel`,
  `Papers.arxiv_1112_4830.sSup_qHermiteKernel_Icc`.
* `Papers.arxiv_1112_4830.qHermiteDensity`, `Papers.arxiv_1112_4830.qHermiteDensity_pos`,
  `Papers.arxiv_1112_4830.continuousOn_qHermiteDensity`,
  `Papers.arxiv_1112_4830.qHermiteDensity_eq_div_sqrt_mul_tprod`,
  `Papers.arxiv_1112_4830.qHermiteDensity_le_of_nonneg`,
  `Papers.arxiv_1112_4830.qHermiteDensity_gt_bound_neg_half`,
  `Papers.arxiv_1112_4830.gaussianHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_contQHermite_qHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_qHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_qHermiteDensity_tsum`,
  `Papers.arxiv_1112_4830.eq_of_qHermiteDensity_tsum_eq`.
* `Papers.arxiv_1112_4830.bigQHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_bigQHermiteDensity`,
  `Papers.arxiv_1112_4830.bigQHermitePoly`, `Papers.arxiv_1112_4830.bigQHermite`,
  `Papers.arxiv_1112_4830.bigQHermite_succ_succ`,
  `Papers.arxiv_1112_4830.integral_bigQHermite_mul_bigQHermiteDensity`.

## Source correspondence

Corresponds to Section 1.2 (lines 350--407) and Section 2 (lines 491--519 and 574--591) of
`main.tex` (`arXiv:1112.4830v3`):

* Eq. (1.14) and Eq. (1.15) (lines 352--368): `vFactor`, `qHermiteKernel`, `qHermiteKernelC`,
  `hasProd_vFactor`, `qHermiteKernel_eq_inv_tprod`, `qHermiteKernelC_eq_inv_tprod`,
  `qHermiteKernel_pos`, `qHermiteKernel_le`, `sSup_qHermiteKernel_Icc`.
* Eqs. (1.16)--(1.17) and continuous $q$-Hermite orthogonality (lines 370--389): `lFactor`,
  `qHermiteDensity`, `qHermiteDensity_nonneg`, `qHermiteDensity_pos`,
  `continuousOn_qHermiteDensity`, `qHermiteDensity_eq_div_sqrt_mul_tprod`,
  `qHermiteDensity_le_of_nonneg`, `qHermiteDensity_gt_bound_neg_half`,
  `integral_contQHermite_qHermiteDensity`, `integral_contQHermite_mul_qHermiteDensity`.
* Remark 3 (lines 391--407): `qHermiteDensity_zero_left`,
  `qHermiteKernel_zero_left`, `gaussianHermiteDensity`,
  `integral_hermite_mul_gaussianHermiteDensity`, `hasSum_hermite_charFun`.
* Eqs. (2.4)--(2.5) and big $q$-Hermite moments (lines 491--519):
  `bigQHermiteDensity`, `bigQHermiteDensity_eq_tsum`, `hasSum_bigQHermiteDensity`,
  `integral_contQHermite_mul_bigQHermiteDensity`, `bigQHermitePoly`, `bigQHermite`,
  `bigQHermite_succ_succ`, `integral_bigQHermite_mul_bigQHermiteDensity`.
* Remark 5 (lines 574--591): `symQPoly_two_conj_exp_eq`,
  `vFactor_mul_conj_exp_eq`, `contQHermitePoissonFactor_eq_szablowski`.
-/
