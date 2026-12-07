# A Contribution to the Condition Number of the Total Least Squares Problem (`arXiv:1101.2342v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongxiao Jia and Bingyu Li, *"A contribution to the condition number of the total least squares problem"* (`arXiv:1101.2342v1`), inside `namespace Papers.arxiv_1101_2342` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Zhongxiao Jia and Bingyu Li, *"A contribution to the condition number of the total least squares problem"* (`arXiv:1101.2342v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Condition Number of $V_{11}^T$ When $n = 1$ (Section 3, Theorem 6, Equation (26))

- **Source location**: `main.tex`, lines 556–567 (`arXiv:1101.2342v1`), Section 3, Theorem 6, Equation (26).
- **Source statement**: Under the paper's standing assumptions ($m, n$ positive integers with $m > n$ and $0 < \sigma_{n+1} < \hat{\sigma}_n$), Theorem 6 states that the singular values of the leading $n \times n$ block $V_{11}$ of the right singular matrix $V$ satisfy
  $$\sigma_1(V_{11}) = 1, \dots, \sigma_{n-1}(V_{11}) = 1, \quad \sigma_n(V_{11}) = \frac{1}{\sqrt{1 + \|x\|^2}}$$
  (Equation (25)) and concludes in Equation (26) that
  $$\kappa(V_{11}^T) = \frac{\sigma_1(V_{11})}{\sigma_n(V_{11})} = \sqrt{1 + \|x\|^2}.$$
- **Mathematical discrepancy for $n = 1$**: Equation (25) holds for every positive integer $n \ge 1$ (with the leading unit-singular-value list $\sigma_1, \dots, \sigma_{n-1}$ empty when $n = 1$). When $n = 1$, however, $V_{11}$ is an invertible $1 \times 1$ matrix whose largest and smallest singular values coincide: $\sigma_1(V_{11}) = \sigma_n(V_{11}) = (1 + \|x\|^2)^{-1/2}$. Consequently, $\kappa_2(V_{11}^T) = \|V_{11}^T\|_2 \|(V_{11}^T)^{-1}\|_2 = \sigma_1(V_{11}) / \sigma_1(V_{11}) = 1$, which differs strictly from $\sqrt{1 + \|x\|^2}$ whenever $x_{\mathrm{TLS}} \ne 0$ (for example, $m = 2, n = 1$).
- **Formalized repair and counterexample**:
  - Singular spectrum for all $n \ge 1$: `Papers.arxiv_1101_2342.singularValues_svdV11` in `Papers/arxiv_1101_2342/ConditionFormula.lean`.
  - Amended condition number formula for $n > 1$: `Papers.arxiv_1101_2342.l2CondNumber_svdV11_transpose` (and `l2CondNumber_svdV11`) in `Papers/arxiv_1101_2342/ConditionFormula.lean` establishes $\kappa_2(V_{11}^T) = \sqrt{1 + \|x_{\mathrm{TLS}}\|^2}$ under the explicit hypothesis `1 < n`.
  - Exact $n = 1$ value: `Papers.arxiv_1101_2342.l2CondNumber_svdV11_transpose_of_one` in `Papers/arxiv_1101_2342/ConditionFormula.lean` proves $\kappa_2(V_{11}^T) = 1$ for $n = 1 < m$ under $\sigma_2 < \hat{\sigma}_1$.
  - Compiling genuine-carrier counterexample: `Papers.arxiv_1101_2342.exists_counterexample_l2CondNumber_svdV11_transpose_fin_one` in `Papers/arxiv_1101_2342/Appendix.lean` exhibits $A = [1, 1]^T \in \mathbb{R}^{2 \times 1}$ and $b = [2, 0]^T \in \mathbb{R}^2$ satisfying all standing assumptions ($1 < 2$, $0 < \sigma_2 < \hat{\sigma}_1$, and $x_{\mathrm{TLS}} \ne 0$) for which $\kappa_2(V_{11}^T) = 1 \ne \sqrt{1 + \|x_{\mathrm{TLS}}\|^2}$.

## Source & Attribution

- **Title**: *A contribution to the condition number of the total least squares problem*
- **Author(s)**: Zhongxiao Jia, Bingyu Li
- **Copyright**: Copyright © 2011 Zhongxiao Jia, Bingyu Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1101.2342 (`arXiv:1101.2342v1`); arXiv math.NA (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, remarks, and constructive test-problem generator specifications in Sections 1–4 and the Appendix of `arXiv:1101.2342v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero open-conjecture hypotheses:

- **Sections 1–2 (`Preliminaries.lean`)**: Variational total least squares (TLS) formulation on `Matrix (Fin m) (Fin n) ℝ` and `EuclideanSpace ℝ (Fin m)`, exact spectral identification $\min \|[E \,\, r]\|_F^2 = \sigma_{n+1}([A \,\, b])^2$, Cauchy singular-value interlacing between $A$ and $[A \,\, b]$, the Golub–Van Loan existence and uniqueness theorem (`golubVanLoan_tls_existsUnique`) with closed-form and thin-SVD representations of $x_{\mathrm{TLS}}$, residual/gradient identities, sign-determined representation of the last right singular vector, compatibility characterization $\sigma_{n+1} = 0 \iff b \in \mathcal{R}(A)$, and Kronecker block identities for $G(x) = [x^T \,\, -1] \otimes I_m$ and $[I_n \otimes r^T \,\, O]$.
- **Section 3 (`ConditionFormula.lean`)**: Rice absolute and relative condition numbers, smooth implicit-function differentiability (`contDiffAt_tlsMap`, `hasStrictFDerivAt_tlsMap`) and second-order perturbation expansion (`tls_perturbation_expansion`, `tlsMap_isBigO_sq`) of the TLS solution map with Kronecker Jacobian $K$, the Kronecker condition formulas $\kappa_g(A, b) = \|K\|_2$ and $\kappa_g^r(A, b) = \|K\|_2 \|[A \,\, b]\|_F / \|x_{\mathrm{TLS}}\|_2$, positive definiteness of $C = A^T A + \sigma_{n+1}^2 I_n - \frac{2\sigma_{n+1}^2}{\|x\|^2 + 1} x x^T$ and the Cholesky condition formula, the compact SVD closed formula $\kappa_g(A, b) = \sqrt{1 + \|x\|^2} \|V_{11}^{-T} S\|_2$, the singular spectrum and 2-norm condition number of $V_{11}^T$ (`singularValues_svdV11`, `l2CondNumber_svdV11_transpose`), and the Baboulin–Gratton SVD formula.
- **Section 4.1 (`SVDBounds.lean`)**: Simple bounds $\alpha^{-1} s_n \le \kappa_g(A, b) \le \alpha^{-2} s_n$ with factor-of-four tightness for $\frac{1}{2} < \alpha < 1$, constructive cosine–sine (CS) decomposition of the orthogonal right singular matrix $V$, the orthogonal-image spectral norm inequality $\frac{1}{2}(\|A_1\|_2 + \|A_2\|_2) \le \|A_1 + A_2\|_2$ when $A_1^T A_2 = O$, and sharp bounds $\underline{\kappa} \le \kappa_g(A, b) \le \bar{\kappa}$ satisfying $\underline{\kappa} < \bar{\kappa} < 4 \underline{\kappa}$ whenever $\alpha \le \frac{1}{2}$.
- **Section 4.2 (`FewSingularBounds.lean`)**: Few-singular-value bounds $\underline{\kappa}_1 \le \kappa_g(A, b) \le \bar{\kappa}_1$, sharpness comparison against the Baboulin–Gratton upper bound, improved lower bound $\underline{\kappa}_2 \le \kappa_g(A, b)$ with dominance criteria over $\underline{\kappa}_1$ (including $\hat{\sigma}_{n-1} \ge 2 \hat{\sigma}_n$) and ratio characterizations, sharp upper bound $\kappa_g(A, b) < \bar{\kappa}_2 = \sqrt{\frac{1 + 31\rho^2}{1 - \rho^2}} \underline{\kappa}_2$ for $\alpha \le \frac{1}{2}$, relative condition bounds $\underline{\kappa}_2^r$, $\bar{\kappa}_1^r$, $\bar{\kappa}_2^r$, and the Björck–Heggernes–Matstoms algebraic identity.
- **Appendix (`Appendix.lean`)**: Constructive orthogonal matrix and TLS test-problem generators `generateV` and `generateAbAlpha` (`generateV_mem_orthogonalGroup`, `generateAbAlpha_spec`), Golub–Van Loan's singular-value gap inequality (`golubVanLoan_lemma43`, `golubVanLoan_lemma43_gap`), concrete $3 \times 2$ intended-domain non-vacuity witnesses, and the $2 \times 1$ counterexample for the $n = 1$ case of $\kappa_2(V_{11}^T)$ documented in `## Formalization Notes`.

### Non-Theorem Empirical Boundary and Statement Notes

- **Floating-point benchmark tables**: The MATLAB floating-point tables in Section 3 (unnumbered table) and Section 5 (Examples 1–2, Tables 1–2) are empirical numerical illustrations rather than mathematical theorems; the algebraic generator constructions underlying those experiments are formalized in `Appendix.lean`.
- **Condition number of $V_{11}^T$ at $n = 1$**: Equation (26) of Section 3 ($\kappa(V_{11}^T) = \sqrt{1 + \|x\|^2}$) requires $n > 1$; for $n = 1$, $V_{11}$ is an invertible $1 \times 1$ matrix with $\kappa_2(V_{11}^T) = 1$. Both regimes and a concrete $2 \times 1$ counterexample are formalized; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1101_2342.lean` | Top-level umbrella re-exporting all formalization modules |
| `Papers/arxiv_1101_2342/Preliminaries.lean` | Sections 1–2: TLS variational problem, Cauchy interlacing, Golub–Van Loan theorem, Kronecker blocks |
| `Papers/arxiv_1101_2342/ConditionFormula.lean` | Section 3: Rice condition numbers, TLS Fréchet derivative, Kronecker/Cholesky/SVD formulas, spectrum of $V_{11}$ |
| `Papers/arxiv_1101_2342/SVDBounds.lean` | Section 4.1: Simple bounds, constructive CS decomposition, orthogonal-image norm lemma, sharp factor-of-four SVD bounds |
| `Papers/arxiv_1101_2342/FewSingularBounds.lean` | Section 4.2: Few-singular-value bounds $\underline{\kappa}_1, \bar{\kappa}_1, \underline{\kappa}_2, \bar{\kappa}_2$ and relative bounds |
| `Papers/arxiv_1101_2342/Appendix.lean` | Appendix: `generateV` and `generateAbAlpha` specifications, Golub–Van Loan inequality, non-vacuity and $n = 1$ witnesses |
