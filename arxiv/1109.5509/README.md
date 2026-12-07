# On Exponential Convergence of Gegenbauer Interpolation and Spectral Differentiation (`arXiv:1109.5509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records the four statement discrepancies identified in `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509v1`, 26 September 2011) during formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with compiling counterexamples and amended statements. Minor tacit non-degeneracy hypotheses (such as `0 < x` and `x ∉ ℤ` at Gamma poles in `(2.9)–(2.10)`, `1 ≤ n` in Theorems 4.1–4.3, `λ ≠ 1` in `(3.26)`, real-valuedness on `[-1, 1]`, and the paper's standing `λ ≠ 0` hypothesis from Section 2) are incorporated directly in the corresponding theorems without separate listing.

### 1. Missing $w^n$ Factor in Eq. `(3.25)` (line 721)

- **Source statement**: In Section 3 (`ExpConv-arXiv-Sept2011.tex`, lines 719–725), equation `(3.25)` writes
  $$\lim_{n\to\infty} \frac{C_n^\lambda(z)}{g_n^\lambda} = \lim_{n\to\infty} \sum_{k=0}^n \frac{g_{n-k}^\lambda}{g_n^\lambda} g_k^\lambda w^{-2k} = (1 - w^{-2})^{-\lambda}$$
  for all $z = \frac{1}{2}(w + w^{-1}) \in \mathcal{E}_\rho$ with $|w| = \rho > 1$ and $\lambda > -1/2$, $\lambda \neq 0$.
- **Note**: The factor $w^n$ is omitted from the denominator of the left-hand side (which should read $C_n^\lambda(z)/(g_n^\lambda w^n)$, matching `(3.7)` and `(3.21)`). Without dividing by $w^n$, the sequence grows like $|w|^n = \rho^n \to \infty$.
- **Compiling counterexample**: `Papers.arxiv_1109_5509.erratum_eq_3_25_counterexample` (`NumericalExamples.lean`) proves at $\lambda = 1$ and $w = 2$ ($\|w\| = 2 > 1$) that $\|C_n^1(J(2)) / g_n^1\| \ge 2^n \to \infty$, giving a counterexample to convergence to $(1 - 2^{-2})^{-1} = 4/3$.
- **Formalized statement**: `Papers.arxiv_1109_5509.tendsto_eval_gegenbauerPoly_joukowsky_div` (`EllipseAsymptotics.lean`) proves $\lim_{n\to\infty} C_n^\lambda(J(w)) / (g_n^\lambda w^n) = (1 - w^{-2})^{-\lambda}$ for all $\rho > 1$, $\|w\| = \rho$, and $\lambda > -1/2$ ($\lambda \neq 0$).

### 2. Overestimated Lobatto Nodal Derivative Exponent in Eq. `(4.23)` (lines 1141–1145)

- **Source statement**: In the proof of Theorem 4.3(b) (`ExpConv-arXiv-Sept2011.tex`, lines 1131–1147), equation `(4.23)` asserts
  $$\max_{|x|\le 1} \big|[(1 - x^2) C_{n-1}^{\lambda+1}(x)]'\big| \cong \frac{2(\lambda+1)}{\Gamma(2\lambda+4)} n^{2\lambda+3},$$
  where $a_n \cong b_n$ is defined on line 878 as $a_n / b_n \to 1$.
- **Note**: On $[-1, 1]$, $(C_{n-1}^{\lambda+1})'(x)$ achieves size $O(n^{2\lambda+3})$ only at the endpoints $x = \pm 1$, where the weight $1 - x^2$ vanishes. Using the exact identity `(4.22)`, `[(1 - x^2) C_{n-1}^{\lambda+1}(x)]' = (n + 2\lambda) C_{n-2}^{\lambda+1}(x) - (n + 1) x C_{n-1}^{\lambda+1}(x)`, both terms grow uniformly at most as $O(n^{2\lambda+2})$ on $[-1, 1]$. Hence the ratio to $\frac{2(\lambda+1)}{\Gamma(2\lambda+4)} n^{2\lambda+3}$ tends to $0$ rather than $1$ for every $\lambda > -1/2$.
- **Compiling counterexample**: `Papers.arxiv_1109_5509.erratum_eq_4_23_counterexample` (`NumericalExamples.lean`) refutes `(4.23)` at $\lambda = 1/2$, while `Papers.arxiv_1109_5509.tendsto_sSup_abs_derivative_gegenbauerLobattoNodal_div_zero` and `Papers.arxiv_1109_5509.tendsto_abs_derivative_gegenbauerLobattoNodal_div_zero` (`GaussLobattoError.lean`) establish convergence of the ratio to $0$ for all $\lambda > -1/2$.
- **Amended theorems**: `Papers.arxiv_1109_5509.abs_derivative_gegenbauerLobattoNodal_le` (`GaussLobattoError.lean`) proves the uniform $O(n^{2\lambda+2})$ bound, yielding the sharper nodal spectral differentiation error estimate $O(n^{\lambda+2}/\rho^n)$ in `gegenbauerGaussLobattoInterp_deriv_at_node_error_sharp` (which improves Theorem 4.3(b) `(4.18)` by a full factor of $n$ and therefore also implies `(4.18)` in `gegenbauerGaussLobattoInterp_deriv_at_node_error`).

### 3. Intermediate Proof Bound in Proposition A.1 for $-1/2 < \lambda < 0$ (line 1302)

- **Source statement**: Proposition A.1 (`ExpConv-arXiv-Sept2011.tex`, lines 1288–1327) is stated for fixed $\lambda > -1/2$ (subject to the paper's standing assumption $\lambda \neq 0$ from line 241), and its proof (lines 1298–1304) quotes Theorem 4.3 of Gottlieb–Shu–Solomonoff–Vandeven (1992) in the form
  $$\max_{|x|\le 1} \big|(\pi_n^\lambda u - u)(x)\big| \le A \frac{C(\delta)\Gamma(\lambda+1/2)\Gamma(n+2\lambda+1)}{n\sqrt{\lambda}\,(2\delta)^n\Gamma(2\lambda)\Gamma(n+\lambda)}, \quad n \ge 1,\; \lambda > -1/2.$$
- **Note**: For $-1/2 < \lambda < 0$, $\lambda < 0$ admits no real square root $\sqrt{\lambda}$ and $\Gamma(2\lambda) < 0$, so the quoted intermediate formula is not a valid real positive upper bound in the negative-parameter subregime.
- **Compiling witness**: `Papers.arxiv_1109_5509.erratum_propadd1_neg_param_obstruction` (`NumericalExamples.lean`) formalizes `(¬ ∃ s : ℝ, s ^ 2 = λ) ∧ Real.Gamma (2 * λ) < 0` for all $-1/2 < \lambda < 0$.
- **Amended proof and theorem**: The target bound `(A.2)` of Proposition A.1 remains true for $-1/2 < \lambda < 0$; `AnalyticExpansionNeg.lean` supplies a self-contained proof via Taylor analytic continuation from `(A.1)` onto a Bernstein ellipse $\mathcal{E}_{\rho_0}$ ($\rho_0 > 2\delta$) and Theorem 4.1(ii), establishing Proposition A.1 for all $\lambda > -1/2$ ($\lambda \neq 0$) in `gegenbauer_expansion_error_of_deriv_bound_neg` and `gegenbauer_expansion_error_of_deriv_bound_all`.

### 4. Strict Equality and $n = 0$ Case in Remark A.2 (lines 1344–1350)

- **Source statement**: In Remark A.2 (`ExpConv-arXiv-Sept2011.tex`, lines 1340–1350), if $u$ is analytic on and inside $\mathcal{E}_\rho$ ($\rho > 1$), equations `(A.3)` and `(A.4)` state
  $$\limsup_{n\to\infty} |\hat u_n|^{1/n} = \rho^{-1}, \qquad |\hat u_n| \le C(\rho) \frac{n}{\rho^{n+1}}, \quad \forall n \ge 0.$$
- **Note**: When $\mathcal{E}_\rho$ is not the maximal ellipse of analyticity (for example, any polynomial or entire function), coefficients can decay strictly faster than $\rho^{-n}$, so `(A.3)` holds in general as $\le$ rather than $=$. Moreover, at $n = 0$ the right-hand side of `(A.4)` vanishes identically ($0$), failing whenever $\hat u_0^{1/2} \neq 0$; the bound `(A.4)` holds for all $n \ge 1$ (with the dependence on $M_\rho = \max_{z \in \partial\mathcal{E}_\rho} |u(z)|$ made explicit).
- **Compiling counterexample**: `Papers.arxiv_1109_5509.erratum_remark_A2_constant_counterexample` (`NumericalExamples.lean`) instantiates $u(z) = 1$ on $\mathcal{E}_\rho$ for any $\rho > 1$, proving $\hat u_0^{1/2} = 1$ (counterexample to `(A.4)` at $n = 0$ for every $C$) and $\hat u_n^{1/2} = 0$ for all $n \ge 1$, giving $\limsup_{n\to\infty} |\hat u_n^{1/2}|^{1/n} = 0 \neq \rho^{-1}$.
- **Amended theorems**: `Papers.arxiv_1109_5509.legendreFourierCoeff_le_of_ellipse` (`LegendreDecay.lean`) proves $|\hat u_n^{1/2}| \le C(\rho) M_\rho \frac{n}{\rho^{n+1}}$ for all $n \ge 1$, and `Papers.arxiv_1109_5509.limsup_legendreFourierCoeff_rpow_le` (`LegendreDecay.lean`) proves $\limsup_{n\to\infty} |\hat u_n^{1/2}|^{1/n} \le \rho^{-1}$.

## Source & Attribution

- **Title**: *On Exponential Convergence of Gegenbauer Interpolation and Spectral Differentiation*
- **Author(s)**: Ziqing Xie, Li-Lian Wang, Xiaodan Zhao
- **Copyright**: Copyright © 2011 Ziqing Xie, Li-Lian Wang, Xiaodan Zhao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1109.5509 (`arXiv:1109.5509`, staged version `arXiv:1109.5509v1`, 2011-09-26); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, remarks, analytic test-function instantiations, and appendices of `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509v1`) strictly inside `namespace Papers.arxiv_1109_5509` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatizations.

Scope boundaries and statement notes:

- All results are formalized directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `Complex.joukowsky`, `Complex.bernsteinEllipse`, `gegenbauerPoly`, `ultrasphericalPoly`, `gegenbauerZero`, `jacobiPoly`, `Real.upperIncompleteGamma`, and `Lagrange.interpolate`).
- Several classical bounds quoted by the paper from external literature—such as the Nevai–Erdélyi–Magnus weighted inequality (eq. `(2.8)`), Stirling's bounds (eq. `(2.11)`), Legendre orthogonality/completeness in $L^2$, and the negative-parameter (`-1/2 < \lambda < 0`) case of Proposition A.1—are proved directly in Lean under standard Lean axioms.
- The empirical Matlab plots in Figures 3.1 (`result1{a,b,c,d}.pdf`) and 4.1 (`sptestdf{1n,1na,2n,2na}.pdf`) are numerical illustrations and not formalizable as theorems; the underlying normalized error quantities (eq. `(3.26)`) and the exact analytic test functions, admissibility ranges, boundary maximum moduli, and spectral differentiation error bounds of Section 4.4 Examples 1 and 2 (eqs. `(4.26)–(4.28)`) are formalized in full.
- Formalization notes for source statements requiring adjustment under universal quantification (equations `(3.25)`, `(4.23)`, `(A.3)–(A.4)`, and the proof intermediate bound of Proposition A.1) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

All modules live under `Papers/arxiv_1109_5509/`:

| Module | Mathematical Content & Source Correspondence |
|:--- |:--- |
| `Defs.lean` | Core objects: binomial coefficients $g_k^\lambda$ (eq. `(3.2)`), $d_{n,k}^\lambda$ (eq. `(3.8)`), remainder $R_n(\rho, \lambda)$ (eq. `(3.7)`), asymptotic constant $A(\rho, \lambda)$ (eq. `(3.22)`), norm constant $h_n^\lambda$ (eq. `(2.4)`), ellipse geometry (eqs. `(2.17)–(2.18)`), Gauss and Gauss–Lobatto nodes/interpolants/quadratures (eqs. `(2.19)`, `(4.24)`), and Fourier partial sums (Proposition A.1). |
| `GegenbauerEllipse.lean` | Joukowsky-circle expansion Lemma 3.1 and Appendix B, special-parameter formulas Remark 3.1 (eq. `(2.2)`), uniform bounds (eq. `(2.7)`), and ellipse distance/perimeter bounds (eqs. `(2.16)–(2.18)`). |
| `Asymptotics.lean` | Stirling bounds (eq. `(2.11)`), Lemma 3.2 coefficient asymptotics, Lemma 3.3 monotonicity and ratio bounds, and binomial generating series for $(1 - w^{-2})^{-\lambda}$. |
| `OrthogonalityAndContour.lean` | Full-range `-1/2 < \lambda` (`\lambda \neq 0`) $L^2$ orthogonality, normalization (eqs. `(2.3)–(2.5)`), and alignment with `Polynomial.gegenbauerNormSq`, Legendre specialization $C_n^{1/2} = L_n$, Gamma duplication and reflection identities (eqs. `(2.9)–(2.10)`), `Real.upperIncompleteGamma` alignment (eqs. `(2.12)–(2.13)`), Cauchy derivative bounds (eq. `(2.14)`), and normalized ellipse error (eqs. `(3.5)`, `(3.26)`). |
| `HermiteContour.lean` | Cauchy and Hermite contour integral representations on Bernstein ellipses (eqs. `(2.19)–(2.20)`) and general contour error bounds (eqs. `(4.3)`, `(4.12)`, `(4.20)–(4.21)`). |
| `RemainderHelpers.lean` | Euler–Maclaurin sum-to-integral comparison and incomplete Gamma tail bounds supporting Theorem 3.1(i). |
| `RemainderAsymptotics.lean` | Remainder decomposition (eq. `(3.7)`) and non-asymptotic bounds Theorem 3.1(i)–(ii) (eqs. `(3.16)`, `(3.18)`). |
| `EllipseAsymptotics.lean` | Balanced truncation asymptotic Theorem 3.2 (eq. `(3.21)`), repaired Joukowsky ratio limit (eq. `(3.25)`), ellipse lower bound (eq. `(4.6)`), and endpoint growth asymptotic (eq. `(4.7)`). |
| `EllipseMinimumModulus.lean` | Positive minimum modulus bounds on $\partial\mathcal{E}_\rho$ for general nodal polynomials and $C_{n+1}^\lambda$, plus asymptotic lower-bound ratio estimates. |
| `GegenbauerGaussError.lean` | Gegenbauer–Gauss interpolation error Theorem 4.1(i)–(ii) and nodal spectral differentiation error Theorem 4.2. |
| `HermiteHigherDeriv.lean` | Differentiated Hermite contour integral (eq. `(4.14)`) and general $k$-th order derivative error estimate on $[-1, 1]$ (Remark 4.2, Remark 4.3). |
| `GaussHigherDerivError.lean` | Uniform higher-order derivative error estimates `O(n^{\lambda + 2k}/\rho^n)` for Gegenbauer–Gauss interpolation (Remark 4.2). |
| `GaussLobattoError.lean` | Gegenbauer–Gauss–Lobatto interpolation and nodal spectral differentiation Theorem 4.3(a)–(b), sharp `O(n^{\lambda+2}/\rho^n)` nodal derivative estimate, refutation of eq. `(4.23)`, and Remark 4.3 higher-order derivative bounds. |
| `PointwiseBounds.lean` | Parity (eq. `(2.5)`), exact midpoint values at `x = 0`, and an unconditional Sonin proof of the Nevai–Erdélyi–Magnus weighted bound (eq. `(2.8)`). |
| `PointwiseAndQuadrature.lean` | Interior pointwise bounds for Gegenbauer–Gauss (Remark 4.1) and Gegenbauer–Gauss–Lobatto interpolation (Remark 4.3), plus quadrature weight representations (eq. `(4.24)`) and error bounds (eq. `(4.25)`) (Section 4.3). |
| `GegenbauerExpansion.lean` | Rodrigues integration by parts, Fourier coefficient decay, and Proposition A.1 (eqs. `(A.1)–(A.2)`) for `\lambda > 0`. |
| `AnalyticExpansionNeg.lean` | Holomorphic continuation from Gottlieb–Shu derivative bounds onto a Bernstein ellipse `E_{\rho_0}` (`\rho_0 > 2\delta`), completing Proposition A.1 for `-1/2 < \lambda < 0` and all `\lambda > -1/2` (`\lambda \neq 0`). |
| `LegendreDecay.lean` | Remark A.2 Legendre coefficient decay bound `|\hat{u}_n^{1/2}| \le C(\rho) M_\rho n / \rho^{n+1}` (`n \ge 1`) and corrected limsup bound `\limsup |\hat{u}_n^{1/2}|^{1/n} \le \rho^{-1}`. |
| `NumericalExamples.lean` | Section 4.4 Examples 1 and 2 (eqs. `(4.26)–(4.28)`), exact boundary maximum moduli, instantiations of Theorems 4.1–4.3, and explicit counterexamples for `## Formalization Notes`. |
