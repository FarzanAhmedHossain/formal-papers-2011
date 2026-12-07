# Formalization of `arXiv:1107.5950v1` — *A Unified Generating Function of the $q$-Genocchi Polynomials with their Interpolation Functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `0`-`sorry` Lean 4 formalization (under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) of all definitions, identities, convergence theorems, and
interpolation results in Serkan Araci, Mehmet Açikgöz, Hassan Jolany, and Jong Jin Seo,
*A Unified Generating Function of the $q$-Genocchi Polynomials with their Interpolation Functions*,
*Proc. Jangjeon Math. Soc.* **15** (2012), no. 2 (`arXiv:1107.5950v1`).

## Formalization Notes

**Source**: Serkan Araci, Mehmet Açikgöz, Hassan Jolany, and Jong Jin Seo, *A Unified Generating
Function of the $q$-Genocchi Polynomials with their Interpolation Functions*, *Proc. Jangjeon Math.
Soc.* **15** (2012), no. 2 (`arXiv:1107.5950v1`,
`unification_of_q-extension_Genocchi_polynomials.tex`).

Every item below records an exact mathematical discrepancy in the compiled LaTeX source of
`arXiv:1107.5950v1`, provides a concrete counterexample satisfying all standing hypotheses of the
paper, and cites both the compiling Lean 4 counterexample and the sharp repaired Lean theorem.

---

### 1. Shifted-Disk Convergence Condition for Ozden's Generating Series (Section 1, Eq. (1.1))

1. **Source location**: `unification_of_q-extension_Genocchi_polynomials.tex`, Section 1, lines
   87–92, Eq. (1.1):
   $$\sum_{n=0}^{\infty} y_{n,\beta}(x; k, a, b)\frac{t^n}{n!} = \frac{2^{1-k} t^k e^{xt}}{\beta^b e^t - a^b}, \quad \left|t + b \ln\left(\frac{\beta}{a}\right)\right| < 2\pi.$$
2. **Explanation and counterexample**: Because the power series on the left is a Maclaurin expansion
   centered at $t = 0$, its disk of convergence is centered at $0$ with radius equal to the modulus
   of the nearest nonzero pole of $t^k / (\beta^b e^t - a^b)$. Whenever $\beta^b \neq a^b$, the
   shifted disk $\lvert t + b \ln(\beta / a)\rvert < 2\pi$ contains poles of the kernel. Taking
   $\beta = e$, $a = 1$, $b = 1$, $k = 1$, $x = 0$, and $t = 2$ gives
   $\lvert 2 + 1 \cdot \ln(e / 1)\rvert = 3 < 2\pi$, yet the kernel $t / (e^{t + 1} - 1)$ has a
   simple pole at $t = -1$, so the Maclaurin series diverges at $t = 2$.
3. **Compiling Lean counterexample** (`Papers/arxiv-1107.5950/UnifiedGenocchiPreliminaries.lean`):
   - `Papers.arxiv_1107_5950.norm_two_add_log_exp_one_lt_two_pi`,
     `Papers.arxiv_1107_5950.abs_two_add_log_exp_one_lt_two_pi`, and
     `Papers.arxiv_1107_5950.not_summable_ozdenUnifiedPoly_at_two_exp_one`.
4. **Sharp repaired Lean theorems** (`Papers/arxiv-1107.5950/UnifiedGenocchiPreliminaries.lean`):
   - `Papers.arxiv_1107_5950.hasSum_ozdenUnifiedPoly_of_cpow_ne` (valid on any zero-free open disk
     $\|t\| < R$ around $0$ when $\beta^b \neq a^b$) and
     `Papers.arxiv_1107_5950.hasSum_ozdenUnifiedPoly_of_cpow_eq` (valid on $\|t\| < 2\pi$ when
     $\beta^b = a^b \neq 0$ and $k \ge 1$).

---

### 2. Omitted $q^{-kx}$ Prefactor in the $q$-Shift Identity and Umbral Corollary (Section 2, Theorem 1 and Corollary 1 / Eq. (2.4))

1. **Source locations**: `unification_of_q-extension_Genocchi_polynomials.tex`, Section 2:
   - Theorem 1 (lines 236–252) prints
     $S_{n,\beta,q}(x \mid k, a, b) = \sum_{l=0}^n \binom{n}{l} q^{lx} S_{l,\beta,q}(k, a, b) [x]_q^{n-l}$,
     dropping the factor $q^{-kx}$ that appears in Eq. (2.3) and line 228 immediately above it.
   - Corollary 1 (Eq. (2.4), lines 256–276) writes
     $S_{n,\beta,q}(x \mid k, a, b) = (S_{\beta,q}(k, a, b) + [x]_q)^n$, omitting both $q^{-kx}$
     and the $q^{lx}$ factors inside the binomial expansion (whereas Corollary 2 on line 441 uses
     the corrected $x = 1$ expression $q^{-k}(q S_{\beta,q}(k, a, b) + 1)^n$).
2. **Explanation and counterexamples**: At $k = 1$, $q = 1/2$, $x = 1$, $a = 2$, $b = 1$,
   $\beta = 1$ (satisfying $0 < q < 1$, $a > 0$, $k \ge 1$, and $\|\beta^b / a^b\| = 1/2 < 1$):
   - For $n = 1$, $S_{1, 1, 1/2}(1 \mid 1, 2, 1) = -1$ whereas the right-hand side of Theorem 1
     evaluates to $\binom{1}{1} (1/2)^1 (-1) = -1/2$.
   - For $n = 2$, $S_{2, 1, 1/2}(1 \mid 1, 2, 1) = -8/3$ whereas the umbral expansion
     $\sum_{l=0}^2 \binom{2}{l} S_{l, 1, 1/2}(1, 2, 1) [1]_{1/2}^{2-l}$ evaluates to
     $0 + 2(-1) + (-4/3) = -10/3$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-1107.5950/UnifiedQGenocchiPolynomials.lean`):
   - `Papers.arxiv_1107_5950.unifiedQGenocchiPoly_ne_printed_thm1`
   - `Papers.arxiv_1107_5950.unifiedQGenocchiPoly_ne_printed_cor1`
4. **Sharp repaired Lean theorem** (`Papers/arxiv-1107.5950/UnifiedQGenocchiPolynomials.lean`):
   - `Papers.arxiv_1107_5950.unifiedQGenocchiPoly_eq_q_shift_sum` (restoring the $q^{-kx}$
     prefactor).

---

### 3. Redundant $a^{-b}$ Factor in the Closed-Form Rational Formula and $a^{3b}$ in Reflection Symmetry (Section 2, Theorem 3 / Eq. (2.7) and Theorem 4)

1. **Source locations**: `unification_of_q-extension_Genocchi_polynomials.tex`, Section 2:
   - Line 317 (Eq. (2.6)) and Theorem 3 (Eq. (2.7), lines 329–347) print
     $$S_{n,\beta,q}(x \mid k, a, b) = \frac{k! [2]_q^{1-k}}{a^b} \left(\frac{1}{1-q}\right)^{n-k} \sum_{l=k}^n \binom{n}{l}\binom{l}{k} (-1)^{l-k} q^{(l-k)x} \frac{1}{\beta^b q^{l-k} - a^b}.$$
   - Theorem 4 (lines 372–389) prints
     $$S_{n,\beta^{-1},q^{-1}}(1 - x \mid k, a^{-1}, b) = (-1)^{n-k-1} q^{n-1} a^{3b} \beta^b S_{n,\beta,q}(x \mid k, a, b).$$
2. **Explanation and counterexamples**: When summing the geometric series in line 315 (Eq. (2.6)),
   $-\frac{1}{a^b} \sum_{m=0}^\infty \left(\frac{\beta^b}{a^b} q^l\right)^m = \frac{1}{\beta^b q^l - a^b}$
   cancels the leading factor $a^{-b}$; retaining $a^{-b}$ in line 317 produces a spurious factor of
   $a^{-b}$ in Eq. (2.7), which in turn propagates a spurious $a^{2b}$ into Theorem 4
   (yielding $a^{3b}$ instead of $a^b$). At $n = 1$, $k = 1$, $q = 1/2$, $x = 0$, $a = 2$,
   $b = 1$, $\beta = 1$:
   - From Eq. (2.2) and Eq. (2.5), $S_{1, 1, 1/2}(0 \mid 1, 2, 1) = -1$,
     whereas printed Eq. (2.7) evaluates to $-1/2$.
   - For the repaired rational form, $S_{1, 1^{-1}, (1/2)^{-1}}^{\mathrm{rat}}(1 \mid 1, 2^{-1}, 1)
     = 2$, matching $(-1)^{-1} (1/2)^0 \cdot 2^1 \cdot 1^1 \cdot (-1) = 2$, whereas the printed
     Theorem 4 right-hand side with $a^{3b}$ evaluates to $8$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-1107.5950/UnifiedQGenocchiPolynomials.lean`):
   - `Papers.arxiv_1107_5950.unifiedQGenocchiPoly_ne_printed_thm3`
   - `Papers.arxiv_1107_5950.unifiedQGenocchiClosedForm_ne_printed_thm4`
4. **Sharp repaired Lean theorems** (`Papers/arxiv-1107.5950/UnifiedQGenocchiPolynomials.lean`):
   - `Papers.arxiv_1107_5950.unifiedQGenocchiPoly_eq_closedForm` (without the spurious $a^{-b}$)
   - `Papers.arxiv_1107_5950.unifiedQGenocchiClosedForm_symm` (with $a^b$ in place of $a^{3b}$).

---

### 4. Omitted Exponent $b$ and Opposite Sign in the Difference Recurrence and Umbral Corollary (Section 2, Eq. (2.8), Theorem 5 / Eq. (2.9), and Corollary 2)

1. **Source locations**: `unification_of_q-extension_Genocchi_polynomials.tex`, Section 2:
   - Eq. (2.8) (lines 393–401), Theorem 5 (Eq. (2.9), lines 405–423), and Corollary 2 (lines
     428–447) print $\frac{\beta}{a}$ (respectively $\frac{\beta}{a q^k}$) in place of
     $\frac{\beta^b}{a^b}$ (respectively $\frac{\beta^b}{a^b q^k}$), and state
     $+\frac{[2]_q^{1-k}}{a^b} k!$ at $n = k$ instead of $-\frac{[2]_q^{1-k}}{a^b} k!$.
2. **Explanation and counterexamples**: From Eq. (2.2), shifting $m \mapsto m + 1$ in
   $\mathcal{F}_{\beta,q}(t, 1 \mid k, a, b)$ scales the weight $\beta^{bm} a^{-bm-b}$ by
   $\beta^b / a^b$. Subtracting $\mathcal{F}_{\beta,q}(t, 0 \mid k, a, b)$ leaves the $m = 0$
   term $-(-[2]_q^{1-k} a^{-b} t^k) = +\frac{[2]_q^{1-k}}{a^b} t^k$, so
   $S_{k,\beta,q}(k, a, b) - \frac{\beta^b}{a^b} S_{k,\beta,q}(1 \mid k, a, b) =
   -\frac{[2]_q^{1-k}}{a^b} k!$.
   - At $n = 1$, $k = 1$, $q = 1/2$, $a = 2$, $b = 1$, $\beta = 1$: the difference equals
     $(-1) - \frac{1}{2}(-1) = -1/2 \neq +1/2$.
   - At $n = 1$, $k = 1$, $q = 1/2$, $a = 2$, $b = 2$, $\beta = 1$: using $\beta / a = 1/2$ yields
     $-1/3 - \frac{1}{2}(-1/3) = -1/6$, matching neither $+1/4$ nor $-1/4$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-1107.5950/UnifiedQGenocchiPolynomials.lean`):
   - `Papers.arxiv_1107_5950.unifiedQGenocchiNumber_ne_printed_thm5_sign`
   - `Papers.arxiv_1107_5950.unifiedQGenocchiNumber_ne_printed_thm5_exp`
   - `Papers.arxiv_1107_5950.unifiedQGenocchiNumber_ne_printed_cor2`
4. **Sharp repaired Lean theorems** (`Papers/arxiv-1107.5950/UnifiedQGenocchiPolynomials.lean`):
   - `Papers.arxiv_1107_5950.unifiedQGenocchiGenFun_shift`,
     `Papers.arxiv_1107_5950.unifiedQGenocchiNumber_sub_mul_one`, and
     `Papers.arxiv_1107_5950.unifiedQGenocchiNumber_sub_umbral_sum`.

---

### 5. Omitted $(a^b)^{d - 1}$ Prefactor in the Distribution Formula (Section 2, Theorem 6)

1. **Source location**: `unification_of_q-extension_Genocchi_polynomials.tex`, Section 2, Theorem 6
   (lines 449–490).
2. **Explanation and counterexample**: In line 460, replacing $a$ by $a^d$ inside
   $S_{n, \beta^d, q^d}\left(\frac{x+l}{d} \mid k, a^d, b\right)$ turns the leading factor $a^{-b}$
   into $(a^d)^{-b} = a^{-bd}$, so the right-hand side of Theorem 6 requires the prefactor
   $(a^b)^{d - 1}$ to match $a^{-b}$. At $d = 2$, $n = 1$, $k = 1$, $q = 1/2$, $x = 0$, $a = 2$,
   $b = 1$, $\beta = 1$, the left-hand side is $-1$ while the unscaled sum on the right-hand side
   is $(1 + 1/2)(-1/3) = -1/2$.
3. **Compiling Lean counterexample** (`Papers/arxiv-1107.5950/UnifiedQGenocchiPolynomials.lean`):
   - `Papers.arxiv_1107_5950.unifiedQGenocchiPoly_ne_printed_thm6`.
4. **Sharp repaired Lean theorem** (`Papers/arxiv-1107.5950/UnifiedQGenocchiPolynomials.lean`):
   - `Papers.arxiv_1107_5950.unifiedQGenocchiPoly_distribution`.

---

### 6. Index Shift by $k$ in the Negative-Integer Interpolation Formula (Section 3, Theorem 8)

1. **Source location**: `unification_of_q-extension_Genocchi_polynomials.tex`, Section 3, Theorem 8
   (lines 550–566):
   $$\boldsymbol{\Im}_{\beta, q}(-n; x, a, b) = -\frac{(n - k)!}{n!} S_{n, \beta, q}(x \mid k, a, b).$$
2. **Explanation and counterexample**: Evaluating Eq. (3.1) at $s = -n$ gives
   $\boldsymbol{\Im}_{\beta, q}(-n; x, a, b) = [2]_q^{1-k} \sum_{m=0}^\infty \beta^{bm} a^{-bm-b}
   [m + x]_q^n$, where the exponent of $[m + x]_q$ is $n$, matching
   $-\frac{n!}{(n + k)!} S_{n + k, \beta, q}(x \mid k, a, b)$ (or equivalently evaluating
   $\boldsymbol{\Im}_{\beta, q}$ at $s = -(n - k)$ for $n \ge k$). At $\beta = 1$, $q = 1/2$,
   $x = 1$, $k = 1$, $a = 2$, $b = 1$, and $n = 1$,
   $\boldsymbol{\Im}_{1, 1/2}(-1; 1, 2, 1) = 4/3$, whereas
   $-\frac{(1 - 1)!}{1!} S_{1, 1, 1/2}(1 \mid 1, 2, 1) = 1$.
3. **Compiling Lean counterexample** (`Papers/arxiv-1107.5950/HurwitzZetaInterpolation.lean`):
   - `Papers.arxiv_1107_5950.unifiedQHurwitzZeta_neg_one_ne_printed_thm8` (using
     `Papers.arxiv_1107_5950.unifiedQHurwitzZeta_neg_one_witness` and
     `Papers.arxiv_1107_5950.unifiedQGenocchiPoly_one_one`).
4. **Sharp repaired Lean theorems** (`Papers/arxiv-1107.5950/HurwitzZetaInterpolation.lean`):
   - `Papers.arxiv_1107_5950.unifiedQHurwitzZeta_neg_nat_eq_poly_add` (at $s = -n$ for all
     $n, k \in \mathbb{N}$)
   - `Papers.arxiv_1107_5950.unifiedQHurwitzZeta_neg_sub_eq_poly` (at $s = -(n - k)$ for
     $k \le n$).

---

### Formalization Notes on Routine Conventions

- **Domain and convergence hypotheses**: The infinite series defining
  $\mathcal{F}_{\beta, q}(t, x \mid k, a, b)$, $S_{n, \beta, q}(x \mid k, a, b)$, and
  $\boldsymbol{\Im}_{\beta, q}(s; x, a, b)$ converge absolutely and define entire functions under
  the standard domain hypotheses $0 < q < 1$, $a \neq 0$ (with $a > 0$ for real branch
  compatibility in reflection and distribution identities), $\|\beta^b / a^b\| < 1$, $1 \le d$, and
  $x \notin -\mathbb{N}$ (in particular $x > 0$ for the Mellin transform); polynomial formulas with
  $(n - k)!$ use the descending factorial $(n)_k$ so that terms with $n < k$ vanish.
- **Minor typographical notes**: In line 112, Ozden's specialization uses $k = 0$ even though line 94
  states $k \in \mathbb{N} = \{1, 2, 3, \dots\}$; line 274 prints $S_{\beta,q}(x \mid k, a, b)$ in
  the umbral convention explanation instead of $S_{\beta,q}(k, a, b)$; and line 511 prints a
  duplicated $t$ in $e^{-t[m+x]_q t}$ inside the Mellin integrand.

## Source & Attribution

- **Title**: *A Unified Generating Function of the $q$-Genocchi Polynomials with their Interpolation
  Functions*
- **Author(s)**: Serkan Araci, Mehmet Açikgöz, Hassan Jolany, Jong Jin Seo
- **Source**: [https://arxiv.org/abs/1107.5950](https://arxiv.org/abs/1107.5950)
  (`arXiv:1107.5950v1`, 2011-07-29; published in *Proc. Jangjeon Math. Soc.* **15** (2012), no. 2)
- **Copyright**: Copyright © 2011 Serkan Araci, Mehmet Açikgöz, Hassan Jolany, and Jong Jin Seo
  (retained by the original authors under CC BY 3.0).
- **Source Paper License**:
  [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/)
  ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 3.0 subject to its
  disclaimer of warranties and limitation of liability (Sections 5–6 of
  [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1107.5950.lean` and
  `Papers/arxiv-1107.5950/*.lean`) and accompanying documentation (`README.md`) are an
  AI-generated adapted work formalizing the definitions, theorems, and proofs of the source preprint
  in Lean 4 (with sharp repaired statements and compiling counterexamples for the mathematical
  discrepancies recorded in `## Formalization Notes`). No endorsement by, or affiliation with, the original
  authors or copyright holders is implied.

## Scope & Overview

All formalizable results across Sections 1–3 of `unification_of_q-extension_Genocchi_polynomials.tex`
are formalized inside `namespace Papers.arxiv_1107_5950` over canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Polynomial.genocchi`, `Polynomial.euler`, `eulerGenKernel`,
`Bernoulli.bernoulliGenKernel`, `Real.qBracket`, `hqGenocchiNumber`, `qGenocchiNumber`,
`MeasureTheory.HasMellin`, `Complex.Gamma`, `Differentiable`, and `AnalyticOnNhd`). Six mathematical
discrepancies in the compiled preprint (shifted-disk convergence radius for Ozden's series, omitted
$q^{-kx}$ factor in the $q$-shift identity, redundant $a^{-b}$ in the closed form and $a^{3b}$ in
reflection symmetry, omitted $b$ exponent and flipped sign in the difference recurrence, omitted
$(a^b)^{d-1}$ factor in the distribution formula, and the $k$-shift in negative-integer Hurwitz-zeta
interpolation) are documented with compiling Lean counterexamples and sharp amended theorems in
`## Formalization Notes`.

## Module Architecture

| Module | Lines | Description |
|:--- | ---: |:--- |
| `UnifiedGenocchiPreliminaries.lean` | 944 | Classical Genocchi–Euler bridge $G_n(X) = n E_{n-1}(X)$ and analytic EGF on $\|z\| < \pi$, Ozden's generating kernel and classical specializations, zero-free disk convergence + shifted-disk counterexample, $q \to 1$ limit of `Real.qBracket`, and Kim's $q$-Genocchi / $(h, q)$-Genocchi series bridged to `qGenocchiNumber` |
| `UnifiedQGenocchiPolynomials.lean` | 1,420 | Unified $q$-Genocchi generating function $\mathcal{F}_{\beta,q}$, polynomials $S_{n,\beta,q}(x \mid k, a, b)$, closed form, exponential generating series, $q \to 1^-$ limit, repaired $q$-shift / reflection / difference / umbral / distribution identities, and 8 compiling counterexamples |
| `HurwitzZetaInterpolation.lean` | 806 | Unified $q$-extension Hurwitz-zeta function $\boldsymbol{\Im}_{\beta,q}(s; x, a, b)$, entirety on $\mathbb{C}$, Mellin integral representation on $\{\mathrm{Re}(s) > 0\}$, $\Gamma(s)$ residues at $-n$, repaired negative-integer interpolation and counterexample, and Section 1–2 bridges |

## Source Correspondence

All declarations below live in `namespace Papers.arxiv_1107_5950`:

| Source Item | Lines | Lean Declaration(s) | Module | Verdict |
|:--- |:--- |:--- |:--- |:--- |
| Ozden generating function (Eq. (1.1)) & specializations | 87–116 | `ozdenGenKernel`, `ozdenUnifiedPoly`, `ozdenUnifiedPoly_euler`, `ozdenUnifiedPoly_genocchi`, `ozdenUnifiedPoly_bernoulli`, `hasSum_ozdenUnifiedPoly_of_cpow_ne`, `hasSum_ozdenUnifiedPoly_of_cpow_eq`, `not_summable_ozdenUnifiedPoly_at_two_exp_one` | `UnifiedGenocchiPreliminaries` | Repaired with counterexample |
| Classical Euler & Genocchi generating series (Eq. (1.2)–Eq. (1.4)) | 117–133 | `genocchiPoly_eq_X_mul_eulerPoly`, `genocchi_eq_mul_euler_sub_one`, `genocchiGenKernel`, `hasSum_aeval_genocchi_mul_pow_div_factorial`, `hasSum_real_aeval_genocchi_mul_pow_div_factorial` | `UnifiedGenocchiPreliminaries` | Faithful |
| $q$-number limit & Kim / $(h, q)$-Genocchi series | 135–156 | `tendsto_qBracket_nhds_one`, `kimQGenocchiSeries`, `hqGenocchiSeries`, `summable_hqGenocchiSeries_term`, `kimQGenocchiSeries_zero_eq_qGenocchiNumber`, `unifiedQGenocchiPoly_succ_q_neg_one_eq_kimQGenocchiSeries` | `UnifiedGenocchiPreliminaries`, `HurwitzZetaInterpolation` | Faithful |
| Definition 1 (Eq. (2.1), Eq. (2.2)) & $q \to 1^-$ limit | 166–210 | `unifiedQGenocchiGenFun`, `unifiedQGenocchiPoly`, `unifiedQGenocchiNumber`, `hasSum_unifiedQGenocchiPoly_mul_pow_div_factorial`, `tendsto_unifiedQGenocchiGenFun_nhdsLT_one_eq_ozdenGenKernel` | `UnifiedQGenocchiPolynomials`, `HurwitzZetaInterpolation` | Faithful |
| Factorization (Eq. (2.3)), Theorem 1, Corollary 1 (Eq. (2.4)) | 212–276 | `unifiedQGenocchiGenFun_eq_mul_zero`, `unifiedQGenocchiPoly_eq_q_shift_sum`, `unifiedQGenocchiPoly_ne_printed_thm1`, `unifiedQGenocchiPoly_ne_printed_cor1` | `UnifiedQGenocchiPolynomials` | Repaired with counterexamples |
| Theorem 2 (Eq. (2.5)) | 278–308 | `unifiedQGenocchiPoly_eq_factorial_div_tsum`, `unifiedQGenocchiPoly_eq_zero_of_lt` | `UnifiedQGenocchiPolynomials` | Faithful |
| Theorem 3 (Eq. (2.7)) | 310–347 | `unifiedQGenocchiClosedForm`, `unifiedQGenocchiPoly_eq_closedForm`, `unifiedQGenocchiPoly_ne_printed_thm3` | `UnifiedQGenocchiPolynomials` | Repaired with counterexample |
| Theorem 4 (reflection symmetry) | 349–389 | `unifiedQGenocchiClosedForm_symm`, `unifiedQGenocchiClosedForm_ne_printed_thm4` | `UnifiedQGenocchiPolynomials` | Repaired with counterexample |
| Eq. (2.8), Theorem 5 (Eq. (2.9)), Corollary 2 | 391–447 | `unifiedQGenocchiGenFun_shift`, `unifiedQGenocchiNumber_sub_mul_one`, `unifiedQGenocchiNumber_sub_umbral_sum`, `unifiedQGenocchiNumber_ne_printed_thm5_sign`, `unifiedQGenocchiNumber_ne_printed_thm5_exp`, `unifiedQGenocchiNumber_ne_printed_cor2` | `UnifiedQGenocchiPolynomials` | Repaired with counterexamples |
| Theorem 6 (distribution formula) | 449–490 | `unifiedQGenocchiPoly_distribution`, `unifiedQGenocchiPoly_ne_printed_thm6` | `UnifiedQGenocchiPolynomials` | Repaired with counterexample |
| Mellin derivation & Theorem 7 (Eq. (3.1)) | 500–548 | `unifiedQHurwitzZeta`, `summable_unifiedQHurwitzZeta_term`, `analyticOnNhd_unifiedQHurwitzZeta`, `hasMellin_unifiedQGenocchiGenFun_neg`, `inv_Gamma_mul_mellin_unifiedQGenocchiGenFun` | `HurwitzZetaInterpolation` | Faithful |
| Theorem 8 & Gamma residue proof | 550–598 | `tendsto_add_natCast_mul_Gamma_nhdsNE_neg`, `unifiedQHurwitzZeta_neg_nat`, `unifiedQHurwitzZeta_neg_nat_eq_poly_add`, `unifiedQHurwitzZeta_neg_sub_eq_poly`, `unifiedQHurwitzZeta_neg_one_ne_printed_thm8` | `HurwitzZetaInterpolation` | Repaired with counterexample |
