# Some Results for the Apostol–Genocchi Polynomials of Higher Order (`arXiv:1104.1501v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, corollaries, and remarks of
`arXiv:1104.1501v1`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no custom axioms.

## Source & Attribution

- **Title**: *Some Results for the Apostol-Genocchi Polynomials of Higher Order*
- **Authors**: Hassan Jolany and Hesam Sharifi
- **Copyright**: Copyright © 2011 Hassan Jolany and Hesam Sharifi (retained under the source
  license)
- **Source**: [https://arxiv.org/abs/1104.1501](https://arxiv.org/abs/1104.1501), formalized from
  version `arXiv:1104.1501v1` (submitted 2011-04-08; published in *Bulletin of the Malaysian
  Mathematical Sciences Society*, vol. 36, no. 2, 2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 3.0` without warranties
  of any kind (see Sections 5–6 of
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The modules under `Papers/arxiv_1104_1501/` and
  `README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:1104.1501v1`;
  mathematical definitions, statements, and proofs have been translated into Lean 4, with statement
  discrepancies documented and repaired in `## Formalization Notes`. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source
of Hassan Jolany and Hesam Sharifi, *"Some results for the Apostol-Genocchi polynomials of higher
order"*, `arXiv:1104.1501v1` (`main.tex`, submitted 2011-04-08). Each
item below cites the exact location in `arXiv:1104.1501v1`, explains the mathematical discrepancy,
lists the compiling Lean 4 counterexample on canonical carriers satisfying the paper's standing and
local assumptions, and gives the amended theorem proved in `Papers/arxiv_1104_1501/`.

---

### 1. Non-Natural Order $\alpha \in \mathbb{C} \setminus \mathbb{N}_0$, Disk Radius at $\lambda = 1$, and Introductory Conventions

- **Location in `arXiv:1104.1501v1`**:
  - Section 1, p. 2 (`main.tex:153`), p. 3 (`main.tex:166`), and pp. 3–4 (`main.tex:216-225,
    234, 242-247`);
  - Section 2, Theorem 2.1 (Eq. (1), `main.tex:298-306`), Corollary 2.2 (`main.tex:341-345`),
    Theorem 2.4 (`main.tex:354-358`), and Corollary 2.5 (`main.tex:377-382`);
  - Section 3, Theorems 3.1–3.3 (Eqs. (2)–(7), `main.tex:565-624`).
- **Note**:
  1. Unlike the Nörlund Bernoulli and Euler kernels $\left(\frac{z}{e^z - 1}\right)^\alpha$ and
     $\left(\frac{2}{e^z + 1}\right)^\alpha$, whose bases approach $1$ as $z \to 0$, the
     Apostol–Genocchi kernel $\frac{2z}{\lambda e^z + 1}$ vanishes to first order at $z = 0$
     whenever $\lambda \neq -1$ (including $\lambda = 1$). For $\alpha \in \mathbb{C} \setminus
     \mathbb{N}_0$, $\left(\frac{2z}{\lambda e^z + 1}\right)^\alpha e^{xz}$ carries a fractional or
     negative-power factor $z^\alpha$ at $z = 0$ and therefore does not admit a Maclaurin series
     $\sum_{n=0}^\infty G_n^{(\alpha)}(x; \lambda)\frac{z^n}{n!}$. Moreover, in Corollary 2.5
     ($\lambda = 1$, even $m$), where the Nörlund Bernoulli polynomials $B_n^{(\alpha)}$ on the
     right-hand side are classically defined for all $\alpha \in \mathbb{C}$, the unrestricted
     multi-index series over $v_1, \dots, v_{m-1} \ge 0$ fails to converge for non-natural orders
     (for instance at $\alpha = -1$, $m = 2$, $n = 0$, every summand equals $1$).
  2. On `main.tex:234`, the convergence region of $\frac{2z e^{xz}}{\lambda e^z + 1}$ at
     $\lambda = 1$ is written parenthetically as $|z| < 2\pi$; because $e^{\pi i} + 1 = 0$, the
     singularity nearest the origin lies at $|z| = \pi$, so the maximal open disk of convergence at
     $\lambda = 1$ is $|z| < \pi$.
  3. On `main.tex:153` and `main.tex:166`, the introductory review writes $G_{2n} = 2n E_{2n-1}$
     (calling $E_n$ Euler numbers, whereas classical odd Euler numbers vanish and $E_{2n-1}(0)$ is
     the intended Euler polynomial evaluation) and describes $G_k(x)$ as having degree $k$ (whereas
     $G_0 = 0$ and $G_1 = 1$ yield $\deg G_k(x) = k - 1$ for $k \ge 1$, matching the explicit list
     $G_1(x), \dots, G_6(x)$ on `main.tex:167-169`).
- **Lean counterexamples / sharpness witnesses**:
  - `not_exists_hasSum_genocchiKernelPhi_neg_one` and
    `exists_hasSum_genocchiKernelPhi_iff_mem_range_natCast` (`Preliminaries.lean`): at $\lambda = 1$
    and $x = 0$, $\left(\frac{2t}{e^t + 1}\right)^\alpha$ admits a convergent Maclaurin series on
    some interval $(0, r)$ ($r > 0$) if and only if $\alpha \in \mathbb{N}_0$.
  - `not_summable_norlundBernoulli_cor25_neg_one` (`Multiplication.lean`): at $\alpha = -1$,
    $m = 2$, $n = 0$, the multi-index series in Corollary 2.5 is not summable for any $x \in
    \mathbb{C}$.
  - `Complex.exp_pi_mul_I_add_one_and_norm_lt_two_pi` and
    `not_summable_apostolGenocchi_one_of_pi_lt_norm` (`TwoVariable.lean`): $z = \pi i$ satisfies
    $\|z\| = \pi < 2\pi$ with $e^z + 1 = 0$, and the $\lambda = 1$ generating series diverges for
    every $\|z\| > \pi$.
  - `eulerNumber_two_mul_add_one` (`PaperLib`), `Polynomial.degree_genocchi`, and
    `Polynomial.natDegree_genocchi` (`Preliminaries.lean`).
- **Amended statements**:
  - For integer orders $l \in \mathbb{N}_0$, $G_n^{(l)}(x; \lambda)$ and $B_n^{(l)}(x; \lambda)$ are
    well-defined for every $\lambda \in \mathbb{C}$, the multi-index sums have finite support
    $\sum_{i=1}^{m-1} v_i \le l$, and both the finite-sum and `tsum` forms of Theorems 2.1 and 2.4,
    Corollaries 2.2 and 2.5, and Theorems 3.1–3.3 hold unconditionally
    (`apostolGenocchi_mul_of_odd_complex`, `apostolGenocchi_mul_of_odd_complex_tsum`,
    `apostolGenocchi_one_mul_of_odd`, `apostolGenocchi_mul_of_even_complex`,
    `apostolGenocchi_mul_of_even_complex_tsum`, `apostolGenocchi_one_mul_of_even_norlund`,
    `genApostolGenocchiNumber_eq_apostolGenocchi`, `genApostolGenocchiPoly_eq_apostolGenocchi`).
  - Analytic convergence on $\|z\| < \pi$ at $\lambda = 1$ (`hasSum_apostolGenocchi_one`) and on an
    open disk around $0$ for every $\lambda \neq -1$ (`exists_pos_hasSum_apostolGenocchi`);
    $G_{2n} = 2n E_{2n-1}(0)$ (`genocchiNumber_two_mul_eq_euler_eval_zero`); and for every
    $k \ge 1$, `(Polynomial.genocchi k).degree = k - 1` (`Polynomial.degree_genocchi`) and
    `(Polynomial.genocchi k).natDegree = k - 1` (`Polynomial.natDegree_genocchi`).

---

### 2. Intermediate Weight Slices in Higher-Order Howard-Type Recurrences (Theorems 2.9 & 2.13, Corollaries 2.10 & 2.14)

- **Location in `arXiv:1104.1501v1`**:
  - Section 2, Theorem 2.9 (`main.tex:440-445`) and proof step `main.tex:458-460`;
  - Section 2, Corollary 2.10 (`main.tex:468-473`);
  - Section 2, Theorem 2.13 (`main.tex:490-494`) and proof step `main.tex:505-506`;
  - Section 2, Corollary 2.14 (`main.tex:515-518`).
- **Note**:
  - In the proofs of Theorem 2.9 (`main.tex:458-460`) and Theorem 2.13 (`main.tex:505-506`),
    expanding $\bigl(1 + \sum_{q=1}^{m-1} (-\lambda)^q e^{qt}\bigr)^l$ sums over all multi-indices
    with $0 \le v_1 + \dots + v_{m-1} \le l$. Separating the zero tuple $v_1 = \dots = v_{m-1} = 0$
    leaves $1 \le v_1 + \dots + v_{m-1} \le l$, which decomposes by total weight $j = v_1 + \dots +
    v_{m-1} \in \{1, \dots, l\}$ into $\sum_{j=1}^l \binom{l}{j} (-1)^j Z_{n-k}^{(j)}(m - 1;
    \lambda)$ (with outer prefactor $-1$ in Theorem 2.9 and $(-2)^l$ in Theorem 2.13). The stated
    formulas retain only the top slice $j = l$ (where the outer prefactor combines with $(-1)^l$
    to give $-(-1)^l = (-1)^{l-1}$ in Theorem 2.9 and $(-2)^l(-1)^l = 2^l$ in Theorem 2.13). When
    $l = 1$, $\{1, \dots, 1\} = \{1\}$ has no omitted intermediate slices, so Corollaries 2.11 and
    2.12 (and Theorem 2.13 at $l = 1$) hold verbatim. For $l \ge 2$, the omitted intermediate
    slices $1 \le j \le l - 1$ are nonzero in general; for $l = 0$, the index set $\{1, \dots, l\}$
    is empty, and retaining the $j = l = 0$ slice double-counts the separated $j = 0$ term at
    $n = 0$.
  - Additionally, in Corollary 2.10 (`main.tex:471`), setting $\lambda = 1$ omits the factor $m^k$
    inside the sum, and in Corollary 2.14 (`main.tex:517`), the summand writes $B_n^{(l)}$ instead
    of $B_k^{(l)}$.
- **Lean counterexamples** (`Multiplication.lean`):
  - `counterexample_thm29_single_slice`: refutes the single-slice formula of Theorem 2.9 at odd
    $m = 3$, $n = 2$, $l = 2$, $\lambda = 2/3$.
  - `counterexample_cor210_stated` and `counterexample_cor210_single_slice`: refute Corollary 2.10
    as written at $m = 3$, $n = 2$, $l = 1$ (omitted $3^k$) and at $m = 3$, $n = 3$, $l = 2$ (even
    with $3^k$ restored).
  - `counterexample_thm213_single_slice`: refutes the single-slice formula of Theorem 2.13 at even
    $m = 2$, $n = 1$, $l = 2$, $\lambda = 1$.
  - `counterexample_cor214_stated`: refutes Corollary 2.14 as written at even $m = 2$, $n = 1$,
    $l = 1$.
- **Amended statements** (`Multiplication.lean`):
  - `apostolGenocchiNumber_odd_pow_mul_sub` (amended Theorem 2.9) and
    `apostolGenocchiNumber_one_odd_pow_sub` (amended Corollary 2.10), together with verbatim
    order-$1$ specializations `apostolGenocchiNumber_one_order_odd_recurrence` (Corollary 2.11) and
    `genocchiNumber_odd_recurrence` (Corollary 2.12).
  - `apostolGenocchiNumber_even_pow_mul_sub` (amended Theorem 2.13),
    `apostolGenocchiNumber_one_even_pow_sub` (amended Corollary 2.14), and verbatim order-$1$
    specializations `apostolGenocchiNumber_one_order_even_recurrence` and
    `genocchiNumber_even_recurrence`.

---

### 3. Factor of $2^\alpha$ in the Derivative Recurrence of Remark 3.4

- **Location in `arXiv:1104.1501v1`**: Section 3, Remark 3.4 (`main.tex:637-644`).
- **Note**: Line 638 writes $\frac{t^\alpha}{(\lambda e^{t \ln(b/a)} +
  1)^\alpha}$ instead of $\frac{(2t)^\alpha}{(\lambda e^{t \ln(b/a)} + 1)^\alpha}$ for the
  generating function of $G_n^{(\alpha)}(x; a, b, c; \lambda)$. Because $(2t)^{l+1} = 2t \cdot
  (2t)^l$, expressing the logarithmic derivative in terms of order-$(l + 1)$ polynomials introduces
  a factor of $\frac{1}{2}$ on the left-hand side of `main.tex:641`.
- **Lean counterexample** (`GeneralizedAbc.lean`): `counterexample_rem34_unhalved` refutes the
  unhalved identity at $a = 1$, $b = e$, $c = e$, $x = 0$, $\lambda = 1$, $l = 1$, $n = 2$ (where
  $a, b, c > 0$, $a \neq b$, and $a \neq -b$, giving left-hand side $2$ vs right-hand side $1$).
- **Amended statement** (`GeneralizedAbc.lean`): `genApostolGenocchiPoly_deriv_recurrence` proves
  the identity for all $a, b, c > 0$ and $\lambda \in \mathbb{C}$ away from the singular locus
  $(a = b \wedge \lambda = -1)$ (i.e., whenever $a \neq b$ or $\lambda \neq -1$), for all $n \ge 1$,
  $l \in \mathbb{N}_0$, and $x \in \mathbb{R}$, with the factor $\frac{1}{2}$ restored on the
  left-hand side.

---

### 4. Shifted Genocchi Index in the $(a, b)$-Bernoulli–Genocchi Convolution of Remark 3.5

- **Location in `arXiv:1104.1501v1`**: Section 3, Remark 3.5 (`main.tex:650`).
- **Note**: Line 650 states
  $$B_n(x + y, a, b) = \frac{1}{2}\sum_{k=0}^n \frac{1}{n - k + 1}\binom{n}{k}
    \bigl[B_k(y, a, b) + B_k(y + 1, a, b)\bigr] G_{n-k}(x).$$
  Because $\frac{e^{xt}}{e^t + 1} = \frac{1}{2t}\sum_{m=0}^\infty G_m(x)\frac{t^m}{m!} =
  \frac{1}{2}\sum_{j=0}^\infty \frac{G_{j+1}(x)}{j + 1}\frac{t^j}{j!}$ (with $G_0(x) = 0$), the
  Cauchy product requires $G_{n-k+1}(x)$ rather than $G_{n-k}(x)$. At $n = 0$, $G_0(x) = 0$ makes
  the written right-hand side vanish identically, whereas $B_0(x + y, a, b) = \frac{1}{\ln b -
  \ln a} \neq 0$. (The remaining three identities in Remark 3.5 — `main.tex:647`, `main.tex:651`,
  and `main.tex:659` — hold as written.)
- **Lean counterexample** (`GeneralizedAbc.lean`): `counterexample_rem35_unshifted` refutes the
  unshifted $G_{n-k}(x)$ formula at $n = 0$, $a = 1$, $b = e$, $x = 0$, $y = 0$ ($1 \neq 0$).
- **Amended statement** (`GeneralizedAbc.lean`): `genBernoulliAbPoly_add_eq_sum_genocchi` proves
  the convolution with $G_{n-k+1}(x)$ for all $a, b > 0$ with $a \neq b$, $n \in \mathbb{N}_0$, and
  $x, y \in \mathbb{R}$.

---

### 5. Factorial Normalization of Two-Variable Genocchi Polynomials in Theorem 4.1

- **Location in `arXiv:1104.1501v1`**: Section 4, Theorem 4.1 (`main.tex:671-697`, specifically
  lines 673, 677, 689, and 693).
- **Note**: Line 677 defines the two-variable polynomials $G_n(u, v, \lambda)$
  via the exponential generating function $\sum_{n=0}^\infty G_n(u, v, \lambda)\frac{t^n}{n!} =
  \frac{2t e^{u t + v t^2}}{\lambda e^t + 1}$, which yields $G_n(u, v, \lambda) = n!\sum_{s=0}^{\lfloor
  n/2 \rfloor}\frac{v^s G_{n-2s}(u; \lambda)}{s!(n - 2s)!}$. On line 689 of the proof, the factor
  $\frac{1}{n!}$ is omitted on the right-hand side, leading line 693 to write ${}_{H}G_n(x, y,
  \lambda) = \sum_{s=0}^{\lfloor n/2 \rfloor}\frac{y^s G_{n-2s}(x, \lambda)}{s!(n - 2s)!}$ without
  $n!$. Comparing the exponential-generating-function left-hand side $G_n(mx, py, \lambda)$ against
  the un-normalized right-hand side omits a factor of $n!$ for $n \ge 2$. (In Remark 4.2 on line
  701, both sides use ${}_{H}G_n$, so the identity holds under both normalizations.)
- **Lean counterexample** (`TwoVariable.lean`): `counterexample_thm41_unnormalized` shows that at
  $x = 1 > 0$, $y = 1 > 0$, odd $m = 1$, $p = 1$, $n = 2$, and $\lambda = 1$, the exponential
  generating function gives $G_2(1, 1, 1) = 1$ whereas the un-normalized line-693 sum gives $1/2$.
- **Amended statements** (`TwoVariable.lean`): `hermiteApostolGenocchiPoly_mul_of_odd` and
  `hermiteApostolGenocchiPoly_mul_of_odd_Ioi` prove Theorem 4.1 for the exponential-generating
  two-variable Hermite–Apostol–Genocchi polynomials (`hermiteApostolGenocchiPoly`), and
  `hermiteApostolGenocchiPoly_mul_of_odd_unnormalized` records the equivalent formula in terms of
  `unnormalizedHermiteGenocchi` with the $n!$ factor explicitly restored. Remark 4.2 is proved under
  both conventions in `hermiteApostolGenocchiPoly_mul_sq_of_odd` and
  `unnormalizedHermiteGenocchi_mul_sq_of_odd`.

## Mathematical Scope

Every section of `arXiv:1104.1501v1` (`main.tex`) is formalized in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Higher-order Apostol–Genocchi, Apostol–Bernoulli, and Nörlund foundations**
   (`PaperLib/NumberTheory/BernoulliPolynomial/ApostolGenocchi.lean`):
   - Generalized multinomial coefficients `Bernoulli.genMultinomial`, multi-index boxes
     `Bernoulli.multiIndexBox`, and weighted index sums `Bernoulli.multiIndexWeight`.
   - Formal binomial power series and Nörlund higher-order Bernoulli and Euler numbers and
     polynomials (`PowerSeries.norlundBernoulli`, `Polynomial.norlundBernoulli`,
     `PowerSeries.norlundEuler`, `Polynomial.norlundEuler`) over commutative $\mathbb{Q}$-algebras.
   - Universal formal generating kernels `PowerSeries.apostolGenocchiKernel` and
     `PowerSeries.apostolBernoulliKernel` over characteristic-zero fields (valid for every parameter
     $\lambda$, including the boundary values $\lambda = \pm 1$), higher-order numbers and Appell
     polynomials `apostolGenocchiNumber`, `Polynomial.apostolGenocchi`,
     `higherOrderApostolBernoulliNumber`, and `Polynomial.higherOrderApostolBernoulli`, the Riccati
     differential equation, lowering-order recurrence, and general Raabe-type odd and even
     multiplication theorems.
2. **Section 1 — Preliminaries and Motivation** (`Papers/arxiv_1104_1501/Preliminaries.lean`,
   `Papers/arxiv_1104_1501/TwoVariable.lean`, `Papers/arxiv_1104_1501/GeneralizedAbc.lean`):
   - Signed and unsigned Genocchi numbers, convergent complex generating series on $\|z\| < \pi$,
     real hyperbolic (`-\tanh(t/2)`) and circular (`\tan(x/2)`) generating series on $(-\pi, \pi)$,
     Euler-number expansions of $G_{2n}$, the Euler-polynomial identity $G_{2n} = 2n E_{2n-1}(0)$,
     explicit polynomials $G_3(X), \dots, G_6(X)$, exact degree $k - 1$, and values $G_8, G_{10},
     G_{12}$.
   - Complex partial differential equations for the kernel $\phi(x, t; \alpha) =
     \left(\frac{2t}{e^t + 1}\right)^\alpha e^{xt}$ (`deriv_genocchiKernelPhi_left`,
     `pde_genocchiKernelPhi_slitPlane` on the full complex slit-plane domain
     $\frac{2t}{e^t + 1} \in \mathbb{C} \setminus (-\infty, 0]$, and `pde_genocchiKernelPhi` on
     real $t > 0$), sharp characterization of Maclaurin series existence on $(0, r)$ by
     $\alpha \in \mathbb{N}_0$ (`exists_hasSum_genocchiKernelPhi_iff_mem_range_natCast`), complex
     analytic convergence of higher-order Apostol–Genocchi generating series
     (`exists_pos_hasSum_apostolGenocchi`, `hasSum_apostolGenocchi_one`), and the
     quadratic-exponential numbers ${}_{H}G_n(\lambda)$ and ${}_{H}G_n(a, b; \lambda)$ with their
     formal generating identities.
3. **Section 2 — Multiplication Formulas, Multiple Alternating Sums, and Recurrences**
   (`Papers/arxiv_1104_1501/Multiplication.lean`):
   - Luo's multiple alternating sums $Z_k^{(l)}(m; \lambda)$ (`Bernoulli.multiAltSum`),
     $Z_k(m; \lambda)$ (`Bernoulli.weightedAltSum`), and $Z_k(m)$ (`Bernoulli.altPowerSum`), their
     exponential generating series, and multi-index weight-slice decomposition.
   - Odd and even Raabe-type multiplication formulas (Theorems 2.1 and 2.4; Corollaries 2.2, 2.3,
     2.5, and 2.6) in both finite-sum and `tsum` forms, including specializations to
     `Polynomial.genocchi`, `Polynomial.bernoulli`, and `Polynomial.norlundBernoulli`.
   - Closed-form evaluation of $Z_n^{(l)}(m; \lambda)$ and $Z_n^{(l)}(m)$ via rising factorials and
     higher-order Apostol–Genocchi polynomials (Theorem 2.7 and Corollary 2.8).
   - Howard-type odd and even recurrences (repaired all-slice Theorems 2.9 and 2.13 and Corollaries
     2.10 and 2.14, together with verbatim order-$1$ Corollaries 2.11 and 2.12) and the
     lowering-order recurrence (Theorem 2.15).
4. **Section 3 — Generalized $(a, b, c)$-Apostol–Genocchi Polynomials**
   (`Papers/arxiv_1104_1501/GeneralizedAbc.lean`):
   - Direct formal-power-series definitions of $(a, b, c)$-generalized Bernoulli polynomials,
     $(a, b)$-Euler numbers, and higher-order $(a, b, c)$-Apostol–Genocchi numbers and polynomials
     (`genApostolGenocchiNumber`, `genApostolGenocchiAbPoly`, `genApostolGenocchiPoly`).
   - Reduction to higher-order Apostol–Genocchi polynomials (Theorems 3.1 and 3.2), the six
     shift, parameter-scaling, order-addition, iterated real differentiation (`iteratedDeriv`), and
     interval integration (`intervalIntegral`) identities of Theorem 3.3, the repaired derivative
     recurrence of Remark 3.4, and the Bernoulli–Euler–Genocchi convolution identities of
     Remark 3.5.
5. **Section 4 — Two-Variable Genocchi Multiplication Theorem**
   (`Papers/arxiv_1104_1501/TwoVariable.lean`):
   - Exponential-generating definition and finite-sum expansion of two-variable
     Hermite–Apostol–Genocchi polynomials `hermiteApostolGenocchiPoly`, the odd-$m$ multiplication
     theorem (Theorem 4.1), and the $p = m^2$ specialization (Remark 4.2).

Routine domain and index guards left tacit in the paper — such as $c \neq 1$ when dividing by
$\ln c$ in Theorem 3.3, Eq. (7), $\ell \le n$ when writing $\frac{n!}{(n - \ell)!}$ in Theorem 3.3,
Eq. (6) (alongside an unconditional `Nat.descFactorial` formulation), $t \neq 0$ and $e^t + 1 \neq 0$
plus the principal-branch slit-plane condition on the complex kernel $\phi(x, t; \alpha)$
(`pde_genocchiKernelPhi_slitPlane`), $a \neq b \vee \lambda \neq -1$ on the $(a, b, c)$
derivative recurrence of Remark 3.4, $a \neq 0$ and $b \neq 0$ when dividing by $ab$ in
${}_{H}G_n(a, b; \lambda)$, and obvious dummy-index normalizations (including $n$ for the
right-hand index $k$ in Theorem 3.3, Eq. (5) on `main.tex:616`) — are made explicit directly in
the Lean signatures. Differences from the source statements in `arXiv:1104.1501v1` (non-natural
orders $\alpha \notin \mathbb{N}_0$, omitted intermediate multinomial weight slices for $l \ge 2$ in
Theorems 2.9 and 2.13, the factor of $1/2$ in Remark 3.4, the shifted index $G_{n-k+1}(x)$ in
Remark 3.5, and the $n!$ normalization in Theorem 4.1) are documented with compiling
counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Source section (`main.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Reusable foundations | `PaperLib/NumberTheory/BernoulliPolynomial/ApostolGenocchi.lean` | Generalized multinomials, Nörlund Bernoulli/Euler polynomials, higher-order Apostol–Genocchi & Apostol–Bernoulli kernels/polynomials, lowering orders, and Raabe multiplication |
| Section 1 (`lines 60–258`) | `Papers/arxiv_1104_1501/Preliminaries.lean` | Signed/unsigned Genocchi series, Euler-number expansions, explicit polynomials & degree, kernel PDEs, and $\alpha \in \mathbb{N}_0$ Maclaurin characterization |
| Section 1 (`lines 278–289`) & Section 2 (`lines 290–548`) | `Papers/arxiv_1104_1501/Multiplication.lean` | Multiple alternating sums $Z_k^{(l)}(m; \lambda)$, Theorems 2.1, 2.4, 2.7, 2.9, 2.13, 2.15, Corollaries 2.2, 2.3, 2.5, 2.6, 2.8, 2.10–2.12, 2.14, and counterexamples |
| Section 1 (`lines 192–227`) & Section 3 (`lines 549–661`) | `Papers/arxiv_1104_1501/GeneralizedAbc.lean` | Generalized $(a, b, c)$-Bernoulli, $(a, b)$-Euler, and $(a, b, c)$-Apostol–Genocchi series, Theorems 3.1–3.3, Remarks 3.4–3.5, and counterexamples |
| Section 1 (`lines 232–276`) & Section 4 (`lines 662–702`) | `Papers/arxiv_1104_1501/TwoVariable.lean` | Analytic Apostol–Genocchi convergence, quadratic-exponential ${}_{H}G_n$, two-variable Hermite–Apostol–Genocchi polynomials, Theorem 4.1, and Remark 4.2 |
