# A Non Explicit Counterexample to a Problem of Quasi-Normality (`arXiv:1111.0841v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shahar Nevo and Xuecheng Pang, *A Non explicit counterexample to a problem
of quasi-normality* (`arXiv:1111.0841v1`, 2011-11-03).

## Formalization Notes

The notes below record two minor local statement discrepancies in Section 3 of Shahar Nevo and
Xuecheng Pang, *A Non explicit counterexample to a problem of quasi-normality*, `arXiv:1111.0841v1`
(2011-11-03; compiled source `main.tex`). Neither discrepancy affects
the validity of the paper's main theorems or its Section 3–4 counterexamples. Machine-checked
counterexamples to the literal intermediate formulas and sharp amended theorems are formalized in
`Papers/arxiv_1111_0841/Errata.lean` under standard Lean axioms.

### 1. Positivity of $c_n = \max_{z \in \overline{\Delta}(0, 2)} |h_n''(z) / h_n(z)^3|$ at $n = 1$

- **Source location**: `main.tex`, Section 3, lines 458–462 (`arXiv:1111.0841v1`).
- **Source statement**: For $g_n(z) = z^n - 1$ ($n \ge 1$) and a polynomial $p_n$ of degree at most
  $4n - 1$ satisfying the root-of-unity jet conditions (7)–(9) so that $h_n = g_n e^{p_n}$ satisfies
  $h_n''(z_\ell^{(n)}) = h_n^{(3)}(z_\ell^{(n)}) = h_n^{(4)}(z_\ell^{(n)}) = 0$ for
  $0 \le \ell \le n - 1$, line 462 writes
  $$\max_{z \in \overline{\Delta}(0, 2)} \left|\frac{h_n''(z)}{h_n^3(z)}\right| = c_n > 0.$$
- **Analysis at $n = 1$**: When $n = 1$, $g_1(z) = z - 1$ has the single root $z_0^{(1)} = 1$, where
  $g_1'(1) = 1$ and $g_1''(1) = g_1^{(3)}(1) = g_1^{(4)}(1) = 0$. Conditions (7)–(9) therefore force
  $p_1'(1) = p_1''(1) = p_1^{(3)}(1) = 0$. For every polynomial $p_1 \in \mathbb{C}[X]$ of degree
  $\le 4 \cdot 1 - 1 = 3$ satisfying these conditions (and in particular for the canonical Hermite
  interpolant `nevoPangP 1 = 0`), $p_1'$ has degree $\le 2$ with a triple root at $1$, so $p_1$ is
  constant, $h_1(z) = (z - 1) e^{p_1(0)}$ is affine, $h_1'' \equiv 0$ on $\mathbb{C}$, and $c_1 = 0$.
- **Adjusted formulation and downstream impact**: In `Papers/arxiv_1111_0841/Errata.lean`:
  - `Papers.arxiv_1111_0841.nevoPangConst_one_eq_zero_of_natDegree_le` and
    `Papers.arxiv_1111_0841.nevoPangConst_one_eq_zero` prove $c_1 = 0$ for every qualifying
    polynomial $p_1$ of degree $\le 3$ and for `nevoPangP 1`.
  - `Papers.arxiv_1111_0841.nevoPangConst_pos_of_two_le` and
    `Papers.arxiv_1111_0841.nevoPangConst_nevoPangP_pos_of_two_le` prove $c_n > 0$ for every
    $n \ge 2$ and every polynomial $p_n$ whose $h_n$ has vanishing second, third, and fourth
    derivatives at all $n$-th roots of unity.
  - Because $0 / |a_1|^2 = 0 \le 1$ holds for every $a_1 \ne 0$, the entire sequence
    $\{f_n\}_{n=1}^\infty$ satisfies $|f_n''(z)| / (1 + |f_n(z)|^3) \le 1$ on $\Delta(0, 2)$ for
    every $n \ge 1$ without needing to drop the $n = 1$ term.

### 2. Coefficient of $g_n p_n' p_n^{(3)}$ in the Displayed Formula for $h_n^{(4)}$

- **Source location**: `main.tex`, Section 3, lines 437–442 (`arXiv:1111.0841v1`).
- **Source statement**: The displayed expansion of $h_n^{(4)}$ for $h_n = g_n e^{p_n}$ writes
  $$h_n^{(4)} = e^{p_n}\big(g_n^{(4)} + 4 g_n^{(3)} p_n' + 6 g_n'' p_n'' + 4 g_n' p_n^{(3)} + g_n p_n^{(4)} + 6 g_n'' p_n'^2 + 12 g_n' p_n' p_n'' + 3 g_n p_n''^2 + 2 g_n p_n' p_n^{(3)} + 4 g_n' p_n'^3 + 6 g_n p_n'^2 p_n'' + g_n p_n'^4\big).$$
- **Analysis**: By the Leibniz and Faà di Bruno rules applied to $g_n \cdot e^{p_n}$, the fourth
  derivative of $e^{p_n}$ contributes $e^{p_n}(p_n^{(4)} + 4 p_n' p_n^{(3)} + 3 (p_n'')^2 + 6
  (p_n')^2 p_n'' + (p_n')^4)$, so the coefficient of $g_n p_n' p_n^{(3)}$ is $4$ rather than $2$;
  the difference between the true fourth derivative and the displayed expression equals
  $2 e^{p_n} g_n p_n' p_n^{(3)}$. At $n = 2$, any polynomial $p_2$ matching the required jet values
  at $z = 1$ has $p_2'(1) = -1 / 2 \ne 0$ and $p_2^{(3)}(1) = -1 / 4 \ne 0$, so
  $g_2 p_2' p_2^{(3)}$ is not identically zero on $\Delta(0, 2)$.
- **Adjusted formulation and downstream impact**:
  - `Papers.arxiv_1111_0841.iteratedDeriv_four_mul_exp` and
    `Papers.arxiv_1111_0841.iteratedDeriv_four_mul_exp_sub_displayed` (in
    `Papers/arxiv_1111_0841/HermiteConstruction.lean`) prove the exact fourth-derivative identity
    with coefficient $4$ and the residual formula $2 e^p g p' p^{(3)}$.
  - `Papers.arxiv_1111_0841.nevoPangH_two_iteratedDeriv_four_ne_displayed`,
    `Papers.arxiv_1111_0841.nevoPangH_two_iteratedDeriv_four_ne_displayed_in_ball` (at
    $z = 3 / 2 \in \Delta(0, 2)$ for `nevoPangP 2`), and
    `Papers.arxiv_1111_0841.exists_nevoPangH_two_iteratedDeriv_four_ne_displayed` (for every
    qualifying $p_2$ on $\Delta(0, 2)$) in `Papers/arxiv_1111_0841/Errata.lean` refute the printed
    coefficient $2$.
  - Equation (9) (`main.tex` lines 444–448) evaluates exclusively at the roots $z_\ell^{(n)}$ of
    $g_n$, where $g_n(z_\ell^{(n)}) = 0$, so the term $g_n p_n' p_n^{(3)}$ vanishes there and
    equation (9) and all subsequent deductions hold verbatim.

## Source & Attribution

- **Title**: *A Non explicit counterexample to a problem of quasi-normality*
- **Author(s)**: Shahar Nevo, Xuecheng Pang
- **Copyright**: Copyright © 2011 Shahar Nevo, Xuecheng Pang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1111.0841 (`arXiv:1111.0841v1`, submitted 2011-11-03); arXiv math.CV (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, construction, counterexample, and formalizable remark in `arXiv:1111.0841v1`
is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
custom axioms, no external `megatheorem` pillars, and no unproved hypothesis assumptions.

Meromorphic functions on planar open sets $D \subseteq \mathbb{C}$ are represented canonically as
holomorphic maps `f : ℂ → OnePoint ℂ` (`MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D`) into the Riemann sphere
equipped with the round-sphere chordal metric `Complex.sphericalChordalDist` and chordally locally
uniform convergence `Complex.TendstoChordallyOn`. Two minor intermediate statement discrepancies in
Section 3 (`c_1 = 0` at $n = 1$ vs. $c_n > 0$ for $n \ge 2$, and coefficient $4$ vs. $2$ on
$g_n p_n' p_n^{(3)}$ in the displayed expansion of $h_n^{(4)}$) are documented with machine-checked
counterexamples and adjusted formulations in `## Formalization Notes` and
`Papers/arxiv_1111_0841/Errata.lean`.

## Module Map

### Shared Complex-Analytic Foundations (`PaperLib/`)

- `PaperLib/Analysis/Complex/MeromorphicNormal/ChordalMetric.lean`: explicit coordinate formulas
  and Lipschitz bounds for `Complex.sphericalChordalDist` and `OnePoint.homeomorphSphere`, global
  holomorphic reciprocal involution `Complex.recipSphere`, and chordally locally uniform convergence
  `Complex.TendstoChordallyOn`.
- `PaperLib/Analysis/Complex/MeromorphicNormal/Basic.lean`: holomorphy of chordal limits, chordal
  Hurwitz theorems (finite values, poles, omitted-value dichotomies, and zero multiplicities
  `analyticOrderAt_affineChart_ge`), and normal meromorphic families `Complex.IsNormalMeromorphicOn`
  and sequences `Complex.IsNormalMeromorphicSeqOn`.
- `PaperLib/Analysis/Complex/MeromorphicNormal/Marty.lean`: spherical derivative
  `Complex.meromorphicSphericalDeriv` (`f^♯`), chordal Lipschitz bounds, and Marty's normality
  criterion `Complex.isNormalMeromorphicOn_iff_locallyBounded_sphericalDeriv`.
- `PaperLib/Analysis/Complex/MeromorphicNormal/QuasiNormal.lean`: Montel's discrete-in-domain
  quasi-normal families `Complex.IsQuasiNormalMeromorphicOn`, finite and exact orders of
  quasi-normality, compact-subset infinite non-normality refutation criteria, and exact order `d` of
  bounded-degree polynomial families `Complex.boundedDegreePolySphereFamily d`.
- `PaperLib/Analysis/Complex/MeromorphicNormal/Zalcman.lean`: two-function meromorphic identity
  theorem, Zalcman's rescaling lemma (`Complex.not_isNormalMeromorphicAt_iff_zalcman`), and Royden's
  first-derivative normality criterion (`Complex.isNormalMeromorphicOn_of_royden`).

### Paper Formalization (`Papers/arxiv_1111_0841/`, `namespace Papers.arxiv_1111_0841`)

- `Papers/arxiv_1111_0841/PoleEscape.lean`: reciprocal iterated differential operator
  `recipIteratedQuot`, higher-derivative meromorphic quotient modulus `meromorphicHigherQuotNorm`
  and `IsLocallyBoundedHigherQuotOn` (eq. (2)), polynomial family sharpness
  `boundedDegreePoly_higherQuot_and_quasiNormal`, Lemma 2
  (`tendstoLocallyUniformlyOn_recipIteratedQuot_of_tendstoChordallyOn_infty` and
  `tendstoLocallyUniformlyOn_higherDeriv_div_pow_of_tendstoChordallyOn_infty`), and necessity `(⇒)`
  of Theorem 2 (`isLocallyBoundedHigherQuotOn_of_isNormalMeromorphicOn`, Cases 1.1, 1.2, and 2).
- `Papers/arxiv_1111_0841/ZalcmanLimit.lean`: Section 1 Theorem 1
  (`isNormalMeromorphicOn_of_royden_bound`, `isNormalMeromorphicOn_of_pos_increasing_deriv_bound`),
  Lemma 1 (Zalcman's Lemma, `not_isNormalMeromorphicAt_iff_zalcman_limit`), and proof that every
  Zalcman blow-up limit under `IsLocallyBoundedHigherQuotOn k ℱ D` is pole-free and belongs to
  `boundedDegreePolySphereFamily (k - 1)`, making `zalcmanLimitFamily ℱ D` quasi-normal of order at
  most `k - 1` (`isQuasiNormalOfOrderAtMostOn_zalcmanLimitFamily`).
- `Papers/arxiv_1111_0841/LiXie.lean`: Section 2 sufficiency `(⇐)`
  (`isNormalMeromorphicOn_of_isLocallyBoundedHigherQuotOn`), full `↔` Theorem 2
  (`isNormalMeromorphicOn_iff_isLocallyBoundedHigherQuotOn` and sequential form), and concrete
  intended-domain joint non-vacuity witness `liXieWitnessFamily_joint_nonvacuity` on
  `ball (0 : ℂ) 3`.
- `Papers/arxiv_1111_0841/HermiteConstruction.lean`: Section 3 polynomials $g_n(X) = X^n - 1$,
  functions $h_n(z) = (z^n - 1) e^{p_n(z)}$, exact first four derivatives of $g \cdot (\exp \circ
  p)$, and Hermite interpolants `nevoPangP n` of degree $< 4n$ achieving equations (7)–(9) and
  vanishing of $h_n'', h_n''', h_n^{(4)}$ at all $n$-th roots of unity.
- `Papers/arxiv_1111_0841/Errata.lean`: Section 3 statement-discrepancy counterexamples and sharp
  repairs (`nevoPangConst_one_eq_zero`, `nevoPangConst_pos_of_two_le`,
  `nevoPangH_two_iteratedDeriv_four_ne_displayed_in_ball`,
  `exists_nevoPangH_two_iteratedDeriv_four_ne_displayed`).
- `Papers/arxiv_1111_0841/ScalingBound.lean`: removable-singularity entire quotient
  `nevoPangEntireQuot`, compact exhaustion sets `nevoPangExhaustionSet` of
  $\mathbb{C} \setminus \partial\Delta$, scaling constants `nevoPangScale`, rescaled entire
  functions `nevoPangF`, and uniform bounds $|f_n''(z) / f_n(z)^3| \le 1$ and
  $|f_n''(z)| / (1 + |f_n(z)|^3) \le 1$ on $\overline{\Delta}(0, 2)$.
- `Papers/arxiv_1111_0841/Counterexample.lean`: locally uniform chordal divergence of $f_{k+1}$ to
  $\infty$ on $\mathbb{C} \setminus \partial\Delta$, subsequence non-normality at every point of
  $\partial\Delta$, and the Section 3 counterexample (`nevoPang_counterexample_seq`,
  `nevoPang_counterexample_family`, `exists_holomorphic_seq_higherQuot_two_le_one_not_quasiNormal`).
- `Papers/arxiv_1111_0841/Remarks.lean`: Section 4 remarks (Remarks 1–3) and the stronger
  holomorphic-quotient counterexample (`nevoPang_remark2_stronger_counterexample_seq`,
  `nevoPang_remark2_stronger_counterexample_family`,
  `exists_holomorphic_seq_quotient_locallyBounded_not_quasiNormal`).
