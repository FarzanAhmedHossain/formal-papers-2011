# Modified $q$-Genocchi Numbers and Polynomials with Weight $(\alpha, \beta)$ (`arXiv:1112.5902`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Serkan Araci, Mehmet Açikgöz, Feng Qi, and Hassan Jolany, *"A note on the modified $q$-Genocchi numbers and polynomials with weight $(\alpha, \beta)$ and their interpolation function at negative integers"* (`arXiv:1112.5902`, *Journal of Fasciculi mathematici*, Politechnika Poznanska. Instytut Matematyki, No. 51 (2013), 21–32).

## Formalization Notes

The notes below record the mathematical statement discrepancies found while formalizing Serkan Araci, Mehmet Açikgöz, Feng Qi, and Hassan Jolany, *"A note on the modified $q$-Genocchi numbers and polynomials with weight $(\alpha, \beta)$ and their interpolation function at negative integers"* (`arXiv:1112.5902`, `main.tex`), together with compiling Lean counterexamples and amended formulations.

### 1. Sign in the umbral recurrence for modified $q$-Euler numbers (eq. (6))

- **Source location**: `main.tex:391-395`, eq. (6).
- **Note**: The preprint prints
  $$(q\varepsilon + 1)^k - \varepsilon_{k,q} = \begin{cases} [2]_q, & k = 0, \\ 0, & k > 0, \end{cases}$$
  for the modified $q$-Euler numbers $\varepsilon_{n,q} = \int_{\mathbb{Z}_p} q^{-t}[t]_q^n\,\mathrm{d}\mu_{-q}(t)$. Because $\mu_{-q}$ is fermionic (`I_{-q}(q^{-x} f(x+1)) + I_{-q}(q^{-x} f(x)) = [2]_q f(0)`), the sign before $\varepsilon_{k,q}$ is `+` rather than `-` (the printed `-` fails already at $k = 0$, where $\varepsilon_{0,q} - \varepsilon_{0,q} = 0 \neq [2]_q$, and for general $k > 0$ when $\varepsilon_{k,q} \neq 0$).
- **Counterexample**: `Papers.arxiv_1112_5902.padicModifiedQEuler_three_four_witness` (`Papers/arxiv_1112_5902/Basic.lean`) evaluates at $p = 3$, $q = 4 \in \mathbb{Z}_3$ ($\lVert 4 - 1 \rVert_3 = 1/3 < r_3$), where $\varepsilon_{0,4} = 5/2$ and $\varepsilon_{1,4} = -1/2$, so $(4\varepsilon + 1)^1 - \varepsilon_{1,4} = 1 \neq 0$.
- **Formalized statement**: `Papers.arxiv_1112_5902.padicModifiedQEuler_umbral` (`Papers/arxiv_1112_5902/Basic.lean`) proves $(q\varepsilon + 1)^k + \varepsilon_{k,q} = \delta_{k,0} [2]_q$ for all $k \in \mathbb{N}$.

### 2. Divergence of the infinite alternating $m$-series (eqs. (101), (107), (108), (112), Corollary 1, Theorem 6)

- **Source location**: `main.tex:577-580` (Definition 1, eq. (101)), `698-700` (Corollary 1), `753-754` (eq. (107)), `760-762` (eq. (108)), `925-927` (Definition 2, eq. (112)), `958` (proof of Theorem 6).
- **Note**:
  1. For every normed field $K$ and every parameter $u \in K$, the $q$-integer identity $[m + 1]_u - u [m]_u = 1$ prevents $[m]_u \to 0$, so $\sum_{m=0}^\infty (-1)^m [m]_{q^\alpha}^n$ diverges unconditionally — both $p$-adically (for $\lVert q - 1 \rVert_p < 1$, where $\lVert [p k + 1]_{q^\alpha} \rVert_p = 1$) and over $\mathbb{C}$ (for $\lvert q \rvert < 1$, where $[m]_{q^\alpha} \to (1 - q^\alpha)^{-1} \neq 0$). Similarly, $\sum_{m=0}^\infty (-1)^m \exp(t [m]_{q^\alpha})$ diverges for $\lvert q \rvert < 1$.
  2. In eq. (112), $\sum_{m=0}^\infty (-1)^m / [m + x]_{q^\alpha}^s$ diverges for every $s \in \mathbb{C}$ when $0 < q < 1$ ($\alpha \ge 1, x > 0$), because $[m + x]_{q^\alpha} \to (1 - q^\alpha)^{-1} > 0$. Even when $q > 1$, direct substitution $s = -n$ ($n \in \mathbb{N}$) produces a divergent series because $[m + x]_{q^\alpha}^n \ge [x]_{q^\alpha}^n > 0$.
- **Counterexamples**:
  - `not_summable_alternating_qInt`, `not_summable_alternating_qInt_complex`, `not_summable_alternating_exp_qInt_complex`, and `not_summable_alternating_qInt_padic` (`Papers/arxiv_1112_5902/Identities.lean`).
  - `not_summable_qGenocchiZetaSeries_of_lt_one` and `not_summable_qGenocchiZetaSeries_neg_nat` (`Papers/arxiv_1112_5902/ZetaContinuation.lean`).
- **Formalized statement**: The numbers and polynomials are defined via the convergent Witt $p$-adic $q$-integral and finite binomial formulas (`padicModifiedQGenocchi`, `modifiedQGenocchi`, `padicModifiedQGenocchiPoly`, `realModifiedQGenocchiPoly` in `Papers/arxiv_1112_5902/Basic.lean`), generating series are formalized as `PowerSeries` (`modifiedQGenocchiSeries_eq_of_pow_ne_one`) and convergent $p$-adic integrals (`hasSum_padicModifiedQGenocchi_div_factorial`) in `Papers/arxiv_1112_5902/GeneratingFunctions.lean`, and $\xi^{(\alpha,\beta)}(s, x \mid q)$ is defined via its Pochhammer continuation (`qGenocchiZetaCont` for $q > 1$, agreeing with the Mellin transform and Dirichlet series on $\mathrm{Re}(s) > 0$) and Abel regularization (`qGenocchiZetaSub` for $0 < q < 1$) in `Papers/arxiv_1112_5902/ZetaContinuation.lean`.

### 3. Missing leading factor $t$ in the generating-function integral (eq. (105))

- **Source location**: `main.tex:707-715`, eq. (105).
- **Note**: Equation (105) writes $\int_{\mathbb{Z}_p} q^{-\beta x} e^{t[x]_{q^\alpha}}\,\mathrm{d}\mu_{-q^\beta}(x)$ for $\sum_{n=0}^\infty g_{n,q}^{(\alpha,\beta)} t^n / n!$, omitting the leading factor $t$ on the integral side (present in eq. (4) for classical Genocchi numbers at `main.tex:348`). At $t = 0$, the integral evaluates to $(1 + q^\beta)/2 \neq 0$, whereas $g_{0,q}^{(\alpha,\beta)} = 0$.
- **Counterexample**: `Papers.arxiv_1112_5902.not_eq105_without_t` (`Papers/arxiv_1112_5902/Identities.lean`) verifies at $p = 3$, $q = 4$, $\alpha = \beta = 1$, $t = 0$ that the unweighted integral equals $5/2 \neq 0$.
- **Amended theorems**: `hasSum_padicModifiedQGenocchi_div_factorial`, `tsum_padicModifiedQGenocchi_div_factorial`, and `hasSum_padicModifiedQGenocchiPoly_div_factorial` (`Papers/arxiv_1112_5902/GeneratingFunctions.lean`) include the leading factor $t$ on the integral side.

### 4. Swapped left-hand terms in the alternating shift-sum identity (Theorem 3)

- **Source location**: `main.tex:769-787`, Theorem 3.
- **Note**: Theorem 3 prints
  $$\frac{g_{m+1,q}^{(\alpha,\beta)}}{m+1} + (-1)^{n-1} \frac{g_{m+1,q}^{(\alpha,\beta)}(n)}{m+1} = [2]_{q^\beta} \sum_{l=0}^{n-1} (-1)^{n-l-1} [l]_{q^\alpha}^m,$$
  transposing $g_{m+1,q}^{(\alpha,\beta)}$ and $g_{m+1,q}^{(\alpha,\beta)}(n)$ relative to Lemma 1 (`main.tex:514-517`, eq. (100)). For every even $n$, the sign of the left-hand side is negated relative to the right-hand side.
- **Counterexamples**:
  - `not_thm3_paper_statement_padic` (`Papers/arxiv_1112_5902/Identities.lean`): $p = 3$, $q = 4$, $\alpha = \beta = m = 1$, $n = 2$ gives $-5 \neq 5$.
  - `not_thm3_paper_statement_real` (`Papers/arxiv_1112_5902/Identities.lean`): $q = 2 \in \mathbb{R}$, $\alpha = \beta = m = 1$, $n = 2$ gives $-3 \neq 3$.
  - `not_thm3_paper_statement_real_sub_one` (`Papers/arxiv_1112_5902/Identities.lean`): $q = 1/2 \in (0, 1)$, $\alpha = \beta = m = 1$, $n = 2$ gives $-3/2 \neq 3/2$.
- **Amended theorems**: `padicModifiedQGenocchiPolyInt_add_natCast`, `padicModifiedQGenocchiPoly_natCast_add`, and `realModifiedQGenocchiPoly_natCast_add` (with natural-exponent forms `*_of_one_le`) in `Papers/arxiv_1112_5902/Identities.lean` prove the corrected identity with $g_{m+1,q}^{(\alpha,\beta)}(n) / (m + 1)$ leading and $(-1)^{n-1} g_{m+1,q}^{(\alpha,\beta)} / (m + 1)$ second.

### 5. Non-entireness of $\xi^{(\alpha,\beta)}(s, x \mid q)$ for $q > 1$ (Definition 2)

- **Source location**: `main.tex:912-931`, Definition 2.
- **Note**: Definition 2 states that $\xi^{(\alpha,\beta)}(s, x \mid q)$ continues analytically to an entire function on $\mathbb{C}$. While the Abel-regularized continuation `qGenocchiZetaSub` for $0 < q < 1$ ($\alpha \ge 1, x > 0$) is genuinely entire (`differentiable_qGenocchiZetaSub`), in the convergent Mellin/Dirichlet regime $q > 1$ ($\alpha \ge 1, x > 0$) the continuation `qGenocchiZetaCont` is **meromorphic** with simple poles along $1 + q^{-\alpha(s + k)} = 0$, i.e., $s = -k + (2j + 1)\pi i / (\alpha \log q)$ ($k \in \mathbb{N}, j \in \mathbb{Z}$).
- **Counterexamples**:
  - `tendsto_qGenocchiZetaCont_pole_witness` (`Papers/arxiv_1112_5902/ZetaContinuation.lean`) shows $(s - s_0) \xi^{(1,1)}(s, 1 \mid 2) \to -3 / \log 2 \neq 0$ at $s_0 = (\pi / \log 2) i$.
  - `not_exists_entire_extension_qGenocchiZeta` and `not_exists_entire_extension_qGenocchiZeta_of_one_lt_re` (`Papers/arxiv_1112_5902/ZetaContinuation.lean`) prove that no entire function agrees with the Dirichlet series $3 \sum_{m=0}^\infty (-1)^m / [m + 1]_2^s$ on $\{s : \mathrm{Re}(s) > 0\}$ or $\{s : \mathrm{Re}(s) > 1\}$.
- **Amended theorems**: `differentiableOn_qGenocchiZetaCont` proves holomorphicity on the open domain `qGenocchiZetaDomain q α` for $q > 1$, and `differentiable_qGenocchiZetaSub` proves entireness for the Abel-regularized continuation when $0 < q < 1$; Theorem 6 holds for both continuations (`qGenocchiZetaCont_neg_nat` and `qGenocchiZetaSub_neg_nat`).

## Source & Attribution

- **Title**: *A note on the modified q-Genocchi numbers and polynomials with weight (\alpha,\beta) and their interpolation function at negative integers*
- **Author(s)**: Serkan Araci, Mehmet Açikgöz, Feng Qi, Hassan Jolany
- **Copyright**: Copyright © 2011 Serkan Araci, Mehmet Açikgöz, Feng Qi, Hassan Jolany (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1112.5902 (`arXiv:1112.5902v2`, preprint submitted 2011-12-26); Journal of Fasciculi mathematici, Politechnika Poznanska. Instytut Matematyki, No. 51 (2013), 21-32
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, identities, analytic continuations, $q \to 1$ limits, and non-vacuity checks from Sections 1–3 of `main.tex` are formalized inside `namespace Papers.arxiv_1112_5902` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Five statement discrepancies in the source preprint are explicitly documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`:

1. Sign of $\varepsilon_{k,q}$ in the umbral recurrence eq. (6) (`- \varepsilon_{k,q}` vs `+ \varepsilon_{k,q}`).
2. Divergence of the infinite alternating sums $\sum_{m=0}^\infty (-1)^m [m]_{q^\alpha}^n$, $\sum_{m=0}^\infty (-1)^m \exp(t [m]_{q^\alpha})$, and the unregularized Dirichlet series eq. (112) for $0 < q < 1$ and at $s = -n$.
3. Missing leading factor $t$ on the integral side of eq. (105) (and eq. (108)).
4. Swapped LHS terms in Theorem 3 ($g_{m+1,q}^{(\alpha,\beta)} / (m+1)$ vs $g_{m+1,q}^{(\alpha,\beta)}(n) / (m+1)$).
5. Meromorphic (with simple poles at $1 + q^{-\alpha(s+k)} = 0$) rather than entire analytic continuation of $\xi^{(\alpha,\beta)}(s, x \mid q)$ for $q > 1$ in Definition 2 (whereas the Abel-regularized continuation for $0 < q < 1$ is entire).

## Module Overview

- **[`Papers/arxiv_1112_5902.lean`](Papers/arxiv_1112_5902/)**: umbrella module re-exporting all five sub-modules below.
- **[`Basic.lean`](Papers/arxiv_1112_5902/Basic.lean)**:
  - $p$-adic weight `padicWeightNegPow` and reduction lemma `fermionicQIntegral_weight_eq` relating $I_{-q^\beta}(q^{-\beta x} f)$ to $\frac{1 + q^\beta}{2} I_{-1}(f)$.
  - One-step and $n$-step alternating shift identities (`fermionicQIntegral_weight_shift_add`, `fermionicQIntegral_weight_shift_add_natCast`).
  - Modified $q$-Genocchi numbers `padicModifiedQGenocchi` and `modifiedQGenocchi`, Witt integral formula (`padicModifiedQGenocchi_div_succ_eq_integral`), binomial evaluation (`padicModifiedQGenocchi_succ_div_eq`), $q^\alpha = 1$ Euler specialization (`padicModifiedQGenocchi_succ_of_pow_eq_one`), and modified $q$-Euler numbers `padicModifiedQEuler` with repaired umbral recurrence (`padicModifiedQEuler_umbral`) and $\mathbb{Q}_3$ witness (`padicModifiedQEuler_three_four_witness`).
  - Modified $q$-Genocchi polynomials `padicModifiedQGenocchiPoly`, `padicModifiedQGenocchiPolyInt`, `realModifiedQGenocchiPoly`.
- **[`GeneratingFunctions.lean`](Papers/arxiv_1112_5902/GeneratingFunctions.lean)**:
  - Formal `PowerSeries` `modifiedQGenocchiSeries` (`modifiedQGenocchiSeries_eq_of_pow_ne_one`, `exp_add_one_mul_modifiedQGenocchiSeries_of_pow_eq_one`).
  - Convergent $p$-adic exponential generating series (`hasSum_padicModifiedQGenocchi_div_factorial`, `tsum_padicModifiedQGenocchi_div_factorial`, `ultrametricEval_modifiedQGenocchiSeries`, `hasSum_padicModifiedQGenocchiPoly_div_factorial`).
- **[`Identities.lean`](Papers/arxiv_1112_5902/Identities.lean)**:
  - Classical Genocchi bridge (Section 1, eq. (4)): `genocchiNumber_div_succ_eq_eval_euler_zero`, `fermionicIntegral_pow_eq_genocchiNumber_div`, `fermionicIntegral_exp_eq_div`, and `hasSum_genocchiNumber_div_factorial`.
  - Repaired $n$-step alternating shift-sum identity (Theorem 3): `padicModifiedQGenocchiPolyInt_add_natCast`, `padicModifiedQGenocchiPoly_natCast_add`, `realModifiedQGenocchiPoly_natCast_add`, and counterexamples `not_thm3_paper_statement_padic`, `not_thm3_paper_statement_real`, `not_thm3_paper_statement_real_sub_one`.
  - Unit-shift recurrence (Theorem 4): `padicModifiedQGenocchiPolyInt_one_add`, `padicModifiedQGenocchiPoly_one_add`, `realModifiedQGenocchiPoly_one_add`.
  - Odd-modulus multiplication theorem (Theorem 5): `padicModifiedQGenocchiPoly_distribution_odd_all`, `realModifiedQGenocchiPoly_distribution_odd_all`, $\mathbb{Q}_3$ witness at $d = 3$ (`padicModifiedQGenocchiPoly_distribution_three_padic_three`), and even-modulus counterexample (`not_padicModifiedQGenocchiPoly_distribution_even`).
  - Divergence and missing-$t$ refutations: `not_summable_alternating_qInt`, `not_summable_alternating_qInt_complex`, `not_summable_alternating_exp_qInt_complex`, `not_summable_alternating_qInt_padic`, and `not_eq105_without_t`.
- **[`ZetaContinuation.lean`](Papers/arxiv_1112_5902/ZetaContinuation.lean)**:
  - Regime A ($q > 1$, $\alpha \ge 1$, $x > 0$): Mellin kernel `qGenocchiZetaKernel`, Mellin transform identity (`mellin_qGenocchiZetaKernel_eq`, `mellin_inv_mul_qGenocchiZetaKernel_eq`), Dirichlet series (`hasSum_qGenocchiZetaCont_of_re_pos`), Pochhammer meromorphic continuation `qGenocchiZetaCont` holomorphic on `qGenocchiZetaDomain` (`differentiableOn_qGenocchiZetaCont`), simple-pole residue witness (`tendsto_qGenocchiZetaCont_pole_witness`), non-entireness proofs (`not_exists_entire_extension_qGenocchiZeta`, `not_exists_entire_extension_qGenocchiZeta_of_one_lt_re`), and negative-integer interpolation (`qGenocchiZetaCont_neg_nat`).
  - Regime B ($0 < q < 1$, $\alpha \ge 1$, $x > 0$): Abel-regularized entire continuation `qGenocchiZetaSub`, Abel convergence (`summable_abel_qGenocchiZetaSub`, `tendsto_abel_qGenocchiZetaSub`), entireness (`differentiable_qGenocchiZetaSub`), and negative-integer interpolation (`qGenocchiZetaSub_neg_nat`).
  - Divergence of the eq. (112) Dirichlet series: `not_summable_qGenocchiZetaSeries_of_lt_one` ($0 < q < 1$) and `not_summable_qGenocchiZetaSeries_neg_nat` ($q > 1$, $s = -n$).
- **[`ZetaInterpolation.lean`](Papers/arxiv_1112_5902/ZetaInterpolation.lean)**:
  - Entire Hurwitz--Euler zeta function `hurwitzEulerZeta` (`differentiable_hurwitzEulerZeta`, `hasSum_hurwitzEulerZeta_of_one_lt_re`, `hurwitzEulerZeta_neg_nat`, `hurwitzEulerZeta_one_zero`).
  - $q \to 1$ limits (`tendsto_qGenocchiZetaCont_one`, `tendsto_realModifiedQGenocchiPoly_one`, `tendsto_qGenocchiZetaCont_neg_nat_one`, `tendsto_qGenocchiZetaSub_neg_nat_one`) and non-vacuity witnesses (`qGenocchiZetaCont_two_one_one_one_neg_one`, `qGenocchiZetaSub_half_one_one_one_neg_one`, `hurwitzEulerZeta_one_neg_one`).

## Source Correspondence

| Source Reference (`main.tex`) | Formalized Lean Declarations |
|:--- |:--- |
| Section 1, eq. (3) | `PadicInt.fermionicQIntegral` |
| Section 1, eq. (4) & moment identity | `genocchiNumber_div_succ_eq_eval_euler_zero`, `fermionicIntegral_pow_eq_genocchiNumber_div`, `fermionicIntegral_exp_eq_div`, `hasSum_genocchiNumber_div_factorial` |
| Section 1, eq. (6) ($\varepsilon_{n,q}$) | `padicModifiedQEuler`, `padicModifiedQEuler_zero`, `padicModifiedQEuler_umbral` (amended sign; witness `padicModifiedQEuler_three_four_witness`) |
| Section 2, Lemma 1 & eqs. (34), (100) | `fermionicQIntegral_weight_eq`, `fermionicQIntegral_weight_shift_add`, `fermionicQIntegral_weight_shift_add_natCast`, `fermionicQIntegral_weight_shift_add_natCast_of_one_le` |
| Section 2, Def. 1 & Thm. 1 / eqs. (101)–(102) | `modifiedQGenocchi`, `padicModifiedQGenocchi_succ_div_eq`, `padicModifiedQGenocchi_succ_of_pow_eq_one` (`not_summable_alternating_qInt*` for eq. (101)) |
| Section 2, Thm. 2 / eqs. (103)–(104) | `padicModifiedQGenocchi`, `padicModifiedQGenocchi_div_succ_eq_integral`, `padicModifiedQGenocchi_eq_modifiedQGenocchi`, `padicModifiedQGenocchi_one_one_succ_div_eq_padicModifiedQEuler` |
| Section 2, Cor. 1 & eq. (105) | `modifiedQGenocchiSeries`, `modifiedQGenocchiSeries_eq_of_pow_ne_one`, `exp_add_one_mul_modifiedQGenocchiSeries_of_pow_eq_one`, `hasSum_padicModifiedQGenocchi_div_factorial`, `ultrametricEval_modifiedQGenocchiSeries` (`not_eq105_without_t`, `not_summable_alternating_exp_qInt_complex`) |
| Section 2, eqs. (106)–(108) | `padicModifiedQGenocchiPoly`, `padicModifiedQGenocchiPolyInt`, `realModifiedQGenocchiPoly`, `padicModifiedQGenocchiPoly_div_succ_eq_integral`, `padicModifiedQGenocchiPoly_succ_div_eq`, `hasSum_padicModifiedQGenocchiPoly_div_factorial` |
| Section 2, Theorem 3 | `padicModifiedQGenocchiPolyInt_add_natCast`, `padicModifiedQGenocchiPoly_natCast_add`, `realModifiedQGenocchiPoly_natCast_add` (repaired; counterexamples `not_thm3_paper_statement_*`) |
| Section 2, Theorem 4 | `padicModifiedQGenocchi_zero`, `modifiedQGenocchi_zero`, `padicModifiedQGenocchiPolyInt_one_add`, `padicModifiedQGenocchiPoly_one_add`, `realModifiedQGenocchiPoly_one_add` |
| Section 2, Theorem 5 / eq. (111) | `padicModifiedQGenocchiPoly_distribution_odd_all`, `realModifiedQGenocchiPoly_distribution_odd_all`, `padicModifiedQGenocchiPoly_distribution_three_padic_three`, `not_padicModifiedQGenocchiPoly_distribution_even` |
| Section 3, Mellin & Def. 2 / eq. (112) | `qGenocchiZetaKernel`, `mellin_qGenocchiZetaKernel_eq`, `hasSum_qGenocchiZetaCont_of_re_pos`, `qGenocchiZetaCont`, `differentiableOn_qGenocchiZetaCont`, `qGenocchiZetaSub`, `tendsto_abel_qGenocchiZetaSub`, `differentiable_qGenocchiZetaSub` (`tendsto_qGenocchiZetaCont_pole_witness`, `not_exists_entire_extension_qGenocchiZeta*`, `not_summable_qGenocchiZetaSeries_*`) |
| Section 3, $q \to 1$ Hurwitz–Euler limit | `hurwitzEulerZeta`, `differentiable_hurwitzEulerZeta`, `hasSum_hurwitzEulerZeta_of_one_lt_re`, `hurwitzEulerZeta_neg_nat`, `tendsto_qGenocchiZetaCont_one`, `tendsto_realModifiedQGenocchiPoly_one`, `tendsto_qGenocchiZetaCont_neg_nat_one`, `tendsto_qGenocchiZetaSub_neg_nat_one` |
| Section 3, Theorem 6 | `qGenocchiZetaCont_neg_nat`, `qGenocchiZetaSub_neg_nat`, `qGenocchiZetaCont_two_one_one_one_neg_one`, `qGenocchiZetaSub_half_one_one_one_neg_one` |
