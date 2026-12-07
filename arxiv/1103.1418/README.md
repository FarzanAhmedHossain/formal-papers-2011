# Integral Solutions to Linear Indeterminate Equation (`arXiv:1103.1418v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Changjiang Zhu, *"Integral Solutions to Linear Indeterminate Equation"* (`arXiv:1103.1418v1`, 2011-03-07).

## Source & Attribution

- **Title:** Integral Solutions to Linear Indeterminate Equation
- **Author:** Changjiang Zhu (The Hubei Key Laboratory of Mathematical Sciences, School of Mathematics and Statistics, Huazhong Normal University, Wuhan 430079, P.R. China)
- **Copyright:** Copyright © 2011 Changjiang Zhu, retained under the license below.
- **Source:** https://arxiv.org/abs/1103.1418v1 (`arXiv:1103.1418v1`, submitted 2011-03-07; `arXiv math.AP`)
- **Source Paper License:** Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties:** Pursuant to Sections 5 and 6 of the CC BY 3.0 license (https://creativecommons.org/licenses/by/3.0/legalcode), the original work is provided on an "as-is" basis, without warranties or conditions of any kind.
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_1103_1418.lean` and `Papers/arxiv_1103_1418/*.lean`, together with `README.md`, are an AI-generated mathematical formalization adapted from the source preprint `arXiv:1103.1418v1`, translating its definitions, lemmas, theorems, and proofs into Lean 4. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

This formalization is complete and unconditional under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `sorry`. Every definition, lemma, theorem, remark, and application in Sections 1–3 of `arXiv:1103.1418v1` is formalized on canonical integer vector and arithmetic carriers (`Fin s → ℤ`, `Matrix.rowLinearSolSet`, `Int.tupleGcd`, `Int.gcd`, `Nat.totient`), with all paper declarations organized inside `namespace Papers.arxiv_1103_1418` (`Int.*` and `Nat.*` subnamespaces).

## Formalization Notes

- **Explicit variable-count and nonvanishing hypotheses (`Theorem 1.1`, `Remark 2.4`):** In the $s$-variable parametric characterizations (`Int.eulerLinearSol` for Eq. `(1.4)` and `Int.dualEulerLinearSol` for `Remark 2.4`), the paper's tacit conventions `2 ≤ s` (needed for $d_2 = (a_1, a_2)$ and $s - 1$ parameters $t_1, \dots, t_{s-1}$) and `∀ i, a i ≠ 0` (needed so the reduced coefficients $\bar{a}_k$ and divisor quotients $\bar{d}_i$ are nonzero where integer division occurs) are stated explicitly in theorem signatures.
- **Sharp nonzero guards in two variables (`Lemma 2.2`):** The individual parametrizations `(2.4)` (`Int.twoVarEulerSolA`) and `(2.5)` (`Int.twoVarEulerSolB`) explicitly assume `b ≠ 0` and `a ≠ 0`, respectively, while the combined `Int.twoVar_lemma` assumes both `a ≠ 0` and `b ≠ 0`.
- **Inverted descending-product convention (`Eq. (1.4)`):** `Int.eulerWeightProd` (and `Int.dualEulerWeightProd`) directly preserves the paper's convention $\prod_{i=j}^{j-\lambda}(\cdot) = 1$ for $\lambda = 1$ and $0$ for $\lambda \ge 2$.
- **Positive exponents in Section 3 (`Eq. (3.1)`–`(3.3)`):** `Nat.totient_two_pow_eq_sub`, `Nat.totient_three_pow_eq_sub`, and `Int.two_pow_three_pow_solutions` follow the paper's explicit hypotheses `0 < m` and `0 < n`, while the single-family characterizations `(3.2)` and `(3.3)` require only `0 < n` and `0 < m`, respectively.

## Section-to-Module Mapping

All declarations listed below live inside `namespace Papers.arxiv_1103_1418`.

| Paper section (`arXiv:1103.1418v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 — Setup, gcd chain, reduced coefficients, and product conventions (`(1.1)`, `(1.2)`, `(1.4)`) | `Papers/arxiv_1103_1418/Defs.lean` | `Int.iterGcd`, `Int.iterGcd_last_eq_tupleGcd`, `Int.reducedCoeff`, `Int.reducedIterGcd`, `Int.gcd_reducedIterGcd_reducedCoeff`, `Int.eulerCongruenceFactor`, `Int.eulerWeightProd`, `Int.eulerLinearSol`, `Int.dualEulerLinearSol`, `Int.twoVarEulerSolA`, `Int.twoVarEulerSolB`, `Int.expTwoThreeSolA`, `Int.expTwoThreeSolB` |
| Section 2 — Euler's lemma (`Lemma 2.1`, `(2.1)`–`(2.2)`) and two-variable equations (`Lemma 2.2`, `(2.3)`–`(2.5)`) | `Papers/arxiv_1103_1418/TwoVar.lean` | `Int.euler_lemma_dvd_left`, `Int.euler_lemma_dvd_right`, `Int.euler_lemma`, `Int.twoVarEulerSolA_eq`, `Int.twoVar_sol_iff_twoVarEulerSolA`, `Int.twoVar_sol_iff_existsUnique_twoVarEulerSolA`, `Int.twoVarEulerSolB_eq`, `Int.twoVar_sol_iff_twoVarEulerSolB`, `Int.twoVar_sol_iff_existsUnique_twoVarEulerSolB`, `Int.twoVar_lemma` |
| Sections 1–2 — Solvability `(1.2)`, `Theorem 1.1` (`(1.4)`), and `Remark 2.4` | `Papers/arxiv_1103_1418/MainTheorem.lean` | `Int.isRowLinearSolvable_iff_iterGcd_dvd`, `Int.eulerLinearSol_mem_rowLinearSolSet`, `Int.eulerLinearSol_injective`, `Int.eulerLinearParam`, `Int.mem_rowLinearSolSet_iff_exists_eulerLinearSol`, `Int.mem_rowLinearSolSet_iff_existsUnique_eulerLinearSol`, `Int.rowLinearSolEquivEulerParam`, `Int.dualEulerLinearSol_mem_rowLinearSolSet`, `Int.mem_rowLinearSolSet_iff_exists_dualEulerLinearSol`, `Int.mem_rowLinearSolSet_iff_existsUnique_dualEulerLinearSol`, `Int.eulerLinearSol_example_three_var` |
| Section 3 — Applications to $2^m x + 3^n y = 1$ (`(1.3)`, `(3.1)`–`(3.3)`) | `Papers/arxiv_1103_1418/Applications.lean` | `Nat.totient_two_pow_eq_sub`, `Nat.totient_three_pow_eq_sub`, `Nat.totient_two_pow_sub_pow_and_three_pow_sub_pow`, `Int.twoVarEulerSolA_two_pow_three_pow_eq_expTwoThreeSolA`, `Int.twoVarEulerSolB_two_pow_three_pow_eq_expTwoThreeSolB`, `Int.eulerLinearSol_two_pow_three_pow_eq`, `Int.expTwoThreeSolA_eq`, `Int.two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolA`, `Int.expTwoThreeSolB_eq`, `Int.two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolB`, `Int.two_pow_three_pow_solutions` |
| Top-level re-export umbrella | `Papers/arxiv_1103_1418.lean` | Re-exports all four modules above |
