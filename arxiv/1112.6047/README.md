# Formalization of `arXiv:1112.6047`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Characterization of $2^n$-periodic binary sequences with fixed 3-error or 4-error linear complexity* by Jianqin Zhou, Jun Liu, and Wanquan Liu (`arXiv:1112.6047`).

All definitions, intermediate lemmas, counting theorems, and worked numerical examples compiled in `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1112_6047`, with sharp boundary refinements and explicit counterexamples documented in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Characterization of $2^n$-periodic binary sequences with fixed 3-error or 4-error linear complexity*
- **Author(s)**: Jianqin Zhou, Jun Liu, Wanquan Liu
- **Copyright**: Copyright © 2011 Jianqin Zhou, Jun Liu, Wanquan Liu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1112.6047 (`arXiv:1112.6047v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

Root export module: `Papers/arxiv_1112_6047.lean` (`Papers.arxiv_1112_6047`).

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_1112_6047/Defs.lean` | Binary $2^n$-periodic sequences over `ZMod 2`, generating and minimal polynomials, LFSR generation, Games–Chan recursion, linear complexity, $k$-error linear complexity, and counting functions (`countLinearComplexity`, `countKErrorLinearComplexity`, `countKErrorLinearComplexityLt`, `countKErrorLinearComplexityEq`, `LParam`). |
| `Papers/arxiv_1112_6047/Preliminaries.lean` | Algebraic equivalence between polynomial minimal degree, Games–Chan recursion, and shortest generating LFSR; Lemmas 2.1–2.3 and Lemmas 3.1–3.2; parity invariance of $k$-error linear complexity. |
| `Papers/arxiv_1112_6047/QuotientFramework.lean` | Polynomial-quotient coset sieve modulo $(1 + X)^d$ (`polyMod`, `subspaceLe`, `goodCosetCard`) and coset-counting formulas for `countKErrorLinearComplexityLt` and `countKErrorLinearComplexityEq`. |
| `Papers/arxiv_1112_6047/DyadicMaps.lean` | Dyadic block-sum homomorphisms (`dyadicPhi`, `dyadicTau`, `dyadicSigma`), divisibility equivalences by $(1+X)^{2^t}$, $(1+X)^{2^t+1}$, $(1+X)^{2^{t_1}+2^{t_2}}$, and $(1+X)^{2^{t_1}+2^{t_2}+1}$, plus recursive fiber-splitting reductions. |
| `Papers/arxiv_1112_6047/DyadicCounting.lean` | Residue-class and half-class combinatorics on `Fin (2 ^ n)` (`classOf`, `halfOf`, `classFiber`, `halfClassFiber`) and exact partition-shape counts. |
| `Papers/arxiv_1112_6047/TwoError.lean` | Lemmas 3.3–3.7, Theorem 3.1 (complete 2-error and 3-error counting functions for linear complexity $< 2^n$), and the $n = 4$ worked example (`example_theorem_3_1_n4`). |
| `Papers/arxiv_1112_6047/ThreeError.lean` | Auxiliary rational functions `thm32F` ($f(n,m)$) and `thm32G` ($g(n,m)$), Theorem 3.2 (complete 3-error and 4-error counting functions for linear complexity $= 2^n$), and Theorem 3.3 (combined 3-error counting function with sharp $r \in \{2, 3\}$ bounds and counterexamples). |
| `Papers/arxiv_1112_6047/FourErrorLemma38.lean` | Verbatim rational terms `lem38E1`–`lem38E8`, `lem38Coeff`, Lemma 3.8 ($N_4(2^{n-1} - 2^{n-m})$), and the $n = 5, m = 5$ example (`lemma_3_8_example_n5_m5`). |
| `Papers/arxiv_1112_6047/FourErrorLemma39Algebra.lean` | Verbatim rational terms `lem39F4`–`lem39F27`, `lem39Coeff`, the rational identity `lem39Coeff_eq_dyadic`, dyadic maps `lem39Alpha`/`lem39Beta`/`lem39Gamma`, and the weight-$0$ fiber evaluation (`goodCosetCard_lem39_zero`). |
| `Papers/arxiv_1112_6047/FourErrorLemma39WeightTwo.lean` | Weight-$2$ fiber classification and summation (`sum_goodCosetCard_lem39_two`) for Lemma 3.9. |
| `Papers/arxiv_1112_6047/FourErrorLemma39WeightFour.lean` | Weight-$4$ fiber classification across all five residue-class partition shapes and summation (`sum_goodCosetCard_lem39_four`) for Lemma 3.9. |
| `Papers/arxiv_1112_6047/FourErrorLemma39.lean` | Lemma 3.9 ($N_4(2^{n-1} - (2^{n-m} + 2^{n-j}))$), the $n = 5, m = 4, j = 5$ example (`lemma_3_9_example_n5_m4_j5`), and non-degenerate joint witnesses (`nonvacuity_witnesses`). |

## Results Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1112_6047` | Status |
| :--- | :--- | :--- |
| §1–§2 Core definitions: LFSR, $W(s)$, $\mathrm{supp}(s)$, $s^N(x)$, $f_s(x)$, $L(s)$, $L_k(s)$, $\mathrm{Left}$/$\mathrm{Right}$ (`main.tex:70-209`) | `leftHalf`, `rightHalf`, `seqSupport`, `seqPoly`, `minimalPoly`, `GeneratesLFSR`, `linearComplexity`, `gamesChan`, `kErrorLinearComplexity`, `linearComplexity_eq_gamesChan`, `linearComplexity_eq_natDegree_minimalPoly`, `generatesLFSR_minimalPoly`, `linearComplexity_le_of_generatesLFSR` | Faithful |
| Lemma 2.1 (`main.tex:213-215`) | `lemma_2_1` | Faithful |
| Lemma 2.2 (`main.tex:225-228`) | `lemma_2_2_ne`, `lemma_2_2_eq`, `lemma_2_2_zero_counterexample` | Repaired boundary (see Formalization Notes) |
| Lemma 2.3 (`main.tex:240-243`) | `lemma_2_3` | Faithful |
| Lemma 3.1 (`main.tex:277-297`) | `phiMap`, `lemma_3_1_weight_le`, `lemma_3_1_weight_parity`, `lemma_3_1_preimage_card` | Faithful (part 2 generalizes $n \ge 2$ to $n \ge 1$) |
| Lemma 3.2 (`main.tex:302-307`) | `countLinearComplexity`, `lemma_3_2` | Faithful |
| Lemma 3.3 (`main.tex:322-330`) | `lemma_3_3_part1`, `lemma_3_3_part2` | Faithful |
| Lemma 3.4 (`main.tex:352-357`) | `lemma_3_4` | Faithful |
| Lemma 3.5 (`main.tex:383-388`) | `lemma_3_5` | Faithful |
| Lemma 3.6 (`main.tex:455-460`) | `lemma_3_6` | Faithful |
| Lemma 3.7 (`main.tex:517-525`) | `LParam`, `lemma_3_7_zero`, `lemma_3_7` | Faithful |
| Theorem 3.1 & 3-error remark (`main.tex:581-600`, `main.tex:652-656`) | `theorem_3_1_zero`, `theorem_3_1_branch2`, `theorem_3_1_branch3`, `theorem_3_1_branch4`, `theorem_3_1_others`, `theorem_3_1_three_error` | Faithful |
| Worked example for Theorem 3.1, $n = 4$ (`main.tex:621-648`) | `example_theorem_3_1_n4` | Faithful |
| Theorem 3.2 & 4-error remark (`main.tex:662-691`, `main.tex:139-141`, `main.tex:264-266`) | `thm32F`, `thm32G`, `theorem_3_2_zero`, `theorem_3_2_branch2`, `theorem_3_2_branch3` (`theorem_3_2_branch3_all`), `theorem_3_2_branch4`, `theorem_3_2_others`, `theorem_3_2_four_error` | Faithful |
| Theorem 3.3 (`main.tex:705-725`) | `theorem_3_3_zero`, `theorem_3_3_branch2`, `theorem_3_3_branch3`, `theorem_3_3_branch4`, `theorem_3_3_others`, `theorem_3_3_literal_others_counterexample_n2`, `theorem_3_3_literal_others_counterexample_n4` | Repaired boundary (see Formalization Notes) |
| Lemma 3.8 & $n = 5, m = 5$ example (`main.tex:746-785`) | `lem38E1`–`lem38E8`, `lem38Coeff`, `lemma_3_8`, `lemma_3_8_example_n5_m5` | Faithful |
| Lemma 3.9 & $n = 5, m = 4, j = 5$ example (`main.tex:789-823`) | `lem39F4`–`lem39F27`, `lem39Coeff`, `lemma_3_9`, `lemma_3_9_example_n5_m4_j5` | Faithful |
| Joint non-vacuity witnesses | `nonvacuity_witnesses` | Non-degenerate period-$8$ ground witness |

## Formalization Notes

During formalization of `arXiv:1112.6047`, two boundary conditions in the compiled source statements required refinement to hold unconditionally, with explicit counterexamples proved under standard Lean axioms:

1. **Lemma 2.2 at zero linear complexity (`main.tex:225-228`, `arXiv:1112.6047`)**: The second clause states that if $L(s_1) = L(s_2)$ then $L(s_1 + s_2) < L(s_1)$, without excluding the zero sequence ($L(s_1) = L(s_2) = 0$), where $L(s_1 + s_2) = 0$ fails the strict inequality.
   - Counterexample: `Papers.arxiv_1112_6047.lemma_2_2_zero_counterexample` (takes $s_1 = s_2 = 0$ for every $n$).
   - Sharp statement: `Papers.arxiv_1112_6047.lemma_2_2_eq` adds the minimal hypothesis `0 < linearComplexity s₁`, which suffices for all downstream uses.

2. **Theorem 3.3 lower bounds on $r$ (`main.tex:705-725`, `arXiv:1112.6047`)**: The piecewise table combines Theorem 3.1 and Theorem 3.2 but writes $r > 3$ in all three nonzero branches ($L = L(r, c)$) and assigns `0` to all other values. However, Theorem 3.1 has nonzero counts at $r \in \{2, 3\}$ (specifically $L(2, 1) = 2^n - 3$, $L(3, 1) = 2^n - 7$, $L(3, 2) = 2^n - 6$, and $L(3, 3) = 2^n - 5$), and Theorem 3.2 also has a nonzero count at $L(3, 1)$ ($r > 2$ in branch 2).
   - Counterexamples: `Papers.arxiv_1112_6047.theorem_3_3_literal_others_counterexample_n2` (at $n = 2$, $L = 1$ falls into the literal `others` case yet $N_3(1) = 1 \ne 0$) and `Papers.arxiv_1112_6047.theorem_3_3_literal_others_counterexample_n4` (at $n = 4$, $L \in \{9, 10, 11, 13\}$ fall into the literal `others` case yet $N_3(9) = 93 \cdot 2^8 = 23808$, $N_3(10) = 17 \cdot 2^9 = 8704$, $N_3(11) = 5 \cdot 2^{10} = 5120$, and $N_3(13) = 2^{12} = 4096$).
   - Sharp statements: Branch 2 holds for `2 < r` (`Papers.arxiv_1112_6047.theorem_3_3_branch2`) and branch 3 holds for `2 ≤ r` (`Papers.arxiv_1112_6047.theorem_3_3_branch3`, using `Papers.arxiv_1112_6047.thm32F_small_zeros`, which verifies $f(2, 2) = f(3, 2) = f(3, 3) = 0$ so the branch-3 formula remains exact at $r \in \{2, 3\}$). With these bounds, all remaining values of $L$ have count zero (`Papers.arxiv_1112_6047.theorem_3_3_others`).
