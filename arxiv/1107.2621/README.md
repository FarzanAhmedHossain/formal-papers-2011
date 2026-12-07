# Depth and Minimal Number of Generators of Square Free Monomial Ideals

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four minor statement or proof discrepancies encountered while formalizing Dorin Popescu, *"Depth and minimal number of generators of square free monomial ideals"* (`main.tex`, `arXiv:1107.2621v3`, updated 2011-10-14). Every item below is accompanied by a compiling counterexample on genuine `MvPolynomial` ideals or interval partitions and a sharp amended theorem in `Papers/arxiv_1107_2621/Errata.lean`.

---

### 1. Proposition 1, Case 1 colon reduction at $d = 1$ (`main.tex`, line 234, `arXiv:1107.2621v3`)

- **Compiled source statement:** Under the standing assumption that $d$ is a positive integer ($d \ge 1$) and $n > d$, Case 1 of the proof of Proposition 1 (`main.tex`, lines 232–234) sets $S' := K[x_2, \dots, x_n]$ and $J = (I : x_1) \cap S'$, observes $\rho_{d-1}(J) \ge \nu_1 > \frac{n - d}{n - d + 1}\binom{n - 1}{d - 1}$, and applies the induction hypothesis to conclude $\mathrm{depth}_{S'}(J) \le d - 1$ and $\mathrm{depth}_S(J S) \le d$.
- **Discrepancy:** When $d = 1$ and $n > 1$, the shifted degree $d - 1 = 0$ falls outside the standing hypothesis $d \ge 1$ of Proposition 1. In fact, whenever $x_1 \in I$, the colon ideal $J = (I : x_1) \cap S'$ contains $1$, so $J = S'$ and $J S = S$. Over $S = \mathbb{Q}[x_1, x_2]$ ($n = 2, d = 1$) with $I = (x_1, x_2)$, every standing and Case 1 hypothesis holds ($\rho_1(I) = 2 > \frac{1}{2}\binom{2}{1} = 1$ and $\nu_1 = 1 > \frac{1}{2}\binom{1}{0} = \frac{1}{2}$), yet $\mathrm{depth}_{S'}(J) = 1 \not\le 0$ and $\mathrm{depth}_S(J S) = 2 \not\le 1$.
- **Formal counterexample & repair:**
  - Counterexample: `Papers.arxiv_1107_2621.erratum1_prop1_d1_colon_ideal_counterexample` (`Papers/arxiv_1107_2621/Errata.lean`).
  - Repair: Proposition 1 itself holds without modification at $d = 1$ because $\rho_1(I) > \frac{n - 1}{n}\binom{n}{1} = n - 1$ forces $\rho_1(I) = n$, hence $I = (x_1, \dots, x_n)$ has $\mathrm{depth}_S(I) = 1$. This base case is handled directly in `Papers.arxiv_1107_2621.depth_le_of_popescuRatioMulChoose_lt_squarefreeCount` (`Papers/arxiv_1107_2621/DepthBound.lean`).

---

### 2. Pre-Lemma 6 generator-count inequality at $n = 3$ (`main.tex`, lines 258–260, `arXiv:1107.2621v3`)

- **Compiled source statement:** Introducing Lemma 6 (`main.tex`, lines 258–260), the paper supposes $n \ge 3$, defines the squarefree monomial ideal $I_n = (f_1, \dots, f_n)$ generated in degree $d = n - 2$ with $\mu(I_n) = n = \binom{n}{d + 1}$, and states that $I_n$ satisfies $\mu(I_n) = \binom{n}{d + 1} \le \frac{n - d}{n - d + 1}\binom{n}{d}$ while $\mathrm{depth}_S(I_n) = d$.
- **Discrepancy:** For $d = n - 2$, one has $\frac{n - d}{n - d + 1}\binom{n}{d} = \frac{2}{3}\binom{n}{n - 2} = \frac{n(n - 1)}{3}$. Comparing $n \le \frac{n(n - 1)}{3}$ gives $3 \le n - 1$, i.e., $n \ge 4$. At $n = 3$ ($d = 1$), $I_3 = (x_1, x_2, x_3)$ has $\mu(I_3) = 3$, whereas $\frac{3 - 1}{3 - 1 + 1}\binom{3}{1} = \frac{2}{3} \cdot 3 = 2 < 3$. (Lemma 6 itself, $\mathrm{depth}_S(L_n) = n - 1$ and $\mathrm{depth}_S(I_n) = n - 2$, holds for all $n \ge 3$.)
- **Formal counterexample & repair:**
  - Counterexample at $n = 3$: `Papers.arxiv_1107_2621.erratum2_tight_ideal_ratio_counterexample` (`Papers/arxiv_1107_2621/Errata.lean`) and `Papers.arxiv_1107_2621.not_popescuI_minimalGeneratorCount_le_ratio_three` (`Papers/arxiv_1107_2621/TightIdeals.lean`).
  - Sharp equivalence ($n \ge 4$ for $n \ge 3$): `Papers.arxiv_1107_2621.erratum2_tight_ideal_ratio_repaired` (`Papers/arxiv_1107_2621/Errata.lean`) and `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount_le_ratio` (`Papers/arxiv_1107_2621/TightIdeals.lean`).

---

### 3. Remark 7 binomial-ratio comparison (`main.tex`, line 284, `arXiv:1107.2621v3`)

- **Compiled source statement:** Remark 7 (`main.tex`, line 284) writes: *"Since $((n - d)/(n - d + 1))\binom{n}{d} \ge \binom{n}{d + 1}$, the Proposition 1 says that in a weaker case $\mathrm{depth}_S I \le \mathrm{sdepth}_S I$, which was in general conjectured by Stanley."*
- **Discrepancy:** Because $\binom{n}{d + 1} = \frac{n - d}{d + 1}\binom{n}{d}$, the inequality $\frac{n - d}{n - d + 1}\binom{n}{d} \ge \binom{n}{d + 1}$ (for $1 \le d < n$) is equivalent to $\frac{1}{n - d + 1} \ge \frac{1}{d + 1}$, i.e., $n \le 2d$. When $n > 2d$, the inequality reverses: for instance, on the parameters $(n, d) = (5, 2)$ of Example 5 in the same paper, $\frac{3}{4}\binom{5}{2} = \frac{15}{2} < 10 = \binom{5}{3}$, and at $(n, d) = (4, 1)$ one has $\frac{3}{4}\binom{4}{1} = 3 < 6 = \binom{4}{2}$. Note that Stanley's Conjecture $\mathrm{depth}_S(I) \le \mathrm{sdepth}_S(I)$ under the hypothesis of Proposition 1 still holds unconditionally for all $1 \le d$ and $n$, because any squarefree monomial ideal $I$ generated in degree $\ge d$ satisfies $\mathrm{sdepth}_S(I) \ge d$ directly by interval cardinality, while Proposition 1 gives $\mathrm{depth}_S(I) \le d$.
- **Formal counterexample & repair:**
  - Counterexamples at $(n, d) = (5, 2)$ and $(n, d) = (4, 1)$: `Papers.arxiv_1107_2621.erratum3_remark7_ratio_counterexample` (`Papers/arxiv_1107_2621/Errata.lean`).
  - Sharp equivalence ($n \le 2d$ for $1 \le d \le n$): `Papers.arxiv_1107_2621.erratum3_remark7_ratio_repaired_iff` (`Papers/arxiv_1107_2621/Errata.lean`) and `Papers.arxiv_1107_2621.choose_succ_le_popescuRatioMulChoose_of_le_two_mul` (`Papers/arxiv_1107_2621/StanleyDepthBounds.lean`).
  - Unconditional Stanley's Conjecture corollary without $n \le 2d$: `Papers.arxiv_1107_2621.satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_squarefreeCount` (`Papers/arxiv_1107_2621/StanleyDepthBounds.lean`).

---

### 4. Example 5 displayed interval partition (`main.tex`, lines 290–291, `arXiv:1107.2621v3`)

- **Compiled source statement:** For the ideal $I = (x_1 x_2, x_1 x_3, x_1 x_4, x_2 x_3, x_2 x_5, x_3 x_4, x_3 x_5, x_4 x_5) \subset K[x_1, \dots, x_5]$ of Example 5, lines 290–291 display an explicit interval decomposition of $P_I$:
  $$P_I = [x_1 x_2, x_1 x_2 x_4] \cup [x_1 x_3, x_1 x_3 x_5] \cup [x_1 x_4, x_1 x_4 x_5] \cup [x_2 x_3, x_1 x_2 x_3] \cup [x_3 x_4, x_1 x_3 x_4] \cup [x_3 x_5, x_3 x_4 x_5] \cup [x_4 x_5, x_2 x_4 x_5] \cup [x_2 x_3 x_4, x_2 x_3 x_4] \cap [x_2 x_3 x_5, x_2 x_3 x_5] \cup \bigcup_{\alpha} [\alpha, \alpha]$$
  (where $\alpha$ runs over squarefree monomials of $I$ of degree $4, 5$), concluding $\mathrm{sdepth}_S(I) = 3$.
- **Discrepancy:** Besides the typographic `\cap` in place of `\cup` before $[x_2 x_3 x_5, x_2 x_3 x_5]$, the $15$ listed intervals (even with `\cup` restored) cover only $22$ of the $24$ squarefree monomials in $P_I$: both the generator $x_2 x_5$ and the cubic multiple $x_1 x_2 x_5$ belong to $P_I$ and lie in none of the $15$ intervals. Adjoining the missing interval $[x_2 x_5, x_1 x_2 x_5]$ (corresponding to $[\{1, 4\}, \{0, 1, 4\}]$ in $0$-based `Fin 5` indexing) produces a disjoint $16$-interval partition of all $24$ elements of $P_I$ whose upper endpoints all have degree $\ge 3$, confirming $\mathrm{sdepth}_S(I) = 3$.
- **Formal counterexample & repair:**
  - Non-coverage of $x_2 x_5$ and $x_1 x_2 x_5$ by the $15$ listed intervals: `Papers.arxiv_1107_2621.erratum4_example5_paper_not_partition` (`Papers/arxiv_1107_2621/Errata.lean`).
  - Repaired $16$-interval partition and exact Stanley depth $\mathrm{sdepth}_S(I) = 3$: `Papers.arxiv_1107_2621.erratum4_example5_repaired_16_partition` (`Papers/arxiv_1107_2621/Errata.lean`), `Papers.arxiv_1107_2621.isIntervalPartition_exampleFive`, and `Papers.arxiv_1107_2621.exampleFive_sdepth` (`Papers/arxiv_1107_2621/StanleyDepthBounds.lean`).

## Source & Attribution

- **Title:** Depth and minimal number of generators of square free monomial ideals
- **Author:** Dorin Popescu (Institute of Mathematics "Simion Stoilow", University of Bucharest)
- **Source:** https://arxiv.org/abs/1107.2621 (`arXiv:1107.2621v3`, submitted 2011-07-13, updated 2011-10-14; `math.AC`, `math.CO`)
- **Copyright / Public-Domain Dedication:** Dedicated to the public domain by the author under the Creative Commons Public Domain Dedication and Certification (`CC-PDDC`).
- **Source Paper License:** Creative Commons Public Domain Dedication and Certification (`CC-PDDC`), canonical URL http://creativecommons.org/licenses/publicdomain/ (see also https://creativecommons.org/licenses/publicdomain/).
- **Disclaimer of Warranties:** The source paper is provided without warranties of any kind under the Creative Commons Public Domain Dedication and Certification.
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_1107_2621/` (re-exported by `Papers/arxiv_1107_2621.lean`) together with `README.md` constitute an AI-generated formalization adapted from `arXiv:1107.2621v3`, translating and verifying the paper's mathematical definitions, theorems, examples, and proofs in Lean 4 (with supporting commutative-algebraic infrastructure in `PaperLib/`). No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This directory contains a complete formalization of `arXiv:1107.2621v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), importing zero megatheorems and assuming zero open conjectures.

Let $K$ be a field and $S = K[x_v : v \in V]$ (`MvPolynomial V K`) be the polynomial algebra in $n = \lvert V \rvert$ variables (`[Fintype V]`). For a squarefree monomial ideal $I \subseteq S$ and $d \ge 1$, let $\rho_d(I)$ (`Papers.arxiv_1107_2621.squarefreeCount V K I d`) denote the number of squarefree monomials of degree $d$ in $I$, and let $\mu(I)$ (`Papers.arxiv_1107_2621.minimalGeneratorCount I`) denote the number of minimal monomial generators of $I$. Both the graded depth $\mathrm{depth}_S(I)$ (`mvPolyGradedDepth K V I`, identified with `(idealOfVars V K).depth`) and the Stanley depth $\mathrm{sdepth}_S(I)$ (`stanleyDepth` on the $\mathbb{N}^V$-graded submodule `I`) are formalized directly on genuine `MvPolynomial` ideals and modules:

1. **Popescu's depth upper bound, Herzog's lower bound, and exact depth (`DepthBound.lean`):**
   - **Proposition 1:** If $1 \le d$, $I$ is generated by squarefree monomials of degree $\ge d$, and $\rho_d(I) > \frac{n - d}{n - d + 1}\binom{n}{d}$, then $\mathrm{depth}_S(I) \le d$ (`Papers.arxiv_1107_2621.depth_le_of_popescuRatioMulChoose_lt_squarefreeCount`).
   - **Remark 2:** Any nonzero ideal generated by squarefree monomials of degree $\ge d$ satisfies $\mathrm{depth}_S(I) \ge d$ (`Papers.arxiv_1107_2621.le_depth_of_squarefree_degree_ge`), giving exact equality $\mathrm{depth}_S(I) = d$ under the hypothesis of Proposition 1 (`Papers.arxiv_1107_2621.depth_eq_of_popescuRatioMulChoose_lt_squarefreeCount`).
   - **Corollary 3:** If $I$ is generated by $\mu(I)$ squarefree monomials of degree $d \ge 1$ with $\mu(I) > \frac{n - d}{n - d + 1}\binom{n}{d}$, then $\mathrm{depth}_S(I) = d$ (`Papers.arxiv_1107_2621.depth_eq_of_popescuRatioMulChoose_lt_minimalGeneratorCount`).
   - **Examples 4 & 5:** Explicit verification of $\mu(I) = 2$, $\mathrm{depth}_S(I) = 2$ for $I = (x_1 x_2, x_2 x_3) \subset K[x_1, x_2, x_3]$ and $\mu(I) = 8$, $\mathrm{depth}_S(I) = 2$ for the $8$-generator quadratic ideal in $K[x_1, \dots, x_5]$.

2. **Tight squarefree monomial ideals (`TightIdeals.lean`):**
   - **Lemma 6:** For $n \ge 3$ and $w = \prod_{j=1}^n x_j$, setting $f_i = w / (x_i x_{i+1})$ ($1 \le i < n$), $f_n = w / (x_1 x_n)$, $L_n = (f_1, \dots, f_{n-1})$, and $I_n = (L_n, f_n)$ in degree $d = n - 2$, one has $\mu(I_n) = n = \binom{n}{d + 1}$, $\mathrm{depth}_S(L_n) = n - 1$ (`Papers.arxiv_1107_2621.popescuL_depth`), and $\mathrm{depth}_S(I_n) = n - 2$ (`Papers.arxiv_1107_2621.popescuI_depth`), showing that the strict threshold in Corollary 3 is sharp for all $n \ge 4$ (`Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount_le_ratio`).

3. **Interval partitions, Remark 7, and Stanley's Conjecture (`StanleyDepthBounds.lean`):**
   - **Herzog–Vlădoiu–Zheng interval partitions:** Connection between `stanleyDepth` of squarefree monomial ideals and finite interval partitions of the finite poset $P_I$ of squarefree monomials in $I$ (`PaperLib/RingTheory/StanleyDepth/IntervalPartition.lean`).
   - **Remark 7:** If $I$ is generated by squarefree monomials of degree $d$ with $\mu(I) > \binom{n}{d + 1}$, then $\mathrm{sdepth}_S(I) = d$ (`Papers.arxiv_1107_2621.sdepth_eq_of_choose_succ_lt_minimalGeneratorCount`). Moreover, Stanley's Conjecture $\mathrm{depth}_S(I) \le \mathrm{sdepth}_S(I)$ holds unconditionally whenever $1 \le d$, $I$ is generated by squarefree monomials of degree $\ge d$, and $\rho_d(I) > \frac{n - d}{n - d + 1}\binom{n}{d}$ (`Papers.arxiv_1107_2621.satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_squarefreeCount`).
   - **Stanley depth of Examples 4 & 5:** Exact evaluations $\mathrm{sdepth}_S(I) = 2$ for Example 4 (`Papers.arxiv_1107_2621.exampleFour_sdepth`) and $\mathrm{sdepth}_S(I) = 3$ for Example 5 (`Papers.arxiv_1107_2621.exampleFive_sdepth`), together with `SatisfiesStanleyConjecture` for both ideals.

4. **Statement discrepancies and repairs (`Errata.lean`, `## Formalization Notes`):**
   - Formal counterexamples and adjusted formulations for four minor statement/proof discrepancies in `arXiv:1107.2621v3` (the $d = 1$ colon-ideal base case in Proposition 1, the $n = 3$ boundary case before Lemma 6, the $n \le 2d$ threshold for the binomial comparison in Remark 7, and a missing interval in the displayed partition of Example 5); see `## Formalization Notes`.

## Module Mapping

| Source location (`arXiv:1107.2621v3`) | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Lines 222, 230–241 | Squarefree counts $\rho_d(I)$, $\nu_i(I)$, double counting, colon reduction, minimal generator count $\mu(I)$, and ratio thresholds | `Papers/arxiv_1107_2621/Preliminaries.lean` | `Papers.arxiv_1107_2621.squarefreeCount`, `Papers.arxiv_1107_2621.squarefreeCountWithVar`, `Papers.arxiv_1107_2621.sum_squarefreeCountWithVar_eq_mul_squarefreeCount`, `Papers.arxiv_1107_2621.minimalGeneratorCount`, `Papers.arxiv_1107_2621.popescuRatioMulChoose` |
| Lines 225–256 (Prop. 1, Rem. 2, Cor. 3, Ex. 4, Ex. 5) | Popescu's depth upper bound, Herzog's lower bound, exact depth equality, and Examples 4 & 5 | `Papers/arxiv_1107_2621/DepthBound.lean` | `Papers.arxiv_1107_2621.depth_le_of_popescuRatioMulChoose_lt_squarefreeCount`, `Papers.arxiv_1107_2621.le_depth_of_squarefree_degree_ge`, `Papers.arxiv_1107_2621.depth_eq_of_popescuRatioMulChoose_lt_squarefreeCount`, `Papers.arxiv_1107_2621.depth_eq_of_popescuRatioMulChoose_lt_minimalGeneratorCount`, `Papers.arxiv_1107_2621.exampleFour_depth`, `Papers.arxiv_1107_2621.exampleFive_depth` |
| Lines 258–274 (Lem. 6) | Tight ideals $L_n, I_n$ in degree $d = n - 2$ ($n \ge 3$) and exact depth formulas via Mayer–Vietoris sequences | `Papers/arxiv_1107_2621/TightIdeals.lean` | `Papers.arxiv_1107_2621.popescuL`, `Papers.arxiv_1107_2621.popescuI`, `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount_le_ratio`, `Papers.arxiv_1107_2621.popescuL_depth`, `Papers.arxiv_1107_2621.popescuI_depth` |
| Lines 275–293 (Ex. 4, Rem. 7, Ex. 5) | Interval partitions of $P_I$, Remark 7 Stanley depth equality, Stanley's Conjecture in the dense regime, and Stanley depths of Examples 4 & 5 | `Papers/arxiv_1107_2621/StanleyDepthBounds.lean` | `Papers.arxiv_1107_2621.sdepth_eq_of_choose_succ_lt_minimalGeneratorCount`, `Papers.arxiv_1107_2621.satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_squarefreeCount`, `Papers.arxiv_1107_2621.exampleFour_sdepth`, `Papers.arxiv_1107_2621.exampleFive_sdepth` |
| Lines 234, 258, 284, 290–291 | Formal counterexamples and adjusted formulations for the four statement discrepancies in `arXiv:1107.2621v3` | `Papers/arxiv_1107_2621/Errata.lean` | `Papers.arxiv_1107_2621.erratum1_prop1_d1_colon_ideal_counterexample`, `Papers.arxiv_1107_2621.erratum2_tight_ideal_ratio_repaired`, `Papers.arxiv_1107_2621.erratum3_remark7_ratio_repaired_iff`, `Papers.arxiv_1107_2621.erratum4_example5_repaired_16_partition` |

Supporting reusable commutative-algebraic results developed for this formalization reside in:

- `PaperLib/RingTheory/StanleyDepth/IntervalPartition.lean`: Herzog–Vlădoiu–Zheng finite interval-partition characterization of `stanleyDepth` for squarefree monomial ideals, quotients, and subquotients.
- `PaperLib/RingTheory/GradedResolution/HomogeneousDepth.lean` and `PaperLib/RingTheory/GradedResolution/MonomialDepth.lean`: homogeneous prime avoidance, Mayer–Vietoris quotient depth exact sequences, Rauf's colon-ideal depth inequality (Proposition 1.2 of Rauf 2010), and Herzog's squarefree generation-degree lower bound on depth.
