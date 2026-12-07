# Higher-order Erdős–Szekeres theorems (`arXiv:1111.3824v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marek Eliáš and Jiří Matoušek, *Higher-order Erdős–Szekeres theorems* (`arXiv:1111.3824v3`, revised March 2012, full version).

## Source & Attribution

- **Title**: *Higher-order Erdős–Szekeres theorems*
- **Author(s)**: Marek Eliáš, Jiří Matoušek
- **Copyright**: Copyright © 2011–2012 Marek Eliáš, Jiří Matoušek (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1111.3824 (`arXiv:1111.3824v3`, submitted 2011-11-16, revised 2012-03-22); arXiv cs.CG, math.CO
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and geometric example in `arxiv.tex` (`arXiv:1111.3824v3`, revised March 2012, full version) is formalized and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external conjectures assumed.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_1111_3824` across the following eight Lean 4 modules:

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1111_3824/Defs.lean` | Sections 1–2 | `realSign`, recursive planar divided differences `pointDividedDiff` and bridge to `Lagrange.dividedDiff`, `IsKGeneralPosition`, `IsPositiveTuple`, `IsNegativeTuple`, `IsKthOrderMonotone`, `tupleSign`, `erdosSzekeresColoring`, `HasKthOrderMonotone`, and `erdosSzekeresNumber` ($\mathrm{ES}_k(n)$). |
| `Papers/arxiv_1111_3824/DividedDiff.lean` | Section 2 | Cauchy's mean-value theorem (`cauchy_dividedDiff`), Newton interpolation (`newtonPoly`, `newtonPoly_eq_lagrange_interpolate`, `newtonPoly_unique`, `newtonPoly_iteratedDeriv`), positivity/sign characterization (`isPositiveTuple_iff_pointDividedDiff_nonneg`, `tupleSign_eq_realSign_pointDividedDiff`), interpolation sign criterion (`realSign_sub_interp_eq`, `tupleSign_of_lt_interp`, `tupleSign_of_gt_interp`), transitivity (`erdosSzekeresColoring_isTransitive`, `isKthOrderMonotone_iff_consecutive`), and Rote's $6$-point obstruction (`roteExample`, `exists_rote_example`). |
| `Papers/arxiv_1111_3824/TransitiveStepDown.lean` | Section 3 | Erdős–Rado step-down recurrence (`transitiveRamsey₂_succ_le_two_pow`) and iterated tower bound (`transitiveRamsey₂_succ_le_tower`) for two-color transitive hypergraph Ramsey numbers. |
| `Papers/arxiv_1111_3824/UpperBound.lean` | Sections 1 & 3 | Equivalence of $1$st- and $2$nd-order monotonicity with monotone and convex/concave sequences (`isKthOrderMonotone_one_iff`, `isKthOrderMonotone_two_iff`), classical Erdős–Szekeres theorems (`erdos_szekeres_monotone`, `erdos_szekeres_convex_concave`), Ramsey finiteness (`exists_hasKthOrderMonotone`), exact geometric evaluations for $k = 1, 2$ (`erdosSzekeresNumber_one`, `exists_cups_caps_avoiding`, `erdosSzekeresNumber_two`), and the general upper bound (`theorem_ub`). |
| `Papers/arxiv_1111_3824/LowerBoundGeom.lean` | Section 4 (geometry) | Affine normalization into $[1, 19/10] \times [0, 1]$ (`exists_normalized_pointSet`), perturbation stability (`exists_perturbation_delta`), cluster construction (`nextPointSet`), cluster proximity (`clusterPoint_close`), and the Slope Lemma (`slope_lemma`). |
| `Papers/arxiv_1111_3824/LowerBound.lean` | Section 4 (combinatorics) | Four-tuple cluster type classification (`TupleType4`, `tupleType4`, `lemma_type_signs`), inductive squaring step (`exists_pointSet_no_thirdOrderMonotone_step`, `exists_pointSet_no_thirdOrderMonotone`), and the doubly exponential lower bound $\mathrm{R}^{\mathrm{trans}}_4(2n + 1) \ge \mathrm{ES}_3(2n + 1) \ge 2^{2^{n-1}} + 1$ (`theorem_lb`, `erdosSzekeresNumber_three_asymptotic`). |
| `Papers/arxiv_1111_3824/OrderTypeDefs.lean` | Section 5 (definitions) | Ordered order-type Ramsey number $\mathrm{OT}_d(n)$ (`seqOrderTypeNumber`), $\mathrm{OT}_1(n) = (n - 1)^2 + 1$ (`seqOrderTypeNumber_one`), Vandermonde lift and determinant identity (`tildePoint`, `orientationDet_tildePoint`, `realSign_orientationDet_tildePoint`), and one-sided hyperplane arrangements $\mathrm{OSH}_d(n)$ (`oneSidedHyperplaneNumber`, `vandermondeHyperplane`). |
| `Papers/arxiv_1111_3824/OrderTypes.lean` | Section 5 (main results) | $\mathrm{OT}_d(n) \ge \mathrm{ES}_d(n)$ and $\mathrm{OT}_3(n) = 2^{2^{\Omega(n)}}$ (`erdosSzekeresNumber_le_seqOrderTypeNumber`, `seqOrderTypeNumber_three_lower`), $\mathrm{OT}_2(n) = 2^{\Theta(n)}$ (`seqOrderTypeNumber_two_asymptotic`), $\mathrm{OSH}_d(n) \ge \mathrm{ES}_{d-1}(n)$ with $\mathrm{OSH}_3(n) = 2^{\Omega(n)}$ and $\mathrm{OSH}_4(n) = 2^{2^{\Omega(n)}}$ (`erdosSzekeresNumber_pred_le_oneSidedHyperplaneNumber`, `oneSidedHyperplaneNumber_three_lower`, `oneSidedHyperplaneNumber_four_lower`), the Dujmović–Langerman ham-sandwich lower-bound translation (`oneSidedHyperplaneNumber_le_of_hasHamSandwichCut`), and intended-domain witnesses (`exists_orderType_and_hyperplane_witness`). |

Reusable paper-independent background on transitive hypergraph colorings and small-arity transitive Ramsey formulas is formalized in `PaperLib/Combinatorics/Ramsey/TransitiveColoring.lean` and `PaperLib/Combinatorics/Ramsey/TransitiveBounds.lean`, building on shared `PaperLib` carriers for hypergraph Ramsey numbers, iterated base-$2$ exponential towers (`Finset.tower`), planar Erdős–Szekeres monotone sequences, divided differences, Euclidean order types, and affine hyperplane arrangements.

## Main Result Map

| Source item (`arXiv:1111.3824v3`) | Lean declaration (`Papers.arxiv_1111_3824`) |
|:--- |:--- |
| Theorem 1.1 | `erdos_szekeres_monotone`, `erdosSzekeresNumber_one_eq` |
| Theorem 1.2 | `erdos_szekeres_convex_concave`, `erdosSzekeresNumber_two_eq` |
| Proposition 1.3 | `exists_hasKthOrderMonotone`, `erdosSzekeresNumber_le_hypergraphRamsey₂` |
| Theorem 1.4 | `theorem_ub`, `erdosSzekeresNumber_one`, `erdosSzekeresNumber_two`, `erdosSzekeresNumber_le_tower` |
| Theorem 1.5 | `theorem_lb`, `erdosSzekeresNumber_three_lower`, `erdosSzekeresNumber_three_asymptotic` |
| Proposition 1.6 | `erdosSzekeresNumber_le_seqOrderTypeNumber`, `seqOrderTypeNumber_three_lower`, `seqOrderTypeNumber_three_lower_all` |
| Proposition 1.7 | `erdosSzekeresNumber_pred_le_oneSidedHyperplaneNumber`, `oneSidedHyperplaneNumber_three_lower`, `oneSidedHyperplaneNumber_four_lower` |
| Ham-sandwich lower bound (Section 1) | `oneSidedHyperplaneNumber_le_of_hasHamSandwichCut`, `hasHamSandwichCut_three_lower`, `hasHamSandwichCut_four_lower`, `hasHamSandwichCut_four_lower_all` |
| Lemma 2.1 | `cauchy_dividedDiff` |
| Lemma 2.2 | `newtonPoly_eq_lagrange_interpolate`, `newtonPoly_unique`, `newtonPoly_coeff_top`, `newtonPoly_iteratedDeriv` |
| Corollary 2.3 | `isPositiveTuple_iff_pointDividedDiff_nonneg`, `isNegativeTuple_iff_pointDividedDiff_nonpos`, `tupleSign_eq_realSign_pointDividedDiff` |
| Lemma 2.4 | `realSign_sub_interp_eq`, `tupleSign_of_lt_interp`, `tupleSign_of_gt_interp` |
| Lemma 2.5 | `erdosSzekeresColoring_isTransitive`, `isKthOrderMonotone_iff_consecutive` |
| Rote's example (Section 2, Figure 1) | `roteExample`, `roteExample_no_single_function`, `exists_rote_example` |
| Eq. (1) (Section 3) | `transitiveRamsey₂_succ_le_two_pow`, `transitiveRamsey₂_succ_le_tower` |
| Lemma 4.1 | `clusterPoint_close` |
| Lemma 4.2 | `slope_lemma` |
| Lemma 4.3 | `lemma_type_signs` |
| Section 5 ($\mathrm{OT}_1$, $\mathrm{OT}_2$) | `seqOrderTypeNumber_one`, `seqOrderTypeNumber_two_asymptotic` |
| Lemma 5.1 | `orientationDet_tildePoint`, `realSign_orientationDet_tildePoint` |

## Formalization Notes

- **Theorem 1.2 (convex/concave Erdős–Szekeres formula at $n = 1$)**: The preprint states Theorem 1.2 for every positive integer $n$ with $N = \binom{2n - 4}{n - 2} + 1$. At $n = 1$, the expression $\binom{-2}{-1}$ lies outside the standard nonnegative domain (and under natural-number truncated subtraction `Nat.choose (2 * 1 - 4) (1 - 2) + 1 = 2`, whereas $\mathrm{ES}_2(1) = 1$). Accordingly, `erdos_szekeres_convex_concave` and `erdosSzekeresNumber_two_eq` include the hypothesis `2 ≤ n`, while `erdosSzekeresNumber_two` establishes $\mathrm{ES}_2(n) = \mathrm{R}^{\mathrm{trans}}_3(n, n)$ for all $n \in \mathbb{N}$ (including $\mathrm{ES}_2(1) = 1$).
- **Lemma 2.1 (Cauchy's mean-value theorem for divided differences)**: The preprint states Lemma 2.1 assuming only that $f^{(k)}$ exists on the open interval $(a, b)$ with $a = x_1 < \cdots < x_{k+1} = b$. In `cauchy_dividedDiff`, two standard regularity and domain hypotheses are stated explicitly: `1 ≤ k` (at $k = 0$, $a = b$ so $(a, b)$ is empty, whereas $\Delta_0(p_1) = f(x_1)$ holds directly at $x_1$) and continuity on the closed interval $[x_1, x_{k+1}]$ (`ContinuousOn f (Set.Icc (x 0) (x (Fin.last k)))`), without which a jump at an endpoint breaks the identity (for example, at $k = 1$ on $[0, 1]$, the function $f(1) = 1$ and $f(t) = 0$ for $t \ne 1$ has $f'(\xi) = 0$ everywhere on $(0, 1)$ while $\Delta_1((0, 0), (1, 1)) = 1$). In Corollary 2.3 (the preprint's sole application of Lemma 2.1), $f$ is $k$-times differentiable everywhere on $\mathbb{R}$, so closed-interval continuity holds automatically and $k = 0$ is handled directly.
- **Standing dimension, half-space, and normalization conventions (Propositions 1.6 and 1.7, Section 1 ham-sandwich reduction, Lemmas 4.2 and 4.3, and Lemma 5.1)**:
  - Propositions 1.6 and 1.7 (`erdosSzekeresNumber_le_seqOrderTypeNumber`, `erdosSzekeresNumber_pred_le_oneSidedHyperplaneNumber`) and Lemma 5.1 (`orientationDet_tildePoint`, `realSign_orientationDet_tildePoint`) state the standing dimension assumption `1 ≤ d` explicitly so that the Vandermonde lift $\tilde{p} = (x, x^2, \ldots, x^{d-1}, y) \in \mathbb{R}^d$ and the coordinate hyperplane $x_d = 0$ are defined (at $d = 0$, $\mathrm{OT}_0(2) = 2 < 3 = \mathrm{ES}_0(2)$).
  - In Proposition 1.7 (`IsOneSidedArrangement`), one-sidedness with respect to $x_d = 0$ is formalized using closed half-spaces ($v_d \ge 0$ for all vertices, or $v_d \le 0$ for all vertices), matching the 2-coloring convention in Section 1 of `arxiv.tex` and yielding an at-least-as-strong lower bound for $\mathrm{OSH}_d(n)$.
  - In the Section 1 ham-sandwich reduction (`oneSidedHyperplaneNumber_le_of_hasHamSandwichCut`), the standing assumptions `2 ≤ d` and `d ≤ n` are stated explicitly so that $d$ affinely independent points lie in $\{x_d = 0\}$ and each $n$-element subarrangement has a nonempty vertex set.
  - In Lemmas 4.2 and 4.3 (`slope_lemma`, `lemma_type_signs`), Section 4's standing normalization setup (`3 ≤ N`, points in $[1, 19/10] \times [0, 1]$, and $3$-general position in Lemma 4.3) is carried explicitly as theorem hypotheses.
