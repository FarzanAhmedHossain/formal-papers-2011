# A Law of Large Numbers for Weighted Plurality (`arXiv:1106.5423v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joe Neeman, *A law of large numbers for weighted plurality*
(`arXiv:1106.5423v2`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope

Every compiled definition, example, proposition, and theorem in
`plurality.tex` is formalized in `namespace Papers.arxiv_1106_5423`
and re-exported by `Papers/arxiv_1106_5423.lean`:

- **Definitions & Example 2.2 (`Papers/arxiv_1106_5423/Defs.lean`)**:
  - **Definition 2.1 (`plurality.tex:63-68`, neutrality)**: `IsNeutral`, `isNeutral_fin_two_iff`.
  - **Example 2.2 (`plurality.tex:74-94`)**: `simpleMajority`, `isNeutral_simpleMajority`, `evenMajorityFirst`, `isNeutral_evenMajorityFirst`, `evenMajorityFixed`, `not_isNeutral_evenMajorityFixed`, `unweightedPlurality`, `isNeutral_unweightedPlurality`, `isWeightedPluralityWith_unweightedPlurality`, `isMaxCount_of_isWeightedPluralityWith_const`, `unweightedPlurality_isMaxCount`, `firstCoord_neutral_not_maxCount`.
  - **Definition 2.3 (`plurality.tex:101-111`, weighted plurality)**: `voteWeight`, `IsWeightedPluralityWith`, `IsWeightedPlurality`, `isNeutral_of_no_ties`, `pluralityTieBreak`, `pluralityTieBreak_isWeightedPluralityWith`.
  - **Definition 2.4 (`plurality.tex:132-140`, voter effect)**: `voterEffectTerm`, `voterEffect`, `voterAbsEffect`, `voterPosEffect`, `voterEffect_fin_two_eq`.
- **Covariance Bounds & Theorem 2.6(a) (`Papers/arxiv_1106_5423/CovarianceBound.lean`)**:
  - **Section 2.2 covariance bounds (`plurality.tex:150-160`)**: `covariance_indicatorOutcome_indicatorVote_eq`, `four_mul_sum_cov_le_voterPosEffect`, `four_mul_sum_cov_le_voterAbsEffect`, `four_mul_sum_cov_fin_two_le`, `plurality_covariance_lower_bound`.
  - **Theorem 2.6(a) (`plurality.tex:196-205`)**: `weightedPlurality_lln_posEffect`, `weightedPlurality_lln_posEffect_exists`, `weightedPlurality_lln_absEffect`, `weightedPlurality_lln_absEffect_exists`, `weightedPlurality_lln_of_nonneg_effectTerm`, `weightedPlurality_lln_of_nonneg_cov`, `weightedPlurality_lln_fin_two`, `weightedPlurality_lln_fin_two_exists`, `weightedPlurality_lln_single_preferred`.
- **Linear Programming Duality & Theorem 2.6(b) (`Papers/arxiv_1106_5423/LinearProgram.lean`)**:
  - **Proposition 2.7 (`plurality.tex:306-313`)**: `voteWeight_le_of_isNeutral`, `isWeightedPluralityWith_iff_of_isNeutral`, `isWeightedPlurality_iff_of_isNeutral`.
  - **Standard-form primal and exact dual LPs**: `lpMatrix`, `lpRhs`, `lpCost`, `isPrimalFeasible_lp_iff`, `isDualFeasible_lp_iff`.
  - **Proposition 2.8 (`plurality.tex:332-335`)**: `isWeightedPlurality_of_primalLPVars_nonneg`, `isWeightedPlurality_of_primalLP_nonneg`.
  - **Proposition 2.9 (`plurality.tex:361-366`)**: `exists_dist_of_dualLP_neg`, `exists_dist_of_isDualFeasible_pos`.
  - **Theorem 2.6(b) (`plurality.tex:206-219, 386-389`)**: `lp_strong_duality`, `exists_dist_of_isNeutral_not_isWeightedPlurality`, `raw_dualLP_unbounded_below_example`, `raw_dualLP_neg_sign_formula_nonpos`.
- **Example 2.5 (`Papers/arxiv_1106_5423/Examples.lean`)**: `voterEffect_eq_zero_of_prodPMF_indep_all`, `voterEffect_unanimous_eq_card`, `unweightedPlurality_uniform_voterAbsEffect_le`, `unweightedPlurality_uniform_voterEffect_le`, `unweightedPlurality_biased_cond_prob_ge`, `unweightedPlurality_biased_voterAbsEffect_le` (independent irrelevant coordinates, unanimous distributions, `O(1 / √n)` uniform bound, and `O(exp (-δ^2 n / 4))` biased Hoeffding bound).
- **Formalization Notes Counterexamples (`Papers/arxiv_1106_5423/Counterexamples.lean`)**: `counterexample_cov_ineq_general`, `counterexample_thm1a_and_wp_cov`, `disproof_thm1a_literal`, `counterexample_unanimous_effect`, `counterexample_thm1b_non_neutral`, `counterexample_prop_fair_missing_weight_conds`.

Several statements in the source preprint require minor repairs (most notably replacing the signed
voter effect by `voterPosEffect`/`voterAbsEffect` in Theorem 2.6(a) for $k \ge 3$, restoring
neutrality in Theorem 2.6(b) and weight constraints in Proposition 2.7, and keeping $\sum q_x = -1$
in the dual linear program). See `## Formalization Notes` for full details, concrete
counterexamples, and exact repairs.

## Formalization Notes

This file records verified mathematical discrepancies found while formalizing Joe Neeman,
*A law of large numbers for weighted plurality* (`arXiv:1106.5423v2`, compiled source
`plurality.tex`), together with the concrete counterexamples
and amended formulations proved in Lean 4 under standard Lean axioms.

### 1. Signed covariance inequality (`plurality.tex:155, 159, 274`)

In Section 2.2 (`plurality.tex:152-160`), the identity
$$P(f(X) = j \mid X_i = j) - P(f(X) = j \mid X_i \neq j) = \frac{\operatorname{Cov}(\mathbf{1}_{f=j}, \mathbf{1}_{X_i=j})}{P(X_i = j) P(X_i \neq j)}$$
is followed by the inequality $\ge 4 \operatorname{Cov}(\mathbf{1}_{f=j}, \mathbf{1}_{X_i=j})$
and its sum $e_i(f, P) \ge 4 \sum_j \operatorname{Cov}(\mathbf{1}_{f=j}, \mathbf{1}_{X_i=j})$.
Because $0 < P(X_i = j) P(X_i \neq j) \le 1/4$, dividing by $P(X_i = j) P(X_i \neq j)$
reverses the inequality whenever $\operatorname{Cov}(\mathbf{1}_{f=j}, \mathbf{1}_{X_i=j}) < 0$.
Even for a neutral weighted plurality rule on $k = 4$ alternatives and $n = 5$ voters with
strictly positive marginals $0 < P(X_i = j) < 1$, negative terms with small
$P(X_i = j) P(X_i \neq j)$ can outweigh positive terms, making
$e_i(f, P) < 0 < 4 \sum_j \operatorname{Cov}(\mathbf{1}_{f=j}, \mathbf{1}_{X_i=j})$ for every voter $i$.

- **Counterexamples**:
  - `Papers.arxiv_1106_5423.counterexample_cov_ineq_general` (single-term and summed reversal on `Fin 1 → Fin 2`).
  - `Papers.arxiv_1106_5423.counterexample_thm1a_and_wp_cov` (5-voter, 4-alternative weighted plurality witness where every voter has $e_i(f, P) < 0 < 4 \sum_j \operatorname{Cov}$).
- **Repairs**:
  - `Papers.arxiv_1106_5423.four_mul_sum_cov_le_voterPosEffect` (replacing $e_i$ by $\sum_j \max(e_{i,j}, 0)$).
  - `Papers.arxiv_1106_5423.four_mul_sum_cov_le_voterAbsEffect` (replacing $e_i$ by $\sum_j |e_{i,j}|$).
  - `Papers.arxiv_1106_5423.four_mul_sum_cov_le_voterEffect_of_nonneg` and
    `Papers.arxiv_1106_5423.four_mul_sum_cov_le_voterEffect_of_nonneg_cov` (signed $e_i$ under nonnegative terms / covariances).
  - `Papers.arxiv_1106_5423.four_mul_sum_cov_fin_two_le` (unconditional for $k = 2$, where both terms share the same sign).

### 2. Theorem 2.6(a) with signed voter effect (`plurality.tex:196-205, 282`)

As a consequence of Item 1, the literal statement of Theorem 2.6(a)
(`plurality.tex:196-205`) using the signed voter effect $e_i(f, P) \le \tau$ does not hold
for $k \ge 4$: on `Fin 5 → Fin 4` with weights $w = (31, 25, 20, 14, 10)/100$ and the
20-point distribution `thm1aCounterexamplePMF` (which has $0 < P(X_i = j) < 1$ for all $i, j$),
the neutral weighted plurality rule `pluralityTieBreak thm1aCounterexampleWeights` satisfies
$\sum_i w_i P(X_i = 0) \ge \sum_i w_i P(X_i = b) + 549/10000$ for all $b \neq 0$ and
$e_i(f, P) < 0 < \tau$ for every voter $i$ and every $\tau > 0$, yet $P(f(X) = 0) = 49/100 < 1/2$.
(Note also the minor typographical slip $A \subset [n]$ at `plurality.tex:201` for a nonempty
subset $A \subseteq [k]$ of alternatives.)

- **Counterexample and refutation**:
  - `Papers.arxiv_1106_5423.counterexample_thm1a_and_wp_cov`
  - `Papers.arxiv_1106_5423.disproof_thm1a_literal`
- **Repairs**:
  - `Papers.arxiv_1106_5423.weightedPlurality_lln_posEffect` and
    `Papers.arxiv_1106_5423.weightedPlurality_lln_posEffect_exists` (using `voterPosEffect`).
  - `Papers.arxiv_1106_5423.weightedPlurality_lln_absEffect` and
    `Papers.arxiv_1106_5423.weightedPlurality_lln_absEffect_exists` (using `voterAbsEffect`).
  - `Papers.arxiv_1106_5423.weightedPlurality_lln_of_nonneg_effectTerm`,
    `Papers.arxiv_1106_5423.weightedPlurality_lln_of_nonneg_cov`,
    `Papers.arxiv_1106_5423.weightedPlurality_lln_fin_two`,
    `Papers.arxiv_1106_5423.weightedPlurality_lln_fin_two_exists`, and
    `Papers.arxiv_1106_5423.weightedPlurality_lln_single_preferred`.

### 3. Example 2.5 unanimous voter effect (`plurality.tex:172`)

In Example 2.5 (`plurality.tex:168-172`), for a unanimous distribution $X_1 = \dots = X_n$ a.s.
and a plurality rule $f$, each summand satisfies
$P(f(X) = j \mid X_i = j) - P(f(X) = j \mid X_i \neq j) = 1 - 0 = 1$, so summing over
$j \in [k]$ yields $e_i(f, P) = k$ rather than $e_i(f, P) = 1$ whenever $k \ge 2$ and the
common marginal has full support.

- **Counterexample**: `Papers.arxiv_1106_5423.counterexample_unanimous_effect` ($k = 2$, $e_0 = 2 \neq 1$).
- **Formalization**: `Papers.arxiv_1106_5423.voterEffect_unanimous_eq_card` ($e_i = k$).

### 4. Neutrality hypothesis in Theorem 2.6(b) (`plurality.tex:207`)

While Section 2 restricts attention in prose to neutral ("reasonable") voting rules, the
statement of Theorem 2.6(b) (`plurality.tex:206-211`) omits the neutrality
hypothesis. Without neutrality, the conclusion fails even for surjective non-weighted-plurality
rules on `Fin 3 → Fin 2`.

- **Counterexample**: `Papers.arxiv_1106_5423.counterexample_thm1b_non_neutral`.
- **Formalization**: `Papers.arxiv_1106_5423.exists_dist_of_isNeutral_not_isWeightedPlurality`
  (assuming `IsNeutral f` and distinct alternatives `a ≠ b`).

### 5. Weight constraints in Proposition 2.7 (`plurality.tex:308-312`)

Proposition 2.7 asks only for weights $w_1, \dots, w_n \in \mathbb{R}$,
omitting the nonnegativity ($w_i \ge 0$) and normalization ($\sum_i w_i = 1$) conditions of
Definition 2.3. Without these conditions, the neutral non-plurality rule
$f(x) = 1 - \mathrm{simpleMajority}(x)$ on `Fin 3 → Fin 2` admits the nonzero weight vector
$w = (-1, -1, -1)$ satisfying the stated inequality.

- **Counterexample**: `Papers.arxiv_1106_5423.counterexample_prop_fair_missing_weight_conds`.
- **Repairs**: `Papers.arxiv_1106_5423.isWeightedPluralityWith_iff_of_isNeutral`,
  `Papers.arxiv_1106_5423.isWeightedPlurality_iff_of_isNeutral`.

### 6. Dual linear program constraint and Proposition 2.9 normalization sign (`plurality.tex:353, 369, 386-388`)

In the dual linear program (`plurality.tex:351-359`), the variable $t_- \ge 0$ of the primal
program (`plurality.tex:321-330`) contributes the complementary constraint
$\sum_{x: f(x)=1} q_x \ge -1$, giving $\sum_{x: f(x)=1} q_x = -1$. The printed dual omits
this lower bound and keeps only $\sum_{x: f(x)=1} q_x \le -1$, which makes the dual program
unbounded below on neutral non-weighted-plurality rules (contradicting the boundedness claim
at `plurality.tex:386-388`). In addition, the proof of Proposition 2.9 (`plurality.tex:369`)
defines $p_x = -q_x / \sum_y q_y$, which is nonpositive for $q_y \le 0$ and $\sum_y q_y \le -1$;
the intended probability weights are $p_x = q_x / \sum_y q_y \ge 0$.

- **Counterexamples**:
  - `Papers.arxiv_1106_5423.raw_dualLP_unbounded_below_example`
  - `Papers.arxiv_1106_5423.raw_dualLP_neg_sign_formula_nonpos`
- **Repairs**:
  - `Papers.arxiv_1106_5423.IsDualLPVarsFeasible`, `Papers.arxiv_1106_5423.isDualFeasible_lp_iff`,
    `Papers.arxiv_1106_5423.exists_dist_of_dualLP_neg`, and
    `Papers.arxiv_1106_5423.lp_strong_duality`.

## Source & Attribution

- **Title**: *A law of large numbers for weighted plurality*
- **Author(s)**: Joe Neeman
- **Copyright**: Copyright © 2011 Joe Neeman (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1106.5423 (`arXiv:1106.5423v2`); arXiv math.PR (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
