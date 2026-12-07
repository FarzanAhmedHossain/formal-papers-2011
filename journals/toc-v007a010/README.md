# The Influence Lower Bound Via Query Elimination

> This formalization is of the published version of the paper (DOI `10.4086/toc.2011.v007a010`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rahul Jain and Shengyu Zhang,
*The Influence Lower Bound Via Query Elimination*, *Theory of Computing* 7(10), 2011
(`toc-v007a010`, DOI: https://doi.org/10.4086/toc.2011.v007a010).

## Source & Attribution

- **Title**: *The Influence Lower Bound Via Query Elimination*
- **Author(s)**: Rahul Jain and Shengyu Zhang
- **Copyright**: Copyright © Rahul Jain and Shengyu Zhang (retained under CC BY 3.0).
- **Source**: `toc-v007a010`; DOI: https://doi.org/10.4086/toc.2011.v007a010; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes the main results of Jain and Zhang (2011) completely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `Cslib`, and
`CslibFrontier` (`Cslib.DecisionTree`, `Cslib.RandomizedDecisionTree`,
`Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.sum_pi_mul_update`,
`Cslib.BitString.influence`, and `Cslib.BitString.tribes`).

All results are proved for arbitrary finite coordinate sets, arbitrary finite coordinate alphabets,
and arbitrary independent (not necessarily identically distributed) product distributions
(Remark 1.5(1)), together with explicit specializations to i.i.d. product distributions
$\mu^{\otimes n}$ on $X^n$.

## Module Structure

- `Papers/toc-v007a010.lean`: umbrella module re-exporting the full formalization.
- `Papers/toc-v007a010/Defs.lean`: multi-alphabet deterministic and randomized query trees
  (`QueryTree`, `RandomizedQueryTree`), bridges to `Cslib.DecisionTree` and
  `Cslib.RandomizedDecisionTree`, query probabilities $\delta_i(\mathcal{P})$, distributional error
  $\varepsilon(\mathcal{P})$, expected queries, distributional expected query complexity
  $\mathrm{D}_\varepsilon^\lambda(f)$, Definition 1.1 (`influence`, `maxInfluence`), metric
  influence (Remark 1.5(2)), and the Section 2 query-elimination operator `eliminateFirstQuery`.
- `Papers/toc-v007a010/QueryElimination.lean`: Section 2 query elimination (Equation (3)),
  Theorem 1.3 (Equations (1)–(2)), Remark 1.5(1)–(2) (independent non-identical coordinate
  distributions and general pseudometric spaces), and the Boolean variance bound
  $1 - f_{\max} \ge \mathrm{Var}[f]/4$.
- `Papers/toc-v007a010/OSSS.lean`: full OSSS covariance and variance inequality with the exact
  $\mathrm{Var}[f]/2$ constant (Theorem 1.2), the O'Donnell–Servedio monotone lower bound,
  critical-threshold existence, and the $\Omega(n^{2/3})$ lower bound for transitive monotone
  Boolean functions.
- `Papers/toc-v007a010/Smoothing.lean`: Corollary 1.4 (smoothed influence lower bound), the
  Section 1 perturbed-Tribes separation showing an explicit constant vs. $n / (24 \log n)$ gap,
  and joint-hypothesis non-vacuity witnesses.

## Formalized Results

All declarations live in `namespace Papers.toc_v007a010`.

| Paper item | Lean declaration(s) |
| :--- | :--- |
| Section 1: Randomized query complexity $\mathrm{D}_\varepsilon^\lambda(f)$ | `QueryTree`, `RandomizedQueryTree`, `distExpectedQueryComplexity` |
| Definition 1.1: Coordinate and maximum influence | `influence`, `maxInfluence`, `influence_eq_toOuterMeasure`, `influence_uniformBool_eq_half_cslib` |
| Theorem 1.2 (OSSS 2005): Zero-error influence lower bound | `abs_distCov_signVal_le_two_mul_sum_influence`, `theorem_1_2_weighted`, `theorem_1_2_query_complexity`, `theorem_1_2_query_complexity_iid` |
| Section 1: O'Donnell–Servedio monotone bound & transitive $\Omega(n^{2/3})$ bound | `odonnell_servedio_monotone_bound_inv`, `odonnell_servedio_monotone_bound`, `exists_critical_threshold_of_monotone`, `transitive_monotone_query_complexity_ge` |
| Section 2, Equation (3): One-step query elimination error bound | `eliminateFirstQuery`, `distError_eliminateFirstQuery_le`, `distributionalError_eliminateFirstQuery_le` |
| Theorem 1.3, Equation (1): Two-sided error weighted influence bound | `theorem_1_3_weighted`, `theorem_1_3_weighted_iid` |
| Theorem 1.3, Equation (2): Two-sided error query complexity bound | `theorem_1_3_query_complexity_mul`, `theorem_1_3_query_complexity`, `theorem_1_3_query_complexity_iid` |
| Section 1 remark: $1 - f_{\max} \ge \mathrm{Var}[f]/4$ | `variance_div_four_le_one_sub_fMax`, `theorem_1_2_up_to_factor_two_of_theorem_1_3` |
| Corollary 1.4: Smoothed influence lower bound | `distExpectedQueryComplexity_le_of_probNe_le`, `corollary_1_4_mul`, `corollary_1_4`, `corollary_1_4_iid` |
| Section 1 example: Perturbed Tribes separation | `perturbedTribes`, `half_mul_eventDensity_le_influence_zero_perturbedTribes`, `direct_eq2_bound_perturbedTribes_le`, `tribes_smoothing_lower_bound`, `explicit_tribes_separation` |
| Remark 1.5(1): Independent non-identical coordinate distributions | `theorem_1_3_weighted`, `theorem_1_3_query_complexity`, `corollary_1_4` (proved for arbitrary `p : ∀ i, PMF (α i)`) |
| Remark 1.5(2): General metric spaces | `metricInfluence`, `remark_1_5_metric_weighted`, `remark_1_5_metric_pair_dist` |
| Joint-hypothesis non-vacuity witnesses | `majority3_osss_witness`, `majority3_transitive_monotone_witness`, `nonboolean_metric_witness`, `explicit_tribes_separation` |
