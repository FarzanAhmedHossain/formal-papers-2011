# Formalization of `arXiv:1111.3356`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ion Marian Olaru (Ion Olaru), *A note about the relation between fixed
point theory on cone metric spaces and fixed point theory on metric spaces* (`arXiv:1111.3356`,
submitted 2011-11-14).

## Overview and Verification Scope

Every compiled definition, lemma, theorem, corollary, example, and remark in
`main.tex` is formalized inside `namespace Papers.arxiv_1111_3356`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All topological vector space results are proved in arbitrary real topological vector spaces
(`[AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]`),
which strictly includes all locally convex Hausdorff spaces considered in the paper. Canonical
carriers from `Mathlib` and `PaperLib` are used throughout (`ProperCone ℝ Y`,
`ProperCone.IsSalient`, `ProperCone.gerstewitz`, `ConeMetric.IsCone`, `ConeMetric.IsConeMetric`,
`ConeMetric.ConvergesTo`, `ConeMetric.IsCauchySeq`, `ConeMetric.IsComplete`,
`IsComparisonFunction`, `Metric.IsBoydWongGauge`, and `Metric.IsBoydWongGauge.existsUnique_fixedPoint`).

Two minor local discrepancies in Example 1(ii) and the $\lambda = 0$ boundary of Remark 2.1 are
documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_1111_3356.lean` — Umbrella export module (`Papers.arxiv_1111_3356`).
- `Papers/arxiv_1111_3356/Preliminaries.lean` — Section 1:
  - Definition 1.1 (`IsTVSCone`) and exact bridges to `ProperCone ℝ E`
    (`isTVSCone_iff_exists_properCone`) and `ConeMetric.IsCone` (`isTVSCone_iff_isCone`).
  - Interior cone algebra and mixed transitivity (`coneLl_of_coneLl_of_coneLe`,
    `coneLl_of_coneLe_of_coneLl`, `coneLl_trans`).
  - Lemma 1.1 (`lemma1_1` and individual sublevel, strict-sublevel, positive homogeneity,
    continuity, monotonicity, and subadditivity theorems for `ProperCone.gerstewitz` in arbitrary
    real TVSs).
  - Theorem 1.1 (`scalarizedDist`, `scalarizedMetric`, plus exact equivalences for convergence,
    Cauchyness, and completeness: `convergesTo_iff_tendsto_scalarizedMetric`,
    `isCauchySeq_iff_cauchySeq_scalarizedMetric`, `isComplete_iff_completeSpace_scalarizedMetric`).
- `Papers/arxiv_1111_3356/Comparison.lean` — Section 2 definitions, examples, and auxiliary lemmas:
  - Definition 2.1 (`IsVectorialComparison`).
  - Example 1(i) (`example1_i`, `example1_i_banach`) and $\lambda = 0$ boundary
    (`not_isVectorialComparison_zero`).
  - Example 1(ii) (`nonnegQuadrant`, `nonnegQuadrantCone`, counterexamples
    `example1_ii_counterexample` and `example1_ii_counterexample_single_zero`, and adjusted formulation
    `example1_ii_iff` / `example1_ii_repaired`).
  - Definition 2.2 (canonical `IsComparisonFunction`) and Lemma 2.1 (`lemma2_1`,
    `isComparisonFunction_of_rightUSC_lt`).
  - Lemma 2.2 (`rayMap`, `rayMap_zero`, `rayMap_mono`, `coneLe_rayMap_gerstewitz`,
    `gerstewitz_rayMap_le`, `gerstewitz_rayMap_eq`, `gerstewitz_strictMono_coneLl`, `lemma2_2`).
- `Papers/arxiv_1111_3356/MainResults.lean` — Section 2 main results:
  - Theorem 2.1 (`scalarizedComparison`, `isComparisonFunction_scalarizedComparison`,
    `scalarizedDist_le_scalarizedComparison`, `theorem2_1`).
  - Corollary 2.1 (`isBoydWongGauge_scalarizedComparison`, `corollary2_1`,
    `corollary2_1_tendsto_iterate`).
  - Remark 2.1 (`remark2_1_du_contraction`, `remark2_1_du_fixedPoint`) and Remark 2.2
    (`remark2_2_huang_zhang`).
  - Remark 2.3 (`ConditionC`, `ConditionC1`, `remark2_3`, `remark2_3_exists`).
  - Joint 2-dimensional nonlinear non-vacuity witness (`quadrantConeMetric`,
    `isConeMetric_quadrantConeMetric`, `isComplete_quadrantConeMetric`,
    `mainResults_nonvacuity_witness`).

## Formalization Notes

The following two minor mathematical discrepancies were identified in Ion Marian Olaru, *A note
about the relation between fixed point theory on cone metric spaces and fixed point theory on
metric spaces* (`arXiv:1111.3356`, `main.tex`). Both are local and
fully repaired without affecting the main theorems (`Theorem 2.1`, `Corollary 2.1`, or
`Remarks 2.1–2.3`).

### 1. Example 1(ii) (`main.tex:170-180`, `arXiv:1111.3356`)

- **Compiled claim**: On $E = \mathbb{R}^2$ with $K = \{(x, y) \mid x, y \ge 0\}$, if
  $\varphi_1, \varphi_2 : [0, \infty) \to [0, \infty)$ satisfy (a) monotonicity, (b)
  $\varphi_i(t) < t$ for all $t > 0$, and (c) right continuity, then
  $\varphi(x, y) = (\varphi_1(x), \varphi_2(y))$ is a vectorial comparison function in the sense of
  Definition 2.1 (`main.tex:148-163`).
- **Note**: Definition 2.1(ii) (`main.tex:156-157`) requires
  $0 <_K \varphi(k) <_K k$ for all $k \in K \setminus \{0\}$. Conditions (a)–(c) do not rule out
  $\varphi_1(t) = 0$ or $\varphi_2(t) = 0$ for some $t > 0$, in which case $\varphi(t, 0) = (0, 0)$
  or $\varphi(0, t) = (0, 0)$ violates $0 <_K \varphi(k)$.
- **Formal counterexamples**:
  - `Papers.arxiv_1111_3356.example1_ii_counterexample` (`Comparison.lean`):
    $\varphi_1 = \varphi_2 = 0$ satisfy (a)–(c) yet $\varphi$ is not a vectorial comparison
    function for any $e \in \mathbb{R}^2$.
  - `Papers.arxiv_1111_3356.example1_ii_counterexample_single_zero` (`Comparison.lean`):
    $\varphi_1 = 0$ and $\varphi_2(t) = t / 2$ satisfy (a)–(c) yet fail Definition 2.1(ii) at the
    boundary vector $k = (1, 0) \in K \setminus \{0\}$.
- **Formalization**: `Papers.arxiv_1111_3356.example1_ii_iff` and
  `Papers.arxiv_1111_3356.example1_ii_repaired` prove that under (a)–(c) and
  $e \in \operatorname{int} K$, $\varphi(x, y) = (\varphi_1(x), \varphi_2(y))$ is a vectorial
  comparison function if and only if $\varphi_1(t) > 0$ and $\varphi_2(t) > 0$ for every $t > 0$.

### 2. Boundary Case $\lambda = 0$ in Remark 2.1 (`main.tex:299-300`, `arXiv:1111.3356`)

- **Compiled claim**: Remark 2.1 states that for $\varphi(k) = \lambda \cdot k$ with
  $\lambda \in [0, 1)$, Corollary 2.1 yields the linear contraction results of W.-S. Du (2010)
  (and Remark 2.2 similarly states $\lambda \in [0, 1)$ for L.-G. Huang and X. Zhang, 2007).
- **Note**: Because Definition 2.1(ii) requires $0 <_K \varphi(k)$ on $K \setminus \{0\}$
  and every cone satisfies $K \neq \{0\}$, the zero map $\varphi(k) = 0 \cdot k = 0$ ($\lambda = 0$)
  is not a vectorial comparison function (note that Example 1(i) at `main.tex:167` correctly
  restricts to $\lambda \in (0, 1)$).
- **Formal counterexample**: `Papers.arxiv_1111_3356.not_isVectorialComparison_zero`
  (`Comparison.lean`) proves that `fun _ ↦ 0` never satisfies `IsVectorialComparison` on any TVS
  cone `K`.
- **Formalization**: The conclusions of W.-S. Du (2010) and Huang–Zhang (2007) hold for all
  $\lambda \in [0, 1)$ (`Papers.arxiv_1111_3356.remark2_1_du_contraction`,
  `Papers.arxiv_1111_3356.remark2_1_du_fixedPoint`, and
  `Papers.arxiv_1111_3356.remark2_2_huang_zhang`), applying Corollary 2.1 directly for
  $\lambda \in (0, 1)$ and majorizing $0 \cdot p(x, y) \le_K \frac{1}{2} p(x, y)$ when
  $\lambda = 0$.

## Source & Attribution

- **Title**: *A note about the relation between fixed point theory on cone metric spaces and fixed point theory on metric spaces*
- **Author(s)**: Ion Olaru (Ion Marian Olaru)
- **Copyright**: Copyright © 2011 Ion Olaru (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1111.3356 (`arXiv:1111.3356v1`); arXiv math.FA (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
