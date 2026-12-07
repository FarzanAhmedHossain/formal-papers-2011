# A New Formula for the Natural Logarithm of a Natural Number (`arXiv:1107.4731v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all sections of Shahar Nevo's preprint *"A New Formula for the Natural
Logarithm of a Natural Number"* (`arXiv:1107.4731v1`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Shahar Nevo,
*"A New Formula for the Natural Logarithm of a Natural Number"* (`arXiv:1107.4731v1`).

### 1. Typographical Sign Slip in Section 2, Line 194 (`S_T` Notation for `Ln T`)

- **Source location**: `main.tex`, Section 2, line 194
  (`arXiv:1107.4731v1`, immediately after equation `(5)`).
- **Source text**: Having established equation `(3)`,
  $$\mathrm{Ln}\,T = \sum_{k=0}^{\infty}\left(\frac{1}{kT+1} + \frac{1}{kT+2} + \dots + \frac{1}{kT+(T-1)} - \frac{T-1}{kT+T}\right),$$
  and defined
  $$S_T(a_1,\dots,a_T) := \sum_{k=0}^{\infty}\left(\frac{a_1}{kT+1} + \frac{a_2}{kT+2} + \dots + \frac{a_T}{(k+1)T}\right)$$
  in `(5)` together with the convergence criterion $a_1 + a_2 + \dots + a_T = 0$ (lines 190–192),
  line 194 writes:
  > *"By (3) and the notation (5), $\mathrm{Ln}\,T = S_T(1, 1, \dots, 1, T - 1)$."*
- **Mathematical note**: Because definition `(5)` places plus signs on all coordinates $a_1, \dots, a_T$,
  matching the term $-\frac{T-1}{kT+T}$ of `(3)` requires the final entry to be $-(T - 1) = 1 - T$
  rather than $+(T - 1)$ (consistent with line 213 of the same section, which writes
  $\mathrm{Ln}(4) = S_4(1, 1, 1, -3)$). Under Section 2's standing hypothesis $T \ge 2$ (line 159),
  the literal tuple $(1, 1, \dots, 1, T - 1)$ has coordinate sum $(T - 1) + (T - 1) = 2(T - 1) > 0$,
  so every block term is bounded below by $\frac{1}{k+1}$ and the partial sums diverge to $+\infty$
  rather than converging to $\mathrm{Ln}\,T$.
- **Lean verification and amended statement** (`Papers/arxiv_1107_4731/SeriesSpace.lean`):
  - Divergence of the unedited tuple `Papers.arxiv_1107_4731.uneditedLogBlockVec ℝ T` for all $T \ge 2$:
    `Papers.arxiv_1107_4731.not_summable_uneditedLogBlockVec`,
    `Papers.arxiv_1107_4731.not_exists_tendsto_sum_uneditedLogBlockVec`,
    `Papers.arxiv_1107_4731.tendsto_sum_uneditedLogBlockVec_atTop`, and
    `Papers.arxiv_1107_4731.not_tendsto_sum_uneditedLogBlockVec_log`.
  - Amended identity with `Papers.arxiv_1107_4731.logBlockVec ℝ T = (1, …, 1, 1 - T)` for all $T \ge 1$:
    `Papers.arxiv_1107_4731.log_nat_eq_harmonicBlockSeries`.

## Source & Attribution

- **Title**: *A New Formula for the Natural Logarithm of a Natural Number*
- **Author**: Shahar Nevo (Department of Mathematics, Bar-Ilan University)
- **Copyright**: Copyright © 2011 Shahar Nevo, retained under the license below.
- **Source**: https://arxiv.org/abs/1107.4731 (`arXiv:1107.4731v1`, submitted 24 July 2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided under CC BY 3.0 without warranties of
  any kind; see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_1107_4731.lean` and
  `Papers/arxiv_1107_4731/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:1107.4731v1`, translating the paper's definitions,
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Scope

Every mathematical definition, series identity, linear-algebraic dimension bound, and integral
evaluation in Sections 1–3 of `arXiv:1107.4731v1` is formalized unconditionally in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems, open
conjectures, or unformalized sections are assumed or omitted.

One typographical sign slip in Section 2, line 194 (`S_T(1, …, 1, T - 1)` in place of
`S_T(1, …, 1, 1 - T)`) is documented with a compiling divergence proof and amended statement in
`## Formalization Notes`.

## Section-to-Module Mapping

All paper-facing declarations live in `namespace Papers.arxiv_1107_4731`.

| Paper Section (`arXiv:1107.4731v1`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| **Section 1** — Introduction (Eq. `(1)`, Mean Value Theorem bounds) | `Papers/arxiv_1107_4731/EulerMascheroni.lean` | `Papers.arxiv_1107_4731.harmonicLogDiff`, `Papers.arxiv_1107_4731.tendsto_harmonicLogDiff`, Lagrange MVT representation `Papers.arxiv_1107_4731.exists_theta_harmonicLogDiff_succ_sub`, strict bounds `-1 / (n (n + 1)) < A_{n+1} - A_n < 0`, and `Papers.arxiv_1107_4731.hasSum_harmonicLogDiff_succ_sub` (`∑ (A_{n+1} - A_n) = γ`). |
| **Section 2** — Block-harmonic formulas `(2)`–`(4)`, rearrangement, rational series | `Papers/arxiv_1107_4731/EulerMascheroni.lean` | `Papers.arxiv_1107_4731.harmonicLogDiff_mul_eq`, `Papers.arxiv_1107_4731.tendsto_harmonicLogDiff_mul`, `Papers.arxiv_1107_4731.hasSum_log_nat`, `Papers.arxiv_1107_4731.hasSum_log_nat_blocks` (for `1 ≤ T`), alternating harmonic series `Papers.arxiv_1107_4731.tendsto_sum_alternating_harmonic_log_two`, explicit rearrangement bijection `Papers.arxiv_1107_4731.blockRearrangementEquiv` with `Papers.arxiv_1107_4731.tendsto_sum_pairedHarmonicTerm_rearranged`, and `Papers.arxiv_1107_4731.hasSum_log_pos_rat`. |
| **Section 2** — Parameterized series `(5)`, subspaces `Σ(T)`, spanning set, `dim Σ(T) ≤ T - 1` | `Papers/arxiv_1107_4731/BlockSeries.lean` | `Papers.arxiv_1107_4731.harmonicBlockTerm`, `Papers.arxiv_1107_4731.harmonicBlockSeries`, convergence criteria `Papers.arxiv_1107_4731.summable_harmonicBlockTerm_iff` and `Papers.arxiv_1107_4731.exists_tendsto_sum_harmonicBlockTerm_iff`, subspaces `Papers.arxiv_1107_4731.harmonicSeriesSubspace` over `ℚ` and algebraic number fields (`Papers.arxiv_1107_4731.realAlgebraicIntermediateField`, `Papers.arxiv_1107_4731.complexAlgebraicIntermediateField`), `Papers.arxiv_1107_4731.span_adjacentDiffSeries_eq`, and `Papers.arxiv_1107_4731.finrank_harmonicSeriesSubspace_le`. |
| **Section 2** — Composite dimension drop, `log Q ∈ Σ(P_1 ⋯ P_k)`, `T = 4` zero series | `Papers/arxiv_1107_4731/SeriesSpace.lean` | `Papers.arxiv_1107_4731.log_nat_eq_harmonicBlockSeries`, composite dimension inequality `Papers.arxiv_1107_4731.finrank_harmonicSeriesSubspace_lt_of_not_prime` (specialized to `ℚ` and real/complex algebraic fields), prime-radical membership `Papers.arxiv_1107_4731.log_pos_rat_mem_harmonicSeriesSubspace`, and `Papers.arxiv_1107_4731.hasSum_zero_series_four` (`S_4(1, -3, 1, 1) = 0`). |
| **Section 3** — Integral derivation (Eqs. `(6)`–`(8)`) and `π` series | `Papers/arxiv_1107_4731/IntegralApproach.lean` | `Papers.arxiv_1107_4731.tendsto_weighted_integral_log_nat`, `Papers.arxiv_1107_4731.intervalIntegrable_pow_sub_div_pow_sub_one`, uniform power-series continuity `Papers.arxiv_1107_4731.continuousOn_tsum_pow_div_sub`, `Papers.arxiv_1107_4731.integral_pow_sub_div_pow_sub_one_eq_tsum`, `Papers.arxiv_1107_4731.log_nat_eq_tsum_via_integral`, `Papers.arxiv_1107_4731.hasDerivAt_two_div_sqrt_three_mul_arctan`, and `Papers.arxiv_1107_4731.pi_eq_three_mul_sqrt_three_mul_harmonicBlockSeries` (`π = 3 √3 · S_3(1, -1, 0)`). |
| **Umbrella** | `Papers/arxiv_1107_4731.lean` | Publicly exports all four modules above. |
