# Formalization of *On partitions avoiding right crossings* (`arXiv:1110.0904v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All compiled theorems, propositions, definitions, and worked examples in `main.tex` (`arXiv:1110.0904v1`) are formalized without mathematical discrepancies; the routine formalization conventions (nonempty index positivity $n \ge 1$ for $P(n + k - 1, k)$, and indexing $1 \le i \le n - 1$ for the prefix-comparison condition on $\mathcal{S}(n, k)$) match standard mathematical usage in the paper.

## Source & Attribution

- **Title**: *On partitions avoiding right crossings*
- **Author(s)**: Sherry H. F. Yan, Yuexiao Xu
- **Copyright**: Copyright © 2011 Sherry H. F. Yan, Yuexiao Xu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1110.0904 (`arXiv:1110.0904v1`, version `arXiv:1110.0904v1`); arXiv math.CO (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, structural lemmas, bijections, worked examples (Figures 1–3), and generating function theorems in the compiled source `main.tex` (`arXiv:1110.0904v1`), formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Set partitions of $[n] = \{1, \ldots, n\}$ are represented via `Finpartition (Finset.univ : Finset (Fin n))` using 0-based `Fin n` coordinates, preserving order, differences, and counts. Bivariate generating functions are formalized over `MvPowerSeries (Fin 2) ℤ` with `MvPowerSeries.X 0` for $x$ and `MvPowerSeries.X 1` for $y$. In the sequence class $\mathcal{S}(n, k)$, the decreasing condition when $0 \le x_i < \max(x_0, \ldots, x_{i-1})$ applies at indices $1 \le i \le n - 1$ (where the preceding prefix is nonempty).

## Module Map & Source Correspondence

| Module | Source Section / Labels | Main Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1110_0904/Definitions.lean` | Section 1; Figures 1 & 3 examples | `IsArc`, `arcs`, `partnerRight`, `partnerLeft`, `IsOpener`, `IsTransient`, `IsCloser`, `IsSingleton`, `IsNesting`, `IsLeftNesting`, `IsRightNesting`, `IsCrossing`, `IsLeftCrossing`, `IsRightCrossing`, `IsNeighborAlignment`, `IsTwoPath`, `AvoidingRightCrossings`, `AvoidingRightNestings`, `IsPartialMatching`, `MatchingSet`, `PSet`, `TSet`, `CTSet`, `PCount`, `CTCount`, `exampleM`, `exampleP` |
| `Papers/arxiv_1110_0904/Sequences.lean` | Section 2 (`ths`, `S(n,k)`) | `prefixMax`, `IsLRMax`, `lrMaxCount`, `IsValidSeq`, `SeqSet`, `SCount`, `SeqMaxSet`, `SeqBlock`, `SeqDecomp`, `seqEquivDecomp`, `seqMaxSetEquivDecomp`, `thm_S_gf` |
| `Papers/arxiv_1110_0904/SequenceBijection.lean` | Section 2 (`bijection`, Fig. 1); Section 1 (`thl`, `L(n,k)`) | `equivPSeq`, `pCount_add_sub_one_eq_sCount`, `pCount_add_eq_sCount`, `equivPSeq_exampleM`, `thm_P_gf` |
| `Papers/arxiv_1110_0904/PartitionBijection.lean` | Section 3 (`reduction1`, Figs. 2–3); Section 1 (`tht`, `T(n,k)`) | `equivPCT`, `equivPCT_card_transients`, `pCount_add_sub_one_eq_ctCount`, `equivPCT_exampleM`, `thm_CT_gf` |
| `Papers/arxiv_1110_0904.lean` | Full paper umbrella | Re-exports all four paper modules above |
