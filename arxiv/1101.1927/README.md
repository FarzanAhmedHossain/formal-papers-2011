# Formalization of *A Finite State Model for Time Travel* (`arXiv:1101.1927v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hwee Kuan Lee, *A Finite State Model for Time Travel*
(`arXiv:1101.1927v1`).

## Formalization Notes

Verified across all compiled sections (Sections I–V, including Sections II.A–II.F and
Appendices A–B) of `9.tex` (`arXiv:1101.1927v1`):

None.

## Source & Attribution

- **Title**: *A Finite State Model for Time Travel*
- **Author(s)**: Hwee Kuan Lee
- **Copyright**: Copyright © 2011 Hwee Kuan Lee (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1101.1927 (`arXiv:1101.1927v1`); arXiv gr-qc (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (https://creativecommons.org/licenses/by/3.0/, legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of
  CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, mathematical models, equations (Eqs. (1)–(32)), paradox preclusions,
non-degenerate consistency witnesses, and resolutions in Section II (including Sections
II.A–II.F), Figs. 1–3, and Appendices A–B (Sections IV–V) of `arXiv:1101.1927v1` (`9.tex`) are
formalized inside namespace `Papers.arxiv_1101_1927` and verified under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or sorrys.

## Module Map

- [`Papers/arxiv_1101_1927.lean`](Papers/arxiv_1101_1927/): Top-level umbrella re-exporting the
  five modules below.
- [`Papers/arxiv_1101_1927/Defs.lean`](Papers/arxiv_1101_1927/Defs.lean): Acyclic chain digraph
  (`mcDigraph`, Fig. 1) and cyclic time-travel digraph (`loopDigraph`, Fig. 2), path weights
  (`mcPathProb`, Eq. (4); `loopPathProb`, Eq. (5)), loop conditional probability constraints
  (`IsLoopCondProb`, Eqs. (6) and (8)), multi-step forward transition matrices
  (`intervalTransition`, `prefixDist`, Eq. (24); `loopForwardMatrix`, Eq. (25)), and global
  consistency (`SatisfiesTV`, Eq. (9)).
- [`Papers/arxiv_1101_1927/ModelNormalization.lean`](Papers/arxiv_1101_1927/ModelNormalization.lean):
  Markov chain probability axioms (Eqs. (1)–(4)), Appendix A (Section IV, Eqs. (21)–(27))
  triple-state marginal factorization and global normalization equivalence with `SatisfiesTV`
  (Eqs. (7) and (9)), marginal probability at `t = k` (Appendix B, Eq. (30)), and the two-state
  (Eq. (10)) and three-state (Eq. (12)) consistency equations.
- [`Papers/arxiv_1101_1927/TwoStateParadoxes.lean`](Papers/arxiv_1101_1927/TwoStateParadoxes.lean):
  Two-state backward-influence dichotomy and witness (Section II.A, Eq. (10)), two-state
  grandfather paradox preclusion and resolutions via resurrection or imperfect killing
  (Section II.B, Eq. (11)), and Deutsch's unproven theorem paradox preclusion and resolution
  (Section II.C).
- [`Papers/arxiv_1101_1927/ThreeStateModel.lean`](Papers/arxiv_1101_1927/ThreeStateModel.lean):
  Feasible difference hexagon (`threeStateDiffRegion`, Fig. 3), infinite family of solutions
  along slope `-a/b`, universal existence and concrete witness of three-state backward influence
  (Section II.D, Eq. (12)), and chicken-and-egg paradox preclusion with consistent witness
  (Section II.F, Eqs. (16)–(20)).
- [`Papers/arxiv_1101_1927/ThreeStateGrandfather.lean`](Papers/arxiv_1101_1927/ThreeStateGrandfather.lean):
  Three-state grandfather consistency equations (Eqs. (13)–(15)), exhaustive four-case analysis
  proving `P(σ_k = 0) = 1` (Section II.E and Appendix B / Section V, Eqs. (28)–(32)),
  non-vacuity of all four cases, and imperfect-killing and resurrection resolutions.
