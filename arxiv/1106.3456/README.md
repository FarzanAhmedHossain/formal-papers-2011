# Conditional and Unique Coloring of Graphs (`arXiv:1106.3456v1`)

Lean 4 formalization of P. Venkata Subba Reddy and K. Viswanathan Iyer, *Conditional and Unique
Coloring of Graphs* (`arXiv:1106.3456v1`), compiled in `Papers.arxiv_1106_3456` strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external axioms.

**Formalization scope**: All sound definitions, propositions, and theorems in the compiled source
(`main.tex`, lines 24–169) are proved in full; Section 2 Proposition 4 (`r ≥ 2`) and Section 3
Theorem 5 (`h = 2` vs `3 ≤ h`) include counterexamples and adjusted formulations (`## Formalization Notes`); and
Section 3, Theorem 2 (`main.tex:101-103`) is shown not to hold as stated by a `12`-vertex counterexample under
standard Lean axioms only (`Papers.arxiv_1106_3456.thm2_disproof`), with sharp valid subcases
proved alongside. No other result in the paper depends on Theorem 2.

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
P. Venkata Subba Reddy and K. Viswanathan Iyer, *Conditional and Unique Coloring of Graphs*
(`arXiv:1106.3456v1`, `main.tex`). All counterexamples, refutations,
and amended theorems are machine-checked in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Section 3, Theorem 2 (`main.tex:101-103`, `arXiv:1106.3456v1`) — Refuted for `r ≥ 3`

- **Compiled statement**: For a connected bipartite graph `G(V₁, V₂, E)` with common
  neighborhoods `S₁ = ⋂_{u ∈ V₁} N_G(u)` and `S₂ = ⋂_{v ∈ V₂} N_G(v)` satisfying
  `|S₁| ≤ |S₂|` and `0 < r ≤ |S₁|`, the theorem claims `χ_r(G) = 2r`.
- **Note**: The paper's proof (`main.tex:105`) claims that `|c(V₁)| ≥ r` and
  `|c(V₂)| ≥ r` force `2r` colors overall. While `c(S₁)` and `c(S₂)` are disjoint (since every
  vertex of `S₁` is adjacent to every vertex of `S₂`), colors outside `S₁ ∪ S₂` need not be
  disjoint between `V₁ \ S₂` and `V₂ \ S₁`. Specifically, `S₁` and `S₂` themselves only need to
  avoid each other's colors, and vertices in `V₁ \ S₂` can reuse colors from `V₂ \ S₁` whenever
  the cross-edges between them allow it.
- **Machine-checked counterexample and refutation** (`Papers/arxiv_1106_3456/JoinAndBox.lean`):
  - `Papers.arxiv_1106_3456.thm2CounterexampleGraph` (`Fin 12`), with parts
    `thm2CounterexampleV₁` (`{0..5}`) and `thm2CounterexampleV₂` (`{6..11}`), has
    `S₁ = {6, 7, 8}` and `S₂ = {0, 1, 2}` (`|S₁| = |S₂| = 3`) and `i + 3` adjacent to `j + 9`
    iff `i ≠ j`.
  - `Papers.arxiv_1106_3456.thm2_counterexample_nonvacuous` proves that this graph satisfies
    every standing and local hypothesis of Section 3, Theorem 2 at `r = 3`.
  - `Papers.arxiv_1106_3456.thm2_counterexample` exhibits the explicit `5`-coloring
    `thm2CounterexampleColoring` (`[0, 0, 0, 2, 3, 4, 1, 1, 1, 2, 3, 4]`), proving
    `χ_3(G) ≤ 5 < 6 = 2 * 3`.
  - `Papers.arxiv_1106_3456.thm2_disproof` proves the negation of the universally quantified
    statement under standard Lean axioms only.
- **Valid special cases formalized**: `Papers.arxiv_1106_3456.thm2_r_eq_one` (`r = 1`),
  `Papers.arxiv_1106_3456.thm2_r_eq_two` (`r = 2`, when `V₁ ∪ V₂ = V`), and
  `Papers.arxiv_1106_3456.thm2_completeBipartite` (`K_{m,n}` for `0 < r ≤ min m n`).
- **Downstream impact**: All other statements in `main.tex` (Section 2 and Section 3 Theorems 1
  and 3–7) are logically independent of Section 3, Theorem 2 and are formalized in full.

### 2. Section 2, Proposition 4 (`pro4`, `main.tex:73-91`, `arXiv:1106.3456v1`) — Missing `r ≥ 2`

- **Compiled statement**: For a rooted tree `T ≠ P_n` on `n` vertices and `k = χ_r(T)`, the
  proposition states that `T` is not uniquely `(k, r)`-colorable unless `k = n`.
- **Note**: At `r = 1`, conditional `(k, 1)`-coloring reduces to ordinary proper
  `k`-coloring. Every nontrivial tree `T` satisfies `χ₁(T) = χ(T) = 2` and is uniquely
  `2`-colorable, so it is uniquely `(2, 1)`-colorable even when `n ≠ 2`. The paper's proof
  explicitly uses `r ≥ 2` in Case 1.1 (`main.tex:79`).
- **Counterexample and adjusted formulation** (`Papers/arxiv_1106_3456/UniqueColoring.lean`):
  - `Papers.arxiv_1106_3456.prop4_counterexample_k13` verifies on `K_{1,3}`
    (`completeKaryTree 3 4`) that `T` is a tree on `4` vertices not isomorphic to `pathGraph 4`,
    `χ₁(T) = 2 ≠ 4`, and yet `IsUniquelyConditionalColorable T 2 1`.
  - `Papers.arxiv_1106_3456.condChromaticNumber_isTree` establishes `χ_r(T) = min r Δ(T) + 1`
    for all finite trees and `1 ≤ r`.
  - `Papers.arxiv_1106_3456.prop4_repaired` proves the amended claim for all `2 ≤ r`.

### 3. Section 3, Theorem 5 (`thm5`, `main.tex:123-131`, `arXiv:1106.3456v1`) — Height `h = 2`

- **Compiled statement**: For the line graph `L(T)` of a complete `k`-ary tree `T` of height
  `h ≥ 2`, the theorem asserts `χ_Δ(L(T)) = 2k + 1` when `r = Δ` (with `Δ(L(T)) = 2k` in the
  proof at `main.tex:130`).
- **Note**: When `h = 2`, the tree `T` has root degree `k`, level-1 vertex degree `k + 1`,
  and leaf degree `1`. Because every edge of `T` joins either the root to a level-1 vertex or a
  level-1 vertex to a leaf, no edge joins two vertices of degree `k + 1`. Hence
  `Δ(L(T)) = k + (k + 1) - 2 = 2k - 1` rather than `2k`, and `χ_{2k - 1}(L(T)) = 2k` rather
  than `2k + 1`. For `3 ≤ h`, edges between level-1 and level-2 internal vertices attain degree
  `2k`, restoring both `Δ(L(T)) = 2k` and `χ_{2k}(L(T)) = 2k + 1`.
- **Counterexample and sharp regimes** (`Papers/arxiv_1106_3456/LineTree.lean`):
  - `Papers.arxiv_1106_3456.thm5_h2_counterexample`: at `k = 2, h = 2`, `Δ(L(T)) = 3` and
    `χ_3(L(T)) = 4 ≠ 2 * 2 + 1`.
  - `Papers.arxiv_1106_3456.thm5_h2_maxDegree`: for `2 ≤ k` and `h = 2`, `Δ(L(T)) = 2k - 1`
    and `χ_{2k - 1}(L(T)) = 2k`.
  - `Papers.arxiv_1106_3456.thm5_h3_maxDegree`: for `2 ≤ k` and `3 ≤ h`, `Δ(L(T)) = 2k` and
    `χ_{2k}(L(T)) = 2k + 1`.
  - `Papers.arxiv_1106_3456.thm5_le_k`: for `2 ≤ k`, `2 ≤ h`, and `0 < r ≤ k`,
    `χ_r(L(T)) = k + 1` holds unchanged.

## Source & Attribution

- **Title**: *Conditional and Unique Coloring of Graphs*
- **Author(s)**: P. Venkata Subba Reddy, K. Viswanathan Iyer
- **Copyright**: Copyright © 2011 P. Venkata Subba Reddy, K. Viswanathan Iyer (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1106.3456 (`arXiv:1106.3456v1`); arXiv cs.DM (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Section 3, Theorem 2** (`main.tex:101-103`, `arXiv:1106.3456v1`): Disproved under standard
  Lean axioms only by `Papers.arxiv_1106_3456.thm2_disproof` (with standing- and
  local-hypothesis non-vacuity witness `Papers.arxiv_1106_3456.thm2_counterexample_nonvacuous`
  and explicit `(5, 3)`-coloring witness `Papers.arxiv_1106_3456.thm2_counterexample` on a
  `12`-vertex bipartite graph with `|S₁| = |S₂| = 3`, `r = 3`, and `χ_3(G) ≤ 5 < 6 = 2 * 3`).
  Valid special cases are proved in `Papers.arxiv_1106_3456.thm2_r_eq_one`,
  `Papers.arxiv_1106_3456.thm2_r_eq_two`, and
  `Papers.arxiv_1106_3456.thm2_completeBipartite`. See [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted Section 3, Theorem 2): None — all remaining
propositions and theorems in `main.tex` are logically independent of Section 3, Theorem 2 and are
formalized in full.

## Module Architecture

| Module | Contents | Source (`main.tex`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_1106_3456.lean`](Papers/arxiv_1106_3456/) | Root export module re-exporting all submodules | — |
| [`Defs.lean`](Papers/arxiv_1106_3456/Defs.lean) | Conditional `(k, r)`-coloring, `χ_r(G)`, equivalence to `rDynamicChromaticNumber`, unique `k`- and `(k, r)`-colorability | Defs. 1–2 (`L24–L34`) |
| [`UniqueColoring.lean`](Papers/arxiv_1106_3456/UniqueColoring.lean) | Uniquely colorable graphs, recursive triangle family `G_k`, `P_n`, tree non-uniqueness (`r = 1` counterexample + `2 ≤ r` repair) | Sec. 2 Props. 1–4, Cor. 1 (`L36–L91`) |
| [`JoinAndBox.lean`](Papers/arxiv_1106_3456/JoinAndBox.lean) | Joins `G₁ + G₂`, bipartite refutation & sharp regimes, tree joins `T₁ + T₂`, box product bound `G₁ □ G₂` | Sec. 3 Thms. 1–4 (`L94–L121`) |
| [`LineTree.lean`](Papers/arxiv_1106_3456/LineTree.lean) | Line graphs of complete `k`-ary trees (`r ≤ k`, `h = 2` counterexample & `2k`, `3 ≤ h` sharp `2k + 1`) | Sec. 3 Thm. 5 (`L123–L131`) |
| [`WheelAndGear.lean`](Papers/arxiv_1106_3456/WheelAndGear.lean) | Wheel graphs `W_n`, `n`-gear graphs `G_n`, exact conditional chromatic numbers | Defs. 3–4, Thms. 6–7 (`L132–L169`) |

## Correspondence with Compiled Source (`main.tex`)

| Source item | Compiled location | Lean declaration(s) | Status |
|:--- |:--- |:--- |:--- |
| Definition 1 (`(k, r)`-coloring, `χ_r`) | `main.tex:25-31` | `IsConditionalColoring`, `ConditionalColorable`, `condChromaticNumber` | Formalized |
| Definition 2 (unique `(k, r)`-colorability) | `main.tex:33-34` | `SameColorPartition`, `IsUniquelyColorable`, `IsUniquelyConditionalColorable` | Formalized |
| Proposition 1 (`pro1`, cited as Prop. 2.1) | `main.tex:36-41` | `Papers.arxiv_1106_3456.prop1` | Formalized |
| Corollary 1 (`cor`) | `main.tex:44-46` | `Papers.arxiv_1106_3456.cor` | Formalized |
| Proposition 2 (`pro2`) | `main.tex:48-58` | `inductiveTriangleGraph`, `Papers.arxiv_1106_3456.prop2` | Formalized |
| Proposition 3 (`pro3`) | `main.tex:60-71` | `Papers.arxiv_1106_3456.prop3` | Formalized |
| Proposition 4 (`pro4`) | `main.tex:73-91` | `prop4_counterexample_k13`, `condChromaticNumber_isTree`, `prop4_repaired` | Repaired (`2 ≤ r`; see `## Formalization Notes`) |
| Theorem 1 (`thm1`) | `main.tex:94-99` | `Papers.arxiv_1106_3456.thm1` | Formalized |
| Theorem 2 (`thm2`) | `main.tex:101-106` | `thm2_disproof`, `thm2_counterexample_nonvacuous`, `thm2_counterexample`, `thm2_r_eq_one`, `thm2_r_eq_two`, `thm2_completeBipartite` | Refuted (`r ≥ 3`; see `## Formalization Notes`) |
| Theorem 3 (`thm3`) | `main.tex:108-113` | `Papers.arxiv_1106_3456.thm3` | Formalized |
| Theorem 4 (`thm4`) | `main.tex:115-121` | `Papers.arxiv_1106_3456.thm4` | Formalized |
| Theorem 5 (`thm5`) | `main.tex:123-131` | `completeKaryTreeOfHeight`, `thm5_le_k`, `thm5_h2_counterexample`, `thm5_h2_maxDegree`, `thm5_h3_maxDegree` | Repaired (`h = 2` vs `3 ≤ h`; see `## Formalization Notes`) |
| Definition 3 & Theorem 6 (`thm6`) | `main.tex:132-142` | `SimpleGraph.wheelGraph` (`PaperLib`), `Papers.arxiv_1106_3456.thm6` | Formalized |
| Definition 4 & Theorem 7 (`thm7`) | `main.tex:143-169` | `gearGraph`, `thm7_r_eq_two`, `thm7_r_eq_three`, `thm7_four_le_r`, `thm7` | Formalized |
