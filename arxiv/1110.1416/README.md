# Formalization of *The matrices of argumentation frameworks* (`arXiv:1110.1416v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Eight items in Xu Yuming, *The matrices of argumentation frameworks* (`arXiv:1110.1416v2`), involve typographical slips, omitted edge-case extensions, or (in `Theorem 20(1)`) a mathematical discrepancy under the paper's standing definitions. Where counterexamples apply, they are formalized in [`Papers/arxiv_1110_1416/Errata.lean`](Papers/arxiv_1110_1416/Errata.lean); the corresponding definitions, characterizations, and example classifications appear in [`Defs.lean`](Papers/arxiv_1110_1416/Defs.lean), [`BlockCharacterizations.lean`](Papers/arxiv_1110_1416/BlockCharacterizations.lean), and [`Examples.lean`](Papers/arxiv_1110_1416/Examples.lean).

### 1. Admissible Extension Quantifier (`Section 2, Definition 1(2)`, `main.tex:80–82`)

- **Compiled statement**: Defines $S \in a(F)$ by requiring $S$ to be conflict-free in $F$ and each $a \in A \setminus S$ to be defended by $S$ in $F$.
- **Note**: In Dung's standard definition (which the paper itself uses throughout `Section 6`, `Example 14`, and the proof of `Theorem 16` at `main.tex:402`), admissibility requires every $a \in S$ (not $a \in A \setminus S$) to be defended by $S$. Under the literal wording with $a \in A \setminus S$:
  1. On the single-argument self-attacking framework $F_1 = (\{1\}, \{(1, 1)\})$, the only conflict-free set is $\emptyset$, and $1 \in A \setminus \emptyset$ is not defended by $\emptyset$, yielding $a(F_1) = \emptyset$ and falsifying $a(F) \neq \emptyset$ (`main.tex:109`; formalized in `erratum1_no_literal_admissible`).
  2. On $F_2 = (\{1, 2\}, \{(1, 2)\})$, $S = \{1\}$ satisfies the matrix-block conditions of `Theorem 16`, yet $2 \in A \setminus \{1\}$ is not defended by $\{1\}$, falsifying `Theorem 16` (`erratum1_block_mismatch`).
- **Formalization**: `IsAdmissibleExtension` in `Defs.lean` requires `∀ a ∈ S, IsDefended F S a`.

### 2. Semi-Stable Extension Range Operator (`Section 2, Definition 1(7)`, `main.tex:101–103`)

- **Compiled statement**: Defines $R^+(U) = \{U \cap \{b : (a, b) \in R, A \in U\}\}$ (using set intersection $\cap$ rather than union $\cup$) and defines $S \in ss(F)$ by $\subseteq$-maximality of $R^+(S)$ among $S \in a(F)$.
- **Note**: For every conflict-free set $U$, $U \cap \{b \mid \exists a \in U, (a, b) \in R\} = \emptyset$ (`erratum2_range_collapses`), collapsing $R^+(U)$ to $\emptyset$ on all admissible sets and falsely classifying $\emptyset$ as semi-stable on $F_2 = (\{1, 2\}, \{(1, 2)\})$ (`erratum2_empty_literal_semistable`), whereas Caminada's range $U^+ = U \cup \{b \mid \exists a \in U, (a, b) \in R\}$ gives $\emptyset^+ = \emptyset \subsetneq \{1, 2\} = \{1\}^+$.
- **Formalization**: `rangeSet` in `Defs.lean` uses `U ∪ {b | IsDefeated F U b}`.

### 3. Eager Extension Quantifier Variable (`Section 2, Definition 1(8)`, `main.tex:106–108`)

- **Compiled statement**: Defines $S \in e(F)$ by requiring $S \in c(F)$, $S \subset \bigcap \{T : T \in ss(F)\}$, and "for each $U \in a(F)$ such that $U \subset \bigcap \{T : T \in ss(F)\}$, we have $S \not\subset T$."
- **Note**: Writing $S \not\subset T$ instead of $S \not\subset U$ is a typographical slip (copied from `Definition 1(6)`), leaving $T$ unbound outside the set comprehension.
- **Formalization**: `IsEagerExtension` in `Defs.lean` binds `U` and requires `¬ (S ⊂ U)`.

### 4. Omitted Empty Admissible Extension (`Section 6, Example 14`, `main.tex:344–348`)

- **Compiled statement**: Lists $\{1\}$, $\{1, 5\}$, and $\{1, 3, 5\}$ as all the admissible extensions of $F = (\{1, 2, 3, 4, 5\}, \{(1, 2), (2, 3), (2, 5), (4, 3), (5, 4)\})$.
- **Note**: Under Dung's definition, $\emptyset$ is conflict-free and vacuously defends all of its members, so $\emptyset$ is also admissible in $F$. The full collection of admissible extensions is $\{\emptyset, \{1\}, \{1, 5\}, \{1, 3, 5\}\}$, while $\{1\}$, $\{1, 5\}$, and $\{1, 3, 5\}$ are all the nonempty admissible extensions.
- **Formalization**: `example14_admissible_iff` in `Examples.lean` verifies the complete classification `{∅, {0}, {0, 4}, {0, 2, 4}}` (in 0-based `Fin 5` indexing), and `example14_nonempty_admissible_iff` recovers the paper's three-element list `{0}`, `{0, 4}`, `{0, 2, 4}` under the hypothesis `S.Nonempty`.

### 5. Attack Relation Slip and Admissible Extensions (`Section 7, Example 17`, `main.tex:419–423`)

- **Compiled statement**: Writes $R = \{(1, 2), (2, 3), \{2, 4\}, (2, 5), (4, 3), (5, 4)\}$ (`main.tex:419`) and states that $\{1, 5\}$ and $\{1, 3, 5\}$ are all the admissible extensions of $F$ (`main.tex:423`).
- **Note**: Printing $\{2, 4\}$ with curly braces is a typographical slip for the directed attack $(2, 4)$, consistent with the matrix entry $a_{2, 4} = 1$ (`main.tex:430`) and the surrounding discussion (`main.tex:436`). Moreover, both $\emptyset$ and $\{1\}$ are conflict-free and have no undefended elements ($1$ has no attackers in $R$), so the complete collection of admissible extensions is $\{\emptyset, \{1\}, \{1, 5\}, \{1, 3, 5\}\}$, while $\{1, 3, 5\}$ remains the unique complete extension.
- **Formalization**: `example17AF` in `Examples.lean` includes the directed edge `(1, 3)` (`(2, 4)` in 1-based indexing), `example17_admissible_iff` proves the full admissible classification `{∅, {0}, {0, 4}, {0, 2, 4}}`, and `example17_complete_iff` verifies `{0, 2, 4}` as the unique complete extension.

### 6. `c`-Block Matrix Display and Block Label (`Section 7, Definition 18`, `main.tex:455–470`)

- **Compiled statement**: Defines the order-$h$ $c$-block $M^{j_1, j_2, \dots, j_h}_{j_1, j_2, \dots, j_h}$ (`main.tex:457–462`), yet displays the $h \times k$ entry array $(a_{j_r, i_s})$ ($1 \le r \le h$, $1 \le s \le k$) copied from `Definition 15`, and at `main.tex:470` states that $M^c$ is the complementary block of "the $s$-block $M^s = M^{i_1, i_2, \dots, i_k}_{i_1, i_2, \dots, i_k}$".
- **Note**: The entries of the order-$h$ principal block $M^{j_1, \dots, j_h}_{j_1, \dots, j_h}$ are $(a_{j_r, j_t})$ ($1 \le r, t \le h$), matching the text ("intersection of rows $j_1, j_2, \dots, j_h$ and the same number of columns"), and the principal block $M^{i_1, \dots, i_k}_{i_1, \dots, i_k}$ is the $cf$-block $M^{cf}$ (as stated correctly in `Section 8`, `main.tex:521`), not the $s$-block $M^s$.
- **Formalization**: `cBlock` in `Defs.lean` selects rows and columns indexed by `↥Sᶜ`, and `cBlock_eq_complementary_cfBlock` proves `cBlock F S = complementaryBlock (afMatrix F) S S`.

### 7. `Lemma 19` Complement Set Membership (`Section 7, Lemma 19`, `main.tex:485, 502`)

- **Compiled statement**: States that $S = \{i_1, \dots, i_k\} \subset A$ is a complete extension iff $S$ is admissible and each argument $j_t \in S$ ($1 \le t \le h$) is not defended by $S$ in $F$ (and repeats $j_t \in S$ at `main.tex:502`).
- **Note**: From `main.tex:442, 504`, $\{j_1, \dots, j_h\} = A \setminus S$; printing $j_t \in S$ is a typographical slip for $j_t \in A \setminus S$. Literally read with $j_t \in S$, on $F_2 = (\{1, 2\}, \{(1, 2)\})$, $S = \{1\}$ is complete while $1 \in S$ is defended by $\{1\}$ (`erratum4_lemma19_literal_false`).
- **Formalization**: `isCompleteExtension_iff_isAdmissible_and_not_defended_compl` in `BlockCharacterizations.lean` quantifies over `j ∉ S`.

### 8. Necessity Direction of `Theorem 20(1)` (`Section 7, Example 17 & Theorem 20`, `main.tex:472–512`)

- **Compiled statement**: Asserts in `Theorem 20` (`main.tex:489–499`) that an admissible extension $S$ is complete iff:
  1. every non-zero row $r$ of the $c$-block $M^c$ corresponds to a zero column $r$ of the $s$-block $M^s$, and
  2. every zero column $t$ of $M^c$ corresponds to a non-zero column $t$ of $M^s$.
  The same condition (1) is also asserted for $S_1 = \{1, 3, 5\}$ in `Example 17` (`main.tex:472–476`).
- **Note**: Sufficiency ($\Leftarrow$) holds (`isCompleteExtension_of_blocks_paper`), but necessity ($\Rightarrow$) is false, even on loopless frameworks and on the paper's own `Example 17`:
  1. On `Example 17` (`example17AF` on $\{1, \dots, 5\}$), $S_1 = \{1, 3, 5\}$ is complete, yet with $A \setminus S_1 = \{2, 4\}$, $M^c = M^{2, 4}_{2, 4} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ has non-zero first row $(0, 1)$ while $M^s = M^{1, 3, 5}_{2, 4} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \\ 0 & 1 \end{pmatrix}$ has non-zero first column $(1, 0, 0)^T$ (`example17_violates_thm20_cond1`).
  2. On $F_3 = (\{1, 2, 3\}, \{(1, 2), (2, 3), (3, 3)\})$, the non-stable admissible set $S = \{1\}$ is complete (`erratum3_isComplete`), yet $M^c = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ has non-zero first row $(0, 1)$ while $M^s = \begin{pmatrix} 1 & 0 \end{pmatrix}$ has non-zero first column $(1)$ (`erratum3_violates_thm20_cond1`). In the proof (`main.tex:504`), $(j_r, j_t) \in R$ and "$j_t$ is not defended by $S$" do not rule out $S$ attacking $j_r$ when $j_t$ has another undefended attacker (and `main.tex:512` similarly conflates non-zero column $M^c_{*, t}$ with non-zero row $M^c_{t, *}$).
- **Formalization**: `isCompleteExtension_iff_blocks` in `BlockCharacterizations.lean` proves that an admissible extension $S$ is complete iff for every $t \in A \setminus S$, either column $t$ of $M^s$ is non-zero or there exists $r \in A \setminus S$ with $M^c_{r, t} = 1$ and column $r$ of $M^s$ equal to zero.

## Source & Attribution

- **Title**: *The matrices of argumentation frameworks*
- **Author(s)**: Xu Yuming
- **Copyright**: Copyright © 2011 Xu Yuming (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1110.1416 (`arXiv:1110.1416v2`); arXiv cs.IT (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of Xu Yuming's preprint *The matrices of argumentation frameworks* (`arXiv:1110.1416v2`), developed strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

An abstract argumentation framework $F = (A, R)$ is represented on Mathlib's `Digraph α`, its binary adjacency matrix $M(F)$ is represented over `ZMod 2` via `Digraph.adjMatrix` (`PaperLib.Combinatorics.Digraph.ExpanderMixing`), and the conflict-free (`cf`), stable (`s`), admissible (`a`), and complete (`c`) blocks are defined via `Matrix.submatrix`.

## Module Map

- [`Papers/arxiv_1110_1416.lean`](Papers/arxiv_1110_1416/): Umbrella module re-exporting all formalization components.
- [`Papers/arxiv_1110_1416/Defs.lean`](Papers/arxiv_1110_1416/Defs.lean): Dung's attack, defeat, defense, and acceptability predicates (`Section 2`), the eight extension-based semantics (`Definition 1`), binary adjacency matrices via `Digraph.adjMatrix` (`Definition 5`), row/column vectors, principal and complementary blocks (`Definitions 2–4`), and the `cf`-, `s`-, `a`-, and `c`-blocks (`Definitions 9, 12, 15, 18`) in both subtype-indexed and ordered-sequence forms.
- [`Papers/arxiv_1110_1416/Semantics.lean`](Papers/arxiv_1110_1416/Semantics.lean): Dung's Fundamental Lemma (`isAdmissibleExtension_insert`), the inclusion chain $s(F) \subseteq p(F) \subseteq c(F) \subseteq a(F)$ (`Section 2`), nonemptiness of $a(F), p(F), c(F), g(F), ss(F)$, uniqueness of grounded, ideal, and eager extensions on finite frameworks (`Section 2`), and the grounded-extension criterion via minimal `cf`-blocks among complete extensions (`Section 8`).
- [`Papers/arxiv_1110_1416/BlockCharacterizations.lean`](Papers/arxiv_1110_1416/BlockCharacterizations.lean): Matrix-block characterizations of conflict-free sets (`Theorem 10`), stable extensions (`Theorem 13`), admissible extensions (`Theorem 16` and the following remark), `Lemma 19`, both the sufficiency direction and sharp necessary-and-sufficient characterization of complete extensions (`Theorem 20`), and the Section 8 grounded-extension matrix-block criteria.
- [`Papers/arxiv_1110_1416/Examples.lean`](Papers/arxiv_1110_1416/Examples.lean): Concrete verification of `Examples 6, 7, 8, 11, 14, 17` on finite `Digraph (Fin n)` frameworks and `ZMod 2` matrices.
- [`Papers/arxiv_1110_1416/Errata.lean`](Papers/arxiv_1110_1416/Errata.lean): Compiling counterexamples demonstrating statement discrepancies in the source preprint (documented in `## Formalization Notes`).
