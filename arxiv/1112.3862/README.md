# Five Exponential Diophantine Equations and Mayhem Problem M429 (`arXiv:1112.3862v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Konstantine Zelator, *Five Exponential Diophantine Equations and Mayhem Problem M429* (`arXiv:1112.3862v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and minor typographical notes identified while formalizing Konstantine Zelator, *Five Exponential Diophantine Equations and Mayhem Problem M429* (`arXiv:1112.3862v1`, `main.tex`).

### 1. Theorem 3 (`main.tex` lines 159–182 vs. proof line 371): Omitted Singleton $\{(2, 2, 2)\}$

- **Source statement (`main.tex` lines 166–181)**: Theorem 3 states that the solution set $S$ of $x^{(y^z)} = y^{xz}$ over $\mathbb{Z}^+$ equals $S_1 \cup S_2 \cup S_3 \cup S_4 \cup S_5$, where:
  - $S_1 = \{(1, 1, c) \mid c \in \mathbb{Z}^+\}$,
  - $S_2 = \{(a, a, 1) \mid a \ge 2,\, a \in \mathbb{Z}^+\}$,
  - $S_3 = \{(4, 2, 1)\}$,
  - $S_4 = \{(2, 4, 1)\}$,
  - $S_5 = \{(b^c, b, c) \mid b \ge 2,\, c \ge 2,\, b, c \in \mathbb{Z}^+\}$.
- **Note**: In the proof of Theorem 3 (`main.tex` lines 369–372), the case $a \ge 2, b \ge 2, c \ge 2$ splits into three possibilities from $a^{(b^c)} = (b^c)^a$: $a = 4, b^c = 2$ (impossible); $a = 2, b^c = 4$, which explicitly gives $a = 2 = b = c$ (the triple $(2, 2, 2)$); and $a = b^c$ (giving $S_5$). The singleton set $S_6 = \{(2, 2, 2)\}$ is inadvertently omitted from the union in the theorem statement:
  - $(2, 2, 2)$ satisfies $2^{(2^2)} = 2^4 = 16 = 2^{2 \cdot 2}$,
  - $(2, 2, 2) \notin S_1 \cup S_2 \cup S_3 \cup S_4$ because its third coordinate is $2 \ne 1$ and its first coordinate is $2 \ne 1$,
  - $(2, 2, 2) \notin S_5$ because $(b^c, b, c) = (2, 2, 2)$ would require $b = 2, c = 2$, yielding $b^c = 4 \ne 2$.
- **Lean verification**:
  - `Papers.arxiv_1112_3862.theorem3_erratum_counterexample` proves both `((2, 2, 2) : ℕ+ × ℕ+ × ℕ+) ∈ eq3Solutions` and `((2, 2, 2) : ℕ+ × ℕ+ × ℕ+) ∉ eq3S1 ∪ eq3S2 ∪ eq3S3 ∪ eq3S4 ∪ eq3S5`.
  - `Papers.arxiv_1112_3862.theorem3` proves the amended equality `eq3Solutions = eq3S1 ∪ eq3S2 ∪ eq3S3 ∪ eq3S4 ∪ eq3S5 ∪ eq3S6` with `eq3S6 = {(2, 2, 2)}`, and `theorem3_pairwiseDisjoint` establishes pairwise disjointness of all six sets.

### 2. Theorem 4 (`main.tex` lines 194 and 216): Typographical Misprints

- **Source text (`main.tex` lines 194 and 216)**:
  - Line 194 writes `S = S_1 \bigcup S_2 \bigcup S_3 \bigcup S_4 \bigcup S_t \bigcup S_6 \bigcup S_7`, where `S_t` is a typographical misprint for `S_5` (defined on line 210).
  - Line 216 defines $S_7 = \{(2, 4, c) \mid c \geq , \ c \in \mathbb{Z}^+\}$ with a missing digit `2` after `\geq`. In the proof (`main.tex` lines 400–401), this branch is explicitly $c \ge 2$ (matching $S_5$ on line 210, $S_6$ on line 213, and disjointness from $S_4 = \{(2, 4, 1)\}$ on line 208).
- **Formalization**: `Papers.arxiv_1112_3862.theorem4` and `theorem4_pairwiseDisjoint` use `eq4S5` and `2 ≤ c` in `eq4S7`.

## Source & Attribution

- **Title**: *Five Exponential Diophantine Equations and Mayhem Problem M429*
- **Author(s)**: Konstantine Zelator
- **Copyright**: Copyright © 2011 Konstantine Zelator (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1112.3862 (`arXiv:1112.3862v1`); arXiv math.GM (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

The formalization models positive integers $\mathbb{Z}^+$ via Lean's canonical type `ℕ+` (`PNat`) and positive rationals $\mathbb{Q}^+$ via `ℚ` (`0 < x`), characterizing all positive integer solutions $(x, y, z) \in (\mathbb{Z}^+)^3$ to the five three-variable exponential Diophantine equations:

1. **Equation (1) — Mayhem Problem M429** ($x^{(y^z)} = x^{yz}$, `Theorem 1`):
   - `Papers.arxiv_1112_3862.theorem1` & `theorem1_pairwiseDisjoint`: complete pairwise-disjoint decomposition into $S_1 = \{(1, b, c)\}$, $S_2 = \{(a, b, 1) \mid a \ge 2\}$, and $S_3 = \{(a, 2, 2) \mid a \ge 2\}$.
2. **Equation (2)** ($x^{(y^z)} = x^{(z^y)}$, `Theorem 2`):
   - `Papers.arxiv_1112_3862.theorem2` & `theorem2_pairwiseDisjoint`: complete pairwise-disjoint decomposition into $S_1 = \{(1, b, c)\}$, $S_2 = \{(a, 1, 1) \mid a \ge 2\}$, $S_3 = \{(a, b, b) \mid a, b \ge 2\}$, $S_4 = \{(a, 4, 2) \mid a \ge 2\}$, and $S_5 = \{(a, 2, 4) \mid a \ge 2\}$.
3. **Equation (3)** ($x^{(y^z)} = y^{xz}$, `Theorem 3`):
   - `Papers.arxiv_1112_3862.theorem3` & `theorem3_pairwiseDisjoint`: complete pairwise-disjoint decomposition into $S_1 = \{(1, 1, c)\}$, $S_2 = \{(a, a, 1) \mid a \ge 2\}$, $S_3 = \{(4, 2, 1)\}$, $S_4 = \{(2, 4, 1)\}$, $S_5 = \{(b^c, b, c) \mid b, c \ge 2\}$, and the singleton $S_6 = \{(2, 2, 2)\}$ (see `## Formalization Notes`).
4. **Equation (4)** ($x^{yz} = y^{xz}$, `Theorem 4`):
   - `Papers.arxiv_1112_3862.theorem4` & `theorem4_pairwiseDisjoint`: complete pairwise-disjoint decomposition into $S_1 = \{(1, 1, c)\}$, $S_2 = \{(a, a, 1) \mid a \ge 2\}$, $S_3 = \{(4, 2, 1)\}$, $S_4 = \{(2, 4, 1)\}$, $S_5 = \{(a, a, c) \mid a, c \ge 2\}$, $S_6 = \{(4, 2, c) \mid c \ge 2\}$, and $S_7 = \{(2, 4, c) \mid c \ge 2\}$.
5. **Equation (5)** ($x^{(y^z)} = z^{xy}$, `Theorem 5`):
   - `Papers.arxiv_1112_3862.theorem5_part1`: all solutions with at least one coordinate equal to $1$ are $\{(1, b, 1) \mid b \in \mathbb{Z}^+\}$.
   - `Papers.arxiv_1112_3862.theorem5_part2`: the unique solution with $x, y, z \ge 2$ and $x = z$ is $(2, 2, 2)$.
   - `Papers.arxiv_1112_3862.theorem5_part3`: the family $F$ of solutions with $x, y, z \ge 2$ and $y = z \ne x$ is $\{(b^b, b, b) \mid b \ge 2\}$.

### Supporting Results Proved Under Standard Lean Axioms

- **Result 1 & Result 2** (`PaperLib.NumberTheory.Diophantine.CommutativePower`, re-exported as `result1_sierpinski_rat`, `result2_pow_iff`, and `result2_pnat`): complete self-contained proof of Goldbach–Euler–Sierpiński's classification of all positive rational solutions $(x, y) = ((1 + 1/n)^n, (1 + 1/n)^{n+1})$ ($n \in \mathbb{Z}^+$) with $y > x$ to $x^y = y^x$, and its corollary characterizing positive integer solutions $\{(a, a)\} \cup \{(4, 2)\} \cup \{(2, 4)\}$.
- **Lemma 1** (`lemma1_part1`, `lemma1_part2`, `lemma1_part3`): inductive lower bounds $b^{n-1} > n$ ($b \ge 3, n \ge 2$), $2^{n-1} > n$ ($n \ge 3$), and $c^n > n$ ($c \ge 2, n \ge 1$).

## Module Layout

- [`Papers/arxiv_1112_3862/Equations.lean`](Papers/arxiv_1112_3862/Equations.lean): solution sets for Equations (1)–(5), candidate solution families, Result 1, Result 2, and Lemma 1.
- [`Papers/arxiv_1112_3862/Theorems.lean`](Papers/arxiv_1112_3862/Theorems.lean): proofs of Theorems 1–5, pairwise disjointness, and the Theorem 3 formalization note counterexample.
- `## Formalization Notes`: statement discrepancies and typographical notes for `arXiv:1112.3862v1`.
