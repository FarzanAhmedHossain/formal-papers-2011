# Jordan Product Determined Points in Matrix Algebras (`arXiv:1111.4108`)

Formalization in Lean 4 of Wenlei Yang and Jun Zhu, *Jordan product determined points in matrix algebras* ([arXiv:1111.4108](https://arxiv.org/abs/1111.4108)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Jordan product determined points in matrix algebras*
- **Author(s)**: Yang Wenlei, Zhu Jun
- **Copyright**: Copyright © 2011 Yang Wenlei, Zhu Jun (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1111.4108 (`arXiv:1111.4108`); arXiv math.OA (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Results

Every definition, lemma, theorem, and corollary in `main.tex` is formalized in `Papers/arxiv_1111_4108/` inside `namespace Papers.arxiv_1111_4108` on canonical `Mathlib` carriers (`Matrix (Fin n) (Fin n) R`, `Matrix.single`, `LinearMap`), with zero `sorry`s and under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Defs.lean`, `DiagonalUnits.lean`, `OffDiagonalSteps.lean`, `OffDiagonalUnits.lean`, `Applications.lean`)**:
  - `matrixSquare` and `IsJordanProductDeterminedPoint` (Section 1 / abstract definitions).
  - **Lemma 2.1**: `isJordanProductDeterminedPoint_iff_sum_jordanMul_eq_zero` (generalized to any commutative ring `R` with `IsUnit (2 : R)`), plus `isJordanProductDeterminedPoint_iff_of_isUnit_six`.
  - **Shared Step 3 reduction**: `sum_apply_eq_zero_of_single_relations`.
  - **Theorem 2.2**: `isJordanProductDeterminedPoint_single_diag_of_isUnit_two` and `isJordanProductDeterminedPoint_single_diag` (every diagonal matrix unit $e_{ss}$ is a Jordan product determined point when $n \ge 3$).
  - **Theorem 2.3**: `isJordanProductDeterminedPoint_single_ne` (every off-diagonal matrix unit $e_{pq}$, $p \ne q$, is a Jordan product determined point when $n \ge 3$ and `IsUnit (6 : R)`).
  - **Unified main theorem**: `isJordanProductDeterminedPoint_single` (all matrix units $e_{ij}$ are Jordan product determined points for $n \ge 3$ and `IsUnit (6 : R)`).
- **Section 3 (`Applications.lean`)**:
  - **Definition 3.1 & Corollary 3.2 (sharp repaired statement)**: `IsJordanAllMultiplicativePoint`, `isJordanAllMultiplicativePoint_of_isJordanProductDeterminedPoint`, and `isJordanAllMultiplicativePoint_single` (codomain taken as a unital $R$-algebra `B` rather than an arbitrary $M_n(R)$-module, concluding global **Jordan** multiplicativity; see [Formalization Notes](#formalization-notes) for the literal-wording transpose counterexample `transpose_jordanMultiplicative_not_mul`).
  - **Definition 3.3 & Corollary 3.4**: `IsJordanAllDerivablePoint`, `isJordanAllDerivablePoint_of_isJordanProductDeterminedPoint`, and `isJordanAllDerivablePoint_single` (for unital central $M_n(R)$-bimodules compatible with $R$).
  - **Intended-domain non-vacuity checks**: `rat_three_isJordanProductDeterminedPoint_single`, `rat_three_transpose_isJordanMultiplicative`, and `rat_three_innerDerivation_isJordanDerivation` on `Matrix (Fin 3) (Fin 3) ℚ`.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_1111_4108.lean`](Papers/arxiv_1111_4108/) | Umbrella module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_1111_4108/Defs.lean) | `matrixSquare`, `IsJordanProductDeterminedPoint`, unit helpers, Lemma 2.1, shared Step-3 reduction |
| [`DiagonalUnits.lean`](Papers/arxiv_1111_4108/DiagonalUnits.lean) | Theorem 2.2 (diagonal matrix units $e_{ss}$, equations (1)–(20)) |
| [`OffDiagonalSteps.lean`](Papers/arxiv_1111_4108/OffDiagonalSteps.lean) | Theorem 2.3, Steps 1–4 (equations (25)–(42)) |
| [`OffDiagonalUnits.lean`](Papers/arxiv_1111_4108/OffDiagonalUnits.lean) | Theorem 2.3, Steps 5–11 and main theorem (off-diagonal matrix units $e_{pq}$) |
| [`Applications.lean`](Papers/arxiv_1111_4108/Applications.lean) | Unified main theorem, Section 3 (Defs 3.1 & 3.3, Cors 3.2 & 3.4), `M_3(ℚ)` non-vacuity checks, transpose counterexample |
| [Formalization Notes](#formalization-notes) | Source discrepancies, sharp repair, and compiling counterexample |

## Building

```bash
lake build
```

## Formalization Notes

Notes comparing `main.tex` (`arXiv:1111.4108`) with the Lean 4 formalization in `Papers/arxiv_1111_4108/`.

### 1. Codomain and conclusion of Definition 3.1 and Corollary 3.2

- **Source location**: `main.tex` lines 38, 403, 415, and 417–419 (`arXiv:1111.4108`).
- **Discrepancy**:
  1. **Codomain structure**: Definition 3.1 and Corollary 3.2 state *"for every $M_n(R)$-module $X$ ... $\varphi(S \circ T) = \varphi(S) \circ \varphi(T)$ ... with $\varphi(I) = I$"*. An arbitrary $M_n(R)$-module $X$ carries neither an internal product $\circ$ nor an identity element $I$. Both expressions require the codomain to be a unital $R$-algebra $B$ (for example, $B = M_n(R)$ itself, as in Gong and Zhu [6]).
  2. **Jordan multiplicativity vs. literal associative multiplicativity**: Line 403 describes the conclusion as *"a multiplicative mapping in $M_n(R)$"*, whereas the proof on line 417 only establishes global **Jordan** multiplicativity $\varphi(S \circ T) = \varphi(S) \circ \varphi(T)$ for all $S, T \in M_n(R)$. Under the paper's standing assumptions, literal associative multiplicativity $\varphi(ST) = \varphi(S)\varphi(T)$ is false: over $R = \mathbb{Q}$ and $B = M_3(\mathbb{Q})$, the matrix transpose $\varphi(S) = S^T$ is $\mathbb{Q}$-linear, satisfies $\varphi(I) = I$, and preserves the Jordan product $S \circ T = ST + TS$ everywhere (hence at every matrix unit $e_{ij}$), yet fails to preserve the associative product since $(e_{01} e_{10})^T = e_{00} \ne e_{11} = e_{10} e_{01} = e_{01}^T e_{10}^T$.
  3. **Factor of $2$ at $S = I$**: In the proofs of Corollary 3.2 (line 415) and Corollary 3.4 (line 431), setting $S = I$ gives $2 \cdot \varphi(T) = \varphi(I \circ T) = \phi(I \circ T) = 2 \cdot \phi(T)$ (with $\phi$ or $\psi$ denoting the linear map on $M_n(R)^2$), rather than $\varphi(T) = \phi(T)$ directly. Canceling the factor of $2$ is valid because $6$ (and hence $2$) is invertible in $R$.
- **Formalization resolution**:
  - `Papers.arxiv_1111_4108.IsJordanAllMultiplicativePoint` and `Papers.arxiv_1111_4108.isJordanAllMultiplicativePoint_single` (`Applications.lean`) take the codomain to be a unital $R$-algebra `B` (`[Ring B] [Algebra R B]`), explicitly cancel `2` using `smul_two_cancel`, and conclude global Jordan multiplicativity `∀ S T, φ (S * T + T * S) = φ S * φ T + φ T * φ S`.
  - `Papers.arxiv_1111_4108.transpose_jordanMultiplicative_not_mul` (`Applications.lean`) gives the compiling counterexample on `Matrix (Fin 3) (Fin 3) ℚ` showing that `Matrix.transpose` satisfies all hypotheses of Definition 3.1 / Corollary 3.2 (including at every matrix unit) while failing associative multiplicativity.
