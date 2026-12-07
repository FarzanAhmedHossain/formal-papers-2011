# Reciprocal Properties of Pythagorean Triangles (`arXiv:1110.0217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the Lean 4 formalization of Konstantine Zelator's *Reciprocal Properties of Pythagorean triangles* (`main.tex`, `arXiv:1110.0217v1`), two statement discrepancies were identified in Section 5. Both are accompanied by compiling counterexamples and sharp amended theorems in `Papers/arxiv_1110_0217/MainTheorems.lean`.

### 1. Theorem 4 (`main.tex:375-392`, proof `main.tex:410-412`): Extra Factor in the Formula for $d$

- **Compiled statement (`main.tex:386-390`)**: Under the generator conditions $n \not\equiv 0 \pmod 3$ and $m \not\equiv n \pmod 3$, Theorem 4 states that $(a, b, c)$ has $R(2, 1, l)$ if and only if
  $$d = t (2 m n)(m^2 - n^2)(3 m^2 + n^2 + 2 m n) \quad \text{and} \quad l = t (2 m n)(m^2 - n^2)$$
  for some positive integer $t$.
- **Note**: Substituting $l = t (2 m n)(m^2 - n^2)$ into Equation (11) (`main.tex:398`),
  $$l (3 m^2 + n^2 + 2 m n) = d (2 m n)(m^2 - n^2),$$
  and cancelling the nonzero factor $(2 m n)(m^2 - n^2)$ from both sides yields
  $$d = t (3 m^2 + n^2 + 2 m n)$$
  rather than $d = t (2 m n)(m^2 - n^2)(3 m^2 + n^2 + 2 m n)$.
- **Counterexample (`theorem_four_counterexample`)**: Taking $m = 2$, $n = 1$, and $t = 1$ gives $2 m n = 4$, $m^2 - n^2 = 3$, and $3 m^2 + n^2 + 2 m n = 17$.
  - With $(d, l) = (17, 12)$, the Pythagorean triple $(a, b, c) = (51, 68, 85)$ has altitude $h = 204 / 5$ and satisfies $R(2, 1, 12)$, since $\frac{1}{51} + \frac{1}{68} + \frac{2}{204/5} = \frac{17}{204} = \frac{1}{12}$, even though $d = 17 \neq 204$.
  - Conversely, with $(d, l) = (204, 12)$, the Pythagorean triple $(a, b, c) = (612, 816, 1020)$ satisfies $\frac{1}{612} + \frac{1}{816} + \frac{2}{2448/5} = \frac{1}{144} \neq \frac{1}{12}$, so $R(2, 1, 12)$ fails.
- **Adjusted formulation (`theorem_four_repaired`)**: $(a, b, c)$ has $R(2, 1, l)$ if and only if there exists $t \in \mathbb{Z}_{>0}$ such that $d = t (3 m^2 + n^2 + 2 m n)$ and $l = t (2 m n)(m^2 - n^2)$.

### 2. Theorem 5 (`main.tex:414-430`, proof `main.tex:482-488`): Omitted Coprimality Condition $\gcd(k, l) = 1$

- **Compiled statement (`main.tex:414-430`)**: Theorem 5 states that the Pythagorean triple $(3, 4, 5)$ has the reciprocal property $R(v, k, l)$ precisely when $(v, k, l)$ belongs to one of six parameter groups indexed by an arbitrary non-negative integer $t \ge 0$:
  - Group 1: $v = 1 + 12 t$, $k = 1 + 5 t$, $l = 1$
  - Group 2: $v = 1 + 6 t$, $k = 2 + 5 t$, $l = 2$
  - Group 3: $v = 1 + 4 t$, $k = 3 + 5 t$, $l = 3$
  - Group 4: $v = 1 + 3 t$, $k = 4 + 5 t$, $l = 4$
  - Group 5: $v = 1 + 2 t$, $k = 6 + 5 t$, $l = 6$
  - Group 6: $v = 1 + t$, $k = 12 + 5 t$, $l = 12$
- **Note**: Definition 1 (`main.tex:60-69`) requires $\gcd(k, l) = 1$ as part of $R(v, k, l)$, whereas the proof of Theorem 5 (`main.tex:482-488`) verifies only $v, k, l > 0$ and $l (7 + 5 v) = 12 k$ for $t \ge 0$. Because $k = l + 5 t$ with $\gcd(5, l) = 1$ in every group, $\gcd(k, l) = \gcd(t, l)$, which fails whenever $\gcd(t, l) > 1$.
- **Counterexample (`theorem_five_counterexample`)**: Setting $t = 2$ in Group 2 yields $(v, k, l) = (13, 12, 2)$, which satisfies $1/3 + 1/4 + 13/(12/5) = 6 = 12/2$ and $t = 2 \ge 0$, but $\gcd(12, 2) = 2 \neq 1$, so $(3, 4, 5)$ does not have $R(13, 12, 2)$ (its reduced form is $(13, 6, 1)$ in Group 1 at $t = 1$).
- **Adjusted formulation (`theorem_five_repaired`, `theorem_five_explicit`)**: $(3, 4, 5)$ has $R(v, k, l)$ if and only if $(v, k, l)$ belongs to one of the six groups with $t \ge 0$ and $\gcd(k, l) = 1$ (equivalently, $\gcd(t, l) = 1$).

## Source & Attribution

- **Title**: *Reciprocal Properties of Pythagorean triangles*
- **Author(s)**: Konstantine Zelator
- **Copyright**: Copyright © 2011 Konstantine Zelator (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1110.0217 (`arXiv:1110.0217v1`); arXiv math.GM (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all definitions, lemmas, equations, and theorems in `main.tex` (`arXiv:1110.0217v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reciprocal Property $R(v, k, l)$ & Key Equation** (`Defs.lean`):
  - Defines the rational altitude $h = a b / c$ (`hypotenuseAltitude`) to the hypotenuse $c$ of a right triangle with integer legs $a, b$, and the reciprocal property $R(v, k, l)$ (`HasReciprocalProperty`), requiring $a, b, c, v, k, l \in \mathbb{Z}_{>0}$, $a^2 + b^2 = c^2$, $\gcd(k, l) = 1$, and
    $$\frac{1}{a} + \frac{1}{b} + \frac{v}{h} = \frac{k}{l}.$$
  - Establishes the bidirectional Euclid parameterization of positive Pythagorean triples (`pos_pythagoreanTriple_iff_euclid`), the cleared-denominator equation $l(b + a + v c) = k a b$ (`hasReciprocalProperty_iff_eq_four`), and the key generator equation (`key_equation_iff`):
    $$l\bigl((v + 1) m^2 + (v - 1) n^2 + 2 m n\bigr) = d k (2 m n)(m^2 - n^2).$$
- **Number-Theoretic Preliminaries** (`NumberTheory.lean`):
  - **Lemma 1** (`euclid_lemma`): Euclid's lemma for positive integers.
  - **Lemma 2** (`coprime_three_sq_add_sq_add_two_mul`): $\gcd(3 r^2 + q^2 + 2 r q,\, 2 r q (r^2 - q^2)) = 1$ when $\gcd(r, q) = 1$, $r + q$ is odd, $q \not\equiv 0 \pmod 3$, and $r \not\equiv q \pmod 3$.
  - **Theorem 1** (`linear_diophantine_no_solution`, `linear_diophantine_exists_particular`, `linear_diophantine_solution_iff`): solvability criterion and general integer parameterization for $A x + B y = C$.
- **Main Classification & Non-Existence Theorems** (`MainTheorems.lean`):
  - **Theorem 2** (`theorem_two_i`–`theorem_two_v`): divisibility necessity $m \mid v - 1$ and $n \mid v + 1$ when $l = 1$; impossibility of $R(2, k, 1)$; uniqueness of $(3, 4, 5)$ (and $(4, 3, 5)$) for $R(1, 1, 1)$ (*Crux Mathematicorum* Mayhem Problem M390); impossibility of $R(1, k, l)$ for $k \ge 2$; and impossibility of $R(v, k, l)$ when $v$ is even and $l$ is odd.
  - **Theorem 3** (`theorem_three`): impossibility of $R(v, k, 1)$ whenever $v - 1$ and $v + 1$ are twin primes.
  - **Theorem 4** (`theorem_four_counterexample`, `theorem_four_repaired`): parametric characterization of $R(2, 1, l)$ when $n \not\equiv 0 \pmod 3$ and $m \not\equiv n \pmod 3$, repairing an extra factor $(2 m n)(m^2 - n^2)$ in the formula for $d$ (see `## Formalization Notes`).
  - **Theorem 5** (`theorem_five_counterexample`, `theorem_five_repaired`, `theorem_five_explicit`): characterization of all parameters $(v, k, l)$ for which $(3, 4, 5)$ satisfies $R(v, k, l)$, repairing the omitted $\gcd(k, l) = 1$ condition in the six-group family (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_1110_0217.lean`: public umbrella module re-exporting all declarations.
- `Papers/arxiv_1110_0217/Defs.lean`: definitions (`hypotenuseAltitude`, `HasReciprocalProperty`, `InSixGroups`, `InSixGroupsCoprime`), Euclid parameterization, and the key equation.
- `Papers/arxiv_1110_0217/NumberTheory.lean`: proofs of Lemma 1, Lemma 2, and Theorem 1.
- `Papers/arxiv_1110_0217/MainTheorems.lean`: proofs of Theorems 2, 3, 4, and 5, counterexamples, and concrete witnesses for each parameter group.
- `## Formalization Notes`: formalization notes and counterexamples for Theorems 4 and 5.
