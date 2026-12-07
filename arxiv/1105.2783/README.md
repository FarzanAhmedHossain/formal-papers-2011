# $p$-ary sequences with six-valued cross-correlation function: a new decimation of Niho type

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Yuhua Sun, Hui Li, Zilong Wang, and Tongjiang Yan
- **Preprint**: `arXiv:1105.2783v1` (https://arxiv.org/abs/1105.2783)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition,
lemma, theorem, remark, example, and magnitude bound in `arXiv:1105.2783v1`, proved under
standard Lean axioms:

1. **Preliminaries & Halved-Norm Decomposition** (`Papers/arxiv_1105_2783/Basic.lean`, backed by
   `PaperLib/InformationTheory/Coding/NihoCrossCorrelation.lean`): defines the $p$-ary
   $m$-sequence $s_t = \mathrm{Tr}_1^n(\alpha^t)$ and periodic cross-correlation
   $C_d(\tau) = \sum_{t=0}^{p^n-2} \omega^{s_{t+\tau} - s_{dt}}$, and partitions the norm-one
   root locus $x^{p^m + 1} = 1$ into the disjoint halved-exponent branches
   $x^{(p^m + 1)/2} = 1$ and $x^{(p^m + 1)/2} = -1$ for odd prime $p$.
2. **Generalized Niho's Theorem & Helleseth's Decimation** (`Papers/arxiv_1105_2783/Helleseth.lean`):
   proves Lemma 1 (Rosendahl's generalized Niho theorem) and Theorem 1 (Helleseth's five-valued
   cross-correlation theorem for $d = (p^{2m} - 1)/2 + 1$).
3. **Six-Valued Niho Decimation & Magnitude Bound** (`Papers/arxiv_1105_2783/SixValuedNiho.lean`):
   proves Theorem 2 ($C_d(\tau) \in \{-1 + (j - 1) p^m \mid 0 \le j \le 5\}$ for
   $d = (p^m - 1)^2 / 2 + 1$ via Vieta's root-product parity obstruction), the Abstract and
   Conclusion magnitude bound $\|C_d(\tau)\| \le 4\sqrt{p^{2m}} - 1$, and Remark 1
   ($\gcd(d, p^{2m} - 1) = 3$ when $p \equiv 2 \pmod 3$ and $m$ is odd, and $\gcd(d, p^{2m} - 1) = 1$
   otherwise).
4. **Example 1 & Sharpness (Remark 2)** (`Papers/arxiv_1105_2783/Example1Field.lean`,
   `Papers/arxiv_1105_2783/Example1Orbits.lean`, and `Papers/arxiv_1105_2783/Example1.lean`): proves
   irreducibility and primitivity of $f(x) = x^6 + x^5 + 2$ over $\mathrm{GF}(3)$ and verifies the
   exact cross-correlation frequency distribution $\{246, 284, 144, 42, 3, 9\}$ for
   $p = 3, n = 6, m = 3, d = 339$, proving the six-value bound in Remark 2 is sharp.
5. **Sign-Discrepancy Counterexamples** (`Papers/arxiv_1105_2783/Errata.lean`): provides concrete
   counterexamples in $\mathrm{GF}(3^2)$ for the middle-term sign discrepancy recorded in
   `## Formalization Notes`.

## Module Map

- `Papers/arxiv_1105_2783.lean` — Root export module for `Papers.arxiv_1105_2783`.
- `Papers/arxiv_1105_2783/Basic.lean` — Standing Section 2 definitions and halved-norm root splitting.
- `Papers/arxiv_1105_2783/Helleseth.lean` — Section 3: Lemma 1 (`rosendahl_generalized_niho`) and
  Theorem 1 (`helleseth_crossCorrelation_mem`).
- `Papers/arxiv_1105_2783/SixValuedNiho.lean` — Section 4, Remark 1, and magnitude bound:
  Theorem 2 (`sixValuedNiho_crossCorrelation_mem`), `sixValuedNiho_norm_crossCorrelation_le`,
  `gcd_sixValuedNiho_eq_three`, `gcd_sixValuedNiho_eq_one`, and `decimated_isPrimitiveRoot_iff`.
- `Papers/arxiv_1105_2783/Example1Field.lean` — Construction of $\mathrm{GF}(3^6)$ from
  $f(x) = x^6 + x^5 + 2$, irreducibility and primitivity proofs, and $m$-sequence recurrence.
- `Papers/arxiv_1105_2783/Example1Orbits.lean` — Period-$728$ trace lookup table and
  Frobenius-orbit partition for Example 1.
- `Papers/arxiv_1105_2783/Example1ChunksA.lean`, `Papers/arxiv_1105_2783/Example1ChunksB.lean` —
  Orbit-chunk residue-difference verification for chunks 2–7 of Example 1.
- `Papers/arxiv_1105_2783/Example1.lean` — Example 1 (`example1_six_valued_distribution`) and
  Remark 2 (`exists_six_distinct_crossCorrelation_values`).
- `Papers/arxiv_1105_2783/Errata.lean` — Counterexamples (`lemma1_plus_sign_counterexample`,
  `theorem1_branch_swap_counterexample`) for `## Formalization Notes`.
- `PaperLib/InformationTheory/Coding/NihoCrossCorrelation.lean` — Reusable library module for
  $p$-ary $m$-sequences, periodic cross-correlation, and generalized Niho's theorem.

## Formalization Notes

The notes below record mathematical discrepancies between the compiled LaTeX source
(`main.tex`, `arXiv:1105.2783v1`, https://arxiv.org/abs/1105.2783)
and the definitions stated in Section 2 (`main.tex:185-190`).

### 1. Middle-Term Signs in Generalized Niho's Theorem (Lemma 1, `main.tex:209`)

- **Compiled statement (`main.tex:188-190, 206-211`)**: Section 2 defines the periodic
  cross-correlation function as
  $$C_d(\tau) = \sum_{t=0}^{p^n-2} \omega^{s_{t+\tau} - s_{dt}}$$
  with $s_t = \mathrm{Tr}_1^n(\alpha^t)$. Lemma 1 (`main.tex:206-211`) states that for
  $d \equiv 1 \pmod{p^m - 1}$ and $s = (d - 1)/(p^m - 1)$, $C_d(\tau) = -1 + (N(y) - 1) p^m$
  where $y = \alpha^\tau$ and $N(y)$ counts solutions in $\mathrm{GF}(p^{2m})$ to
  $$x^{2s-1} + y^{p^m} x^s + y x^{s-1} + 1 = 0, \qquad x^{p^m + 1} = 1.$$
- **Note**: Under $C_d(\tau) = \sum_{t=0}^{p^n-2} \omega^{s_{t+\tau} - s_{dt}}$,
  the trace exponent $\mathrm{Tr}_1^{2m}(\alpha^{t+\tau} - \alpha^{dt})$ expands via
  $\mathrm{Tr}_m^{2m}(z) = z + z^{p^m}$ to a polynomial with **minus** signs on the two middle
  terms:
  $$x^{2s-1} - y^{p^m} x^s - y x^{s-1} + 1 = 0, \qquad x^{p^m + 1} = 1.$$
  (The `+` signs in `main.tex:209` correspond instead to the additive-sign sum
  $\sum_{t=0}^{p^n-2} \omega^{s_{t+\tau} + s_{dt}}$, or equivalently to replacing
  $y = \alpha^\tau$ with $-y$ in the minus-sign equation since $p^m$ and
  $d \equiv 1 \pmod{p^m - 1}$ are odd; this shift $y \mapsto -y$ preserves the overall
  multiset of values across $y \in \mathrm{GF}(p^n)^*$ while disagreeing pointwise at
  $y = \alpha^\tau$. By contrast, the complex conjugate
  $\sum_{t=0}^{p^n-2} \omega^{s_{dt} - s_{t+\tau}}$ equals $C_d(\tau)$ itself because
  $C_d(\tau)$ is real-valued.)
- **Counterexample (`Papers.arxiv_1105_2783.lemma1_plus_sign_counterexample`)**: Take
  $p = 3$, $m = 1$, $n = 2$, $d = 3 \equiv 1 \pmod 2$ ($s = 1$), and $\tau = 0$ ($y = 1$) in
  $\mathrm{GF}(3^2)$. Since $\mathrm{Tr}_1^2(\alpha^t) = \mathrm{Tr}_1^2(\alpha^{3t})$, every
  term in $C_3(0)$ equals $\omega^0 = 1$, so $C_3(0) = 8$. However, the `+`-sign equation
  $x^1 + 1^3 x^1 + 1 \cdot x^0 + 1 = 2x + 2 = 0$ on $x^4 = 1$ has only $N_{\text{plus}}(1) = 1$
  solution ($x = -1$), yielding $-1 + (1 - 1) \cdot 3 = -1 \ne 8$. By contrast, the `-`-sign
  equation $x^1 - x^1 - 1 + 1 = 0$ holds for all $4$ solutions of $x^4 = 1$, yielding
  $-1 + (4 - 1) \cdot 3 = 8$.
- **Formalization**: Formalized in `FiniteField.nihoPoly` (`PaperLib/InformationTheory/Coding/NihoCrossCorrelation.lean`)
  and `Papers.arxiv_1105_2783.rosendahl_generalized_niho` (`Papers/arxiv_1105_2783/Helleseth.lean`)
  with `-` signs on the middle terms.

### 2. Exchanged $y = 1$ and $y = -1$ Branch Counts in Theorem 1 (`main.tex:264-278`)

- **Compiled proof (`main.tex:264-278`)**: Carrying the `+` signs of `main.tex:209` into
  $(3.1.1)$ and $(3.1.2)$ (`main.tex:241-256`), the proof of Theorem 1 states for
  $d = (p^{2m} - 1)/2 + 1$ ($s = (p^m + 1)/2$) that
  $$N_1(1) + N_{-1}(1) = \begin{cases} 1 + \frac{p^m + 1}{2} & \text{if } p^m + 1 \equiv 0 \pmod 4,\\ \frac{p^m + 1}{2} & \text{if } p^m + 1 \equiv 2 \pmod 4, \end{cases}$$
  and conversely for $y = -1$.
- **Note**: With the `-` signs required by Section 2 (`helleseth_plus_branch_iff` and
  `helleseth_minus_branch_iff` in `Papers/arxiv_1105_2783/Helleseth.lean`), the $y = 1$ and
  $y = -1$ cases are interchanged (while the resulting five-element value set of Theorem 1 is
  unchanged).
- **Counterexample (`Papers.arxiv_1105_2783.theorem1_branch_swap_counterexample`)**: For
  $p = 3$, $m = 1$, $n = 2$ ($p^m + 1 = 4 \equiv 0 \pmod 4$) and $d = 5$ ($s = 2$) in
  $\mathrm{GF}(3^2)$, at $y = 1$ ($\tau = 0$) the polynomial $x^3 - x^2 - x + 1 = (x - 1)^2(x + 1)$
  has $N(1) = 2 = (p^m + 1)/2$ roots on $x^4 = 1$, rather than $1 + (p^m + 1)/2 = 3$.
- **Formalization**: Formalized in `Papers.arxiv_1105_2783.helleseth_plus_branch_iff`,
  `Papers.arxiv_1105_2783.helleseth_minus_branch_iff`, and
  `Papers.arxiv_1105_2783.helleseth_crossCorrelation_mem` (`Papers/arxiv_1105_2783/Helleseth.lean`).

## Source & Attribution

- **Title**: $p$-ary sequences with six-valued cross-correlation function: a new decimation of Niho type
- **Authors**: Yuhua Sun, Hui Li, Zilong Wang, and Tongjiang Yan
- **Copyright**: Copyright (c) 2011 Yuhua Sun, Hui Li, Zilong Wang, and Tongjiang Yan
- **Source URL**: https://arxiv.org/abs/1105.2783 (`arXiv:1105.2783v1`)
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) —
  https://creativecommons.org/licenses/by/3.0/ (legalcode:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in Sections 5–6 of
  the CC BY 3.0 license (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated adapted work translating and formalizing the mathematical definitions, statements,
  and proofs of `arXiv:1105.2783v1`.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is
  stated or implied.
