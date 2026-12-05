# Formalization of *Type classes for efficient exact real arithmetic in Coq* (`arXiv:1106.3448v3`)

- **Title**: *Type classes for efficient exact real arithmetic in Coq*
- **Authors**: Robbert Krebbers, Bas Spitters
- **Source**: [`arXiv:1106.3448v3`](https://arxiv.org/abs/1106.3448) (`lmcs.tex`), DOI: [`10.2168/LMCS-9(1:1)2013`](https://doi.org/10.2168/LMCS-9(1:1)2013), *Logical Methods in Computer Science*, Volume 9, Issue 1 (February 14, 2013), paper 1 (`lmcs:958`).

## Scope & Verification

All mathematical definitions, typeclass hierarchies, constructions, lemmas, propositions, and theorems from Sections 2–5 of the source paper are formalized in Lean 4 (`v4.36.0`) and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Empirical runtime benchmark tables in Section 6 (Tables 1 and 2) are outside the scope of this formalization.

## Module Map

### Reusable Foundation Modules (`PaperLib/`)

- `PaperLib/Topology/MetricSpace/BallCompletion.lean` (`PaperLib.Metric`):
  Richman–O'Connor ball-relation metric spaces (`BallMetricSpace`), prelength spaces (`PrelengthSpace`), uniform continuity with explicit rational moduli (`UniformContinuousWith`, `UniformContinuousWith₂`), quotient metric completion (`BallCompletion`), Kleisli completion monad (`pure`, `bind`, `map`, `map₂`, `join`) with monad laws and universal property on prelength spaces, completeness (`CompleteBallMetricSpace`), and canonical instances on `ℚ`.
- `PaperLib/Algebra/Order/PseudoOrder.lean` (`PaperLib.ConstructiveOrder`):
  Constructive apartness (`Apartness`), Heyting strong setoids (`StrongSetoid`, `TrivialApartness`), strong extensionality (`StrongExtensional`, `StrongExtensional₂`), Heyting pseudo-orders (`PseudoOrder`), pseudo-ring and pseudo-semiring orders (`PseudoRingOrder`, `PseudoSemiRingOrder`, `FullPseudoSemiRingOrder`, including unconditional `mul_self_nonneg`), left-shift specifications (`ShiftL`, `ShiftLSpec`), and bi-induction (`Biinduction`).
- `PaperLib/NumericalAnalysis/FloatingPoint/DyadicRationals.lean` (`PaperLib.FloatingPoint`):
  Arbitrary-precision binary floating-point representations (`Dyadic`, including decidable order `≤`), quotient ring of dyadic rationals (`DyadicRat`), Bauer–Kavler / Krebbers–Spitters approximate rationals (`AppDiv`, `AppApprox`, `AppRationals`), and canonical `AppRationals` instances for `ℚ` and `DyadicRat`.

### Paper Modules (`Papers/arxiv-1106.3448/`)

- `Papers/arxiv-1106.3448.lean`:
  Top-level module re-exporting all formalization components in `namespace Papers.arxiv_1106_3448`.
- `Papers/arxiv-1106.3448/Basic.lean`:
  Section 2.3 bounded linear search for constructive indefinite description on `ℕ` (`constructiveIndefiniteDescriptionNat`), Section 4 `FullPseudoSemiRingOrder` and `ShiftLSpec` instances on `ℕ`, `ℤ`, `ℚ`, and `DyadicRat`, initial-semiring order embedding and order uniqueness on `ℕ`, `ℤ`, and `ℚ`, lambda-guarded relation decision (`decideRel`, `decideDyadicLe`), and explicit type casts (`Cast`, `nonNegInject`).
- `Papers/arxiv-1106.3448/AlgebraicHierarchy.lean`:
  Section 4.1–4.3 constructive and decidable fields (`ConstructiveRecip`, `ConstructiveField`, `DecField`, `DecField.toConstructiveField`, derived strong extensionality of negation and reciprocal, canonical instances on `ℚ` and `CReal AQ`), `PropHolds`-automated `OrderPreserving` / `OrderReflecting` monotonicity, and Σ-type absolute value (`AbsClass`, with constructive `CReal` instantiation via `BallCompletion.map`).
- `Papers/arxiv-1106.3448/CompletionReals.lean`:
  Sections 5–5.3 completion reals `CReal AQ := PaperLib.Metric.BallCompletion AQ`, constructive completion-monad ring operations (`Neg`, `Add`, `Sub`, `Mul`) built via `BallCompletion.map` and `BallCompletion.map₂`, bit-length compression (`compress x = x`), canonical ring isomorphism `toRealRingEquiv : CReal AQ ≃+* ℝ`, constructive non-negativity (`NonNeg`), weak and strict orders (`≤`, `<ₜ`, `<ₚ`), apartness (`⪥ₜ`, `⪥ₚ`), equivalence of `Prop`-based and `Type`-based strict inequality and apartness, `PseudoOrder` and `PseudoRingOrder` instances, constructive reciprocal `recip`, and concrete instantiations on `DyadicRat` (Section 5.2) and `ℚ` (Section 5.3).
- `Papers/arxiv-1106.3448/PowerSeries.lean`:
  Section 5.4 streams (`Stream`, `powers`), coinductive and lazy termination predicates (`StreamExists`, `LazyExists`, `lazyExistsInc`, `lazyExists_iff_streamExists`), alternating series with approximate division stopping criterion (Equation (5.1)) and its power-of-2 variant wired through `streamExists_stopping_pow2` into `infiniteAlternatingSum`, error bounds, and `abs_partialAltApproxSum_sub_tsum_le`.
- `Papers/arxiv-1106.3448/Transcendental.lean`:
  Section 5.4 constructive elementary transcendental functions (`exp`, `atan`, `sin`, `cos`, Machin-like `pi`) constructed via `infiniteAlternatingSum`, `BallCompletion.bind`, and range reduction, power series expansions on `[-1, 0]` and `[-1, 1]`, and functional equations (5.3)–(5.7).
- `Papers/arxiv-1106.3448/SquareRoot.lean`:
  Section 5.5 Wolfram square-root iteration (`aqRootLoop`), the four loop invariants (5.8)–(5.11), convergence of `2^{-(n+1)} s_n` to `√a` (`aqRootMid`), domain-extended `crealSqrt` via `ShiftL` `4^k` scaling and `BallCompletion.bind`, and exact and approximate-division Newton iteration steps lifted via `BallCompletion.bind`.
- `Papers/arxiv-1106.3448/Errata.lean`:
  Formal genuine-carrier counterexamples and adjusted formulations for transposed factorials in Section 5.4 and Equations (5.2) and (5.7) (see `## Formalization Notes`).

## Formalization Notes

Source file: `lmcs.tex` (`arXiv:1106.3448v3`, *Logical Methods in Computer Science*, Vol. 9, Issue 1, 2013).

### 1. Swapped Factorials in the $\mathrm{atan}$ and $\sin$ Power Series

- **Location**: Section 5.4 (*Power series*), `lmcs.tex` lines 757–758.
- **Compiled statement**:
  $$\mathrm{atan}\ x = \sum_{i=0}^\infty (-1)^i * \frac{x^{2i+1}}{(2i+1)!}, \qquad \sin\ x = \sum_{i=0}^\infty (-1)^i * \frac{x^{2i+1}}{2i+1}$$
  for $x \in [-1, 1]$.
- **Note**: The factorial symbols $(2i+1)!$ and $2i+1$ are transposed between the two equations. At $x = 1 \in [-1, 1]$, the Gregory–Leibniz series $\sum_{i=0}^\infty (-1)^i/(2i+1) = \pi/4 < 4/5$, whereas $\sum_{i=0}^\infty (-1)^i/(2i+1)! = \sin 1 > 5/6$, so both compiled equalities fail.
- **Sharp repair**: Restore the non-factorial denominator $2i+1$ to $\mathrm{atan}\ x$ and the factorial denominator $(2i+1)!$ to $\sin\ x$:
  $$\mathrm{atan}\ x = \sum_{i=0}^\infty (-1)^i \frac{x^{2i+1}}{2i+1}, \qquad \sin\ x = \sum_{i=0}^\infty (-1)^i \frac{x^{2i+1}}{(2i+1)!}.$$
- **Formalization**:
  - Counterexamples at $x = 1$: `Papers.arxiv_1106_3448.atan_series_swapped_false_at_one` and `Papers.arxiv_1106_3448.sin_series_swapped_false_at_one` in `Papers/arxiv-1106.3448/Errata.lean`.
  - Amended identities: `Papers.arxiv_1106_3448.atan_series_repaired` and `Papers.arxiv_1106_3448.sin_series_repaired` in `Papers/arxiv-1106.3448/Errata.lean`.

### 2. Shift Direction Typographical Slip in Equation (5.2)

- **Location**: Section 5.4 (*Power series*), Equation (5.2), `lmcs.tex` line 762.
- **Compiled statement**:
  $$\exp x = (\exp(x \ll 1))^2,$$
  where Section 4.3 (`ShiftLSpec`, `lmcs.tex` lines 536–540) defines left shift by $x \ll n = 2^n x$, so $x \ll 1 = 2x$.
- **Note**: Under the paper's definition $x \ll 1 = 2x$, the right-hand side evaluates to $(\exp(2x))^2 = \exp(4x)$, which differs from $\exp(x)$ for every $x \neq 0$. Evaluating at $x = 1$ yields $\exp(1) \neq \exp(4) = (\exp(1 \ll 1))^2$.
- **Sharp repair**: Replace the shift exponent $1$ by $-1$ (halving rather than doubling):
  $$\exp x = (\exp(x \ll (-1)))^2 = \left(\exp\frac{x}{2}\right)^2.$$
- **Formalization**:
  - Counterexample at $x = 1$: `Papers.arxiv_1106_3448.exp_squaring_eq_false_at_one` in `Papers/arxiv-1106.3448/Errata.lean`.
  - Amended identity for all $x$: `Papers.arxiv_1106_3448.exp_squaring_repaired` (and `exp_half_sq`) in `Papers/arxiv-1106.3448/Errata.lean`.

### 3. Sign Slip in Equation (5.7)

- **Location**: Section 5.4 (*Power series*), Equation (5.7), `lmcs.tex` line 767.
- **Compiled statement**:
  $$\mathrm{atan}\ x = \frac{\pi}{4} - \mathrm{atan}\left(\frac{x - 1}{x + 1}\right) \quad \text{for } 0 < x.$$
- **Note**: Because $\tan(\pi/4 + \theta) = \frac{1 + \tan\theta}{1 - \tan\theta}$, taking $\theta = \mathrm{atan}\!\left(\frac{x-1}{x+1}\right) \in (-\pi/4, \pi/4)$ gives $\mathrm{atan}\ x = \frac{\pi}{4} + \mathrm{atan}\!\left(\frac{x-1}{x+1}\right)$, not minus. The compiled minus sign fails for every $x > 0$ with $x \neq 1$; at $x = 2$, $\mathrm{atan}(2) > \pi/4 > \pi/4 - \mathrm{atan}(1/3)$.
- **Sharp repair**: Replace $-$ with $+$ (or negate the numerator inside $\mathrm{atan}$):
  $$\mathrm{atan}\ x = \frac{\pi}{4} + \mathrm{atan}\left(\frac{x - 1}{x + 1}\right) = \frac{\pi}{4} - \mathrm{atan}\left(\frac{1 - x}{x + 1}\right) \quad (0 < x).$$
- **Formalization**:
  - Counterexample at $x = 2$: `Papers.arxiv_1106_3448.atan_cayley_sub_eq_false_at_two` (and `atan_cayley_sub_ne_at_two`) in `Papers/arxiv-1106.3448/Errata.lean` / `Transcendental.lean`.
  - Amended identities: `Papers.arxiv_1106_3448.atan_cayley_repaired` (`atan_cayley_of_pos`) and `Papers.arxiv_1106_3448.atan_cayley_sub_neg_repaired` in `Papers/arxiv-1106.3448/Errata.lean`.

## Source & Attribution

- **Title**: *Type classes for efficient exact real arithmetic in Coq*
- **Author(s)**: Robbert Krebbers, Bas Spitters
- **Copyright**: Copyright © 2013 Robbert Krebbers, Bas Spitters (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1106.3448 (`arXiv:1106.3448v3`); DOI: https://doi.org/10.2168/LMCS-9(1:1)2013; Logical Methods in Computer Science, Volume 9, Issue 1 (February 14, 2013) lmcs:958
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
