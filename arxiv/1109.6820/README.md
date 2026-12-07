# Properties of Proper Rational Numbers (`arXiv:1109.6820v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantine Zelator, *Properties of proper rational numbers* (`arXiv:1109.6820v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

## Formalization Notes

None. All compiled definitions, statements, and proofs in Konstantine Zelator, *Properties of proper rational numbers* (`arXiv:1109.6820v1`, `main.tex`) were verified and formalized faithfully with no mathematical discrepancies found.

## Source & Attribution

- **Title**: *Properties of proper rational numbers*
- **Author(s)**: Konstantine Zelator
- **Copyright**: Copyright © 2011 Konstantine Zelator (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1109.6820 (`arXiv:1109.6820v1`); arXiv math.GM (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and proofs in `main.tex` (`arXiv:1109.6820v1`) under standard Lean axioms:

- **Proper rationals and standard form (Sections 1–2)**: Defines proper rational numbers (`ℚ \ ℤ`) and standard form `r = c / b` with `Int.gcd c b = 1` and `2 ≤ b`, proves existence and uniqueness of standard forms for every proper rational, and classifies the reciprocal `r⁻¹` according to `|c| = 1`, `2 ≤ c`, or `2 ≤ |c|` with `c < 0`.
- **Sums and products with integers and proper rationals (Sections 3–7)**: Reuses Euclid's lemma from Mathlib (`Int.dvd_of_dvd_mul_right_of_gcd_one` and `Nat.Coprime.dvd_of_dvd_mul_left`) and establishes necessary and sufficient divisibility conditions for `r + d`, `r * i`, `r₁ + r₂`, and `r₁ * r₂` to be integers or proper rationals.
- **Impossibility of simultaneous integer sum and product & Rational Root proof (Sections 8–9)**: Proves both directly via standard-form divisibility and via the Rational Root Theorem applied to `X ^ 2 - i₁ * X + i₂ ∈ ℤ[X]` that if both `r₁ + r₂` and `r₁ * r₂` are integers then `r₁` and `r₂` are integers, so no two proper rationals can have both an integer sum and an integer product.

## Module Structure

- `Papers/arxiv_1109_6820.lean`: Root export module importing `Basic` and `Arithmetic`.
- `Papers/arxiv_1109_6820/Basic.lean`: Sections 1–2 (`IsProperRational`, `IsStandardForm`, existence/uniqueness of standard form, and reciprocal classification).
- `Papers/arxiv_1109_6820/Arithmetic.lean`: Sections 3–9 (sums and products involving proper rationals and integers, Theorems 6 and 7, and the Rational Root Theorem alternative proof).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1109_6820` |
|:--- |:--- |
| Definition 1 (`main.tex:36-37`) | `IsProperRational` |
| Proposition 1 (`main.tex:46-60`) | `exists_standardForm` |
| Definition 2 (`main.tex:64-66`) | `IsStandardForm`, `IsStandardForm.unique`, `isStandardForm_num_den` |
| Theorem 1 (`main.tex:72-85`) | `inv_isInteger_of_abs_num_eq_one`, `inv_isProperRational_pos_of_two_le_num`, `inv_isProperRational_neg_standardForm` |
| Theorem 2 (`main.tex:92-99`) | `isProperRational_add_int` |
| Lemma 1 (`main.tex:107-117`) | Reused from Mathlib (`Int.dvd_of_dvd_mul_right_of_gcd_one`, `Nat.Coprime.dvd_of_dvd_mul_left`) |
| Theorem 3 (`main.tex:124-152`) | `mul_int_isInteger_iff`, `mul_int_isProperRational_iff` |
| Theorem 4 (`main.tex:159-197`) | `add_isInteger_iff`, `add_isProperRational_iff` |
| Theorem 5 (`main.tex:201-228`) | `mul_isInteger_iff`, `mul_isProperRational_iff` |
| Theorem 6 (`main.tex:240-282`) | `isInteger_of_add_and_mul_isInteger` |
| Theorem 7 (`main.tex:286-287`) | `not_exists_properRationals_add_and_mul_isInteger` |
| Section 9 Closing Remark (`main.tex:289-302`) | `quadraticIntPoly`, `isInteger_of_monic_intPoly_rat_root`, `irrational_or_isInteger_of_monic_intPoly_real_root`, `isInteger_of_add_and_mul_isInteger_via_rationalRoot`, `not_exists_properRationals_add_and_mul_isInteger_via_rationalRoot` |
