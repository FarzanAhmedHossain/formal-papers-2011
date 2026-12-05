module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantine Zelator, "Properties of proper
   rational numbers", arXiv:1109.6820 (v1), https://arxiv.org/abs/1109.6820v1. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_1109_6820.Basic
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic of Proper Rational Numbers and Rational Root Proof

Formalizes Sections 3 through 9 of Konstantine Zelator, *Properties of proper rational numbers*
(`arXiv:1109.6820v1`): sums and products involving proper rational numbers and integers, the
impossibility of two proper rationals having both an integer sum and an integer product, and the
closing remark's alternative proof via the Rational Root Theorem.

## Main declarations

- `Papers.arxiv_1109_6820.isProperRational_add_int`: adding an integer to a proper rational
  yields a proper rational.
- `Papers.arxiv_1109_6820.mul_int_isInteger_iff`,
  `Papers.arxiv_1109_6820.mul_int_isProperRational_iff`: characterization of when the product
  of a proper rational and an integer is an integer or a proper rational.
- `Papers.arxiv_1109_6820.add_isInteger_iff`,
  `Papers.arxiv_1109_6820.add_isProperRational_iff`: characterization of when the sum of two
  proper rationals is an integer or a proper rational.
- `Papers.arxiv_1109_6820.mul_isInteger_iff`,
  `Papers.arxiv_1109_6820.mul_isProperRational_iff`: characterization of when the product of
  two proper rationals is an integer or a proper rational.
- `Papers.arxiv_1109_6820.isInteger_of_add_and_mul_isInteger`: if both the sum and product of
  two rationals are integers, then both rationals are integers.
- `Papers.arxiv_1109_6820.not_exists_properRationals_add_and_mul_isInteger`: no two proper
  rationals have both an integer sum and an integer product.
- `Papers.arxiv_1109_6820.quadraticIntPoly`,
  `Papers.arxiv_1109_6820.isInteger_of_monic_intPoly_rat_root`,
  `Papers.arxiv_1109_6820.irrational_or_isInteger_of_monic_intPoly_real_root`,
  `Papers.arxiv_1109_6820.isInteger_of_add_and_mul_isInteger_via_rationalRoot`,
  `Papers.arxiv_1109_6820.not_exists_properRationals_add_and_mul_isInteger_via_rationalRoot`:
  the Rational Root Theorem alternative proof from Section 9.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1109.6820v1`):
- Theorem 2 (`main.tex:92-99`): `isProperRational_add_int` (stated for any proper rational `r`,
  which is equivalent to assuming a standard form via `exists_standardForm`).
- Lemma 1 (`main.tex:107-117`, Euclid's lemma, cited from Rose): reused directly in greater
  generality from Mathlib (`Nat.Coprime.dvd_of_dvd_mul_left` and
  `Int.dvd_of_dvd_mul_right_of_gcd_one`).
- Theorem 3 (`main.tex:124-152`): `mul_int_isInteger_iff` and `mul_int_isProperRational_iff`.
- Theorem 4 (`main.tex:159-197`): `add_isInteger_iff` and `add_isProperRational_iff`.
- Theorem 5 (`main.tex:201-228`): `mul_isInteger_iff` and `mul_isProperRational_iff`.
- Theorem 6 (`main.tex:240-282`): `isInteger_of_add_and_mul_isInteger`.
- Theorem 7 (`main.tex:286-287`): `not_exists_properRationals_add_and_mul_isInteger`.
- Section 9 closing remark (`main.tex:289-302`): `quadraticIntPoly`,
  `isInteger_of_monic_intPoly_rat_root`, `irrational_or_isInteger_of_monic_intPoly_real_root`,
  `isInteger_of_add_and_mul_isInteger_via_rationalRoot`, and
  `not_exists_properRationals_add_and_mul_isInteger_via_rationalRoot`.
-/

public section

namespace Papers.arxiv_1109_6820

/-- Adding an integer to a proper rational number always produces a proper rational number. -/
theorem isProperRational_add_int {r : ℚ} (hr : IsProperRational r) (d : ℤ) :
    IsProperRational (r + (d : ℚ)) := by
  rw [isProperRational_iff_not_exists_int] at hr ⊢
  rintro ⟨i, hi⟩
  exact hr ⟨i - d, by push_cast; linarith⟩

/-- For a proper rational `r = c / b` in standard form and an integer `i`, the product `r * i` is
an integer if and only if `b ∣ i`. -/
theorem mul_int_isInteger_iff {r : ℚ} {c b : ℤ} (hr : IsStandardForm r c b) (i : ℤ) :
    (∃ t : ℤ, r * (i : ℚ) = (t : ℚ)) ↔ b ∣ i := by
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr.den_ne_zero
  constructor
  · rintro ⟨t, ht⟩
    have hq : (c : ℚ) * (i : ℚ) = (b : ℚ) * (t : ℚ) := by
      have h1 : (c : ℚ) / (b : ℚ) * (i : ℚ) = (t : ℚ) := hr.eq_div ▸ ht
      have h2 : ((c : ℚ) * (i : ℚ)) / (b : ℚ) = (t : ℚ) := by rwa [div_mul_eq_mul_div] at h1
      calc
        (c : ℚ) * (i : ℚ) = (t : ℚ) * (b : ℚ) := (div_eq_iff hbq).mp h2
        _ = (b : ℚ) * (t : ℚ) := mul_comm _ _
    have hz : c * i = b * t := by exact_mod_cast hq
    have hdvd : b ∣ c * i := ⟨t, hz⟩
    have hgcd : Int.gcd b c = 1 := by
      rw [Int.gcd_comm]
      exact hr.gcd_eq_one
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hgcd
  · rintro ⟨q, rfl⟩
    refine ⟨c * q, ?_⟩
    rw [hr.eq_div]
    push_cast
    field_simp [hbq]

/-- For a proper rational `r = c / b` in standard form and an integer `i`, the product `r * i` is
a proper rational if and only if `b` does not divide `i`. -/
theorem mul_int_isProperRational_iff {r : ℚ} {c b : ℤ} (hr : IsStandardForm r c b) (i : ℤ) :
    IsProperRational (r * (i : ℚ)) ↔ ¬ b ∣ i := by
  rw [isProperRational_iff_not_exists_int, mul_int_isInteger_iff hr i]

private lemma add_eq_int_clear_den {r₁ r₂ : ℚ} {c₁ b₁ c₂ b₂ i : ℤ}
    (hr₁ : IsStandardForm r₁ c₁ b₁) (hr₂ : IsStandardForm r₂ c₂ b₂)
    (hi : r₁ + r₂ = (i : ℚ)) :
    c₁ * b₂ + c₂ * b₁ = i * b₁ * b₂ := by
  have hb₁q : (b₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr₁.den_ne_zero
  have hb₂q : (b₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr₂.den_ne_zero
  have hsum_q : (c₁ : ℚ) / (b₁ : ℚ) + (c₂ : ℚ) / (b₂ : ℚ) = (i : ℚ) := by
    rw [← hr₁.eq_div, ← hr₂.eq_div, hi]
  have hq : (c₁ : ℚ) * (b₂ : ℚ) + (c₂ : ℚ) * (b₁ : ℚ) = (i : ℚ) * (b₁ : ℚ) * (b₂ : ℚ) := by
    have hmul := congrArg (fun x ↦ x * ((b₁ : ℚ) * (b₂ : ℚ))) hsum_q
    field_simp [hb₁q, hb₂q] at hmul
    linarith
  exact_mod_cast hq

private lemma mul_eq_int_clear_den {r₁ r₂ : ℚ} {c₁ b₁ c₂ b₂ i : ℤ}
    (hr₁ : IsStandardForm r₁ c₁ b₁) (hr₂ : IsStandardForm r₂ c₂ b₂)
    (hi : r₁ * r₂ = (i : ℚ)) :
    c₁ * c₂ = i * b₁ * b₂ := by
  have hb₁q : (b₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr₁.den_ne_zero
  have hb₂q : (b₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr₂.den_ne_zero
  have hprod_q : ((c₁ : ℚ) / (b₁ : ℚ)) * ((c₂ : ℚ) / (b₂ : ℚ)) = (i : ℚ) := by
    rw [← hr₁.eq_div, ← hr₂.eq_div, hi]
  have hq : (c₁ : ℚ) * (c₂ : ℚ) = (i : ℚ) * (b₁ : ℚ) * (b₂ : ℚ) := by
    have hmul := congrArg (fun x ↦ x * ((b₁ : ℚ) * (b₂ : ℚ))) hprod_q
    field_simp [hb₁q, hb₂q] at hmul
    linarith
  exact_mod_cast hq

/-- For two proper rationals `r₁ = c₁ / b₁` and `r₂ = c₂ / b₂` in standard form, their sum
`r₁ + r₂` is an integer if and only if `b₁ = b₂` and `b₁ ∣ c₁ + c₂`. -/
theorem add_isInteger_iff {r₁ r₂ : ℚ} {c₁ b₁ c₂ b₂ : ℤ}
    (hr₁ : IsStandardForm r₁ c₁ b₁) (hr₂ : IsStandardForm r₂ c₂ b₂) :
    (∃ i : ℤ, r₁ + r₂ = (i : ℚ)) ↔ b₁ = b₂ ∧ b₁ ∣ c₁ + c₂ := by
  have hb₁q : (b₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr₁.den_ne_zero
  constructor
  · rintro ⟨i, hi⟩
    have hEq2 : c₁ * b₂ + c₂ * b₁ = i * b₁ * b₂ := add_eq_int_clear_den hr₁ hr₂ hi
    have hEq3 : c₁ * b₂ = b₁ * (i * b₂ - c₂) := by linarith
    have hb₁_dvd_c₁b₂ : b₁ ∣ c₁ * b₂ := ⟨i * b₂ - c₂, hEq3⟩
    have hgcd₁ : Int.gcd b₁ c₁ = 1 := by
      rw [Int.gcd_comm]
      exact hr₁.gcd_eq_one
    have hb₁_dvd_b₂ : b₁ ∣ b₂ := Int.dvd_of_dvd_mul_right_of_gcd_one hb₁_dvd_c₁b₂ hgcd₁
    have hEq3' : c₂ * b₁ = b₂ * (i * b₁ - c₁) := by linarith
    have hb₂_dvd_c₂b₁ : b₂ ∣ c₂ * b₁ := ⟨i * b₁ - c₁, hEq3'⟩
    have hgcd₂ : Int.gcd b₂ c₂ = 1 := by
      rw [Int.gcd_comm]
      exact hr₂.gcd_eq_one
    have hb₂_dvd_b₁ : b₂ ∣ b₁ := Int.dvd_of_dvd_mul_right_of_gcd_one hb₂_dvd_c₂b₁ hgcd₂
    have hb_eq : b₁ = b₂ :=
      Int.dvd_antisymm (le_of_lt hr₁.den_pos) (le_of_lt hr₂.den_pos) hb₁_dvd_b₂ hb₂_dvd_b₁
    refine ⟨hb_eq, ?_⟩
    subst hb_eq
    have hmul_eq : (c₁ + c₂) * b₁ = (i * b₁) * b₁ := by linarith
    have hsum_eq : c₁ + c₂ = i * b₁ := mul_right_cancel₀ hr₁.den_ne_zero hmul_eq
    exact ⟨i, by rw [hsum_eq, mul_comm]⟩
  · rintro ⟨rfl, k, hk⟩
    refine ⟨k, ?_⟩
    rw [hr₁.eq_div, hr₂.eq_div, ← add_div]
    have hkq : (c₁ : ℚ) + (c₂ : ℚ) = (b₁ : ℚ) * (k : ℚ) := by exact_mod_cast hk
    rw [hkq, mul_div_cancel_left₀ _ hb₁q]

/-- For two proper rationals `r₁ = c₁ / b₁` and `r₂ = c₂ / b₂` in standard form, their sum
`r₁ + r₂` is a proper rational if and only if either `b₁ ≠ b₂` or `b₁ = b₂` and `b₁` does not
divide `c₁ + c₂`. -/
theorem add_isProperRational_iff {r₁ r₂ : ℚ} {c₁ b₁ c₂ b₂ : ℤ}
    (hr₁ : IsStandardForm r₁ c₁ b₁) (hr₂ : IsStandardForm r₂ c₂ b₂) :
    IsProperRational (r₁ + r₂) ↔ b₁ ≠ b₂ ∨ (b₁ = b₂ ∧ ¬ b₁ ∣ c₁ + c₂) := by
  rw [isProperRational_iff_not_exists_int, add_isInteger_iff hr₁ hr₂]
  by_cases h : b₁ = b₂ <;> simp [h]

/-- For two proper rationals `r₁ = c₁ / b₁` and `r₂ = c₂ / b₂` in standard form, their product
`r₁ * r₂` is an integer if and only if `b₁ ∣ c₂` and `b₂ ∣ c₁`. -/
theorem mul_isInteger_iff {r₁ r₂ : ℚ} {c₁ b₁ c₂ b₂ : ℤ}
    (hr₁ : IsStandardForm r₁ c₁ b₁) (hr₂ : IsStandardForm r₂ c₂ b₂) :
    (∃ i : ℤ, r₁ * r₂ = (i : ℚ)) ↔ b₁ ∣ c₂ ∧ b₂ ∣ c₁ := by
  have hb₁q : (b₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr₁.den_ne_zero
  have hb₂q : (b₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr₂.den_ne_zero
  constructor
  · rintro ⟨i, hi⟩
    have hEq4 : c₁ * c₂ = i * b₁ * b₂ := mul_eq_int_clear_den hr₁ hr₂ hi
    have hb₁_dvd : b₁ ∣ c₁ * c₂ := ⟨i * b₂, by linarith⟩
    have hb₂_dvd : b₂ ∣ c₂ * c₁ := ⟨i * b₁, by linarith⟩
    have hgcd₁ : Int.gcd b₁ c₁ = 1 := by
      rw [Int.gcd_comm]
      exact hr₁.gcd_eq_one
    have hgcd₂ : Int.gcd b₂ c₂ = 1 := by
      rw [Int.gcd_comm]
      exact hr₂.gcd_eq_one
    exact ⟨Int.dvd_of_dvd_mul_right_of_gcd_one hb₁_dvd hgcd₁,
      Int.dvd_of_dvd_mul_right_of_gcd_one hb₂_dvd hgcd₂⟩
  · rintro ⟨⟨a, ha⟩, ⟨d, hd⟩⟩
    refine ⟨a * d, ?_⟩
    rw [hr₁.eq_div, hr₂.eq_div, ha, hd]
    push_cast
    field_simp [hb₁q, hb₂q]

/-- For two proper rationals `r₁ = c₁ / b₁` and `r₂ = c₂ / b₂` in standard form, their product
`r₁ * r₂` is a proper rational if and only if `b₁` does not divide `c₂` or `b₂` does not divide
`c₁`. -/
theorem mul_isProperRational_iff {r₁ r₂ : ℚ} {c₁ b₁ c₂ b₂ : ℤ}
    (hr₁ : IsStandardForm r₁ c₁ b₁) (hr₂ : IsStandardForm r₂ c₂ b₂) :
    IsProperRational (r₁ * r₂) ↔ ¬ b₁ ∣ c₂ ∨ ¬ b₂ ∣ c₁ := by
  rw [isProperRational_iff_not_exists_int, mul_isInteger_iff hr₁ hr₂, not_and_or]

/-- If both the sum and the product of two rational numbers are integers, then both rational
numbers are integers. -/
theorem isInteger_of_add_and_mul_isInteger {r₁ r₂ : ℚ}
    (hadd : ∃ i₁ : ℤ, r₁ + r₂ = (i₁ : ℚ))
    (hmul : ∃ i₂ : ℤ, r₁ * r₂ = (i₂ : ℚ)) :
    (∃ k₁ : ℤ, r₁ = (k₁ : ℚ)) ∧ (∃ k₂ : ℤ, r₂ = (k₂ : ℚ)) := by
  obtain ⟨i₁, hi₁⟩ := hadd
  obtain ⟨i₂, hi₂⟩ := hmul
  rcases isInteger_or_isProperRational r₁ with ⟨k₁, hk₁⟩ | hr₁
  · exact ⟨⟨k₁, hk₁⟩, ⟨i₁ - k₁, by push_cast; linarith⟩⟩
  · rcases isInteger_or_isProperRational r₂ with ⟨k₂, hk₂⟩ | hr₂
    · exact ⟨⟨i₁ - k₂, by push_cast; linarith⟩, ⟨k₂, hk₂⟩⟩
    · exfalso
      obtain ⟨c₁, b₁, hs₁⟩ := exists_standardForm hr₁
      obtain ⟨c₂, b₂, hs₂⟩ := exists_standardForm hr₂
      have hEq6a : c₁ * b₂ + c₂ * b₁ = i₁ * b₁ * b₂ := add_eq_int_clear_den hs₁ hs₂ hi₁
      have hEq6b : c₁ * c₂ = i₂ * b₁ * b₂ := mul_eq_int_clear_den hs₁ hs₂ hi₂
      have hb₁_dvd_c₁b₂ : b₁ ∣ c₁ * b₂ := ⟨i₁ * b₂ - c₂, by linarith⟩
      have hgcd₁ : Int.gcd b₁ c₁ = 1 := by
        rw [Int.gcd_comm]
        exact hs₁.gcd_eq_one
      have hb₁_dvd_b₂ : b₁ ∣ b₂ := Int.dvd_of_dvd_mul_right_of_gcd_one hb₁_dvd_c₁b₂ hgcd₁
      have hb₂_dvd_c₂b₁ : b₂ ∣ c₂ * b₁ := ⟨i₁ * b₁ - c₁, by linarith⟩
      have hgcd₂ : Int.gcd b₂ c₂ = 1 := by
        rw [Int.gcd_comm]
        exact hs₂.gcd_eq_one
      have hb₂_dvd_b₁ : b₂ ∣ b₁ := Int.dvd_of_dvd_mul_right_of_gcd_one hb₂_dvd_c₂b₁ hgcd₂
      have hb_eq : b₁ = b₂ :=
        Int.dvd_antisymm (le_of_lt hs₁.den_pos) (le_of_lt hs₂.den_pos) hb₁_dvd_b₂ hb₂_dvd_b₁
      have hEq7 : c₁ * c₂ = i₂ * b₁ ^ 2 := by
        rw [hEq6b, ← hb_eq]
        ring
      have hb₁_dvd_c₁c₂ : b₁ ∣ c₁ * c₂ := ⟨i₂ * b₁, by linarith⟩
      have hb₁_dvd_c₂ : b₁ ∣ c₂ := Int.dvd_of_dvd_mul_right_of_gcd_one hb₁_dvd_c₁c₂ hgcd₁
      have hgcd_b₁_c₂ : Int.gcd b₁ c₂ = 1 := hb_eq ▸ hgcd₂
      have hnat_dvd : b₁.natAbs ∣ Int.gcd b₁ c₂ :=
        Nat.dvd_gcd (dvd_refl _) (Int.natAbs_dvd_natAbs.mpr hb₁_dvd_c₂)
      rw [hgcd_b₁_c₂] at hnat_dvd
      have hb₁_le : b₁.natAbs ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hnat_dvd
      have hb₁_ge := hs₁.two_le_den
      omega

/-- There do not exist two proper rational numbers whose sum and product are both integers. -/
theorem not_exists_properRationals_add_and_mul_isInteger :
    ¬ ∃ r₁ r₂ : ℚ, IsProperRational r₁ ∧ IsProperRational r₂ ∧
      (∃ i₁ : ℤ, r₁ + r₂ = (i₁ : ℚ)) ∧ (∃ i₂ : ℤ, r₁ * r₂ = (i₂ : ℚ)) := by
  rintro ⟨r₁, r₂, hr₁, _hr₂, hadd, hmul⟩
  obtain ⟨hk₁, _hk₂⟩ := isInteger_of_add_and_mul_isInteger hadd hmul
  exact (isProperRational_iff_not_exists_int r₁).mp hr₁ hk₁

/-- The monic quadratic integer polynomial `X ^ 2 - i₁ * X + i₂` whose roots are two numbers
with sum `i₁` and product `i₂`. -/
noncomputable def quadraticIntPoly (i₁ i₂ : ℤ) : Polynomial ℤ :=
  Polynomial.X ^ 2 - Polynomial.C i₁ * Polynomial.X + Polynomial.C i₂

theorem quadraticIntPoly_def (i₁ i₂ : ℤ) :
    quadraticIntPoly i₁ i₂ =
      Polynomial.X ^ 2 - Polynomial.C i₁ * Polynomial.X + Polynomial.C i₂ := by rfl

/-- The quadratic integer polynomial `X ^ 2 - i₁ * X + i₂` is monic. -/
theorem quadraticIntPoly_monic (i₁ i₂ : ℤ) : (quadraticIntPoly i₁ i₂).Monic := by
  rw [quadraticIntPoly_def]
  have hdeg_lin :
      (Polynomial.C i₁ * Polynomial.X).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
    have h1 : (Polynomial.C i₁ * Polynomial.X).degree ≤ 1 := by
      calc
        (Polynomial.C i₁ * Polynomial.X).degree
            ≤ (Polynomial.C i₁).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ = 1 := by norm_num
    have h2 : (Polynomial.X ^ 2 : Polynomial ℤ).degree = 2 := by simp
    exact lt_of_le_of_lt h1 (by rw [h2]; decide)
  have hsub : (Polynomial.X ^ 2 - Polynomial.C i₁ * Polynomial.X).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left hdeg_lin
  have hdeg_c :
      (Polynomial.C i₂).degree < (Polynomial.X ^ 2 - Polynomial.C i₁ * Polynomial.X).degree := by
    have hdeg_sub :
        (Polynomial.X ^ 2 - Polynomial.C i₁ * Polynomial.X).degree =
          (Polynomial.X ^ 2 : Polynomial ℤ).degree :=
      Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lin
    have h2 : (Polynomial.X ^ 2 : Polynomial ℤ).degree = 2 := by simp
    exact lt_of_le_of_lt Polynomial.degree_C_le (by rw [hdeg_sub, h2]; decide)
  exact hsub.add_of_left hdeg_c

/-- Evaluation of `quadraticIntPoly i₁ i₂` in any commutative ring `R` via `Polynomial.aeval`. -/
@[simp]
theorem aeval_quadraticIntPoly {R : Type*} [CommRing R] (i₁ i₂ : ℤ) (x : R) :
    Polynomial.aeval x (quadraticIntPoly i₁ i₂) = x ^ 2 - (i₁ : R) * x + (i₂ : R) := by
  rw [quadraticIntPoly_def]
  simp

/-- Over `ℚ`, `quadraticIntPoly (r₁ + r₂) (r₁ * r₂)` factors as `(X - r₁) * (X - r₂)`. -/
theorem map_quadraticIntPoly_eq_mul {r₁ r₂ : ℚ} {i₁ i₂ : ℤ}
    (hadd : r₁ + r₂ = (i₁ : ℚ)) (hmul : r₁ * r₂ = (i₂ : ℚ)) :
    Polynomial.map (Int.castRingHom ℚ) (quadraticIntPoly i₁ i₂) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
  rw [quadraticIntPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom]
  rw [← hadd, ← hmul]
  simp only [map_add, map_mul]
  ring

/-- Every rational root of a monic polynomial with integer coefficients is an integer. -/
theorem isInteger_of_monic_intPoly_rat_root {p : Polynomial ℤ} (hp : p.Monic)
    {r : ℚ} (hr : Polynomial.aeval r p = 0) :
    ∃ k : ℤ, r = (k : ℚ) := by
  obtain ⟨k, hk⟩ := isInteger_of_is_root_of_monic hp hr
  exact ⟨k, hk.symm⟩

/-- Every real root of a monic polynomial with integer coefficients is either irrational or an
integer. -/
theorem irrational_or_isInteger_of_monic_intPoly_real_root {p : Polynomial ℤ} (hp : p.Monic)
    {x : ℝ} (hx : Polynomial.aeval x p = 0) :
    Irrational x ∨ ∃ n : ℤ, x = (n : ℝ) := by
  by_cases hirr : Irrational x
  · exact Or.inl hirr
  · right
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
    have hq_root : Polynomial.aeval q p = 0 := by
      have hcast : ((Polynomial.aeval q p : ℚ) : ℝ) = 0 := by
        have hcomp : Polynomial.aeval (q : ℝ) p = ((Polynomial.aeval q p : ℚ) : ℝ) := by
          simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℚ ℝ) q p
        rw [← hcomp, ← hq, hx]
      exact Rat.cast_eq_zero.mp hcast
    obtain ⟨k, hk⟩ := isInteger_of_monic_intPoly_rat_root hp hq_root
    exact ⟨k, by rw [hq, hk]; simp⟩

/-- Alternative proof via the Rational Root Theorem that two rational numbers whose sum and
product are integers must themselves be integers. -/
theorem isInteger_of_add_and_mul_isInteger_via_rationalRoot {r₁ r₂ : ℚ}
    (hadd : ∃ i₁ : ℤ, r₁ + r₂ = (i₁ : ℚ))
    (hmul : ∃ i₂ : ℤ, r₁ * r₂ = (i₂ : ℚ)) :
    (∃ k₁ : ℤ, r₁ = (k₁ : ℚ)) ∧ (∃ k₂ : ℤ, r₂ = (k₂ : ℚ)) := by
  obtain ⟨i₁, hi₁⟩ := hadd
  obtain ⟨i₂, hi₂⟩ := hmul
  have hmonic : (quadraticIntPoly i₁ i₂).Monic := quadraticIntPoly_monic i₁ i₂
  have hroot₁ : Polynomial.aeval r₁ (quadraticIntPoly i₁ i₂) = 0 := by
    rw [aeval_quadraticIntPoly, ← hi₁, ← hi₂]
    ring
  have hroot₂ : Polynomial.aeval r₂ (quadraticIntPoly i₁ i₂) = 0 := by
    rw [aeval_quadraticIntPoly, ← hi₁, ← hi₂]
    ring
  exact ⟨isInteger_of_monic_intPoly_rat_root hmonic hroot₁,
    isInteger_of_monic_intPoly_rat_root hmonic hroot₂⟩

/-- Alternative proof via the Rational Root Theorem that there do not exist two proper rational
numbers whose sum and product are both integers. -/
theorem not_exists_properRationals_add_and_mul_isInteger_via_rationalRoot :
    ¬ ∃ r₁ r₂ : ℚ, IsProperRational r₁ ∧ IsProperRational r₂ ∧
      (∃ i₁ : ℤ, r₁ + r₂ = (i₁ : ℚ)) ∧ (∃ i₂ : ℤ, r₁ * r₂ = (i₂ : ℚ)) := by
  rintro ⟨r₁, r₂, hr₁, _hr₂, hadd, hmul⟩
  obtain ⟨hk₁, _hk₂⟩ := isInteger_of_add_and_mul_isInteger_via_rationalRoot hadd hmul
  exact (isProperRational_iff_not_exists_int r₁).mp hr₁ hk₁

end Papers.arxiv_1109_6820
