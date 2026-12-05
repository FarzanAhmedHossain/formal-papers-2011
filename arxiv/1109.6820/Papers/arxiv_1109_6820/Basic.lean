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

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Image
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper Rational Numbers, Standard Form, and Reciprocals

Formalizes Sections 1 and 2 of Konstantine Zelator, *Properties of proper rational numbers*
(`arXiv:1109.6820v1`): the notion of a proper rational number, existence and uniqueness of its
standard form `c / b` with `Int.gcd c b = 1` and `2 ≤ b`, and the classification of the
reciprocal of a proper rational number.

## Main declarations

- `Papers.arxiv_1109_6820.IsProperRational`: predicate characterizing rational numbers that are
  not integers.
- `Papers.arxiv_1109_6820.IsStandardForm`: predicate characterizing a standard-form
  representation `r = c / b` with `Int.gcd c b = 1` and `2 ≤ b`.
- `Papers.arxiv_1109_6820.exists_standardForm`: existence of a standard form for every proper
  rational number.
- `Papers.arxiv_1109_6820.inv_isInteger_of_abs_num_eq_one`,
  `Papers.arxiv_1109_6820.inv_isProperRational_pos_of_two_le_num`,
  `Papers.arxiv_1109_6820.inv_isProperRational_neg_standardForm`: classification of the
  reciprocal of a proper rational number according to its standard-form numerator.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1109.6820v1`):
- Definition 1 (`main.tex:36-37`): `IsProperRational`.
- Proposition 1 (`main.tex:46-60`): `exists_standardForm`.
- Definition 2 (`main.tex:64-66`): `IsStandardForm`.
- Theorem 1 (`main.tex:72-85`): `inv_isInteger_of_abs_num_eq_one`,
  `inv_isProperRational_pos_of_two_le_num`, and `inv_isProperRational_neg_standardForm`.
-/

public section

namespace Papers.arxiv_1109_6820

/-- A rational number is proper if it is not an integer. -/
def IsProperRational (r : ℚ) : Prop :=
  ¬ ∃ n : ℤ, r = (n : ℚ)

theorem isProperRational_def (r : ℚ) :
    IsProperRational r = ¬ ∃ n : ℤ, r = (n : ℚ) := by rfl

@[simp]
theorem isProperRational_iff (r : ℚ) :
    IsProperRational r ↔ ∀ n : ℤ, r ≠ (n : ℚ) := by
  rw [isProperRational_def, not_exists]

theorem isProperRational_iff_not_exists_int (r : ℚ) :
    IsProperRational r ↔ ¬ ∃ n : ℤ, r = (n : ℚ) := by rfl

theorem isProperRational_iff_not_mem_range_intCast (r : ℚ) :
    IsProperRational r ↔ r ∉ Set.range (Int.cast : ℤ → ℚ) := by
  simp only [isProperRational_iff_not_exists_int, Set.mem_range, eq_comm]

theorem not_isProperRational_iff (r : ℚ) :
    ¬ IsProperRational r ↔ ∃ n : ℤ, r = (n : ℚ) := by
  rw [isProperRational_iff_not_exists_int, not_not]

theorem not_isProperRational_intCast (n : ℤ) : ¬ IsProperRational (n : ℚ) := by
  intro h
  exact h ⟨n, rfl⟩

/-- Every rational number is either an integer or a proper rational number. -/
theorem isInteger_or_isProperRational (r : ℚ) :
    (∃ n : ℤ, r = (n : ℚ)) ∨ IsProperRational r := by
  exact em _

/-- A proper rational number is nonzero. -/
theorem IsProperRational.ne_zero {r : ℚ} (hr : IsProperRational r) : r ≠ 0 := by
  intro h0
  exact hr ⟨0, by simp [h0]⟩

/-- A rational number is proper if and only if its reduced denominator is not `1`. -/
theorem isProperRational_iff_den_ne_one (r : ℚ) :
    IsProperRational r ↔ r.den ≠ 1 := by
  rw [isProperRational_iff_not_exists_int, not_iff_not]
  constructor
  · rintro ⟨n, rfl⟩
    exact Rat.den_intCast n
  · intro hden
    exact ⟨r.num, (Rat.den_eq_one_iff r).mp hden |>.symm⟩

/-- A rational number is proper if and only if its reduced denominator is at least `2`. -/
theorem isProperRational_iff_two_le_den (r : ℚ) :
    IsProperRational r ↔ 2 ≤ r.den := by
  rw [isProperRational_iff_den_ne_one]
  have hpos : 0 < r.den := r.pos
  omega

/-- A rational number `r` is in standard form `(c, b)` if `r = c / b` with relatively prime
integers `c` and `b` and `2 ≤ b`. -/
def IsStandardForm (r : ℚ) (c b : ℤ) : Prop :=
  r = (c : ℚ) / (b : ℚ) ∧ Int.gcd c b = 1 ∧ 2 ≤ b

theorem isStandardForm_def (r : ℚ) (c b : ℤ) :
    IsStandardForm r c b = (r = (c : ℚ) / (b : ℚ) ∧ Int.gcd c b = 1 ∧ 2 ≤ b) := by rfl

theorem isStandardForm_iff (r : ℚ) (c b : ℤ) :
    IsStandardForm r c b ↔ r = (c : ℚ) / (b : ℚ) ∧ Int.gcd c b = 1 ∧ 2 ≤ b := by rfl

theorem IsStandardForm.eq_div {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    r = (c : ℚ) / (b : ℚ) := by
  exact h.1

theorem IsStandardForm.gcd_eq_one {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    Int.gcd c b = 1 := by
  exact h.2.1

theorem IsStandardForm.two_le_den {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    2 ≤ b := by
  exact h.2.2

theorem IsStandardForm.den_pos {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    0 < b := by
  have := h.two_le_den
  omega

theorem IsStandardForm.den_ne_zero {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    b ≠ 0 :=
  ne_of_gt h.den_pos

/-- The numerator in any standard form is nonzero. -/
theorem IsStandardForm.num_ne_zero {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    c ≠ 0 := by
  intro hc
  have hgcd : Int.gcd 0 b = 1 := hc ▸ h.gcd_eq_one
  rw [Int.gcd_zero_left] at hgcd
  have hb := h.two_le_den
  omega

/-- Any rational number admitting a standard form is nonzero. -/
theorem IsStandardForm.ne_zero {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    r ≠ 0 := by
  rw [h.eq_div]
  exact div_ne_zero (Int.cast_ne_zero.mpr h.num_ne_zero) (Int.cast_ne_zero.mpr h.den_ne_zero)

/-- Any rational number admitting a standard form is a proper rational number. -/
theorem IsStandardForm.isProperRational {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    IsProperRational r := by
  rintro ⟨k, hk⟩
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.den_ne_zero
  have hcb : (c : ℚ) = (k : ℚ) * (b : ℚ) := by
    have h1 : (c : ℚ) / (b : ℚ) = (k : ℚ) := h.eq_div.symm.trans hk
    exact (div_eq_iff hbq).mp h1
  have hcz : c = k * b := by exact_mod_cast hcb
  have hbdvd : b ∣ c := ⟨k, by rw [hcz, mul_comm]⟩
  have hnatdvd : b.natAbs ∣ c.natAbs := Int.natAbs_dvd_natAbs.mpr hbdvd
  have hgdvd : b.natAbs ∣ Int.gcd c b := Nat.dvd_gcd hnatdvd (dvd_refl _)
  rw [h.gcd_eq_one] at hgdvd
  have hb1 : b.natAbs ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hgdvd
  have hb2 := h.two_le_den
  omega

/-- The standard-form numerator coincides with `Rat.num`. -/
theorem IsStandardForm.num_eq {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    c = r.num := by
  have hcop : Nat.Coprime c.natAbs b.natAbs := by
    rw [Nat.Coprime, ← Int.gcd_def]
    exact h.gcd_eq_one
  have hnum := Rat.num_div_eq_of_coprime h.den_pos hcop
  rw [← h.eq_div] at hnum
  exact hnum.symm

/-- The standard-form denominator coincides with `Rat.den`. -/
theorem IsStandardForm.den_eq {r : ℚ} {c b : ℤ} (h : IsStandardForm r c b) :
    b = (r.den : ℤ) := by
  have hcop : Nat.Coprime c.natAbs b.natAbs := by
    rw [Nat.Coprime, ← Int.gcd_def]
    exact h.gcd_eq_one
  have hden := Rat.den_div_eq_of_coprime h.den_pos hcop
  rw [← h.eq_div] at hden
  exact hden.symm

/-- The standard form of a proper rational number is unique. -/
theorem IsStandardForm.unique {r : ℚ} {c₁ b₁ c₂ b₂ : ℤ}
    (h₁ : IsStandardForm r c₁ b₁) (h₂ : IsStandardForm r c₂ b₂) :
    c₁ = c₂ ∧ b₁ = b₂ :=
  ⟨h₁.num_eq.trans h₂.num_eq.symm, h₁.den_eq.trans h₂.den_eq.symm⟩

/-- For a proper rational number `r`, `(r.num, r.den)` is a standard form of `r`. -/
theorem isStandardForm_num_den {r : ℚ} (hr : IsProperRational r) :
    IsStandardForm r r.num r.den := by
  refine ⟨(Rat.num_div_den r).symm, ?_, ?_⟩
  · rw [Int.gcd_def, Int.natAbs_natCast]
    exact r.reduced
  · have hden : 2 ≤ r.den := (isProperRational_iff_two_le_den r).mp hr
    exact_mod_cast hden

private lemma exists_pos_ratio_of_pos {r : ℚ} (hr : 0 < r) :
    ∃ A B : ℤ, 0 < A ∧ 0 < B ∧ r = (A : ℚ) / (B : ℚ) := by
  refine ⟨r.num, (r.den : ℤ), Rat.num_pos.mpr hr, Int.natCast_pos.mpr r.pos, ?_⟩
  exact (Rat.num_div_den r).symm

private lemma reduce_pos_ratio {r : ℚ} {A B : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hr : r = (A : ℚ) / (B : ℚ)) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ Int.gcd a b = 1 ∧ r = (a : ℚ) / (b : ℚ) := by
  have hgpos : 0 < Int.gcd A B := Int.gcd_pos_of_ne_zero_left B (ne_of_gt hA)
  obtain ⟨a, b, hgcd, hAg, hBg⟩ := Int.exists_gcd_one hgpos
  set g : ℕ := Int.gcd A B
  have hgpos' : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hgpos
  have ha : 0 < a := by nlinarith
  have hb : 0 < b := by nlinarith
  have hgq : ((g : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hgpos')
  refine ⟨a, b, ha, hb, hgcd, ?_⟩
  rw [hr, hAg, hBg]
  push_cast
  exact mul_div_mul_right (a : ℚ) (b : ℚ) hgq

/-- Every proper rational number can be written in standard form `r = c / b` with relatively
prime integers `c` and `b` and `2 ≤ b`. -/
theorem exists_standardForm {r : ℚ} (hr : IsProperRational r) :
    ∃ c b : ℤ, IsStandardForm r c b := by
  have hr0 : r ≠ 0 := hr.ne_zero
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · have hpos' : 0 < -r := neg_pos.mpr hneg
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_pos_ratio_of_pos hpos'
    obtain ⟨a, b, _ha, hb, hgcd, hab⟩ := reduce_pos_ratio hA hB hAB
    have hr_eq : r = ((-a : ℤ) : ℚ) / (b : ℚ) := by
      have h1 : r = -((a : ℚ) / (b : ℚ)) := by linarith
      rw [h1, Int.cast_neg, neg_div]
    have hgcd' : Int.gcd (-a) b = 1 := by
      rw [Int.gcd_def, Int.natAbs_neg, ← Int.gcd_def]
      exact hgcd
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb1 : b = 1 := by omega
      apply hr
      refine ⟨-a, ?_⟩
      rw [hr_eq, hb1]
      simp
    exact ⟨-a, b, hr_eq, hgcd', hb2⟩
  · obtain ⟨A, B, hA, hB, hAB⟩ := exists_pos_ratio_of_pos hpos
    obtain ⟨a, b, _ha, hb, hgcd, hab⟩ := reduce_pos_ratio hA hB hAB
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb1 : b = 1 := by omega
      apply hr
      refine ⟨a, ?_⟩
      rw [hab, hb1]
      simp
    exact ⟨a, b, hab, hgcd, hb2⟩

/-- If `r = c / b` is a proper rational in standard form with `|c| = 1`, then its reciprocal
`r⁻¹ = b / c` is an integer. -/
theorem inv_isInteger_of_abs_num_eq_one {r : ℚ} {c b : ℤ}
    (hr : IsStandardForm r c b) (hc : |c| = 1) :
    r⁻¹ = (b : ℚ) / (c : ℚ) ∧ ∃ k : ℤ, r⁻¹ = (k : ℚ) := by
  have hinv : r⁻¹ = (b : ℚ) / (c : ℚ) := by
    rw [hr.eq_div, inv_div]
  refine ⟨hinv, ?_⟩
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc with rfl | rfl
  · exact ⟨b, by rw [hinv]; push_cast; ring⟩
  · exact ⟨-b, by rw [hinv]; push_cast; ring⟩

/-- If `r = c / b` is a proper rational in standard form with `2 ≤ c`, then its reciprocal `r⁻¹`
is a positive proper rational number. -/
theorem inv_isProperRational_pos_of_two_le_num {r : ℚ} {c b : ℤ}
    (hr : IsStandardForm r c b) (hc : 2 ≤ c) :
    IsProperRational r⁻¹ ∧ 0 < r⁻¹ := by
  have hinv_eq : r⁻¹ = (b : ℚ) / (c : ℚ) := by
    rw [hr.eq_div, inv_div]
  have hstd : IsStandardForm r⁻¹ b c := by
    refine ⟨hinv_eq, ?_, hc⟩
    rw [Int.gcd_comm]
    exact hr.gcd_eq_one
  refine ⟨hstd.isProperRational, ?_⟩
  rw [hinv_eq]
  have hb : (0 : ℚ) < (b : ℚ) := Int.cast_pos.mpr hr.den_pos
  have hc' : (0 : ℚ) < (c : ℚ) := Int.cast_pos.mpr (by omega)
  exact div_pos hb hc'

/-- If `r = c / b` is a proper rational in standard form with `2 ≤ |c|` and `c < 0`, then its
reciprocal `r⁻¹` is a negative proper rational number whose standard form is `(-b) / |c|`. -/
theorem inv_isProperRational_neg_standardForm {r : ℚ} {c b : ℤ}
    (hr : IsStandardForm r c b) (hc_abs : 2 ≤ |c|) (hc_neg : c < 0) :
    IsProperRational r⁻¹ ∧ r⁻¹ < 0 ∧ IsStandardForm r⁻¹ (-b) |c| := by
  have habs : |c| = -c := abs_of_neg hc_neg
  have hinv_eq : r⁻¹ = ((-b : ℤ) : ℚ) / ((|c| : ℤ) : ℚ) := by
    rw [hr.eq_div, inv_div, habs]
    push_cast
    rw [neg_div_neg_eq]
  have hgcd : Int.gcd (-b) |c| = 1 := by
    rw [habs, Int.gcd_def, Int.natAbs_neg, Int.natAbs_neg, ← Int.gcd_def, Int.gcd_comm]
    exact hr.gcd_eq_one
  have hstd : IsStandardForm r⁻¹ (-b) |c| := ⟨hinv_eq, hgcd, hc_abs⟩
  have hneg : r⁻¹ < 0 := by
    rw [hinv_eq]
    have hnum : ((-b : ℤ) : ℚ) < 0 := by
      have : -b < 0 := by have := hr.den_pos; omega
      exact Int.cast_lt_zero.mpr this
    have hden : (0 : ℚ) < ((|c| : ℤ) : ℚ) := Int.cast_pos.mpr (by omega)
    exact div_neg_of_neg_of_pos hnum hden
  exact ⟨hstd.isProperRational, hneg, hstd⟩

end Papers.arxiv_1109_6820
