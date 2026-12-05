module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqin Zhou, Jun Liu, Wanquan Liu,
   "Characterization of $2^n$-periodic binary sequences with fixed 3-error or 4-error linear
   complexity", arXiv:1112.6047, https://arxiv.org/abs/1112.6047. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1112_6047.Defs
public import Papers.arxiv_1112_6047.QuotientFramework
public import Papers.arxiv_1112_6047.DyadicMaps
public import Papers.arxiv_1112_6047.DyadicCounting
public import Mathlib.Data.Rat.Defs
import Papers.arxiv_1112_6047.Preliminaries
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Rat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3.9: Verbatim Formulas, Algebraic Equivalence, and Weight-0 Fiber

This module defines the verbatim rational auxiliary expressions $F4, F6, F7, F8, F10, F11, F13,
F14, F17, F18, F19, F22, F23, F25, F26, F27$ and the bracketed coefficient of Lemma 3.9
(`main.tex:789-819`), proves the exact algebraic identity equating `lem39Coeff n m j` to our
dyadic fiber decomposition (`lem39Coeff_eq_dyadic`), introduces the additive projections
`(lem39Alpha, lem39Beta, lem39F, lem39Gamma)` at $d = 2^{t_1} + 2^{t_2}$, and evaluates the
weight-$0$ fiber of `ballEven k 4`.
-/

namespace Papers.arxiv_1112_6047

public section

/-! ### Verbatim rational definitions of `F4`–`F27` and `lem39Coeff` (`main.tex:793-819`) -/

/-- Term $F4$ from Lemma 3.9 (`main.tex:801`). -/
def lem39F4 (n m j : ℕ) : ℚ :=
  (2 ^ (n + 2 * m + j - 6) : ℚ) + (2 ^ (n + m - 4) : ℚ) + (2 ^ (n + j - 4) : ℚ) +
    3 * (2 ^ (n + m + j - 4) : ℚ)

/-- Term $F6$ from Lemma 3.9 (`main.tex:802`). -/
def lem39F6 (n k : ℕ) : ℚ := (2 ^ (n + k - 4) : ℚ)

/-- Term $F7$ from Lemma 3.9 (`main.tex:802`). -/
def lem39F7 (n m k : ℕ) : ℚ := 3 * (2 ^ (n + m + k - 4) : ℚ)

/-- Term $F8$ from Lemma 3.9 (`main.tex:802`). -/
def lem39F8 (n m k : ℕ) : ℚ := (2 ^ (n + 2 * m + k - 6) : ℚ)

/-- Term $F10$ from Lemma 3.9 (`main.tex:804`). -/
def lem39F10 (n : ℕ) : ℚ := (2 ^ (n - 1) : ℚ)

/-- Term $F11$ from Lemma 3.9 (`main.tex:804`). -/
def lem39F11 (n m : ℕ) : ℚ :=
  (2 ^ (n - m + 1) : ℚ) * ((2 ^ (m - 1)).choose 2 : ℚ) - (2 ^ (n - 1) : ℚ)

/-- Term $F13$ from Lemma 3.9 (`main.tex:805`). -/
def lem39F13 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m + 1)).choose 2 : ℚ) * ((2 : ℕ).choose 1 : ℚ) * (2 ^ (m - 2) : ℚ) *
    ((2 ^ (m - 1) : ℚ) - 2) * (2 ^ (m - 1) : ℚ)

/-- Term $F14$ from Lemma 3.9 (`main.tex:807`). -/
def lem39F14 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m + 1)).choose 2 : ℚ) * (((2 ^ (m - 1) : ℚ) - 4) / 3) *
    ((2 ^ (m - 1) : ℚ) - 2) * (2 ^ (2 * m - 2) : ℚ)

/-- Term $F17$ from Lemma 3.9 (`main.tex:808`). -/
def lem39F17 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m + 1)).choose 2 : ℚ) * ((2 : ℕ).choose 1 : ℚ) * (2 ^ (m - 2) : ℚ) *
    (((2 ^ (m - 1)).choose 2 : ℚ) - (2 ^ (m - 2) : ℚ))

/-- Term $F18$ from Lemma 3.9 (`main.tex:809`). -/
def lem39F18 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m + 1)).choose 2 : ℚ) *
    (((2 ^ (m - 1)).choose 2 : ℚ) - (2 ^ (m - 2) : ℚ)) ^ 2

/-- Term $F19$ from Lemma 3.9 (`main.tex:811-812`). -/
def lem39F19 (n m j : ℕ) : ℚ :=
  ((2 ^ (n - m + 1)).choose 2 : ℚ) * (((2 ^ (m - 1)).choose 2 : ℚ) ^ 2)
    - (2 ^ (n + m - 4) : ℚ)
    - (∑ k ∈ Finset.Icc (m + 1) j, (2 ^ (n + k - 4) : ℚ))
    - lem39F17 n m - lem39F18 n m

/-- Term $F22$ from Lemma 3.9 (`main.tex:813`). -/
def lem39F22 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m + 1)).choose 3 : ℚ) * ((3 : ℕ).choose 1 : ℚ) *
    (((2 ^ (m - 1)).choose 2 : ℚ) - (2 ^ (m - 2) : ℚ)) * ((2 ^ (m - 1) : ℚ) ^ 2)

/-- Term $F23$ from Lemma 3.9 (`main.tex:815-816`). -/
def lem39F23 (n m j : ℕ) : ℚ :=
  ((2 ^ (n - m + 1)).choose 3 : ℚ) * ((3 : ℕ).choose 1 : ℚ) *
      ((2 ^ (m - 1)).choose 2 : ℚ) * ((2 ^ (m - 1) : ℚ) ^ 2)
    - 3 * (∑ k ∈ Finset.Icc (m + 1) j, (2 ^ (n + m + k - 4) : ℚ))
    - lem39F22 n m

/-- Term $F25$ from Lemma 3.9 (`main.tex:817`). -/
def lem39F25 (n m : ℕ) : ℚ :=
  (2 ^ (n - m + 1) : ℚ) * ((2 ^ (m - 2)).choose 2 : ℚ)

/-- Term $F26$ from Lemma 3.9 (`main.tex:818`). -/
def lem39F26 (n m : ℕ) : ℚ :=
  (2 ^ (n - m + 1) : ℚ) * (2 ^ (m - 2) : ℚ) *
    (((2 ^ (m - 1) - 2).choose 2 : ℚ) - ((2 ^ (m - 2) : ℚ) - 1))

/-- Term $F27$ from Lemma 3.9 (`main.tex:819`). -/
def lem39F27 (n m : ℕ) : ℚ :=
  (2 ^ (n - m + 1) : ℚ) * ((2 ^ (m - 1)).choose 4 : ℚ) - lem39F25 n m - lem39F26 n m

/-- Bracketed coefficient of Lemma 3.9 (`main.tex:794-798`). -/
def lem39Coeff (n m j : ℕ) : ℚ :=
  1 + ((2 ^ n).choose 2 : ℚ) + ((2 ^ n).choose 4 : ℚ) - lem39F4 n m j
    - (∑ k ∈ Finset.Ico (m + 1) j,
        (((2 ^ (2 * m - 3) : ℚ) - 1) / (2 ^ (2 * m - 3) : ℚ) * lem39F6 n k +
          ((2 ^ (m - 1) : ℚ) - 1) / (2 ^ (m - 1) : ℚ) * lem39F7 n m k +
          lem39F8 n m k / 2))
    - ((2 ^ (m - 2) : ℚ) - 1) / (2 ^ (m - 2) : ℚ) * lem39F10 n
    - lem39F11 n m / 2 - lem39F13 n m - (3 : ℚ) / 4 * lem39F14 n m
    - ((2 ^ (m - 1) : ℚ) - 1) / (2 ^ (m - 1) : ℚ) * lem39F17 n m
    - (3 : ℚ) / 4 * lem39F18 n m
    - ((2 ^ (2 * m - 4) : ℚ) - 1) / (2 ^ (2 * m - 4) : ℚ) * lem39F19 n m j
    - lem39F22 n m / 2
    - ((2 ^ (m - 2) : ℚ) - 1) / (2 ^ (m - 2) : ℚ) * lem39F23 n m j
    - lem39F25 n m - lem39F26 n m - (7 : ℚ) / 8 * lem39F27 n m

/-! ### Telescoping geometric sums and rational algebraic identity -/

private lemma rat_choose_two_39 (N : ℕ) :
    (N.choose 2 : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  cases N with
  | zero => simp
  | succ m =>
    have h : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hq : (2 : ℚ) * ((m + 1).choose 2 : ℚ) = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
      exact_mod_cast h
    push_cast at hq ⊢; linarith

private lemma rat_choose_three_39 (N : ℕ) :
    (N.choose 3 : ℚ) = (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) / 6 := by
  have h : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
    have := Nat.descFactorial_eq_factorial_mul_choose N 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
    linarith [show (N - 2) * ((N - 1) * N) = N * (N - 1) * (N - 2) by ring]
  rcases Nat.lt_or_ge N 2 with hlt | hge
  · interval_cases N <;> norm_num [Nat.choose_eq_zero_of_lt]
  · have hq : (6 : ℚ) * (N.choose 3 : ℚ) = (N : ℚ) * ((N - 1 : ℕ) : ℚ) * ((N - 2 : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hge] at hq
    push_cast at hq; linarith

private lemma rat_choose_four_39 (N : ℕ) :
    (N.choose 4 : ℚ) = (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * ((N : ℚ) - 3) / 24 := by
  have h : 24 * N.choose 4 = N * (N - 1) * (N - 2) * (N - 3) := by
    have := Nat.descFactorial_eq_factorial_mul_choose N 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
    linarith [show (N - 3) * ((N - 2) * ((N - 1) * N)) = N * (N - 1) * (N - 2) * (N - 3) by ring]
  rcases Nat.lt_or_ge N 3 with hlt | hge
  · interval_cases N <;> norm_num [Nat.choose_eq_zero_of_lt]
  · have hq : (24 : ℚ) * (N.choose 4 : ℚ) =
        (N : ℚ) * ((N - 1 : ℕ) : ℚ) * ((N - 2 : ℕ) : ℚ) * ((N - 3 : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N),
      Nat.cast_sub hge] at hq
    push_cast at hq; linarith

private lemma sum_two_pow_Ico {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (2 : ℚ) ^ k = (2 : ℚ) ^ b - (2 : ℚ) ^ a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [Finset.sum_Ico_succ_top h, ih, pow_succ]; ring

private lemma sum_two_pow_Icc {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (2 : ℚ) ^ k = (2 : ℚ) ^ (b + 1) - (2 : ℚ) ^ a := by
  have heq : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [heq, sum_two_pow_Ico (by omega)]

/-- Exact algebraic identity equating our closed-form dyadic fiber sum (`f0 + f2 + f4`) to
`lem39Coeff (k + 1) m j`, where `t₁ = k + 1 - m`, `t₂ = k + 1 - j` (`t₂ < t₁`, `t₁ + 2 ≤ k`). -/
theorem lem39Coeff_eq_dyadic {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ + 2 ≤ k) :
    let K₁ : ℕ := 2 ^ t₁
    let K₂ : ℕ := 2 ^ t₂
    let Q : ℕ := 2 ^ (t₁ - t₂)
    let Qh : ℕ := 2 ^ (t₁ - t₂ - 1)
    let S : ℕ := 2 ^ (k - t₁)
    let H : ℕ := 2 ^ (k - t₁ - 1)
    let f0 : ℕ := 1 + 2 * K₁ + 4 * K₂.choose 2 * Q ^ 2 + 2 * (2 * K₂ * Qh.choose 2)
    let f2 : ℕ :=
      4 * K₁ * (2 * K₁ * H.choose 2) +
      (8 * K₁ - 6 * Q) * (K₁ * H ^ 2) +
      (8 * K₁ - 4) * (K₂.choose 2 * Q ^ 2 * S ^ 2) +
      (8 * K₁ - 8) * (2 * K₂ * Qh.choose 2 * S ^ 2) +
      (8 * K₁ - 12) * (K₂ * Qh ^ 2 * S ^ 2)
    let f4 : ℕ :=
      16 * K₁.choose 4 * S ^ 4 +
      (8 * (2 * K₁ * H.choose 2) + 16 * (K₁ * H ^ 2)) * (K₁ - 1).choose 2 * S ^ 2 +
      (4 * K₁.choose 2 * (2 * H.choose 2) ^ 2 +
        8 * K₁.choose 2 * (2 * (2 * H.choose 2) * H ^ 2) +
        16 * K₂.choose 2 * Q ^ 2 * H ^ 4 +
        8 * (2 * K₂ * Qh.choose 2) * H ^ 4) +
      (4 * (2 * K₁ * H.choose 3) + 8 * (2 * K₁ * H.choose 2 * H)) * (K₁ - 1) * S +
      (2 * (2 * K₁ * H.choose 4) + 4 * K₁ * (S.choose 4 - 2 * H.choose 4))
    ((f0 + f2 + f4 : ℕ) : ℚ) = lem39Coeff (k + 1) (k + 1 - t₁) (k + 1 - t₂) := by
  dsimp only
  set m : ℕ := k + 1 - t₁
  set j : ℕ := k + 1 - t₂
  set K₂ : ℚ := (2 ^ t₂ : ℚ)
  set Qh : ℚ := (2 ^ (t₁ - t₂ - 1) : ℚ)
  set H : ℚ := (2 ^ (k - t₁ - 1) : ℚ)
  have hm3 : 3 ≤ m := by omega
  have hmj : m < j := by omega
  have hjn : j ≤ k + 1 := by omega
  have hnm1 : k + 1 - m + 1 = t₁ + 1 := by omega
  have hm1 : m - 1 = k - t₁ := by omega
  have hm2 : m - 2 = k - t₁ - 1 := by omega
  have hH_pos : (H : ℚ) ≠ 0 := by dsimp only [H]; positivity
  -- Bounds for `ℕ` subtraction casts.
  have hK1_ge1 : 1 ≤ 2 ^ t₁ := Nat.one_le_pow _ _ (by norm_num)
  have hK1_ge2 : 2 ≤ 2 ^ t₁ := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ t₁)
  have h8K1_ge6Q : 6 * 2 ^ (t₁ - t₂) ≤ 8 * 2 ^ t₁ := by
    have : 2 ^ (t₁ - t₂) ≤ 2 ^ t₁ := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
    omega
  have h8K1_ge12 : 12 ≤ 8 * 2 ^ t₁ := by omega
  have hS_ge2 : 2 ≤ 2 ^ (k - t₁) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ k - t₁)
  have hS4_ge : 2 * (2 ^ (k - t₁ - 1)).choose 4 ≤ (2 ^ (k - t₁)).choose 4 := by
    have hS2 : 2 ^ (k - t₁) = 2 * 2 ^ (k - t₁ - 1) := by
      conv_lhs => rw [show k - t₁ = (k - t₁ - 1) + 1 by omega, pow_succ']
    rw [hS2]
    have hq : (2 * (2 ^ (k - t₁ - 1)).choose 4 : ℚ) ≤ ((2 * 2 ^ (k - t₁ - 1)).choose 4 : ℚ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, rat_choose_four_39]
      push_cast
      have hH2 : (2 : ℚ) ≤ H := by
        dsimp only [H]
        exact_mod_cast
          (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ k - t₁ - 1) :
            2 ≤ 2 ^ (k - t₁ - 1))
      nlinarith [sq_nonneg (H - 2), mul_nonneg (sub_nonneg.mpr hH2) (sq_nonneg (H - 2)),
        mul_nonneg (sq_nonneg (H - 2)) (sq_nonneg (H - 2))]
    exact_mod_cast hq
  -- Express every geometric sum inside `lem39Coeff`, `lem39F19`, `lem39F23` in closed form.
  have hsum_Icc1 : ∑ i ∈ Finset.Icc (m + 1) j, (2 ^ (k + 1 + i - 4) : ℚ) =
      (2 ^ (k - 3) : ℚ) * ((2 : ℚ) ^ (j + 1) - (2 : ℚ) ^ (m + 1)) := by
    have hterm : ∀ i ∈ Finset.Icc (m + 1) j,
        (2 ^ (k + 1 + i - 4) : ℚ) = (2 ^ (k - 3) : ℚ) * (2 : ℚ) ^ i := by
      intro i _; rw [← pow_add, show k - 3 + i = k + 1 + i - 4 by omega]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_two_pow_Icc (by omega)]
  have hsum_Icc2 : ∑ i ∈ Finset.Icc (m + 1) j, (2 ^ (k + 1 + m + i - 4) : ℚ) =
      (2 ^ (k + m - 3) : ℚ) * ((2 : ℚ) ^ (j + 1) - (2 : ℚ) ^ (m + 1)) := by
    have hterm : ∀ i ∈ Finset.Icc (m + 1) j,
        (2 ^ (k + 1 + m + i - 4) : ℚ) = (2 ^ (k + m - 3) : ℚ) * (2 : ℚ) ^ i := by
      intro i _; rw [← pow_add, show k + m - 3 + i = k + 1 + m + i - 4 by omega]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_two_pow_Icc (by omega)]
  have hsum_Ico :
      ∑ i ∈ Finset.Ico (m + 1) j,
        (((2 ^ (2 * m - 3) : ℚ) - 1) / (2 ^ (2 * m - 3) : ℚ) * lem39F6 (k + 1) i +
          ((2 ^ (m - 1) : ℚ) - 1) / (2 ^ (m - 1) : ℚ) * lem39F7 (k + 1) m i +
          lem39F8 (k + 1) m i / 2) =
      (((2 ^ (2 * m - 3) : ℚ) - 1) / (2 ^ (2 * m - 3) : ℚ) * (2 ^ (k - 3) : ℚ) +
        ((2 ^ (m - 1) : ℚ) - 1) / (2 ^ (m - 1) : ℚ) * (3 * (2 ^ (k + m - 3) : ℚ)) +
        (2 ^ (k + 2 * m - 5) : ℚ) / 2) * ((2 : ℚ) ^ j - (2 : ℚ) ^ (m + 1)) := by
    have hterm : ∀ i ∈ Finset.Ico (m + 1) j,
        (((2 ^ (2 * m - 3) : ℚ) - 1) / (2 ^ (2 * m - 3) : ℚ) * lem39F6 (k + 1) i +
          ((2 ^ (m - 1) : ℚ) - 1) / (2 ^ (m - 1) : ℚ) * lem39F7 (k + 1) m i +
          lem39F8 (k + 1) m i / 2) =
        (((2 ^ (2 * m - 3) : ℚ) - 1) / (2 ^ (2 * m - 3) : ℚ) * (2 ^ (k - 3) : ℚ) +
          ((2 ^ (m - 1) : ℚ) - 1) / (2 ^ (m - 1) : ℚ) * (3 * (2 ^ (k + m - 3) : ℚ)) +
          (2 ^ (k + 2 * m - 5) : ℚ) / 2) * (2 : ℚ) ^ i := by
      intro i _
      unfold lem39F6 lem39F7 lem39F8
      have e1 : (2 : ℚ) ^ (k + 1 + i - 4) = (2 ^ (k - 3) : ℚ) * (2 : ℚ) ^ i := by
        rw [← pow_add, show k - 3 + i = k + 1 + i - 4 by omega]
      have e2 : (2 : ℚ) ^ (k + 1 + m + i - 4) = (2 ^ (k + m - 3) : ℚ) * (2 : ℚ) ^ i := by
        rw [← pow_add, show k + m - 3 + i = k + 1 + m + i - 4 by omega]
      have e3 : (2 : ℚ) ^ (k + 1 + 2 * m + i - 6) = (2 ^ (k + 2 * m - 5) : ℚ) * (2 : ℚ) ^ i := by
        rw [← pow_add, show k + 2 * m - 5 + i = k + 1 + 2 * m + i - 6 by omega]
      rw [e1, e2, e3]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_two_pow_Ico (by omega)]
  -- Express every power of 2 in terms of `K₂, Qh, H`.
  have hQ_q : (2 : ℚ) ^ (t₁ - t₂) = 2 * Qh := by
    rw [show t₁ - t₂ = (t₁ - t₂ - 1) + 1 by omega, pow_succ']
  have hK1_q : (2 : ℚ) ^ t₁ = 2 * K₂ * Qh := by
    rw [show t₁ = 1 + t₂ + (t₁ - t₂ - 1) by omega, pow_add, pow_add, pow_one]
  have hK1s_q : (2 : ℚ) ^ (t₁ + 1) = 4 * K₂ * Qh := by rw [pow_succ, hK1_q]; ring
  have hS_q : (2 : ℚ) ^ (k - t₁) = 2 * H := by
    rw [show k - t₁ = (k - t₁ - 1) + 1 by omega, pow_succ']
  have h2k_q : (2 : ℚ) ^ k = 4 * K₂ * Qh * H := by
    rw [show k = 2 + t₂ + (t₁ - t₂ - 1) + (k - t₁ - 1) by omega, pow_add, pow_add, pow_add]
    dsimp only [K₂, Qh, H]; ring
  have h2k1_q : (2 : ℚ) ^ (k + 1) = 8 * K₂ * Qh * H := by rw [pow_succ, h2k_q]; ring
  have h2m_q : (2 : ℚ) ^ m = 4 * H := by
    rw [show m = 2 + (k - t₁ - 1) by omega, pow_add]; dsimp only [H]; ring
  have h2m1_q : (2 : ℚ) ^ (m + 1) = 8 * H := by rw [pow_succ, h2m_q]; ring
  have h2j_q : (2 : ℚ) ^ j = 8 * Qh * H := by
    rw [show j = 3 + (t₁ - t₂ - 1) + (k - t₁ - 1) by omega, pow_add, pow_add]
    dsimp only [Qh, H]; ring
  have h2j1_q : (2 : ℚ) ^ (j + 1) = 16 * Qh * H := by rw [pow_succ, h2j_q]; ring
  have h2_2m2 : (2 : ℚ) ^ (2 * m - 2) = 4 * H ^ 2 := by
    rw [show 2 * m - 2 = 2 + 2 * (k - t₁ - 1) by omega, pow_add, mul_comm 2 (k - t₁ - 1), pow_mul]
    dsimp only [H]; ring
  have h2_2m3 : (2 : ℚ) ^ (2 * m - 3) = 2 * H ^ 2 := by
    rw [show 2 * m - 3 = 1 + 2 * (k - t₁ - 1) by omega, pow_add, pow_one,
      mul_comm 2 (k - t₁ - 1), pow_mul]
  have h2_2m4 : (2 : ℚ) ^ (2 * m - 4) = H ^ 2 := by
    rw [show 2 * m - 4 = 2 * (k - t₁ - 1) by omega, mul_comm 2 (k - t₁ - 1), pow_mul]
  have h2_k3 : (2 : ℚ) ^ (k - 3) = K₂ * Qh * H / 2 := by
    have : (2 : ℚ) ^ k = 8 * (2 : ℚ) ^ (k - 3) := by
      rw [show k = 3 + (k - 3) by omega, pow_add]; norm_num
    linarith [h2k_q]
  have h2_km3 : (2 : ℚ) ^ (k + m - 3) = 2 * K₂ * Qh * H ^ 2 := by
    rw [show k + m - 3 = 1 + t₂ + (t₁ - t₂ - 1) + 2 * (k - t₁ - 1) by omega,
      pow_add, pow_add, pow_add, pow_one, mul_comm 2 (k - t₁ - 1), pow_mul]
  have h2_k2m5 : (2 : ℚ) ^ (k + 2 * m - 5) = 2 * K₂ * Qh * H ^ 3 := by
    rw [show k + 2 * m - 5 = 1 + t₂ + (t₁ - t₂ - 1) + 3 * (k - t₁ - 1) by omega,
      pow_add, pow_add, pow_add, pow_one, mul_comm 3 (k - t₁ - 1), pow_mul]
  have h2_f4a : (2 : ℚ) ^ (k + 1 + 2 * m + j - 6) = 16 * K₂ * Qh ^ 2 * H ^ 4 := by
    rw [show k + 1 + 2 * m + j - 6 = 4 + t₂ + 2 * (t₁ - t₂ - 1) + 4 * (k - t₁ - 1) by omega,
      pow_add, pow_add, pow_add, mul_comm 2 (t₁ - t₂ - 1), mul_comm 4 (k - t₁ - 1), pow_mul,
      pow_mul]
    dsimp only [K₂, Qh, H]; ring
  have h2_f4b : (2 : ℚ) ^ (k + 1 + m - 4) = 2 * K₂ * Qh * H ^ 2 := by
    rw [show k + 1 + m - 4 = k + m - 3 by omega, h2_km3]
  have h2_f4c : (2 : ℚ) ^ (k + 1 + j - 4) = 4 * K₂ * Qh ^ 2 * H ^ 2 := by
    rw [show k + 1 + j - 4 = 2 + t₂ + 2 * (t₁ - t₂ - 1) + 2 * (k - t₁ - 1) by omega,
      pow_add, pow_add, pow_add, mul_comm 2 (t₁ - t₂ - 1), mul_comm 2 (k - t₁ - 1), pow_mul,
      pow_mul]
    dsimp only [K₂, Qh, H]; ring
  have h2_f4d : (2 : ℚ) ^ (k + 1 + m + j - 4) = 16 * K₂ * Qh ^ 2 * H ^ 3 := by
    rw [show k + 1 + m + j - 4 = 4 + t₂ + 2 * (t₁ - t₂ - 1) + 3 * (k - t₁ - 1) by omega,
      pow_add, pow_add, pow_add, mul_comm 2 (t₁ - t₂ - 1), mul_comm 3 (k - t₁ - 1), pow_mul,
      pow_mul]
    dsimp only [K₂, Qh, H]; ring
  have h3c1 : ((3 : ℕ).choose 1 : ℚ) = 3 := by norm_num
  have h2c1 : ((2 : ℕ).choose 1 : ℚ) = 2 := by norm_num
  have hK2_def : (2 : ℚ) ^ t₂ = K₂ := rfl
  have hQh_def : (2 : ℚ) ^ (t₁ - t₂ - 1) = Qh := rfl
  have hH_def : (2 : ℚ) ^ (k - t₁ - 1) = H := rfl
  unfold lem39Coeff
  rw [hsum_Ico]
  unfold lem39F19 lem39F23 lem39F27
  unfold lem39F4 lem39F10 lem39F11 lem39F13 lem39F14 lem39F17 lem39F18 lem39F22 lem39F25 lem39F26
  rw [hsum_Icc1, hsum_Icc2, hnm1, hm1, hm2, Nat.add_sub_cancel]
  push_cast
  simp only [rat_choose_two_39, rat_choose_three_39, rat_choose_four_39, h3c1, h2c1]
  rw [Nat.cast_sub hK1_ge1, Nat.cast_sub h8K1_ge6Q, Nat.cast_sub (by omega : 4 ≤ 8 * 2 ^ t₁),
    Nat.cast_sub (by omega : 8 ≤ 8 * 2 ^ t₁), Nat.cast_sub h8K1_ge12,
    Nat.cast_sub hS_ge2, Nat.cast_sub hS4_ge]
  push_cast
  simp only [rat_choose_four_39]
  push_cast
  rw [hQ_q, hK1_q, hK1s_q, hS_q, h2k_q, h2k1_q, h2m1_q, h2j_q, h2j1_q, h2_2m2, h2_2m3, h2_2m4,
    h2_k3, h2_km3, h2_k2m5, h2_f4a, h2_f4b, h2_f4c, h2_f4d, hK2_def, hQh_def, hH_def]
  field_simp [hH_pos]
  ring

/-! ### The `(α, β, γ)` linear maps for `d = 2 ^ t₁ + 2 ^ t₂` -/

/-- Projection `α = dyadicPhi k t₁` for Lemma 3.9. -/
def lem39Alpha (k t₁ : ℕ) (ht₁ : t₁ ≤ k) :
    (Fin (2 ^ k) → ZMod 2) →+ (Fin (2 ^ t₁) → ZMod 2) :=
  dyadicPhiHom k t₁ ht₁

/-- Projection `β = dyadicPhi t₁ t₂ ∘ dyadicTau k t₁` for Lemma 3.9. -/
def lem39Beta (k t₁ t₂ : ℕ) (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k) :
    (Fin (2 ^ k) → ZMod 2) →+ (Fin (2 ^ t₂) → ZMod 2) :=
  (dyadicPhiHom t₁ t₂ ht₂.le).comp (dyadicTauHom k t₁ ht₁)

/-- Combined map `f = (α, β)` for Lemma 3.9. -/
def lem39F (k t₁ t₂ : ℕ) (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k) :
    (Fin (2 ^ k) → ZMod 2) →+ (Fin (2 ^ t₁) → ZMod 2) × (Fin (2 ^ t₂) → ZMod 2) :=
  AddMonoidHom.prod (lem39Alpha k t₁ ht₁) (lem39Beta k t₁ t₂ ht₂ ht₁)

/-- Scalar parity map `γ = dyadicSigma t₁ t₂ ∘ dyadicTau k t₁` for Lemma 3.9. -/
def lem39Gamma (k t₁ t₂ : ℕ) (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k) :
    (Fin (2 ^ k) → ZMod 2) →+ ZMod 2 :=
  (dyadicSigmaHom t₁ t₂ ht₂.le).comp (dyadicTauHom k t₁ ht₁)

theorem lem39Alpha_eq_dyadicPhi {k t₁ : ℕ} (ht₁ : t₁ ≤ k) (v : Fin (2 ^ k) → ZMod 2) :
    lem39Alpha k t₁ ht₁ v = dyadicPhi k t₁ ht₁ v := by
  simp [lem39Alpha]

theorem lem39Beta_apply {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k) (v : Fin (2 ^ k) → ZMod 2) :
    lem39Beta k t₁ t₂ ht₂ ht₁ v = dyadicPhi t₁ t₂ ht₂.le (dyadicTau k t₁ ht₁ v) := by
  simp [lem39Beta]

theorem lem39Gamma_apply {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k) (v : Fin (2 ^ k) → ZMod 2) :
    lem39Gamma k t₁ t₂ ht₂ ht₁ v = dyadicSigma t₁ t₂ ht₂.le (dyadicTau k t₁ ht₁ v) := by
  simp [lem39Gamma]

theorem lem39Alpha_unitSeq {k t₁ : ℕ} (ht₁ : t₁ ≤ k) (i : Fin (2 ^ k)) :
    lem39Alpha k t₁ ht₁ (unitSeq i) = unitSeq (classOf k t₁ i) := by
  rw [lem39Alpha_eq_dyadicPhi, dyadicPhi_unitSeq ht₁ i]
  congr 1; apply Fin.ext; dsimp only; rw [classOf_val]

theorem lem39Beta_unitSeq {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k) (i : Fin (2 ^ k)) :
    lem39Beta k t₁ t₂ ht₂ ht₁ (unitSeq i) =
      if halfOf t₁ i then unitSeq (classOf t₁ t₂ (classOf k t₁ i)) else 0 := by
  rw [lem39Beta_apply, dyadicTau_unitSeq ht₁ i]
  cases hi : halfOf t₁ i
  · have hnot : ¬ Odd (i.1 / 2 ^ t₁) := Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff i).mp hi)
    simp [hnot]
  · have hodd : Odd (i.1 / 2 ^ t₁) := (halfOf_eq_true_iff i).mp hi
    rw [ite_eq_left hodd, dyadicPhi_unitSeq ht₂.le]
    simp only [↓reduceIte]
    congr 1; apply Fin.ext; dsimp only; rw [classOf_val, classOf_val]

theorem lem39Gamma_unitSeq {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k) (i : Fin (2 ^ k)) :
    lem39Gamma k t₁ t₂ ht₂ ht₁ (unitSeq i) =
      if halfOf t₁ i && halfOf t₂ (classOf k t₁ i) then 1 else 0 := by
  rw [lem39Gamma_apply, dyadicTau_unitSeq ht₁ i]
  cases hi : halfOf t₁ i
  · have hnot : ¬ Odd (i.1 / 2 ^ t₁) := Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff i).mp hi)
    simp [hnot]
  · have hodd : Odd (i.1 / 2 ^ t₁) := (halfOf_eq_true_iff i).mp hi
    rw [ite_eq_left hodd, dyadicSigma_unitSeq ht₂.le]
    simp only [Bool.true_and]
    cases hb : halfOf t₂ (classOf k t₁ i)
    · have hnot' : ¬ Odd ((classOf k t₁ i).1 / 2 ^ t₂) :=
        Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff _).mp hb)
      rw [classOf_val] at hnot'
      simp [hnot']
    · have hodd' : Odd ((classOf k t₁ i).1 / 2 ^ t₂) := (halfOf_eq_true_iff _).mp hb
      rw [classOf_val] at hodd'
      simp [hodd']

theorem lem39F_apply {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k) (v : Fin (2 ^ k) → ZMod 2) :
    lem39F k t₁ t₂ ht₂ ht₁ v = (lem39Alpha k t₁ ht₁ v, lem39Beta k t₁ t₂ ht₂ ht₁ v) := by
  rfl

/-- Congruence between `(polyMod (2^t₁ + 2^t₂), polyMod (2^t₁ + 2^t₂ + 1))` and
`(lem39F k t₁ t₂, lem39Gamma k t₁ t₂)` on any finite set `B`. -/
theorem goodCosetCard_congr_lem39 {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k)
    (B : Finset (Fin (2 ^ k) → ZMod 2)) :
    goodCosetCard B (polyMod (2 ^ t₁ + 2 ^ t₂)) (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
      goodCosetCard B (lem39F k t₁ t₂ ht₂ ht₁) (lem39Gamma k t₁ t₂ ht₂ ht₁) := by
  have hadd_eq_zero : ∀ {V : Type} [AddCommGroup V] (_ : ∀ x : V, x + x = 0) (x y : V),
      x + y = 0 ↔ x = y := fun h2 x y ↦ by
    constructor
    · intro h; have := congr_arg (· + y) h; rwa [add_assoc, h2, add_zero, zero_add] at this
    · intro h; rw [h, h2]
  refine goodCosetCard_congr B _ _ _ _ ?_ ?_
  · intro a _ b _
    rw [polyMod_eq_iff_dvd, dvd_one_add_X_pow_sum_two_pow_iff ht₂ ht₁,
      lem39F_apply, lem39F_apply, Prod.mk.injEq, lem39Alpha_eq_dyadicPhi, lem39Alpha_eq_dyadicPhi,
      lem39Beta_apply, lem39Beta_apply, dyadicPhi_add, dyadicTau_add, dyadicPhi_add,
      hadd_eq_zero add_self_zmod2, hadd_eq_zero add_self_zmod2]
  · intro a _ b _ hfeq
    have h12 : dyadicPhi k t₁ ht₁ (a + b) = 0 ∧
        dyadicPhi t₁ t₂ ht₂.le (dyadicTau k t₁ ht₁ (a + b)) = 0 :=
      (dvd_one_add_X_pow_sum_two_pow_iff ht₂ ht₁ (a + b)).mp ((polyMod_eq_iff_dvd _ _ _).mp hfeq)
    rw [polyMod_eq_iff_dvd, dvd_one_add_X_pow_sum_two_pow_add_one_iff ht₂ ht₁,
      lem39Gamma_apply, lem39Gamma_apply, h12.1, h12.2]
    simp only [true_and, dyadicTau_add, dyadicSigma_add]
    exact hadd_eq_zero (fun x : ZMod 2 ↦ CharTwo.add_self_eq_zero x) _ _

/-! ### Exact evaluation of the `W(w) = 0` fiber -/

/-- Small helper evaluating `goodCosetCard` on `Bool × Bool` for a pair of distinct mod-$2^{t_1}$
classes `{r₁, r₂}`. -/
private lemma goodCosetCard_bool_pair {t₁ t₂ : ℕ} (r₁ r₂ : Fin (2 ^ t₁)) :
    let fB : Bool × Bool → (Fin (2 ^ t₂) → ZMod 2) := fun p ↦
      (if p.1 then unitSeq (classOf t₁ t₂ r₁) else 0) +
      (if p.2 then unitSeq (classOf t₁ t₂ r₂) else 0)
    let gB : Bool × Bool → ZMod 2 := fun p ↦
      (if p.1 && halfOf t₂ r₁ then 1 else 0) + (if p.2 && halfOf t₂ r₂ then 1 else 0)
    goodCosetCard (Finset.univ : Finset (Bool × Bool)) fB gB =
      (if (({r₁, r₂} : Finset _).image (classOf t₁ t₂)).card = 2 then 4 else 0) +
      (if (({r₁, r₂} : Finset _).image (classOf t₁ t₂)).card = 1 ∧
          (({r₁, r₂} : Finset _).image (halfOf t₂)).card = 1 then 2 else 0) := by
  classical
  dsimp only
  let fB : Bool × Bool → (Fin (2 ^ t₂) → ZMod 2) := fun p ↦
    (if p.1 then unitSeq (classOf t₁ t₂ r₁) else 0) +
    (if p.2 then unitSeq (classOf t₁ t₂ r₂) else 0)
  let gB : Bool × Bool → ZMod 2 := fun p ↦
    (if p.1 && halfOf t₂ r₁ then 1 else 0) + (if p.2 && halfOf t₂ r₂ then 1 else 0)
  have hunit_ne0 : ∀ (q : Fin (2 ^ t₂)), (unitSeq q : Fin (2 ^ t₂) → ZMod 2) ≠ 0 := by
    intro q h; have := congr_fun h q; simp [unitSeq_apply] at this
  by_cases hq : classOf t₁ t₂ r₁ = classOf t₁ t₂ r₂
  · have him_q : (({r₁, r₂} : Finset _).image (classOf t₁ t₂)).card = 1 := by
      rw [Finset.image_insert, Finset.image_singleton, hq,
        Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    by_cases hb : halfOf t₂ r₁ = halfOf t₂ r₂
    · have him_b : (({r₁, r₂} : Finset _).image (halfOf t₂)).card = 1 := by
        rw [Finset.image_insert, Finset.image_singleton, hb,
          Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
      have hfB_eq : ∀ p : Bool × Bool,
          fB p = if xor p.1 p.2 then unitSeq (classOf t₁ t₂ r₂) else 0 := fun ⟨a₁, a₂⟩ ↦ by
        cases a₁ <;> cases a₂ <;> simp [fB, hq, add_self_zmod2]
      have hgB_eq : ∀ p : Bool × Bool,
          gB p = if xor p.1 p.2 && halfOf t₂ r₂ then 1 else 0 := fun ⟨a₁, a₂⟩ ↦ by
        cases a₁ <;> cases a₂ <;> simp [gB, hb, CharTwo.add_self_eq_zero]
      have hcongr2 : goodCosetCard (Finset.univ : Finset (Bool × Bool)) fB gB =
          goodCosetCard (Finset.univ : Finset (Bool × Bool)) (fun p ↦ xor p.1 p.2)
            (fun p ↦ xor p.1 p.2) := by
        refine goodCosetCard_congr _ _ _ _ _ ?_ ?_
        · intro a _ b _
          rw [hfB_eq, hfB_eq]
          cases ha : xor a.1 a.2 <;> cases hb' : xor b.1 b.2 <;>
            simp [hunit_ne0, Ne.symm]
        · intro a _ b _ hfeq
          rw [hfB_eq, hfB_eq] at hfeq
          have hxor : xor a.1 a.2 = xor b.1 b.2 := by
            cases ha : xor a.1 a.2 <;> cases hb' : xor b.1 b.2 <;> simp_all [Ne.symm]
          simp [hgB_eq, hxor]
      rw [hcongr2, goodCosetCard_self]
      have him_xor : ((Finset.univ : Finset (Bool × Bool)).image fun p ↦ xor p.1 p.2) =
          Finset.univ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨(x, false), by cases x <;> rfl⟩
      rw [him_xor, Finset.card_univ, Fintype.card_bool, him_q, him_b]; simp
    · have him_b : (({r₁, r₂} : Finset _).image (halfOf t₂)).card = 2 := by
        rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hb]
      have h0 : goodCosetCard (Finset.univ : Finset (Bool × Bool)) fB gB = 0 := by
        refine goodCosetCard_eq_zero_of_forall_twin _ _ _ fun ⟨a₁, a₂⟩ _ ↦
          ⟨(!a₁, !a₂), Finset.mem_univ _, ?_, ?_⟩
        · cases a₁ <;> cases a₂ <;> simp [fB, hq, add_self_zmod2]
        · cases a₁ <;> cases a₂ <;> cases h1 : halfOf t₂ r₁ <;> cases h2 : halfOf t₂ r₂ <;>
            simp_all [gB]
      rw [h0, him_q, him_b]; simp
  · have him_q : (({r₁, r₂} : Finset _).image (classOf t₁ t₂)).card = 2 := by
      rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hq]
    have hfB_inj : Function.Injective fB := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
      have h1 := congr_fun heq (classOf t₁ t₂ r₁)
      have h2 := congr_fun heq (classOf t₁ t₂ r₂)
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp [fB, unitSeq_apply, hq, Ne.symm hq] at h1 h2 ⊢
    have hcongr4 : goodCosetCard (Finset.univ : Finset (Bool × Bool)) fB gB =
        goodCosetCard (Finset.univ : Finset (Bool × Bool)) fB fB :=
      goodCosetCard_congr _ _ _ _ _ (fun _ _ _ _ ↦ Iff.rfl) fun a _ b _ h ↦ by
        rw [hfB_inj h]; simp
    rw [hcongr4, goodCosetCard_self, Finset.card_image_of_injective _ hfB_inj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, him_q]; simp

/-- Exact evaluation of `goodCosetCard` on the `w = 0` fiber (`halfFiber k 4 0`) at
`d = 2 ^ t₁ + 2 ^ t₂`. -/
theorem goodCosetCard_lem39_zero {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ + 2 ≤ k) :
    goodCosetCard (halfFiber k 4 0) (polyMod (2 ^ t₁ + 2 ^ t₂))
        (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
      1 + 2 * 2 ^ t₁ +
        4 * (2 ^ t₂).choose 2 * (2 ^ (t₁ - t₂)) ^ 2 +
        2 * (2 * 2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)).choose 2) := by
  classical
  have ht₁' : t₁ ≤ k := by omega
  have ht₁1 : t₁ + 1 ≤ k := by omega
  have ht₂1 : t₂ + 1 ≤ t₁ := by omega
  rw [goodCosetCard_congr_lem39 ht₂ ht₁']
  set F := lem39F k t₁ t₂ ht₂ ht₁'
  set α := lem39Alpha k t₁ ht₁'
  set β := lem39Beta k t₁ t₂ ht₂ ht₁'
  set γ := lem39Gamma k t₁ t₂ ht₂ ht₁'
  have hunit_inj : ∀ {m : ℕ}, Function.Injective (unitSeq (n := m)) := by
    intro m r₁ r₂ h; by_contra hne
    have := congr_fun h r₁; simp [unitSeq_apply, hne] at this
  have hunit_ne0 : ∀ {m : ℕ} (r : Fin (2 ^ m)), (unitSeq r : Fin (2 ^ m) → ZMod 2) ≠ 0 := by
    intro m r h; have := congr_fun h r; simp [unitSeq_apply] at this
  -- Split `halfFiber k 4 0` into `S_odd` (weight 1) and `S_even` (weight 0 or 2).
  set S_odd : Finset (Fin (2 ^ k) → ZMod 2) := weightShell k 1
  set S_even : Finset (Fin (2 ^ k) → ZMod 2) := insert 0 (weightShell k 2)
  have hhf : halfFiber k 4 0 = S_odd ∪ S_even := by
    ext B
    simp only [mem_halfFiber_zero, S_odd, S_even, Finset.mem_union, Finset.mem_insert,
      mem_weightShell]
    constructor
    · intro hle
      rcases (by omega : hammingNorm B = 0 ∨ hammingNorm B = 1 ∨ hammingNorm B = 2) with
        h0 | h1 | h2
      · exact Or.inr (Or.inl (hammingNorm_eq_zero.mp h0))
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
    · rintro (h1 | rfl | h2) <;> simp_all
  have hdisj_eo : Disjoint (S_odd.image F) (S_even.image F) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨v, hv, hveq⟩
    have hα : α v = α u := congr_arg Prod.fst hveq
    have hodd : ¬ Even (hammingNorm (α u)) := by
      rw [lem39Alpha_eq_dyadicPhi, (dyadicPhi_weight_and_parity ht₁' u).2, mem_weightShell.mp hu]
      decide
    have hev : Even (hammingNorm (α v)) := by
      rw [lem39Alpha_eq_dyadicPhi, (dyadicPhi_weight_and_parity ht₁' v).2]
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · simp
      · rw [mem_weightShell.mp hv2]; exact ⟨1, rfl⟩
    exact hodd (hα ▸ hev)
  rw [hhf, goodCosetCard_union_of_disjoint_image _ _ _ _ hdisj_eo]
  -- Part 1: `goodCosetCard S_odd F γ = 2 * 2 ^ t₁`.
  have hSodd : goodCosetCard S_odd F γ = 2 * 2 ^ t₁ := by
    have hS1_eq : S_odd = Finset.univ.image (unitSeq (n := k)) := by
      ext e; simp only [S_odd, mem_weightShell, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h1
        have hc : (seqSupport e).card = 1 := by rw [card_seqSupport_eq_hammingNorm, h1]
        rcases Finset.card_eq_one.mp hc with ⟨i, hi⟩
        exact ⟨i, by rw [← indicatorSeq_seqSupport e, hi, indicatorSeq_eq_sum_unitSeq,
          Finset.sum_singleton]⟩
      · rintro ⟨i, rfl⟩; exact hammingNorm_unitSeq i
    have hF_inj_rh : ∀ i j : Fin (2 ^ k),
        F (unitSeq i) = F (unitSeq j) ↔
          classOf k t₁ i = classOf k t₁ j ∧ halfOf t₁ i = halfOf t₁ j := by
      intro i j
      rw [show F (unitSeq i) = (α (unitSeq i), β (unitSeq i)) from rfl,
        show F (unitSeq j) = (α (unitSeq j), β (unitSeq j)) from rfl, Prod.mk.injEq,
        lem39Alpha_unitSeq, lem39Alpha_unitSeq, lem39Beta_unitSeq, lem39Beta_unitSeq,
        hunit_inj.eq_iff]
      constructor
      · rintro ⟨hcl, hβ⟩
        refine ⟨hcl, ?_⟩
        cases hi : halfOf t₁ i <;> cases hj : halfOf t₁ j <;> simp_all [Ne.symm]
      · rintro ⟨hcl, hhf⟩; rw [hcl, hhf]; exact ⟨rfl, rfl⟩
    have hcongr1 : goodCosetCard S_odd F γ = goodCosetCard S_odd F F := by
      refine goodCosetCard_congr S_odd F γ F F (fun _ _ _ _ ↦ Iff.rfl) fun u hu v hv hfeq ↦ ?_
      rw [hS1_eq] at hu hv
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      rcases (hF_inj_rh i j).mp hfeq with ⟨hcl, hhf⟩
      simp [hfeq, γ, lem39Gamma_unitSeq, hcl, hhf]
    rw [hcongr1, goodCosetCard_self, hS1_eq]
    have hbij : ((Finset.univ.image (unitSeq (n := k))).image F).card =
        (Finset.univ : Finset (Fin (2 ^ t₁) × Bool)).card := by
      refine Finset.card_bij
        (fun y hy ↦ by
          have hex : ∃ i : Fin (2 ^ k), F (unitSeq i) = y := by
            rcases Finset.mem_image.mp hy with ⟨_, hu, rfl⟩
            rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
            exact ⟨i, rfl⟩
          exact (classOf k t₁ hex.choose, halfOf t₁ hex.choose))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro y₁ hy₁ y₂ hy₂ heq
        have hex₁ : ∃ i : Fin (2 ^ k), F (unitSeq i) = y₁ := by
          rcases Finset.mem_image.mp hy₁ with ⟨_, hu, rfl⟩
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
        have hex₂ : ∃ i : Fin (2 ^ k), F (unitSeq i) = y₂ := by
          rcases Finset.mem_image.mp hy₂ with ⟨_, hu, rfl⟩
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
        have hpr := Prod.mk.inj heq
        rw [← hex₁.choose_spec, ← hex₂.choose_spec]
        exact (hF_inj_rh _ _).mpr hpr
      · rintro ⟨r, h⟩ _
        obtain ⟨i, hi⟩ := Finset.card_pos.mp
          (by rw [card_halfClassFiber ht₁1]; positivity : 0 < (halfClassFiber k t₁ r h).card)
        rcases mem_halfClassFiber.mp hi with ⟨hcl, hhf⟩
        refine ⟨F (unitSeq i),
          Finset.mem_image_of_mem F (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
        have hex : ∃ j : Fin (2 ^ k), F (unitSeq j) = F (unitSeq i) := ⟨i, rfl⟩
        have hpair := (hF_inj_rh hex.choose i).mp hex.choose_spec
        exact Prod.ext (hpair.1.trans hcl) (hpair.2.trans hhf)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  -- Part 2: `goodCosetCard S_even F γ` via `goodCosetCard_pair` on `α`.
  have hSeven : goodCosetCard S_even F γ =
      1 + 4 * (2 ^ t₂).choose 2 * (2 ^ (t₁ - t₂)) ^ 2 +
        2 * (2 * 2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)).choose 2) := by
    have hpair : goodCosetCard S_even F γ =
        ∑ x ∈ S_even.image α, goodCosetCard (S_even.filter fun e ↦ α e = x) β γ :=
      goodCosetCard_pair S_even α β γ
    rw [hpair]
    have him_α : S_even.image α =
        insert (0 : Fin (2 ^ t₁) → ZMod 2)
          (((Finset.univ : Finset (Fin (2 ^ t₁))).powersetCard 2).image indicatorSeq) := by
      ext x
      simp only [S_even, Finset.mem_image, Finset.mem_insert, mem_weightShell,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨v, rfl | hv2, rfl⟩
        · exact Or.inl (map_zero _)
        · have hc2 : (seqSupport v).card = 2 := by rw [card_seqSupport_eq_hammingNorm, hv2]
          rcases Finset.card_eq_two.mp hc2 with ⟨i, j, hij, hS⟩
          have hv : v = unitSeq i + unitSeq j := by
            rw [← indicatorSeq_seqSupport v, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hij]
          rw [hv, map_add, lem39Alpha_unitSeq, lem39Alpha_unitSeq]
          by_cases hcl : classOf k t₁ i = classOf k t₁ j
          · left; rw [hcl, add_self_zmod2]
          · right
            refine ⟨{classOf k t₁ i, classOf k t₁ j}, Finset.card_pair hcl, ?_⟩
            rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hcl]
      · rintro (rfl | ⟨P, hP2, rfl⟩)
        · exact ⟨0, Or.inl rfl, map_zero _⟩
        · rcases Finset.card_eq_two.mp hP2 with ⟨r₁, r₂, hr12, rfl⟩
          obtain ⟨i, hi⟩ := Finset.card_pos.mp
            (by rw [card_classFiber ht₁']; positivity : 0 < (classFiber k t₁ r₁).card)
          obtain ⟨j, hj⟩ := Finset.card_pos.mp
            (by rw [card_classFiber ht₁']; positivity : 0 < (classFiber k t₁ r₂).card)
          have hij : i ≠ j := fun h ↦ hr12 ((mem_classFiber.mp hi).symm.trans
            (h ▸ mem_classFiber.mp hj))
          refine ⟨unitSeq i + unitSeq j, Or.inr ?_, ?_⟩
          · have hS : seqSupport (unitSeq i + unitSeq j) = {i, j} := by
              ext z; simp only [mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_insert,
                Finset.mem_singleton]
              by_cases hzi : z = i
              · subst hzi; simp [hij]
              · by_cases hzj : z = j
                · subst hzj; simp [hzi]
                · simp [hzi, hzj]
            rw [← card_seqSupport_eq_hammingNorm, hS, Finset.card_pair hij]
          · rw [map_add, lem39Alpha_unitSeq, lem39Alpha_unitSeq, mem_classFiber.mp hi,
              mem_classFiber.mp hj, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hr12]
    have h0not : (0 : Fin (2 ^ t₁) → ZMod 2) ∉
        ((Finset.univ : Finset (Fin (2 ^ t₁))).powersetCard 2).image indicatorSeq := by
      simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        not_exists, not_and]
      intro P hP2 h0
      have := congr_arg hammingNorm h0
      rw [hammingNorm_indicatorSeq, hammingNorm_zero] at this; omega
    rw [him_α, Finset.sum_insert h0not]
    have hx0 : goodCosetCard (S_even.filter fun e ↦ α e = 0) β γ = 1 := by
      set B0 := S_even.filter fun e ↦ α e = 0
      set B0_zero := B0.filter fun e ↦ β e = 0
      set B0_nz := B0.filter fun e ↦ β e ≠ 0
      have hB0_split : B0 = B0_zero ∪ B0_nz := by
        ext e; simp only [B0_zero, B0_nz, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj0 : Disjoint (B0_zero.image β) (B0_nz.image β) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨v, hv, hveq⟩
        exact (Finset.mem_filter.mp hv).2 (hveq.trans (Finset.mem_filter.mp hu).2)
      rw [hB0_split, goodCosetCard_union_of_disjoint_image _ _ _ _ hdisj0]
      have h0good : goodCosetCard B0_zero β γ = 1 := by
        have hγ0 : ∀ e ∈ B0_zero, γ e = 0 := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heB0, hβ0⟩
          rcases Finset.mem_filter.mp heB0 with ⟨heS, hα0⟩
          rcases Finset.mem_insert.mp heS with rfl | hw2
          · exact map_zero _
          · have hc2 : (seqSupport e).card = 2 := by
              rw [card_seqSupport_eq_hammingNorm, mem_weightShell.mp hw2]
            rcases Finset.card_eq_two.mp hc2 with ⟨i, j, hij, hS⟩
            have he_eq : e = unitSeq i + unitSeq j := by
              rw [← indicatorSeq_seqSupport e, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hij]
            rw [he_eq, map_add, lem39Alpha_unitSeq, lem39Alpha_unitSeq] at hα0
            have hcl : classOf k t₁ i = classOf k t₁ j := by
              by_contra hne
              have := congr_fun hα0 (classOf k t₁ i); simp [unitSeq_apply, hne] at this
            rw [he_eq, map_add, lem39Beta_unitSeq, lem39Beta_unitSeq, hcl] at hβ0
            have hhf : halfOf t₁ i = halfOf t₁ j := by
              cases hi : halfOf t₁ i <;> cases hj : halfOf t₁ j <;> simp_all
            rw [he_eq, map_add, lem39Gamma_unitSeq, lem39Gamma_unitSeq, hcl, hhf,
              CharTwo.add_self_eq_zero]
        have hcongr0 : goodCosetCard B0_zero β γ = goodCosetCard B0_zero β β := by
          refine goodCosetCard_congr B0_zero β γ β β (fun _ _ _ _ ↦ Iff.rfl)
            fun a ha b hb hβab ↦ by simp [hβab, hγ0 a ha, hγ0 b hb]
        rw [hcongr0, goodCosetCard_self]
        have him0 : B0_zero.image β = {0} := by
          ext y; simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2
          · rintro rfl
            exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_insert_self _ _, map_zero _⟩, map_zero _⟩, map_zero _⟩
        rw [him0, Finset.card_singleton]
      have hnz0 : goodCosetCard B0_nz β γ = 0 := by
        refine goodCosetCard_eq_zero_of_forall_twin _ _ _ fun e he ↦ ?_
        rcases Finset.mem_filter.mp he with ⟨heB0, hβnz⟩
        rcases Finset.mem_filter.mp heB0 with ⟨heS, hα0⟩
        rcases Finset.mem_insert.mp heS with rfl | hw2
        · exact absurd (map_zero _) hβnz
        · have hc2 : (seqSupport e).card = 2 := by
            rw [card_seqSupport_eq_hammingNorm, mem_weightShell.mp hw2]
          rcases Finset.card_eq_two.mp hc2 with ⟨i, j, hij, hS⟩
          have he_eq : e = unitSeq i + unitSeq j := by
            rw [← indicatorSeq_seqSupport e, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hij]
          rw [he_eq, map_add, lem39Alpha_unitSeq, lem39Alpha_unitSeq] at hα0
          have hcl : classOf k t₁ i = classOf k t₁ j := by
            by_contra hne
            have := congr_fun hα0 (classOf k t₁ i); simp [unitSeq_apply, hne] at this
          have hhf_ne : halfOf t₁ i ≠ halfOf t₁ j := by
            intro heq
            apply hβnz
            rw [he_eq, map_add, lem39Beta_unitSeq, lem39Beta_unitSeq, hcl, heq, add_self_zmod2]
          have hβ_e : β e = unitSeq (classOf t₁ t₂ (classOf k t₁ i)) := by
            rw [he_eq, map_add, lem39Beta_unitSeq, lem39Beta_unitSeq, ← hcl]
            cases hi : halfOf t₁ i <;> cases hj : halfOf t₁ j <;> simp_all
          have hγ_e : γ e = if halfOf t₂ (classOf k t₁ i) then 1 else 0 := by
            rw [he_eq, map_add, lem39Gamma_unitSeq, lem39Gamma_unitSeq, ← hcl]
            cases hi : halfOf t₁ i <;> cases hj : halfOf t₁ j <;> simp_all
          set r := classOf k t₁ i
          obtain ⟨r', hr'⟩ := Finset.card_pos.mp (by
            rw [card_halfClassFiber ht₂1]; positivity :
              0 < (halfClassFiber t₁ t₂ (classOf t₁ t₂ r) (!halfOf t₂ r)).card)
          rcases mem_halfClassFiber.mp hr' with ⟨hqr', hbr'⟩
          obtain ⟨i', hi'⟩ := Finset.card_pos.mp (by
            rw [card_halfClassFiber ht₁1]; positivity : 0 < (halfClassFiber k t₁ r' false).card)
          obtain ⟨j', hj'⟩ := Finset.card_pos.mp (by
            rw [card_halfClassFiber ht₁1]; positivity : 0 < (halfClassFiber k t₁ r' true).card)
          rcases mem_halfClassFiber.mp hi' with ⟨hci', hhi'⟩
          rcases mem_halfClassFiber.mp hj' with ⟨hcj', hhj'⟩
          have hij' : i' ≠ j' := fun h ↦ Bool.false_ne_true (hhi'.symm.trans (h ▸ hhj'))
          refine ⟨unitSeq i' + unitSeq j', ?_, ?_, ?_⟩
          · refine Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ?_, ?_⟩, ?_⟩
            · rw [mem_weightShell]
              have hS' : seqSupport (unitSeq i' + unitSeq j') = {i', j'} := by
                ext z; simp only [mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_insert,
                  Finset.mem_singleton]
                by_cases h1 : z = i'
                · subst h1; simp [hij']
                · by_cases h2 : z = j'
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              rw [← card_seqSupport_eq_hammingNorm, hS', Finset.card_pair hij']
            · rw [map_add, lem39Alpha_unitSeq, lem39Alpha_unitSeq, hci', hcj', add_self_zmod2]
            · rw [map_add, lem39Beta_unitSeq, lem39Beta_unitSeq, hci', hcj', hhi', hhj']
              simp [hunit_ne0]
          · rw [map_add, lem39Beta_unitSeq, lem39Beta_unitSeq, hci', hcj', hhi', hhj', hqr', hβ_e]
            simp
          · rw [map_add, lem39Gamma_unitSeq, lem39Gamma_unitSeq, hci', hcj', hhi', hhj', hbr', hγ_e]
            cases hb : halfOf t₂ r <;> simp
      rw [h0good, hnz0]
    rw [hx0, Finset.sum_image (fun P₁ _ P₂ _ h ↦ by
      rw [← seqSupport_indicatorSeq P₁, ← seqSupport_indicatorSeq P₂, h])]
    have hxP : ∀ P ∈ (Finset.univ : Finset (Fin (2 ^ t₁))).powersetCard 2,
        goodCosetCard (S_even.filter fun e ↦ α e = indicatorSeq P) β γ =
          (if (P.image (classOf t₁ t₂)).card = 2 then 4 else 0) +
          (if (P.image (classOf t₁ t₂)).card = 1 ∧ (P.image (halfOf t₂)).card = 1 then 2 else 0) :=
      by
      intro P hP
      have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
      rcases Finset.card_eq_two.mp hP2 with ⟨r₁, r₂, hr12, rfl⟩
      set Fib := S_even.filter fun e ↦ α e = indicatorSeq {r₁, r₂}
      let fB : Bool × Bool → (Fin (2 ^ t₂) → ZMod 2) := fun p ↦
        (if p.1 then unitSeq (classOf t₁ t₂ r₁) else 0) +
        (if p.2 then unitSeq (classOf t₁ t₂ r₂) else 0)
      let gB : Bool × Bool → ZMod 2 := fun p ↦
        (if p.1 && halfOf t₂ r₁ then 1 else 0) + (if p.2 && halfOf t₂ r₂ then 1 else 0)
      have hfib_bij : goodCosetCard Fib β γ = goodCosetCard Finset.univ fB gB := by
        have him_pair : Fib.image (fun e ↦ (β e, γ e)) =
            (Finset.univ : Finset (Bool × Bool)).image (fun p ↦ (fB p, gB p)) := by
          ext ⟨y, z⟩
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e, he, heq⟩
            rcases Finset.mem_filter.mp he with ⟨heS, hαe⟩
            rcases Finset.mem_insert.mp heS with rfl | hw2
            · rw [map_zero] at hαe
              have := congr_arg hammingNorm hαe
              rw [hammingNorm_zero, hammingNorm_indicatorSeq, Finset.card_pair hr12] at this
              omega
            · have hc2 : (seqSupport e).card = 2 := by
                rw [card_seqSupport_eq_hammingNorm, mem_weightShell.mp hw2]
              rcases Finset.card_eq_two.mp hc2 with ⟨i, j, hij, hS⟩
              have he_eq : e = unitSeq i + unitSeq j := by
                rw [← indicatorSeq_seqSupport e, hS, indicatorSeq_eq_sum_unitSeq,
                  Finset.sum_pair hij]
              have hcl_set : ({classOf k t₁ i, classOf k t₁ j} : Finset (Fin (2 ^ t₁))) =
                  {r₁, r₂} := by
                have hne_cl : classOf k t₁ i ≠ classOf k t₁ j := by
                  intro h
                  rw [he_eq, map_add, lem39Alpha_unitSeq, lem39Alpha_unitSeq, h,
                    add_self_zmod2] at hαe
                  have := congr_arg hammingNorm hαe
                  rw [hammingNorm_zero, hammingNorm_indicatorSeq, Finset.card_pair hr12] at this
                  omega
                have hα' : α e = indicatorSeq {classOf k t₁ i, classOf k t₁ j} := by
                  rw [he_eq, map_add, lem39Alpha_unitSeq, lem39Alpha_unitSeq,
                    indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hne_cl]
                rw [← seqSupport_indicatorSeq {classOf k t₁ i, classOf k t₁ j},
                  ← seqSupport_indicatorSeq {r₁, r₂}, ← hα', hαe]
              have hi_mem : classOf k t₁ i ∈ ({r₁, r₂} : Finset _) :=
                hcl_set ▸ Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp hi_mem with h1 | h1
              · have h2 : classOf k t₁ j = r₂ := by
                  have hj_mem : classOf k t₁ j ∈ ({r₁, r₂} : Finset _) :=
                    hcl_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  rcases Finset.mem_insert.mp hj_mem with h2 | h2
                  · exfalso
                    have := hcl_set
                    rw [h1, h2, Finset.pair_eq_singleton] at this
                    have hc := congr_arg Finset.card this
                    rw [Finset.card_singleton, Finset.card_pair hr12] at hc; omega
                  · exact Finset.mem_singleton.mp h2
                refine ⟨(halfOf t₁ i, halfOf t₁ j), ?_⟩
                rw [← heq, he_eq, map_add, map_add, lem39Beta_unitSeq, lem39Beta_unitSeq,
                  lem39Gamma_unitSeq, lem39Gamma_unitSeq, h1, h2]
              · have h1' : classOf k t₁ i = r₂ := Finset.mem_singleton.mp h1
                have h2 : classOf k t₁ j = r₁ := by
                  have hj_mem : classOf k t₁ j ∈ ({r₁, r₂} : Finset _) :=
                    hcl_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  rcases Finset.mem_insert.mp hj_mem with h2 | h2
                  · exact h2
                  · exfalso
                    have := hcl_set
                    rw [h1', Finset.mem_singleton.mp h2, Finset.pair_eq_singleton] at this
                    have hc := congr_arg Finset.card this
                    rw [Finset.card_singleton, Finset.card_pair hr12] at hc; omega
                refine ⟨(halfOf t₁ j, halfOf t₁ i), ?_⟩
                rw [← heq, he_eq, map_add, map_add, lem39Beta_unitSeq, lem39Beta_unitSeq,
                  lem39Gamma_unitSeq, lem39Gamma_unitSeq, h1', h2, Prod.mk.injEq]
                exact ⟨add_comm _ _, add_comm _ _⟩
          · rintro ⟨⟨h₁, h₂⟩, heq⟩
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
              rw [card_halfClassFiber ht₁1]; positivity : 0 < (halfClassFiber k t₁ r₁ h₁).card)
            obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
              rw [card_halfClassFiber ht₁1]; positivity : 0 < (halfClassFiber k t₁ r₂ h₂).card)
            rcases mem_halfClassFiber.mp hi with ⟨hci, hhi⟩
            rcases mem_halfClassFiber.mp hj with ⟨hcj, hhj⟩
            have hij : i ≠ j := fun h ↦ hr12 (hci.symm.trans (h ▸ hcj))
            refine ⟨unitSeq i + unitSeq j, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ?_, ?_⟩
              · rw [mem_weightShell]
                have hS : seqSupport (unitSeq i + unitSeq j) = {i, j} := by
                  ext x; simp only [mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_insert,
                    Finset.mem_singleton]
                  by_cases h1 : x = i
                  · subst h1; simp [hij]
                  · by_cases h2 : x = j
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [← card_seqSupport_eq_hammingNorm, hS, Finset.card_pair hij]
              · rw [map_add, lem39Alpha_unitSeq, lem39Alpha_unitSeq, hci, hcj,
                  indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hr12]
            · rw [← heq, map_add, map_add, lem39Beta_unitSeq, lem39Beta_unitSeq,
                lem39Gamma_unitSeq, lem39Gamma_unitSeq, hci, hcj, hhi, hhj]
        have hfac1 : goodCosetCard Fib β γ =
            goodCosetCard (Fib.image fun e ↦ (β e, γ e)) Prod.fst Prod.snd :=
          goodCosetCard_image_factor Fib (fun e ↦ (β e, γ e)) Prod.fst Prod.snd
        have hfac2 : goodCosetCard Finset.univ fB gB =
            goodCosetCard ((Finset.univ : Finset (Bool × Bool)).image fun p ↦ (fB p, gB p))
              Prod.fst Prod.snd :=
          goodCosetCard_image_factor Finset.univ (fun p ↦ (fB p, gB p)) Prod.fst Prod.snd
        rw [hfac1, him_pair, ← hfac2]
      rw [hfib_bij]
      exact goodCosetCard_bool_pair r₁ r₂
    rw [Finset.sum_congr rfl hxP, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rw [card_powersetCard_distinct_classes ht₂.le, card_powersetCard_single_half ht₂1 (by omega)]
    ring
  rw [hSodd, hSeven]; ring

end

end Papers.arxiv_1112_6047
