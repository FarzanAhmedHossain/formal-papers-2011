module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changjiang Zhu, "Integral Solutions to Linear Indeterminate Equation", arXiv:1103.1418v1
(2011-03-07, https://arxiv.org/abs/1103.1418v1). Original paper copyright (c) 2011
Changjiang Zhu, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1103_1418.MainTheorem

import Mathlib.Tactic.NormNum

/-!
# Applications: Integral Solutions to $2^m x + 3^n y = 1$

This module formalizes Section 3 (`Applications`, equations `(1.3)`, `(3.1)`, `(3.2)`, and `(3.3)`)
of Changjiang Zhu, *Integral Solutions to Linear Indeterminate Equation* (`arXiv:1103.1418v1`),
deriving the totient identities $\phi(2^m) = 2^m - 2^{m-1}$ and $\phi(3^n) = 3^n - 3^{n-1}$ and
establishing both closed-form integer parametrizations for $2^m x + 3^n y = 1$ directly from the
general Euler-totient formulas.

## Main declarations

- `Nat.totient_two_pow_eq_sub`, `Nat.totient_three_pow_eq_sub`,
  `Nat.totient_two_pow_sub_pow_and_three_pow_sub_pow`: equation `(3.1)` evaluating
  `Nat.totient (2 ^ m)` and `Nat.totient (3 ^ n)` for `0 < m` and `0 < n`.
- `Int.twoVarEulerSolA_two_pow_three_pow_eq_expTwoThreeSolA`,
  `Int.twoVarEulerSolB_two_pow_three_pow_eq_expTwoThreeSolB`: reduction of the general Euler
  formulas `(2.4)` and `(2.5)` at `(2^m, 3^n, 1)` to `(3.2)` and `(3.3)`.
- `Int.eulerLinearSol_two_pow_three_pow_eq`: direct specialization of `Int.eulerLinearSol`
  (`Theorem 1.1`, `(1.4)`) at `![2^m, 3^n]` and `1` to `Int.expTwoThreeSolA`.
- `Int.expTwoThreeSolA_eq`, `Int.two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolA`,
  `Int.two_pow_mul_add_three_pow_mul_eq_one_iff_existsUnique_expTwoThreeSolA`: formula `(3.2)` for
  all integer solutions to $2^m x + 3^n y = 1$.
- `Int.expTwoThreeSolB_eq`, `Int.two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolB`,
  `Int.two_pow_mul_add_three_pow_mul_eq_one_iff_existsUnique_expTwoThreeSolB`: formula `(3.3)` for
  all integer solutions to $2^m x + 3^n y = 1$.
- `Int.two_pow_three_pow_solutions`: combined Section 3 application theorem covering both `(3.2)`
  and `(3.3)`.

## Source correspondence

All declarations are placed inside `namespace Papers.arxiv_1103_1418` (`Nat.*` and `Int.*`).

- `main.tex` (`arXiv:1103.1418v1`, 2011-03-07):
  - Section 1 `(1.3)` & Section 3 `(3.1)`: `Nat.totient_two_pow_eq_sub`,
    `Nat.totient_three_pow_eq_sub`, `Nat.totient_two_pow_sub_pow_and_three_pow_sub_pow`.
  - Section 3 `(3.2)` & `(3.3)`: `Int.twoVarEulerSolA_two_pow_three_pow_eq_expTwoThreeSolA`,
    `Int.twoVarEulerSolB_two_pow_three_pow_eq_expTwoThreeSolB`,
    `Int.eulerLinearSol_two_pow_three_pow_eq`,
    `Int.two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolA`,
    `Int.two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolB`,
    `Int.two_pow_three_pow_solutions`.
-/

public section

namespace Papers.arxiv_1103_1418

namespace Nat

/-- For every positive exponent `0 < m`, Euler's totient of `2 ^ m` satisfies
`Nat.totient (2 ^ m) = 2 ^ m - 2 ^ (m - 1)`. -/
theorem totient_two_pow_eq_sub {m : ℕ} (hm : 0 < m) :
    Nat.totient (2 ^ m) = 2 ^ m - 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one, Nat.totient_prime_pow_succ Nat.prime_two k, Nat.add_sub_cancel,
    pow_succ]
  omega

/-- For every positive exponent `0 < n`, Euler's totient of `3 ^ n` satisfies
`Nat.totient (3 ^ n) = 3 ^ n - 3 ^ (n - 1)`. -/
theorem totient_three_pow_eq_sub {n : ℕ} (hn : 0 < n) :
    Nat.totient (3 ^ n) = 3 ^ n - 3 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp3 : Nat.Prime 3 := by decide
  rw [Nat.succ_eq_add_one, Nat.totient_prime_pow_succ hp3 k, Nat.add_sub_cancel, pow_succ]
  omega

/-- Combined prime-power totient evaluations for `2 ^ m` and `3 ^ n` when `0 < m` and `0 < n`. -/
theorem totient_two_pow_sub_pow_and_three_pow_sub_pow {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.totient (2 ^ m) = 2 ^ m - 2 ^ (m - 1) ∧
      Nat.totient (3 ^ n) = 3 ^ n - 3 ^ (n - 1) :=
  ⟨totient_two_pow_eq_sub hm, totient_three_pow_eq_sub hn⟩

end Nat

namespace Int

section ExponentialTwoThree

private lemma gcd_two_pow_three_pow (m n : ℕ) : Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) = 1 := by
  have hcop : Nat.Coprime (2 ^ m) (3 ^ n) :=
    ((by decide : Nat.Coprime 2 3).pow_left m).pow_right n
  simpa [Int.gcd_def] using hcop

/-- Specialization of `Int.twoVarEulerSolA` at `((2 : ℤ) ^ m, (3 : ℤ) ^ n, 1)` to the closed-form
pair `Int.expTwoThreeSolA m n t` for any `m : ℕ` and `0 < n`. -/
theorem twoVarEulerSolA_two_pow_three_pow_eq_expTwoThreeSolA (m : ℕ) {n : ℕ} (hn : 0 < n)
    (t : ℤ) :
    twoVarEulerSolA ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) 1 t = expTwoThreeSolA m n t := by
  have hgcd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) = 1 := by
    exact_mod_cast gcd_two_pow_three_pow m n
  have htot3 : Nat.totient (3 ^ n) = 3 ^ n - 3 ^ (n - 1) := Nat.totient_three_pow_eq_sub hn
  have hnat3 : ((3 : ℤ) ^ n).natAbs = 3 ^ n := by simp
  rw [twoVarEulerSolA_def, expTwoThreeSolA_def, hgcd]
  simp only [Int.ediv_one, one_mul, hnat3, htot3, ← pow_mul]

/-- Specialization of `Int.twoVarEulerSolB` at `((2 : ℤ) ^ m, (3 : ℤ) ^ n, 1)` to the closed-form
pair `Int.expTwoThreeSolB m n t` for `0 < m` and any `n : ℕ`. -/
theorem twoVarEulerSolB_two_pow_three_pow_eq_expTwoThreeSolB {m : ℕ} (hm : 0 < m) (n : ℕ)
    (t : ℤ) :
    twoVarEulerSolB ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) 1 t = expTwoThreeSolB m n t := by
  have hgcd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) = 1 := by
    exact_mod_cast gcd_two_pow_three_pow m n
  have htot2 : Nat.totient (2 ^ m) = 2 ^ m - 2 ^ (m - 1) := Nat.totient_two_pow_eq_sub hm
  have hnat2 : ((2 : ℤ) ^ m).natAbs = 2 ^ m := by simp
  rw [twoVarEulerSolB_def, expTwoThreeSolB_def, hgcd]
  simp only [Int.ediv_one, one_mul, hnat2, htot2, ← pow_mul]

private lemma eulerLinearSol_fst_two_pow_three_pow (m : ℕ) {n : ℕ} (hn : 0 < n)
    (hd : iterGcd (![(2 : ℤ) ^ m, (3 : ℤ) ^ n] : Fin 2 → ℤ) 1 = 1) (t : Fin 1 → ℤ) :
    eulerLinearSol (![(2 : ℤ) ^ m, (3 : ℤ) ^ n]) 1 t 0 =
      (2 : ℤ) ^ (m * (3 ^ n - 3 ^ (n - 1) - 1)) + (3 : ℤ) ^ n * t 0 := by
  have hr0 : reducedCoeff (![(2 : ℤ) ^ m, (3 : ℤ) ^ n]) ⟨0, by decide⟩ = (2 : ℤ) ^ m := by
    rw [reducedCoeff_zero (s := 2) le_rfl, hd, Int.ediv_one]
    rfl
  have hr1 : reducedCoeff (![(2 : ℤ) ^ m, (3 : ℤ) ^ n]) 1 = (3 : ℤ) ^ n := by
    rw [reducedCoeff_of_pos _ (k := 1) le_rfl, Fin.val_one, hd, Int.ediv_one]
    rfl
  have htot3 : Nat.totient (3 ^ n) = 3 ^ n - 3 ^ (n - 1) := Nat.totient_three_pow_eq_sub hn
  rw [eulerLinearSol_succ_zero (m := 1), hd, Int.ediv_one, one_mul,
    eulerWeightProd_succ_right _ (j := 0) (k := 0) le_rfl (by decide), eulerWeightProd_self,
    one_mul, reducedIterGcd_zero (s := 2) (by decide), hr0, Fin.sum_univ_one]
  have hs0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  have hc1 : (⟨0 + 1, by decide⟩ : Fin 2) = 1 := rfl
  rw [hc1, hs0, hr1]
  simp only [Fin.val_zero, eulerWeightProd_self, mul_one, ← pow_mul]
  have hnat3 : ((3 : ℤ) ^ n).natAbs = 3 ^ n := by simp
  rw [hnat3, htot3]

/-- Direct evaluation of the general `s`-variable parametrization `Int.eulerLinearSol` at
`a = ![2 ^ m, 3 ^ n]` and right-hand side `1`, matching `Int.expTwoThreeSolA m n (t 0)`
coordinatewise for any `m : ℕ` and `0 < n`. -/
theorem eulerLinearSol_two_pow_three_pow_eq (m : ℕ) {n : ℕ} (hn : 0 < n) (t : Fin 1 → ℤ) :
    eulerLinearSol (![(2 : ℤ) ^ m, (3 : ℤ) ^ n]) 1 t =
      ![(expTwoThreeSolA m n (t 0)).1, (expTwoThreeSolA m n (t 0)).2] := by
  have hsol : ![(expTwoThreeSolA m n (t 0)).1, (expTwoThreeSolA m n (t 0)).2] ∈
      Matrix.rowLinearSolSet (![(2 : ℤ) ^ m, (3 : ℤ) ^ n] : Fin 2 → ℤ) 1 := by
    rw [Matrix.mem_rowLinearSolSet_iff, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      ← twoVarEulerSolA_two_pow_three_pow_eq_expTwoThreeSolA m hn (t 0)]
    have h3 : (3 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
    have hdvd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) ∣ 1 := by
      rw [gcd_two_pow_three_pow]; exact dvd_rfl
    exact twoVarEulerSolA_eq h3 hdvd (t 0)
  have ha : ∀ i : Fin 2, (![(2 : ℤ) ^ m, (3 : ℤ) ^ n] : Fin 2 → ℤ) i ≠ 0 := by
    intro i
    fin_cases i
    · exact pow_ne_zero m (by decide)
    · exact pow_ne_zero n (by decide)
  have hd : iterGcd (![(2 : ℤ) ^ m, (3 : ℤ) ^ n] : Fin 2 → ℤ) 1 = 1 := by
    simp only [iterGcd_succ, (by decide : 1 < 2), iterGcd_zero, (by decide : 0 < 2), ↓reduceDIte,
      Int.gcd_def, Int.natAbs_natCast]
    exact_mod_cast gcd_two_pow_three_pow m n
  have hdvd1 : iterGcd (![(2 : ℤ) ^ m, (3 : ℤ) ^ n] : Fin 2 → ℤ) (2 - 1) ∣ 1 := by
    change iterGcd (![(2 : ℤ) ^ m, (3 : ℤ) ^ n] : Fin 2 → ℤ) 1 ∣ 1
    rw [hd]
  obtain ⟨t', ht', _⟩ :=
    (mem_rowLinearSolSet_iff_existsUnique_eulerLinearSol (s := 2) le_rfl ha hdvd1 _).mp hsol
  have ht_eq : t' = t := by
    ext k
    have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0
    have h0 := congrFun ht' 0
    rw [eulerLinearSol_fst_two_pow_three_pow m hn hd t'] at h0
    simp only [Matrix.cons_val_zero, expTwoThreeSolA_fst] at h0
    have h3 : (3 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
    have hmul : (3 : ℤ) ^ n * t' 0 = (3 : ℤ) ^ n * t 0 := by linarith
    exact mul_left_cancel₀ h3 hmul
  rw [ht_eq] at ht'
  exact ht'.symm

/-- Every pair `(x, y) = Int.expTwoThreeSolA m n t` solves `2 ^ m * x + 3 ^ n * y = 1` when
`0 < n`. -/
theorem expTwoThreeSolA_eq (m : ℕ) {n : ℕ} (hn : 0 < n) (t : ℤ) :
    (2 : ℤ) ^ m * (expTwoThreeSolA m n t).1 + (3 : ℤ) ^ n * (expTwoThreeSolA m n t).2 = 1 := by
  rw [← twoVarEulerSolA_two_pow_three_pow_eq_expTwoThreeSolA m hn t]
  have h3 : (3 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have hdvd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) ∣ 1 := by
    rw [gcd_two_pow_three_pow]; exact dvd_rfl
  exact twoVarEulerSolA_eq h3 hdvd t

/-- Unique-parameter characterization of integer solutions to `2 ^ m * x + 3 ^ n * y = 1` via
`Int.expTwoThreeSolA m n` when `0 < n`. -/
theorem two_pow_mul_add_three_pow_mul_eq_one_iff_existsUnique_expTwoThreeSolA
    (m : ℕ) {n : ℕ} (hn : 0 < n) (x y : ℤ) :
    (2 : ℤ) ^ m * x + (3 : ℤ) ^ n * y = 1 ↔ ∃! t : ℤ, (x, y) = expTwoThreeSolA m n t := by
  have h3 : (3 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have hdvd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) ∣ 1 := by
    rw [gcd_two_pow_three_pow]; exact dvd_rfl
  rw [twoVar_sol_iff_existsUnique_twoVarEulerSolA h3 hdvd]
  simp_rw [twoVarEulerSolA_two_pow_three_pow_eq_expTwoThreeSolA m hn]

/-- First closed-form characterization for `2 ^ m * x + 3 ^ n * y = 1`: when `0 < n`, an integer
pair `(x, y)` solves `2 ^ m * x + 3 ^ n * y = 1` if and only if `(x, y) = Int.expTwoThreeSolA m n t`
for some `t : ℤ`. -/
theorem two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolA (m : ℕ) {n : ℕ}
    (hn : 0 < n) (x y : ℤ) :
    (2 : ℤ) ^ m * x + (3 : ℤ) ^ n * y = 1 ↔ ∃ t : ℤ, (x, y) = expTwoThreeSolA m n t := by
  have h3 : (3 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have hdvd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) ∣ 1 := by
    rw [gcd_two_pow_three_pow]; exact dvd_rfl
  rw [twoVar_sol_iff_twoVarEulerSolA h3 hdvd]
  simp_rw [twoVarEulerSolA_two_pow_three_pow_eq_expTwoThreeSolA m hn]

/-- Every pair `(x, y) = Int.expTwoThreeSolB m n t` solves `2 ^ m * x + 3 ^ n * y = 1` when
`0 < m`. -/
theorem expTwoThreeSolB_eq {m : ℕ} (hm : 0 < m) (n : ℕ) (t : ℤ) :
    (2 : ℤ) ^ m * (expTwoThreeSolB m n t).1 + (3 : ℤ) ^ n * (expTwoThreeSolB m n t).2 = 1 := by
  rw [← twoVarEulerSolB_two_pow_three_pow_eq_expTwoThreeSolB hm n t]
  have h2 : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by decide)
  have hdvd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) ∣ 1 := by
    rw [gcd_two_pow_three_pow]; exact dvd_rfl
  exact twoVarEulerSolB_eq h2 hdvd t

/-- Unique-parameter characterization of integer solutions to `2 ^ m * x + 3 ^ n * y = 1` via
`Int.expTwoThreeSolB m n` when `0 < m`. -/
theorem two_pow_mul_add_three_pow_mul_eq_one_iff_existsUnique_expTwoThreeSolB
    {m : ℕ} (hm : 0 < m) (n : ℕ) (x y : ℤ) :
    (2 : ℤ) ^ m * x + (3 : ℤ) ^ n * y = 1 ↔ ∃! t : ℤ, (x, y) = expTwoThreeSolB m n t := by
  have h2 : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by decide)
  have hdvd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) ∣ 1 := by
    rw [gcd_two_pow_three_pow]; exact dvd_rfl
  rw [twoVar_sol_iff_existsUnique_twoVarEulerSolB h2 hdvd]
  simp_rw [twoVarEulerSolB_two_pow_three_pow_eq_expTwoThreeSolB hm n]

/-- Second closed-form characterization for `2 ^ m * x + 3 ^ n * y = 1`: when `0 < m`, an integer
pair `(x, y)` solves `2 ^ m * x + 3 ^ n * y = 1` if and only if `(x, y) = Int.expTwoThreeSolB m n t`
for some `t : ℤ`. -/
theorem two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolB {m : ℕ} (hm : 0 < m)
    (n : ℕ) (x y : ℤ) :
    (2 : ℤ) ^ m * x + (3 : ℤ) ^ n * y = 1 ↔ ∃ t : ℤ, (x, y) = expTwoThreeSolB m n t := by
  have h2 : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by decide)
  have hdvd : (Int.gcd ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) : ℤ) ∣ 1 := by
    rw [gcd_two_pow_three_pow]; exact dvd_rfl
  rw [twoVar_sol_iff_twoVarEulerSolB h2 hdvd]
  simp_rw [twoVarEulerSolB_two_pow_three_pow_eq_expTwoThreeSolB hm n]

/-- For positive integers `0 < m` and `0 < n`, all integer solutions `(x, y)` to
`2 ^ m * x + 3 ^ n * y = 1` are equivalently parametrized by `Int.expTwoThreeSolA m n t` and by
`Int.expTwoThreeSolB m n t`. -/
theorem two_pow_three_pow_solutions {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ x y : ℤ, (2 : ℤ) ^ m * x + (3 : ℤ) ^ n * y = 1 ↔
      ∃ t : ℤ, (x, y) = expTwoThreeSolA m n t) ∧
    (∀ x y : ℤ, (2 : ℤ) ^ m * x + (3 : ℤ) ^ n * y = 1 ↔
      ∃ t : ℤ, (x, y) = expTwoThreeSolB m n t) :=
  ⟨two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolA m hn,
    two_pow_mul_add_three_pow_mul_eq_one_iff_expTwoThreeSolB hm n⟩

end ExponentialTwoThree

end Int

end Papers.arxiv_1103_1418
