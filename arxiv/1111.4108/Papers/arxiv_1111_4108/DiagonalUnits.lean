module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Wenlei, Zhu Jun, "Jordan product
   determined points in matrix algebras", arXiv:1111.4108, https://arxiv.org/abs/1111.4108.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_4108.Defs

import Mathlib.Tactic.Abel

/-!
# Jordan Product Determined Points: Diagonal Matrix Units (Theorem 2.2)

This module proves Theorem 2.2 of Yang Wenlei and Zhu Jun, *Jordan product determined points in
matrix algebras* (`arXiv:1111.4108`), showing that for `3 ≤ n` every diagonal matrix unit
$e_{ss}$ in $M_n(R)$ is a Jordan product determined point under standard Lean axioms whenever `2`
(in particular `6`) is invertible in `R`.

## Main declarations

* `Papers.arxiv_1111_4108.isJordanProductDeterminedPoint_single_diag_of_isUnit_two`:
  Theorem 2.2 over any commutative ring `R` with `IsUnit (2 : R)`.
* `Papers.arxiv_1111_4108.isJordanProductDeterminedPoint_single_diag`:
  Theorem 2.2 over any commutative ring `R` with `IsUnit (6 : R)`.

## Source correspondence

* `main.tex` lines 48-175: Theorem 2.2, identities (1)-(20), and
  verification of relations (21)-(23) for Step 3 (`sum_apply_eq_zero_of_single_relations`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1111_4108

/-- Helper identity `c2 • x + c2 • x - x = 0` when `c2 + c2 = 1`. -/
private theorem two_half_smul_sub {R Y : Type*} [CommRing R] [AddCommGroup Y] [Module R Y]
    {c2 : R} (hc2_add : c2 + c2 = 1) (x : Y) : c2 • x + c2 • x - x = 0 := by
  rw [← add_smul, hc2_add, one_smul, sub_self]

section DiagHelpers

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] {n : ℕ} (s : Fin n)
  (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
  (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single s s 1 → φ x y = w)
  {c2 : R} (hc2_add : c2 + c2 = 1)

include s φ w hw hc2_add

/-- Diagonal-unit identity `c2 • φ (Matrix.single s s 1) (Matrix.single s s 1) = w` when
`c2 + c2 = 1`. -/
private theorem diag_eq1 : c2 • φ (Matrix.single s s 1) (Matrix.single s s 1) = w := by
  have hmul :
      (c2 • Matrix.single s s (1 : R)) * Matrix.single s s 1 +
        Matrix.single s s 1 * (c2 • Matrix.single s s 1) = Matrix.single s s 1 := by
    simp only [smul_mul_assoc, mul_smul_comm, single_one_mul_single_one, ↓reduceIte,
      ← add_smul, hc2_add, one_smul]
  simpa only [map_smul, LinearMap.smul_apply] using hw _ _ hmul

variable (h1 : c2 • φ (Matrix.single s s 1) (Matrix.single s s 1) = w)
include h1

/-- Vanishing identity `φ (Matrix.single i j 1) (Matrix.single s s 1) = 0` for `i ≠ s`
and `j ≠ s`. -/
private theorem diag_eq2 {i j : Fin n} (his : i ≠ s) (hjs : j ≠ s) :
    φ (Matrix.single i j 1) (Matrix.single s s 1) = 0 := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single i j 1) * Matrix.single s s 1 +
        Matrix.single s s 1 * (c2 • Matrix.single s s 1 + Matrix.single i j 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, single_one_mul_single_one,
      his.symm, hjs, ↓reduceIte, add_zero]
    rw [← add_smul, hc2_add, one_smul]
  have h := hw _ _ hmul
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1] at h
  rw [← sub_eq_zero.mpr h]; abel

variable (hsymm : ∀ x y, φ x y = φ y x)
include hsymm

variable (h2eq : ∀ a b, a ≠ s → b ≠ s → φ (Matrix.single a b 1) (Matrix.single s s 1) = 0)
include h2eq

/-- Vanishing identity `φ (Matrix.single i j 1) (Matrix.single k m 1) = 0` for `i, j, k, m ≠ s`,
`i ≠ m`, and `j ≠ k`. -/
private theorem diag_eq3 {i j k m : Fin n} (his : i ≠ s) (hjs : j ≠ s) (hks : k ≠ s)
    (hms : m ≠ s) (him : i ≠ m) (hjk : j ≠ k) :
    φ (Matrix.single i j 1) (Matrix.single k m 1) = 0 := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single i j 1) *
          (Matrix.single s s 1 + Matrix.single k m 1) +
        (Matrix.single s s 1 + Matrix.single k m 1) *
          (c2 • Matrix.single s s 1 + Matrix.single i j 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, single_one_mul_single_one,
      his.symm, hjs, hks.symm, hms, him.symm, hjk, ↓reduceIte, smul_zero, add_zero]
    rw [← add_smul, hc2_add, one_smul]
  have h := hw _ _ hmul
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1,
    (hsymm _ _).trans (h2eq k m hks hms), h2eq i j his hjs, smul_zero, zero_add, add_zero] at h
  rw [← sub_eq_zero.mpr h]; abel

/-- Chain identity `φ (Matrix.single i k 1) (Matrix.single k k 1) =
φ (Matrix.single i k 1) (Matrix.single i i 1)` for `i, k ≠ s` and `i ≠ k`. -/
private theorem diag_eq4 {i k : Fin n} (his : i ≠ s) (hks : k ≠ s) (hik : i ≠ k) :
    φ (Matrix.single i k 1) (Matrix.single k k 1) =
      φ (Matrix.single i k 1) (Matrix.single i i 1) := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single i k 1) *
          (Matrix.single s s 1 + Matrix.single k k 1 - Matrix.single i i 1) +
        (Matrix.single s s 1 + Matrix.single k k 1 - Matrix.single i i 1) *
          (c2 • Matrix.single s s 1 + Matrix.single i k 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, his, his.symm, hks, hks.symm, hik.symm, ↓reduceIte,
      smul_zero, add_zero, zero_add, sub_zero, zero_sub]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1,
    (hsymm _ _).trans (h2eq k k hks hks), (hsymm _ _).trans (h2eq i i his his),
    h2eq i k his hks, add_zero] at h
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h]; abel

/-- Chain identity `φ (Matrix.single i j 1) (Matrix.single j k 1) =
φ (Matrix.single i k 1) (Matrix.single k k 1)` for `i, j, k ≠ s` with `j ≠ k` and `i ≠ k`. -/
private theorem diag_eq5
    (h3 : ∀ a b c d, a ≠ s → b ≠ s → c ≠ s → d ≠ s → a ≠ d → b ≠ c →
      φ (Matrix.single a b 1) (Matrix.single c d 1) = 0)
    {i j k : Fin n} (his : i ≠ s) (hjs : j ≠ s) (hks : k ≠ s)
    (hjk : j ≠ k) (hik : i ≠ k) :
    φ (Matrix.single i j 1) (Matrix.single j k 1) =
      φ (Matrix.single i k 1) (Matrix.single k k 1) := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single i j 1 + Matrix.single i k 1) *
          (Matrix.single s s 1 + Matrix.single j k 1 - Matrix.single k k 1) +
        (Matrix.single s s 1 + Matrix.single j k 1 - Matrix.single k k 1) *
          (c2 • Matrix.single s s 1 + Matrix.single i j 1 + Matrix.single i k 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, his.symm, hjs, hjs.symm, hks, hks.symm, hjk, hjk.symm,
      hik.symm, ↓reduceIte, smul_zero, add_zero, zero_add, sub_zero]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1,
    (hsymm _ _).trans (h2eq j k hjs hks), (hsymm _ _).trans (h2eq k k hks hks),
    h2eq i j his hjs, h2eq i k his hks, h3 i j k k his hjs hks hks hik hjk,
    h3 i k j k his hks hjs hks hik hjk.symm, add_zero] at h
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h]; abel

/-- Swap identity `2 • φ (Matrix.single i j 1) (Matrix.single j i 1) =
φ (Matrix.single i i 1) (Matrix.single i i 1) + φ (Matrix.single j j 1) (Matrix.single j j 1)`
for `i, j ≠ s` and `i ≠ j`. -/
private theorem diag_eq8 (hc2 : 2 * c2 = 1)
    (h3 : ∀ a b c d, a ≠ s → b ≠ s → c ≠ s → d ≠ s → a ≠ d → b ≠ c →
      φ (Matrix.single a b 1) (Matrix.single c d 1) = 0)
    (h4 : ∀ a b, a ≠ s → b ≠ s → a ≠ b →
      φ (Matrix.single a b 1) (Matrix.single b b 1) =
        φ (Matrix.single a b 1) (Matrix.single a a 1))
    {i j : Fin n} (his : i ≠ s) (hjs : j ≠ s) (hij : i ≠ j) :
    (2 : R) • φ (Matrix.single i j 1) (Matrix.single j i 1) =
      φ (Matrix.single i i 1) (Matrix.single i i 1) +
        φ (Matrix.single j j 1) (Matrix.single j j 1) := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + c2 • Matrix.single i i 1 +
          Matrix.single i j 1 - c2 • Matrix.single j j 1) *
        (Matrix.single s s 1 + Matrix.single j i 1 -
          Matrix.single i i 1 + Matrix.single j j 1) +
      (Matrix.single s s 1 + Matrix.single j i 1 -
          Matrix.single i i 1 + Matrix.single j j 1) *
        (c2 • Matrix.single s s 1 + c2 • Matrix.single i i 1 +
          Matrix.single i j 1 - c2 • Matrix.single j j 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_sub, single_one_mul_single_one, his, his.symm, hjs, hjs.symm,
      hij, hij.symm, ↓reduceIte, smul_zero, add_zero, zero_add, sub_zero]
    apply eq_of_sub_eq_zero
    calc
      _ - Matrix.single s s (1 : R)
        = (c2 • Matrix.single s s 1 + c2 • Matrix.single s s 1 - Matrix.single s s 1) -
            (c2 • Matrix.single i i 1 + c2 • Matrix.single i i 1 - Matrix.single i i 1) -
            (c2 • Matrix.single j j 1 + c2 • Matrix.single j j 1 - Matrix.single j j 1) := by
          abel
      _ = 0 := by simp only [two_half_smul_sub hc2_add, sub_zero]
  have h := hw _ _ hmul
  have h4ji : φ (Matrix.single i i 1) (Matrix.single j i 1) =
      φ (Matrix.single j j 1) (Matrix.single j i 1) := by
    rw [hsymm (Matrix.single i i 1), hsymm (Matrix.single j j 1)]
    exact h4 j i hjs his hij.symm
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h1, (hsymm _ _).trans (h2eq j i hjs his),
    (hsymm _ _).trans (h2eq i i his his), (hsymm _ _).trans (h2eq j j hjs hjs),
    h2eq i i his his, h2eq i j his hjs, h2eq j j hjs hjs,
    h3 i i j j his his hjs hjs hij hij, h3 j j i i hjs hjs his his hij.symm hij.symm,
    h4 i j his hjs hij, h4ji, smul_zero, add_zero, sub_zero, zero_add] at h
  have hhalf :
      φ (Matrix.single i j 1) (Matrix.single j i 1) =
        c2 • φ (Matrix.single i i 1) (Matrix.single i i 1) +
          c2 • φ (Matrix.single j j 1) (Matrix.single j j 1) := by
    apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h]; abel
  simpa only [smul_add, smul_smul, hc2, one_smul] using congrArg ((2 : R) • ·) hhalf

/-- Chain identity `φ (Matrix.single s i 1) (Matrix.single s s 1) =
φ (Matrix.single s i 1) (Matrix.single i i 1)` for `i ≠ s`. -/
private theorem diag_eq9 {i : Fin n} (his : i ≠ s) :
    φ (Matrix.single s i 1) (Matrix.single s s 1) =
      φ (Matrix.single s i 1) (Matrix.single i i 1) := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) - Matrix.single s i 1) *
          (Matrix.single s s 1 - Matrix.single i i 1) +
        (Matrix.single s s 1 - Matrix.single i i 1) *
          (c2 • Matrix.single s s 1 - Matrix.single s i 1) =
      Matrix.single s s 1 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, single_one_mul_single_one,
      his, his.symm, ↓reduceIte, smul_zero, sub_zero, zero_sub]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1,
    (hsymm _ _).trans (h2eq i i his his), smul_zero] at h
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h.symm]; abel

/-- Chain identity `φ (Matrix.single i s 1) (Matrix.single s s 1) =
φ (Matrix.single i s 1) (Matrix.single i i 1)` for `i ≠ s`. -/
private theorem diag_eq10 {i : Fin n} (his : i ≠ s) :
    φ (Matrix.single i s 1) (Matrix.single s s 1) =
      φ (Matrix.single i s 1) (Matrix.single i i 1) := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) - Matrix.single i s 1) *
          (Matrix.single s s 1 - Matrix.single i i 1) +
        (Matrix.single s s 1 - Matrix.single i i 1) *
          (c2 • Matrix.single s s 1 - Matrix.single i s 1) =
      Matrix.single s s 1 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, single_one_mul_single_one,
      his, his.symm, ↓reduceIte, smul_zero, sub_zero, zero_sub]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1,
    (hsymm _ _).trans (h2eq i i his his), smul_zero] at h
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h.symm]; abel

/-- Vanishing identity `φ (Matrix.single s j 1) (Matrix.single k m 1) = 0` for `j, k, m ≠ s`
and `j ≠ k`. -/
private theorem diag_eq11
    (h9 : ∀ a, a ≠ s →
      φ (Matrix.single s a 1) (Matrix.single s s 1) =
        φ (Matrix.single s a 1) (Matrix.single a a 1))
    {j k m : Fin n} (hjs : j ≠ s) (hks : k ≠ s) (hms : m ≠ s) (hjk : j ≠ k) :
    φ (Matrix.single s j 1) (Matrix.single k m 1) = 0 := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single s j 1) *
          (Matrix.single s s 1 + Matrix.single k m 1 - Matrix.single j j 1) +
        (Matrix.single s s 1 + Matrix.single k m 1 - Matrix.single j j 1) *
          (c2 • Matrix.single s s 1 + Matrix.single s j 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, hjs, hjs.symm, hks.symm, hms, hjk, ↓reduceIte,
      smul_zero, add_zero, zero_add, sub_zero]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1,
    (hsymm _ _).trans (h2eq k m hks hms), (hsymm _ _).trans (h2eq j j hjs hjs),
    h9 j hjs, smul_zero] at h
  rw [← sub_eq_zero.mpr h]; abel

omit h2eq in
/-- Self-vanishing identity `φ (Matrix.single s i 1) (Matrix.single s i 1) = 0` for `i ≠ s`. -/
private theorem diag_eq12 (h2 : IsUnit (2 : R)) (hc2 : 2 * c2 = 1)
    {i : Fin n} (his : i ≠ s) :
    φ (Matrix.single s i 1) (Matrix.single s i 1) = 0 := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single s i 1) *
          (Matrix.single s s 1 - (2 : R) • Matrix.single s i 1) +
        (Matrix.single s s 1 - (2 : R) • Matrix.single s i 1) *
          (c2 • Matrix.single s s 1 + Matrix.single s i 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, his, ↓reduceIte,
      smul_zero, add_zero, sub_zero, smul_smul, hc2, one_smul]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
    smul_smul, hc2, one_smul, h1, hsymm (Matrix.single s s 1) (Matrix.single s i 1)] at h
  apply eq_zero_of_two_smul_eq_zero h2
  rw [← sub_eq_zero.mpr h.symm]; abel

/-- Vanishing identity `φ (Matrix.single s j 1) (Matrix.single s i 1) = 0` for `i, j ≠ s`
and `i ≠ j`. -/
private theorem diag_eq13
    (h9 : ∀ a, a ≠ s →
      φ (Matrix.single s a 1) (Matrix.single s s 1) =
        φ (Matrix.single s a 1) (Matrix.single a a 1))
    (h11 : ∀ a b c, a ≠ s → b ≠ s → c ≠ s → a ≠ b →
      φ (Matrix.single s a 1) (Matrix.single b c 1) = 0)
    (h12 : ∀ a, a ≠ s → φ (Matrix.single s a 1) (Matrix.single s a 1) = 0)
    {i j : Fin n} (his : i ≠ s) (hjs : j ≠ s) (hij : i ≠ j) :
    φ (Matrix.single s j 1) (Matrix.single s i 1) = 0 := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single s j 1 - c2 • Matrix.single s i 1) *
          (Matrix.single s s 1 + Matrix.single s i 1 - Matrix.single j j 1) +
        (Matrix.single s s 1 + Matrix.single s i 1 - Matrix.single j j 1) *
          (c2 • Matrix.single s s 1 + Matrix.single s j 1 - c2 • Matrix.single s i 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, his, hjs, hjs.symm, hij, ↓reduceIte,
      smul_zero, add_zero, zero_add, sub_zero]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h1, (hsymm _ _).trans (h2eq j j hjs hjs), h9 j hjs,
    h11 i j j his hjs hjs hij, h12 i his, hsymm (Matrix.single s s 1) (Matrix.single s i 1),
    smul_zero, sub_zero] at h
  rw [← sub_eq_zero.mpr h]; abel

/-- Vanishing identity `φ (Matrix.single j s 1) (Matrix.single k m 1) = 0` for `j, k, m ≠ s`
and `j ≠ m`. -/
private theorem diag_eq14
    (h10 : ∀ a, a ≠ s →
      φ (Matrix.single a s 1) (Matrix.single s s 1) =
        φ (Matrix.single a s 1) (Matrix.single a a 1))
    {j k m : Fin n} (hjs : j ≠ s) (hks : k ≠ s) (hms : m ≠ s) (hjm : j ≠ m) :
    φ (Matrix.single j s 1) (Matrix.single k m 1) = 0 := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single j s 1) *
          (Matrix.single s s 1 + Matrix.single k m 1 - Matrix.single j j 1) +
        (Matrix.single s s 1 + Matrix.single k m 1 - Matrix.single j j 1) *
          (c2 • Matrix.single s s 1 + Matrix.single j s 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, hjs, hjs.symm, hks.symm, hms, hjm.symm, ↓reduceIte,
      smul_zero, add_zero, sub_zero, zero_sub]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1,
    (hsymm _ _).trans (h2eq k m hks hms), (hsymm _ _).trans (h2eq j j hjs hjs),
    h10 j hjs, smul_zero] at h
  rw [← sub_eq_zero.mpr h]; abel

omit h2eq in
/-- Self-vanishing identity `φ (Matrix.single i s 1) (Matrix.single i s 1) = 0` for `i ≠ s`. -/
private theorem diag_eq15 (h2 : IsUnit (2 : R)) (hc2 : 2 * c2 = 1)
    {i : Fin n} (his : i ≠ s) :
    φ (Matrix.single i s 1) (Matrix.single i s 1) = 0 := by
  have hc2' : c2 * 2 = 1 := by rw [mul_comm, hc2]
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single i s 1) *
          (Matrix.single s s 1 - (2 : R) • Matrix.single i s 1) +
        (Matrix.single s s 1 - (2 : R) • Matrix.single i s 1) *
          (c2 • Matrix.single s s 1 + Matrix.single i s 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_sub, single_one_mul_single_one, his.symm, ↓reduceIte,
      smul_zero, add_zero, sub_zero, smul_smul, hc2', one_smul]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_add, smul_smul, hc2, one_smul, h1,
    hsymm (Matrix.single s s 1) (Matrix.single i s 1)] at h
  apply eq_zero_of_two_smul_eq_zero h2
  rw [← sub_eq_zero.mpr h.symm]; abel

/-- Vanishing identity `φ (Matrix.single j s 1) (Matrix.single i s 1) = 0` for `i, j ≠ s`
and `i ≠ j`. -/
private theorem diag_eq16
    (h10 : ∀ a, a ≠ s →
      φ (Matrix.single a s 1) (Matrix.single s s 1) =
        φ (Matrix.single a s 1) (Matrix.single a a 1))
    (h14 : ∀ a b c, a ≠ s → b ≠ s → c ≠ s → a ≠ c →
      φ (Matrix.single a s 1) (Matrix.single b c 1) = 0)
    (h15 : ∀ a, a ≠ s → φ (Matrix.single a s 1) (Matrix.single a s 1) = 0)
    {i j : Fin n} (his : i ≠ s) (hjs : j ≠ s) (hij : i ≠ j) :
    φ (Matrix.single j s 1) (Matrix.single i s 1) = 0 := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single j s 1 - c2 • Matrix.single i s 1) *
          (Matrix.single s s 1 + Matrix.single i s 1 - Matrix.single j j 1) +
        (Matrix.single s s 1 + Matrix.single i s 1 - Matrix.single j j 1) *
          (c2 • Matrix.single s s 1 + Matrix.single j s 1 - c2 • Matrix.single i s 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_add, single_one_mul_single_one, his.symm, hjs, hjs.symm,
      hij.symm, ↓reduceIte, smul_zero, add_zero, sub_zero, zero_sub]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h1, (hsymm _ _).trans (h2eq j j hjs hjs), h10 j hjs,
    h14 i j j his hjs hjs hij, h15 i his, hsymm (Matrix.single s s 1) (Matrix.single i s 1),
    smul_zero, sub_zero] at h
  rw [← sub_eq_zero.mpr h]; abel

/-- Chain identity `φ (Matrix.single i k 1) (Matrix.single k s 1) =
φ (Matrix.single i s 1) (Matrix.single s s 1)` for `i, k ≠ s` and `i ≠ k`. -/
private theorem diag_eq17
    (h10 : ∀ a, a ≠ s →
      φ (Matrix.single a s 1) (Matrix.single s s 1) =
        φ (Matrix.single a s 1) (Matrix.single a a 1))
    (h16 : ∀ a b, a ≠ s → b ≠ s → a ≠ b →
      φ (Matrix.single b s 1) (Matrix.single a s 1) = 0)
    {i k : Fin n} (his : i ≠ s) (hks : k ≠ s) (hik : i ≠ k) :
    φ (Matrix.single i k 1) (Matrix.single k s 1) =
      φ (Matrix.single i s 1) (Matrix.single s s 1) := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single i k 1 -
          Matrix.single i s 1 - c2 • Matrix.single k k 1) *
        (Matrix.single s s 1 + Matrix.single k s 1) +
      (Matrix.single s s 1 + Matrix.single k s 1) *
        (c2 • Matrix.single s s 1 + Matrix.single i k 1 -
          Matrix.single i s 1 - c2 • Matrix.single k k 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_add, single_one_mul_single_one, his.symm, hks, hks.symm,
      ↓reduceIte, smul_zero, add_zero, zero_add, sub_zero]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  have h10k : φ (Matrix.single s s 1) (Matrix.single k s 1) =
      φ (Matrix.single k k 1) (Matrix.single k s 1) := by
    rw [hsymm (Matrix.single s s 1), hsymm (Matrix.single k k 1)]
    exact h10 k hks
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h1, h10k, h2eq i k his hks, h2eq k k hks hks,
    h16 k i hks his hik.symm, smul_zero, add_zero, sub_zero] at h
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h]; abel

/-- Chain identity `φ (Matrix.single s k 1) (Matrix.single k i 1) =
φ (Matrix.single s s 1) (Matrix.single s i 1)` for `i, k ≠ s` and `i ≠ k`. -/
private theorem diag_eq18
    (h9 : ∀ a, a ≠ s →
      φ (Matrix.single s a 1) (Matrix.single s s 1) =
        φ (Matrix.single s a 1) (Matrix.single a a 1))
    (h13 : ∀ a b, a ≠ s → b ≠ s → a ≠ b →
      φ (Matrix.single s b 1) (Matrix.single s a 1) = 0)
    {i k : Fin n} (his : i ≠ s) (hks : k ≠ s) (hik : i ≠ k) :
    φ (Matrix.single s k 1) (Matrix.single k i 1) =
      φ (Matrix.single s s 1) (Matrix.single s i 1) := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single k i 1 -
          Matrix.single s i 1 - c2 • Matrix.single k k 1) *
        (Matrix.single s s 1 + Matrix.single s k 1) +
      (Matrix.single s s 1 + Matrix.single s k 1) *
        (c2 • Matrix.single s s 1 + Matrix.single k i 1 -
          Matrix.single s i 1 - c2 • Matrix.single k k 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, his, hks, hks.symm,
      ↓reduceIte, smul_zero, add_zero, zero_add, sub_zero]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  have h9k : φ (Matrix.single s s 1) (Matrix.single s k 1) =
      φ (Matrix.single k k 1) (Matrix.single s k 1) := by
    rw [hsymm (Matrix.single s s 1), hsymm (Matrix.single k k 1)]
    exact h9 k hks
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h1, h9k, h2eq k i hks his, h2eq k k hks hks,
    h13 k i hks his hik.symm, hsymm (Matrix.single k i 1) (Matrix.single s k 1),
    hsymm (Matrix.single s i 1) (Matrix.single s s 1), smul_zero, add_zero, sub_zero] at h
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h]; abel

/-- Chain identity `φ (Matrix.single s k 1) (Matrix.single j s 1) =
φ (Matrix.single j k 1) (Matrix.single k k 1)` for `j, k ≠ s` and `j ≠ k`. -/
private theorem diag_eq19
    (h9 : ∀ a, a ≠ s →
      φ (Matrix.single s a 1) (Matrix.single s s 1) =
        φ (Matrix.single s a 1) (Matrix.single a a 1))
    (h14 : ∀ a b c, a ≠ s → b ≠ s → c ≠ s → a ≠ c →
      φ (Matrix.single a s 1) (Matrix.single b c 1) = 0)
    (h15 : ∀ a, a ≠ s → φ (Matrix.single a s 1) (Matrix.single a s 1) = 0)
    {j k : Fin n} (hjs : j ≠ s) (hks : k ≠ s) (hjk : j ≠ k) :
    φ (Matrix.single s k 1) (Matrix.single j s 1) =
      φ (Matrix.single j k 1) (Matrix.single k k 1) := by
  have hmul :
      (c2 • Matrix.single s s (1 : R) + Matrix.single s k 1 +
          Matrix.single j k 1 - c2 • Matrix.single j s 1) *
        (Matrix.single s s 1 + Matrix.single j s 1 - Matrix.single k k 1) +
      (Matrix.single s s 1 + Matrix.single j s 1 - Matrix.single k k 1) *
        (c2 • Matrix.single s s 1 + Matrix.single s k 1 +
          Matrix.single j k 1 - c2 • Matrix.single j s 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_add, single_one_mul_single_one, hjs.symm, hks, hks.symm,
      hjk.symm, ↓reduceIte, smul_zero, add_zero, zero_add, sub_zero]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h1, (hsymm _ _).trans (h2eq k k hks hks), h9 k hks,
    h2eq j k hjs hks, (hsymm _ _).trans (h14 j j k hjs hjs hks hjk), h15 j hjs,
    h14 j k k hjs hks hks hjk, hsymm (Matrix.single s s 1) (Matrix.single j s 1),
    smul_zero, add_zero, sub_zero, zero_add] at h
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h]; abel

omit h2eq in
/-- Swap identity `2 • φ (Matrix.single s i 1) (Matrix.single i s 1) =
φ (Matrix.single s s 1) (Matrix.single s s 1) + φ (Matrix.single i i 1) (Matrix.single i i 1)`
for `i ≠ s`. -/
private theorem diag_eq20 (hc2 : 2 * c2 = 1)
    (h12 : ∀ a, a ≠ s → φ (Matrix.single s a 1) (Matrix.single s a 1) = 0)
    (h15 : ∀ a, a ≠ s → φ (Matrix.single a s 1) (Matrix.single a s 1) = 0)
    {i : Fin n} (his : i ≠ s) :
    (2 : R) • φ (Matrix.single s i 1) (Matrix.single i s 1) =
      φ (Matrix.single s s 1) (Matrix.single s s 1) +
        φ (Matrix.single i i 1) (Matrix.single i i 1) := by
  let c4 : R := c2 * c2
  have hc2' : c2 * 2 = 1 := by rw [mul_comm, hc2]
  have hc2_sq : c2 * c2 = c4 := rfl
  have hc24 : 2 * c4 = c2 := by dsimp only [c4]; rw [← mul_assoc, hc2, one_mul]
  have hc42 : c4 * 2 = c2 := by rw [mul_comm, hc24]
  have hmul :
      ((2 : R) • Matrix.single s i (1 : R) + c2 • Matrix.single i s 1 -
          Matrix.single i i 1) *
        (Matrix.single s i 1 + c4 • Matrix.single i s 1 + c2 • Matrix.single i i 1) +
      (Matrix.single s i 1 + c4 • Matrix.single i s 1 + c2 • Matrix.single i i 1) *
        ((2 : R) • Matrix.single s i 1 + c2 • Matrix.single i s 1 -
          Matrix.single i i 1) =
      Matrix.single s s 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, single_one_mul_single_one, his, his.symm, ↓reduceIte,
      smul_zero, add_zero, zero_add, sub_zero, smul_smul, hc2', hc2_sq, hc24, hc42, one_smul]
    apply eq_of_sub_eq_zero
    rw [← two_half_smul_sub hc2_add (Matrix.single s s (1 : R))]; abel
  have h := hw _ _ hmul
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_add, smul_sub, h12 i his, h15 i his,
    hsymm (Matrix.single i s 1) (Matrix.single s i 1),
    hsymm (Matrix.single i i 1) (Matrix.single s i 1),
    hsymm (Matrix.single i i 1) (Matrix.single i s 1),
    smul_zero, add_zero, zero_add, smul_smul, hc42, hc2', hc2_sq, one_smul] at h
  have hhalf :
      φ (Matrix.single s i 1) (Matrix.single i s 1) =
        c2 • φ (Matrix.single s s 1) (Matrix.single s s 1) +
          c2 • φ (Matrix.single i i 1) (Matrix.single i i 1) := by
    apply eq_of_sub_eq_zero
    rw [h1, ← sub_zero (0 : X)]
    nth_rw 1 [← sub_eq_zero.mpr h]
    rw [← two_half_smul_sub hc2_add (φ (Matrix.single s i 1) (Matrix.single i s 1))]
    abel
  simpa only [smul_add, smul_smul, hc2, one_smul] using congrArg ((2 : R) • ·) hhalf

end DiagHelpers

/-- Theorem 2.2 (`main.tex:48-175`): over any commutative ring `R` with `2` invertible and `3 ≤ n`,
every diagonal matrix unit `Matrix.single s s (1 : R)` is a Jordan product determined point in
`Matrix (Fin n) (Fin n) R`. -/
theorem isJordanProductDeterminedPoint_single_diag_of_isUnit_two.{u, v} {R : Type u} [CommRing R]
    (h2 : IsUnit (2 : R)) {n : ℕ} (hn : 3 ≤ n) (s : Fin n) :
    IsJordanProductDeterminedPoint.{u, v} (Matrix.single s s (1 : R)) := by
  rw [isJordanProductDeterminedPoint_iff_sum_jordanMul_eq_zero h2]
  intro X _ _ φ hsymm ⟨w, hw⟩ l x y hsum
  obtain ⟨u2, hu2⟩ := id h2
  let c2 : R := (u2⁻¹ : Rˣ).val
  have hc2 : 2 * c2 = 1 := by dsimp only [c2]; rw [← hu2]; exact Units.mul_inv u2
  have hc2_add : c2 + c2 = 1 := by rw [← two_mul, hc2]
  have h1 := diag_eq1 s φ w hw hc2_add
  have h2eq := fun a b ha hb ↦ diag_eq2 s φ w hw hc2_add h1 (i := a) (j := b) ha hb
  have h3 := fun a b c d ha hb hc hd had hbc ↦
    diag_eq3 s φ w hw hc2_add h1 hsymm h2eq (i := a) (j := b) (k := c) (m := d)
      ha hb hc hd had hbc
  have h4 := fun a b ha hb hab ↦
    diag_eq4 s φ w hw hc2_add h1 hsymm h2eq (i := a) (k := b) ha hb hab
  have h5 := fun a b c ha hb hc hbc hac ↦
    diag_eq5 s φ w hw hc2_add h1 hsymm h2eq h3 (i := a) (j := b) (k := c) ha hb hc hbc hac
  have h8 := fun a b ha hb hab ↦
    diag_eq8 s φ w hw hc2_add h1 hsymm h2eq hc2 h3 h4 (i := a) (j := b) ha hb hab
  have h9 := fun a ha ↦ diag_eq9 s φ w hw hc2_add h1 hsymm h2eq (i := a) ha
  have h10 := fun a ha ↦ diag_eq10 s φ w hw hc2_add h1 hsymm h2eq (i := a) ha
  have h11 := fun a b c ha hb hc hab ↦
    diag_eq11 s φ w hw hc2_add h1 hsymm h2eq h9 (j := a) (k := b) (m := c) ha hb hc hab
  have h12 := fun a ha ↦ diag_eq12 s φ w hw hc2_add h1 hsymm h2 hc2 (i := a) ha
  have h13 := fun a b ha hb hab ↦
    diag_eq13 s φ w hw hc2_add h1 hsymm h2eq h9 h11 h12 (i := a) (j := b) ha hb hab
  have h14 := fun a b c ha hb hc hac ↦
    diag_eq14 s φ w hw hc2_add h1 hsymm h2eq h10 (j := a) (k := b) (m := c) ha hb hc hac
  have h15 := fun a ha ↦ diag_eq15 s φ w hw hc2_add h1 hsymm h2 hc2 (i := a) ha
  have h16 := fun a b ha hb hab ↦
    diag_eq16 s φ w hw hc2_add h1 hsymm h2eq h10 h14 h15 (i := a) (j := b) ha hb hab
  have h17 := fun a b ha hb hab ↦
    diag_eq17 s φ w hw hc2_add h1 hsymm h2eq h10 h16 (i := a) (k := b) ha hb hab
  have h18 := fun a b ha hb hab ↦
    diag_eq18 s φ w hw hc2_add h1 hsymm h2eq h9 h13 (i := a) (k := b) ha hb hab
  have h19 := fun a b ha hb hab ↦
    diag_eq19 s φ w hw hc2_add h1 hsymm h2eq h9 h14 h15 (j := a) (k := b) ha hb hab
  have h20 := fun a ha ↦ diag_eq20 s φ w hw hc2_add h1 hsymm hc2 h12 h15 (i := a) ha
  have h21 : ∀ i j k m : Fin n, i ≠ m → j ≠ k →
      φ (Matrix.single i j (1 : R)) (Matrix.single k m 1) = 0 := by
    intro i j k m him hjk
    by_cases hi : i = s
    · subst i
      have hms : m ≠ s := Ne.symm him
      by_cases hj : j = s
      · subst j; exact (hsymm _ _).trans (h2eq k m (Ne.symm hjk) hms)
      · by_cases hk : k = s
        · subst k
          by_cases hjm : j = m
          · subst m; exact h12 j hj
          · exact h13 m j hms hj (Ne.symm hjm)
        · exact h11 j k m hj hk hms hjk
    · by_cases hj : j = s
      · subst j
        have hks : k ≠ s := Ne.symm hjk
        by_cases hm : m = s
        · subst m
          by_cases hik : i = k
          · subst k; exact h15 i hi
          · exact h16 k i hks hi (Ne.symm hik)
        · exact h14 i k m hi hks hm him
      · by_cases hk : k = s
        · subst k
          by_cases hm : m = s
          · subst m; exact h2eq i j hi hj
          · exact (hsymm _ _).trans (h11 m i j hm hi hj (Ne.symm him))
        · by_cases hm : m = s
          · subst m; exact (hsymm _ _).trans (h14 k i j hk hi hj (Ne.symm hjk))
          · exact h3 i j k m hi hj hk hm him hjk
  have h22 : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      φ (Matrix.single i j (1 : R)) (Matrix.single j k 1) =
        φ (Matrix.single i k 1) (Matrix.single k k 1) ∧
      φ (Matrix.single i k 1) (Matrix.single k k 1) =
        φ (Matrix.single i i 1) (Matrix.single i k 1) := by
    intro i j k hij hjk hik
    by_cases hi : i = s
    · subst i
      have h2_part : φ (Matrix.single s k 1) (Matrix.single k k 1) =
          φ (Matrix.single s s 1) (Matrix.single s k 1) := by
        rw [hsymm (Matrix.single s s 1)]; exact (h9 k (Ne.symm hik)).symm
      exact ⟨(h18 k j (Ne.symm hik) (Ne.symm hij) (Ne.symm hjk)).trans h2_part.symm, h2_part⟩
    · by_cases hj : j = s
      · subst j
        refine ⟨?_, ?_⟩
        · rw [hsymm]; exact h19 i k hij (Ne.symm hjk) hik
        · rw [hsymm (Matrix.single i i 1)]; exact h4 i k hi (Ne.symm hjk) hik
      · by_cases hk : k = s
        · subst k
          refine ⟨h17 i j hi hj hij, ?_⟩
          rw [hsymm (Matrix.single i i 1)]; exact h10 i hi
        · refine ⟨h5 i j k hi hj hk hjk hik, ?_⟩
          rw [hsymm (Matrix.single i i 1)]; exact h4 i k hi hk hik
  have h23 : ∀ i j : Fin n, i ≠ j →
      (2 : R) • φ (Matrix.single i j (1 : R)) (Matrix.single j i 1) =
        φ (Matrix.single i i 1) (Matrix.single i i 1) +
          φ (Matrix.single j j 1) (Matrix.single j j 1) := by
    intro i j hij
    by_cases hi : i = s
    · subst i; exact h20 j (Ne.symm hij)
    · by_cases hj : j = s
      · subst j; rw [hsymm, h20 i hi, add_comm]
      · exact h8 i j hi hj hij
  exact sum_apply_eq_zero_of_single_relations h2 hn φ hsymm h21 h22 h23 x y hsum

/-- Theorem 2.2 (`main.tex:48-175`): over any commutative ring `R` with `6` invertible and `3 ≤ n`,
every diagonal matrix unit `Matrix.single s s (1 : R)` is a Jordan product determined point in
`Matrix (Fin n) (Fin n) R`. -/
theorem isJordanProductDeterminedPoint_single_diag.{u, v} {R : Type u} [CommRing R]
    (h6 : IsUnit (6 : R)) {n : ℕ} (hn : 3 ≤ n) (s : Fin n) :
    IsJordanProductDeterminedPoint.{u, v} (Matrix.single s s (1 : R)) :=
  isJordanProductDeterminedPoint_single_diag_of_isUnit_two (isUnit_two_of_isUnit_six h6) hn s

end Papers.arxiv_1111_4108
