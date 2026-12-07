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

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.BilinearMap

import Papers.arxiv_1111_4108.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Off-Diagonal Matrix Units: Steps 1-4

This module formalizes Steps 1-4 of the proof of Theorem 2.3 from Yang Wenlei and Zhu Jun,
*Jordan product determined points in matrix algebras* (`arXiv:1111.4108`), establishing the
matrix-unit bilinear identities needed for off-diagonal matrix units `Matrix.single p q (1 : R)`
(`p ≠ q`) when `n ≥ 3` and `6` is a unit in `R`.

## Main declarations

* Utilities: `four_le_of_four_distinct`, `exists_two_inv`, `c2_mul_two`, `two_mul_c2_mul`,
  `two_mul_mul_c2`.
* Step 1: `phi_single_pq_chain`, `phi_single_p_left_eq_zero`, `phi_single_q_right_eq_zero`,
  `phi_single_eq_zero_of_ne_q_ne_p`.
* Step 2: `phi_single_diag_right_eq_left`, `phi_single_chain_of_ne_q_ne_p`.
* Step 3: `two_smul_phi_single_swap_of_distinct`.
* Step 4: `phi_single_q_ne_qp`, `phi_single_q_diag_eq`, `phi_single_q_q_eq_zero`,
  `phi_single_qp_qp_eq_zero`, `phi_single_qp_qq_eq_pp_qp`, `phi_single_qp_ne_pq_eq_zero`,
  `phi_single_qp_qm_eq_zero`, `phi_single_qp_pm_eq_qm_mm`.

## Source correspondence

* `main.tex` lines 180-278: Steps 1-4, equations (25)-(42).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1111_4108

section Utilities

/-- Four pairwise distinct elements in `Fin n` yield `4 ≤ n`. -/
theorem four_le_of_four_distinct {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ n := by
  have hcard : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hcd
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hbc, hbd⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac, had⟩
  have hle := Finset.card_le_univ ({a, b, c, d} : Finset (Fin n))
  rw [hcard, Fintype.card_fin] at hle
  exact hle

/-- Extract a right inverse `c2` for `2` from `IsUnit (2 : R)`. -/
theorem exists_two_inv {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    ∃ c2 : R, (2 : R) * c2 = 1 := by
  obtain ⟨u2, hu2⟩ := h2
  refine ⟨(u2⁻¹ : Rˣ).val, ?_⟩
  rw [← hu2]
  exact Units.mul_inv u2

/-- Left inverse identity `c2 * 2 = 1` from `2 * c2 = 1`. -/
theorem c2_mul_two {R : Type*} [CommRing R] {c2 : R} (hc2 : (2 : R) * c2 = 1) :
    c2 * (2 : R) = 1 := by
  rw [mul_comm, hc2]

/-- Cancellation `2 * (c2 * a) = a` from `2 * c2 = 1`. -/
theorem two_mul_c2_mul {R : Type*} [CommRing R] {c2 : R} (hc2 : (2 : R) * c2 = 1) (a : R) :
    (2 : R) * (c2 * a) = a := by
  rw [← mul_assoc, hc2, one_mul]

/-- Cancellation `2 * (a * c2) = a` from `2 * c2 = 1`. -/
theorem two_mul_mul_c2 {R : Type*} [CommRing R] {c2 : R} (hc2 : (2 : R) * c2 = 1) (a : R) :
    (2 : R) * (a * c2) = a := by
  rw [mul_left_comm, hc2, mul_one]

end Utilities

section Steps

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] {n : ℕ} {p q : Fin n}

/-! ### Step 1: equations (25)-(27) -/

/-- Chain identity `φ (Matrix.single p s 1) (Matrix.single s q 1) = w` when `p ≠ q`. -/
theorem phi_single_pq_chain (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (s : Fin n) :
    φ (Matrix.single p s 1) (Matrix.single s q 1) = w := by
  refine hw _ _ ?_
  simp only [single_one_mul_single_one, ite_true, hpq.symm, ite_false, add_zero]

/-- Left vanishing identity `φ (Matrix.single p s 1) (Matrix.single k m 1) = 0` when
`p ≠ q`, `m ≠ p`, and `s ≠ k`. -/
theorem phi_single_p_left_eq_zero (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {s k m : Fin n} (hmp : m ≠ p) (hsk : s ≠ k) :
    φ (Matrix.single p s 1) (Matrix.single k m 1) = 0 := by
  have hjord : Matrix.single p s (1 : R) * (Matrix.single s q 1 + Matrix.single k m 1) +
      (Matrix.single s q 1 + Matrix.single k m 1) * Matrix.single p s 1 =
      Matrix.single p q 1 := by
    simp only [add_mul, mul_add, single_one_mul_single_one, ite_true,
      hpq.symm, hsk, hmp, ite_false, add_zero]
  have hphi := hw _ _ hjord
  simp only [map_add, phi_single_pq_chain hpq φ w hw s, add_eq_left] at hphi
  exact hphi

/-- Right vanishing identity `φ (Matrix.single i j 1) (Matrix.single s q 1) = 0` when
`p ≠ q`, `i ≠ q`, and `s ≠ j`. -/
theorem phi_single_q_right_eq_zero (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i j s : Fin n} (hiq : i ≠ q) (hsj : s ≠ j) :
    φ (Matrix.single i j 1) (Matrix.single s q 1) = 0 := by
  have hjord : (Matrix.single p s (1 : R) + Matrix.single i j 1) * Matrix.single s q 1 +
      Matrix.single s q 1 * (Matrix.single p s 1 + Matrix.single i j 1) =
      Matrix.single p q 1 := by
    simp only [add_mul, mul_add, single_one_mul_single_one, ite_true,
      hpq.symm, hsj.symm, hiq.symm, ite_false, add_zero]
  have hphi := hw _ _ hjord
  simp only [map_add, LinearMap.add_apply, phi_single_pq_chain hpq φ w hw s, add_eq_left] at hphi
  exact hphi

/-- General vanishing identity `φ (Matrix.single i j 1) (Matrix.single k m 1) = 0` when
`3 ≤ n`, `p ≠ q`, `i ≠ q`, `m ≠ p`, `i ≠ m`, and `j ≠ k`. -/
theorem phi_single_eq_zero_of_ne_q_ne_p (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i j k m : Fin n} (hiq : i ≠ q) (hmp : m ≠ p) (him : i ≠ m) (hjk : j ≠ k) :
    φ (Matrix.single i j 1) (Matrix.single k m 1) = 0 := by
  obtain ⟨s, hsj, hsk⟩ := exists_ne_ne hn j k
  have hjord : (Matrix.single p s (1 : R) + Matrix.single i j 1) *
      (Matrix.single s q 1 + Matrix.single k m 1) +
      (Matrix.single s q 1 + Matrix.single k m 1) *
      (Matrix.single p s 1 + Matrix.single i j 1) = Matrix.single p q 1 := by
    simp only [add_mul, mul_add, single_one_mul_single_one, ite_true,
      hpq.symm, hsk, hmp, hsj.symm, hiq.symm, hjk, him.symm, ite_false, add_zero]
  have hphi := hw _ _ hjord
  simp only [map_add, LinearMap.add_apply, phi_single_pq_chain hpq φ w hw s,
    phi_single_p_left_eq_zero hpq φ w hw hmp hsk,
    phi_single_q_right_eq_zero hpq φ w hw hiq hsj, add_zero, zero_add] at hphi
  rw [add_eq_left] at hphi
  exact hphi

/-! ### Step 2: equations (28)-(31) -/

private theorem step2_eq28 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i m : Fin n} (hiq : i ≠ q) (hmp : m ≠ p) (him : i ≠ m) (hip : i ≠ p) :
    φ (Matrix.single i m 1) (Matrix.single m m 1) =
      φ (Matrix.single i m 1) (Matrix.single i i 1) := by
  obtain ⟨s, hsi, hsm⟩ := exists_ne_ne hn i m
  have hjord : (Matrix.single p s (1 : R) + Matrix.single i m 1) *
      (Matrix.single s q 1 + Matrix.single m m 1 - Matrix.single i i 1) +
      (Matrix.single s q 1 + Matrix.single m m 1 - Matrix.single i i 1) *
      (Matrix.single p s 1 + Matrix.single i m 1) = Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hsm, hmp, hsi, hip, hsm.symm, hiq.symm, him.symm]
    abel
  have hphi := hw _ _ hjord
  simp only [map_add, map_sub, LinearMap.add_apply,
    phi_single_pq_chain hpq φ w hw s, phi_single_p_left_eq_zero hpq φ w hw hmp hsm,
    phi_single_p_left_eq_zero hpq φ w hw hip hsi, phi_single_q_right_eq_zero hpq φ w hw hiq hsm,
    add_zero, zero_add] at hphi
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at hphi
  rw [← hphi]
  abel

private theorem step2_eq29 (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {m : Fin n} (hmp : m ≠ p) :
    φ (Matrix.single p m 1) (Matrix.single m m 1) =
      φ (Matrix.single p m 1) (Matrix.single p p 1) := by
  have hjord : Matrix.single p m (1 : R) *
      (Matrix.single m q 1 + Matrix.single m m 1 - Matrix.single p p 1) +
      (Matrix.single m q 1 + Matrix.single m m 1 - Matrix.single p p 1) *
      Matrix.single p m 1 = Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hmp]
    abel
  have hphi := hw _ _ hjord
  simp only [map_add, map_sub, phi_single_pq_chain hpq φ w hw m] at hphi
  rw [add_sub_assoc, add_eq_left, sub_eq_zero] at hphi
  exact hphi

/-- Diagonal shift identity
`φ (Matrix.single i m 1) (Matrix.single m m 1) = φ (Matrix.single i m 1) (Matrix.single i i 1)`
when `3 ≤ n`, `p ≠ q`, `i ≠ q`, `m ≠ p`, and `i ≠ m`. -/
theorem phi_single_diag_right_eq_left (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i m : Fin n} (hiq : i ≠ q) (hmp : m ≠ p) (him : i ≠ m) :
    φ (Matrix.single i m 1) (Matrix.single m m 1) =
      φ (Matrix.single i m 1) (Matrix.single i i 1) := by
  by_cases hip : i = p
  · subst i
    exact step2_eq29 hpq φ w hw hmp
  · exact step2_eq28 hn hpq φ w hw hiq hmp him hip

/-- Off-diagonal chain identity for `φ (Matrix.single i j 1) (Matrix.single j m 1)` when
`3 ≤ n`, `p ≠ q`, `i ≠ q`, `m ≠ p`, `j ≠ m`, and `i ≠ m`. -/
theorem phi_single_chain_of_ne_q_ne_p (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i j m : Fin n} (hiq : i ≠ q) (hmp : m ≠ p) (hjm : j ≠ m) (him : i ≠ m) :
    φ (Matrix.single i j 1) (Matrix.single j m 1) =
        φ (Matrix.single i m 1) (Matrix.single m m 1) ∧
      φ (Matrix.single i m 1) (Matrix.single m m 1) =
        φ (Matrix.single i i 1) (Matrix.single i m 1) := by
  refine ⟨?_, (phi_single_diag_right_eq_left hn hpq φ w hw hiq hmp him).trans (hsymm _ _)⟩
  obtain ⟨s, hsj, hsm⟩ := exists_ne_ne hn j m
  have hjord : (Matrix.single p s (1 : R) + Matrix.single i j 1 + Matrix.single i m 1) *
      (Matrix.single s q 1 + Matrix.single j m 1 - Matrix.single m m 1) +
      (Matrix.single s q 1 + Matrix.single j m 1 - Matrix.single m m 1) *
      (Matrix.single p s 1 + Matrix.single i j 1 + Matrix.single i m 1) =
      Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hsj, hmp, hsm, hsj.symm, hiq.symm, him.symm, hjm.symm, hjm, hsm.symm]
    abel
  have hphi := hw _ _ hjord
  simp only [map_add, map_sub, LinearMap.add_apply,
    phi_single_pq_chain hpq φ w hw s,
    phi_single_p_left_eq_zero hpq φ w hw hmp hsj, phi_single_p_left_eq_zero hpq φ w hw hmp hsm,
    phi_single_q_right_eq_zero hpq φ w hw hiq hsj, phi_single_q_right_eq_zero hpq φ w hw hiq hsm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hmp him hjm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hmp him hjm.symm,
    add_zero, zero_add] at hphi
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at hphi
  rw [← hphi]
  abel

/-! ### Step 3: equation (32) -/

/-- Swap identity `(2 : R) • φ (Matrix.single i m 1) (Matrix.single m i 1) =
φ (Matrix.single i i 1) (Matrix.single i i 1) + φ (Matrix.single m m 1) (Matrix.single m m 1)`
for `p ≠ q`, `2` invertible, `i ≠ q`, `m ≠ p`, `i ≠ p`, `i ≠ m`, and `m ≠ q`. -/
theorem two_smul_phi_single_swap_of_distinct (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R))
    {i m : Fin n} (hiq : i ≠ q) (hmp : m ≠ p) (hip : i ≠ p) (him : i ≠ m) (hmq : m ≠ q) :
    (2 : R) • φ (Matrix.single i m 1) (Matrix.single m i 1) =
      φ (Matrix.single i i 1) (Matrix.single i i 1) +
        φ (Matrix.single m m 1) (Matrix.single m m 1) := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  have h4n : 4 ≤ n :=
    four_le_of_four_distinct hpq hip.symm hmp.symm hiq.symm hmq.symm him
  have hn : 3 ≤ n := Nat.le_trans (by decide : 3 ≤ 4) h4n
  obtain ⟨s, hsi, hsm, _⟩ := exists_ne_ne_ne h4n i m p
  have hjord : (Matrix.single p s (1 : R) + c2 • Matrix.single i i 1 + Matrix.single i m 1 -
      c2 • Matrix.single m m 1) *
      (Matrix.single s q 1 + Matrix.single m i 1 - Matrix.single i i 1 + Matrix.single m m 1) +
      (Matrix.single s q 1 + Matrix.single m i 1 - Matrix.single i i 1 + Matrix.single m m 1) *
      (Matrix.single p s 1 + c2 • Matrix.single i i 1 + Matrix.single i m 1 -
        c2 • Matrix.single m m 1) = Matrix.single p q 1 := by
    apply smul_two_cancel h2
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hsm, hip, hsi, hmp, hsi.symm, hiq.symm, him, hsm.symm, hmq.symm, him.symm,
      smul_add, smul_sub, smul_zero, smul_smul, hc2, one_smul]
    module
  have hphi := congrArg (fun z : X ↦ (2 : R) • z) (hw _ _ hjord)
  have hmi : φ (Matrix.single i i 1) (Matrix.single m i 1) =
      φ (Matrix.single m m 1) (Matrix.single m i 1) := by
    rw [hsymm, step2_eq28 hn hpq φ w hw hmq hip him.symm hmp, hsymm]
  have him' : φ (Matrix.single i m 1) (Matrix.single i i 1) =
      φ (Matrix.single i m 1) (Matrix.single m m 1) :=
    (step2_eq28 hn hpq φ w hw hiq hmp him hip).symm
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_add, smul_sub, smul_smul, hc2, one_smul,
    phi_single_pq_chain hpq φ w hw s,
    phi_single_p_left_eq_zero hpq φ w hw hip hsm, phi_single_p_left_eq_zero hpq φ w hw hip hsi,
    phi_single_p_left_eq_zero hpq φ w hw hmp hsm,
    phi_single_q_right_eq_zero hpq φ w hw hiq hsi, phi_single_q_right_eq_zero hpq φ w hw hiq hsm,
    phi_single_q_right_eq_zero hpq φ w hw hmq hsm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hmp him him,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hmq hip him.symm him.symm,
    hmi, him'] at hphi
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at hphi
  rw [← hphi]
  module

/-! ### Step 4: equations (33)-(42) -/

/-- Vanishing identity `φ (Matrix.single q j 1) (Matrix.single k m 1) = 0` when `3 ≤ n`, `p ≠ q`,
`j ≠ p`, `k ≠ q`, `m ≠ q`, and `j ≠ k`. -/
theorem phi_single_q_ne_qp (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {j k m : Fin n} (hjp : j ≠ p) (hkq : k ≠ q) (hmq : m ≠ q) (hjk : j ≠ k) :
    φ (Matrix.single q j 1) (Matrix.single k m 1) = 0 := by
  rw [hsymm]
  exact phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hkq hjp hjk.symm hmq

/-- Diagonal shift identity
`φ (Matrix.single q j 1) (Matrix.single q q 1) = φ (Matrix.single q j 1) (Matrix.single j j 1)`
when `p ≠ q`, `j ≠ p`, and `j ≠ q`. -/
theorem phi_single_q_diag_eq (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {j : Fin n} (hjp : j ≠ p) (hjq : j ≠ q) :
    φ (Matrix.single q j 1) (Matrix.single q q 1) =
      φ (Matrix.single q j 1) (Matrix.single j j 1) := by
  have hjord : (Matrix.single p q (1 : R) + Matrix.single q j 1) *
      (Matrix.single q q 1 - Matrix.single j j 1) +
      (Matrix.single q q 1 - Matrix.single j j 1) *
      (Matrix.single p q 1 + Matrix.single q j 1) = Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hjq.symm, hjp, hjq]
    abel
  have hphi := hw _ _ hjord
  simp only [map_add, map_sub, LinearMap.add_apply,
    phi_single_pq_chain hpq φ w hw q, phi_single_p_left_eq_zero hpq φ w hw hjp hjq.symm,
    zero_add] at hphi
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at hphi
  rw [← hphi]
  abel

/-- Vanishing identity `φ (Matrix.single q j 1) (Matrix.single q m 1) = 0` when `3 ≤ n`, `p ≠ q`,
`j ≠ p`, `j ≠ q`, `m ≠ p`, and `m ≠ q`. -/
theorem phi_single_q_q_eq_zero (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {j m : Fin n} (hjp : j ≠ p) (hjq : j ≠ q) (hmp : m ≠ p) (hmq : m ≠ q) :
    φ (Matrix.single q j 1) (Matrix.single q m 1) = 0 := by
  have hjord : (Matrix.single p q (1 : R) + Matrix.single q j 1 + Matrix.single p p 1) *
      (Matrix.single q q 1 + Matrix.single q m 1 - Matrix.single j j 1 - Matrix.single p m 1) +
      (Matrix.single q q 1 + Matrix.single q m 1 - Matrix.single j j 1 - Matrix.single p m 1) *
      (Matrix.single p q 1 + Matrix.single q j 1 + Matrix.single p p 1) =
      Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hpq, hjq.symm, hjp, hmp, hjq, hmq, hjp.symm]
    abel
  have hphi := hw _ _ hjord
  have hpqm : φ (Matrix.single p q 1) (Matrix.single q m 1) =
      φ (Matrix.single p p 1) (Matrix.single p m 1) := by
    have h31 := phi_single_chain_of_ne_q_ne_p hn hpq φ hsymm w hw hpq hmp hmq.symm hmp.symm
    exact h31.1.trans h31.2
  simp only [map_add, map_sub, LinearMap.add_apply,
    phi_single_pq_chain hpq φ w hw q,
    phi_single_p_left_eq_zero hpq φ w hw hjp hjq.symm,
    phi_single_p_left_eq_zero hpq φ w hw hmp hpq.symm,
    phi_single_q_diag_eq hpq φ w hw hjp hjq,
    phi_single_q_ne_qp hn hpq φ hsymm w hw hjp hpq hmq hjp,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hpq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hmp hmp.symm hpq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hjp hjp.symm hjp.symm,
    hpqm] at hphi
  rw [← sub_eq_zero] at hphi
  rw [← hphi]
  abel

private theorem step4_base_jord (h2 : IsUnit (2 : R)) {c2 : R} (hc2 : (2 : R) * c2 = 1)
    (hpq : p ≠ q) :
    (c2 • Matrix.single p p (1 : R) + c2 • Matrix.single p q 1 + Matrix.single q p 1) *
      (Matrix.single p q 1 - (2 : R) • Matrix.single q p 1 + Matrix.single q q 1) +
      (Matrix.single p q 1 - (2 : R) • Matrix.single q p 1 + Matrix.single q q 1) *
      (c2 • Matrix.single p p 1 + c2 • Matrix.single p q 1 + Matrix.single q p 1) =
      Matrix.single p q 1 := by
  apply smul_two_cancel h2
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    single_one_mul_single_one, ite_true, ite_false, hpq, hpq.symm,
    smul_add, smul_sub, smul_zero, smul_smul, hc2, c2_mul_two hc2, one_smul]
  module

private theorem step4_eq36 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) :
    φ (Matrix.single q p 1) (Matrix.single q q 1) -
      φ (Matrix.single p p 1) (Matrix.single q p 1) -
      (2 : R) • φ (Matrix.single q p 1) (Matrix.single q p 1) = 0 := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  have hphi := congrArg (fun z : X ↦ (2 : R) • z) (hw _ _ (step4_base_jord h2 hc2 hpq))
  apply eq_zero_of_two_smul_eq_zero h2
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_add, smul_sub, smul_smul, hc2, one_smul,
    phi_single_pq_chain hpq φ w hw p, phi_single_pq_chain hpq φ w hw q,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hpq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hpq.symm,
    hsymm (Matrix.single p q 1) (Matrix.single q p 1)] at hphi
  rw [← sub_eq_zero] at hphi
  rw [← hphi]
  module

private theorem step4_eq37 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) :
    φ (Matrix.single q p 1) (Matrix.single q q 1) -
      φ (Matrix.single p p 1) (Matrix.single q p 1) -
      (4 : R) • φ (Matrix.single q p 1) (Matrix.single q p 1) = 0 := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  have hjord : (c2 • Matrix.single p p (1 : R) + Matrix.single p q 1 +
      (2 : R) • Matrix.single q p 1) *
      (Matrix.single p q 1 - (2 : R) • Matrix.single q p 1 + c2 • Matrix.single q q 1) +
      (Matrix.single p q 1 - (2 : R) • Matrix.single q p 1 + c2 • Matrix.single q q 1) *
      (c2 • Matrix.single p p 1 + Matrix.single p q 1 + (2 : R) • Matrix.single q p 1) =
      Matrix.single p q 1 := by
    apply smul_two_cancel h2
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, ite_true, ite_false, hpq, hpq.symm,
      smul_add, smul_sub, smul_zero, smul_smul, hc2, c2_mul_two hc2, one_smul]
    module
  have hphi := congrArg (fun z : X ↦ (2 : R) • z) (hw _ _ hjord)
  apply eq_zero_of_two_smul_eq_zero h2
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_add, smul_sub, smul_smul, hc2,
    two_mul_c2_mul hc2, one_smul,
    phi_single_pq_chain hpq φ w hw p, phi_single_pq_chain hpq φ w hw q,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hpq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hpq.symm,
    smul_zero, hsymm (Matrix.single p q 1) (Matrix.single q p 1)] at hphi
  rw [← sub_eq_zero] at hphi
  rw [← hphi]
  module

/-- Self-vanishing identity `φ (Matrix.single q p 1) (Matrix.single q p 1) = 0` when `3 ≤ n`,
`p ≠ q`, and `2` is invertible. -/
theorem phi_single_qp_qp_eq_zero (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) :
    φ (Matrix.single q p 1) (Matrix.single q p 1) = 0 := by
  have h36 := step4_eq36 hn hpq φ hsymm w hw h2
  have h37 := step4_eq37 hn hpq φ hsymm w hw h2
  apply eq_zero_of_two_smul_eq_zero h2
  have hdiff : (2 : R) • φ (Matrix.single q p 1) (Matrix.single q p 1) =
      (φ (Matrix.single q p 1) (Matrix.single q q 1) -
        φ (Matrix.single p p 1) (Matrix.single q p 1) -
        (2 : R) • φ (Matrix.single q p 1) (Matrix.single q p 1)) -
      (φ (Matrix.single q p 1) (Matrix.single q q 1) -
        φ (Matrix.single p p 1) (Matrix.single q p 1) -
        (4 : R) • φ (Matrix.single q p 1) (Matrix.single q p 1)) := by
    module
  rw [hdiff, h36, h37, sub_zero]

/-- Diagonal shift identity
`φ (Matrix.single q p 1) (Matrix.single q q 1) = φ (Matrix.single p p 1) (Matrix.single q p 1)`
when `3 ≤ n`, `p ≠ q`, and `2` is invertible. -/
theorem phi_single_qp_qq_eq_pp_qp (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) :
    φ (Matrix.single q p 1) (Matrix.single q q 1) =
      φ (Matrix.single p p 1) (Matrix.single q p 1) := by
  have h36 := step4_eq36 hn hpq φ hsymm w hw h2
  rw [phi_single_qp_qp_eq_zero hn hpq φ hsymm w hw h2, smul_zero, sub_zero, sub_eq_zero] at h36
  exact h36

/-- Vanishing identity `φ (Matrix.single q p 1) (Matrix.single k m 1) = 0` when `3 ≤ n`, `p ≠ q`,
`2` is invertible, `k ≠ p`, `k ≠ q`, `m ≠ p`, and `m ≠ q`. -/
theorem phi_single_qp_ne_pq_eq_zero (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R))
    {k m : Fin n} (hkp : k ≠ p) (hkq : k ≠ q) (hmp : m ≠ p) (hmq : m ≠ q) :
    φ (Matrix.single q p 1) (Matrix.single k m 1) = 0 := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  let L : Matrix (Fin n) (Fin n) R :=
    c2 • Matrix.single p p (1 : R) + c2 • Matrix.single p q 1 + Matrix.single q p 1
  let R0 : Matrix (Fin n) (Fin n) R :=
    Matrix.single p q (1 : R) - (2 : R) • Matrix.single q p 1 + Matrix.single q q 1
  have hbase : L * R0 + R0 * L = Matrix.single p q 1 := step4_base_jord h2 hc2 hpq
  have hextra : L * Matrix.single k m (1 : R) + Matrix.single k m 1 * L = 0 := by
    simp only [L, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, single_one_mul_single_one,
      hkp.symm, hmp, hkq.symm, hmq, ite_false, smul_zero, add_zero]
  have hjord : L * (R0 + Matrix.single k m 1) + (R0 + Matrix.single k m 1) * L =
      Matrix.single p q 1 := by
    calc
      L * (R0 + Matrix.single k m 1) + (R0 + Matrix.single k m 1) * L
        = (L * R0 + R0 * L) + (L * Matrix.single k m 1 + Matrix.single k m 1 * L) := by
          simp only [mul_add, add_mul]
          abel
      _ = Matrix.single p q 1 := by rw [hbase, hextra, add_zero]
  have hphiL : φ L (Matrix.single k m 1) = 0 := by
    have hsum := hw _ _ hjord
    rw [map_add, hw _ _ hbase, add_eq_left] at hsum
    exact hsum
  have h2phi := congrArg (fun z : X ↦ (2 : R) • z) hphiL
  apply eq_zero_of_two_smul_eq_zero h2
  simp only [L, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hmp hmp.symm hkp.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hmp hmp.symm hkq.symm,
    zero_add, smul_zero] at h2phi
  exact h2phi

private theorem step4_case44_eq (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) {c2 : R} (hc2 : (2 : R) * c2 = 1)
    {m : Fin n} (hmp : m ≠ p) (hmq : m ≠ q)
    (a b : R) (hab1 : c2 + c2 * b + a = 0) (hab2 : 1 + a * b = 0) :
    φ (Matrix.single q p 1) (Matrix.single p m 1) +
      b • φ (Matrix.single q p 1) (Matrix.single q m 1) -
      φ (Matrix.single m m 1) (Matrix.single q m 1) = 0 := by
  let L : Matrix (Fin n) (Fin n) R :=
    c2 • Matrix.single p p (1 : R) + c2 • Matrix.single p q 1 + Matrix.single q p 1
  let R0 : Matrix (Fin n) (Fin n) R :=
    Matrix.single p q (1 : R) - (2 : R) • Matrix.single q p 1 + Matrix.single q q 1
  have hbase : L * R0 + R0 * L = Matrix.single p q 1 := step4_base_jord h2 hc2 hpq
  have hab1' : (1 : R) + b + (2 : R) * a = 0 := by
    calc
      (1 : R) + b + (2 : R) * a
        = (2 : R) * (c2 + c2 * b + a) := by
          rw [mul_add, mul_add, hc2, ← mul_assoc, hc2, one_mul]
      _ = 0 := by rw [hab1, mul_zero]
  have hab2' : a * b = -1 := eq_neg_of_add_eq_zero_right hab2
  have hjord : (L + a • Matrix.single m m 1) *
      (R0 + b • Matrix.single q m 1 + Matrix.single p m 1) +
      (R0 + b • Matrix.single q m 1 + Matrix.single p m 1) *
      (L + a • Matrix.single m m 1) = Matrix.single p q 1 := by
    have hrest :
        (L * (b • Matrix.single q m (1 : R) + Matrix.single p m 1) +
          (b • Matrix.single q m 1 + Matrix.single p m 1) * L) +
        ((a • Matrix.single m m 1) * R0 + R0 * (a • Matrix.single m m 1)) +
        ((a • Matrix.single m m 1) * (b • Matrix.single q m 1 + Matrix.single p m 1) +
          (b • Matrix.single q m 1 + Matrix.single p m 1) * (a • Matrix.single m m 1)) = 0 := by
      apply smul_two_cancel h2
      simp only [L, R0, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        single_one_mul_single_one, ite_true, ite_false,
        hpq, hpq.symm, hmq.symm, hmp, hmp.symm, hmq,
        smul_add, smul_sub, smul_zero, smul_smul, hc2, two_mul_mul_c2 hc2]
      have hpm : ((1 : R) + b + (2 : R) * a) • Matrix.single p m (1 : R) = 0 := by
        rw [hab1', zero_smul]
      have hqm : ((2 : R) + (2 : R) * (a * b)) • Matrix.single q m (1 : R) = 0 := by
        rw [hab2', mul_neg_one, add_neg_cancel, zero_smul]
      calc
        _ = ((1 : R) + b + (2 : R) * a) • Matrix.single p m (1 : R) +
            ((2 : R) + (2 : R) * (a * b)) • Matrix.single q m (1 : R) := by
          simp only [add_smul, one_smul]
          module
        _ = 0 := by rw [hpm, hqm, add_zero]
    calc
      (L + a • Matrix.single m m 1) * (R0 + b • Matrix.single q m 1 + Matrix.single p m 1) +
          (R0 + b • Matrix.single q m 1 + Matrix.single p m 1) * (L + a • Matrix.single m m 1)
        = (L * R0 + R0 * L) +
          ((L * (b • Matrix.single q m 1 + Matrix.single p m 1) +
            (b • Matrix.single q m 1 + Matrix.single p m 1) * L) +
          ((a • Matrix.single m m 1) * R0 + R0 * (a • Matrix.single m m 1)) +
          ((a • Matrix.single m m 1) * (b • Matrix.single q m 1 + Matrix.single p m 1) +
            (b • Matrix.single q m 1 + Matrix.single p m 1) * (a • Matrix.single m m 1))) := by
          simp only [add_mul, mul_add, add_assoc]
          abel
      _ = Matrix.single p q 1 := by rw [hbase, hrest, add_zero]
  have hpqm : φ (Matrix.single p q 1) (Matrix.single q m 1) =
      φ (Matrix.single p p 1) (Matrix.single p m 1) := by
    have h31 := phi_single_chain_of_ne_q_ne_p hn hpq φ hsymm w hw hpq hmp hmq.symm hmp.symm
    exact h31.1.trans h31.2
  have hmmpm : φ (Matrix.single m m 1) (Matrix.single p m 1) =
      φ (Matrix.single p p 1) (Matrix.single p m 1) := by
    rw [hsymm, step2_eq29 hpq φ w hw hmp, hsymm]
  have hmmqp : φ (Matrix.single m m 1) (Matrix.single q p 1) = 0 := by
    rw [hsymm]
    exact phi_single_qp_ne_pq_eq_zero hn hpq φ w hw h2 hmp hmq hmp hmq
  have hmmR0 : φ (Matrix.single m m 1) R0 = 0 := by
    simp only [R0, map_add, map_sub, map_smul,
      phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hmq hpq.symm hmq hmp,
      hmmqp, phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hmq hpq.symm hmq hmq,
      smul_zero, sub_zero, add_zero]
  have h2Lqm : (2 : R) • φ L (Matrix.single q m 1) =
      φ (Matrix.single p p 1) (Matrix.single p m 1) +
        (2 : R) • φ (Matrix.single q p 1) (Matrix.single q m 1) := by
    simp only [L, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
      smul_smul, hc2, one_smul,
      phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hmp hmp.symm hpq,
      hpqm, zero_add]
  have h2Lpm : (2 : R) • φ L (Matrix.single p m 1) =
      φ (Matrix.single p p 1) (Matrix.single p m 1) +
        (2 : R) • φ (Matrix.single q p 1) (Matrix.single p m 1) := by
    simp only [L, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
      smul_smul, hc2, one_smul,
      phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hmp hmp.symm hpq.symm,
      add_zero]
  have hphi0 : b • φ L (Matrix.single q m 1) + φ L (Matrix.single p m 1) +
      (a * b) • φ (Matrix.single m m 1) (Matrix.single q m 1) +
      a • φ (Matrix.single p p 1) (Matrix.single p m 1) = 0 := by
    have hw1 := hw _ _ hjord
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hw _ _ hbase, hmmR0, hmmpm, smul_add, smul_smul, smul_zero, add_zero] at hw1
    rw [mul_comm b a] at hw1
    apply add_left_cancel (a := w)
    rw [add_zero]
    conv_rhs => rw [← hw1]
    module
  have h2phi0 := congrArg (fun z : X ↦ (2 : R) • z) hphi0
  simp only [smul_add, smul_zero] at h2phi0
  rw [smul_comm (2 : R) b, h2Lqm, h2Lpm, ← smul_assoc, ← smul_assoc,
    smul_eq_mul, smul_eq_mul, hab2'] at h2phi0
  apply eq_zero_of_two_smul_eq_zero h2
  have hzero :
      ((1 : R) + b + (2 : R) * a) • φ (Matrix.single p p 1) (Matrix.single p m 1) = 0 := by
    rw [hab1', zero_smul]
  have hcomb :
      (2 : R) • (φ (Matrix.single q p 1) (Matrix.single p m 1) +
        b • φ (Matrix.single q p 1) (Matrix.single q m 1) -
        φ (Matrix.single m m 1) (Matrix.single q m 1)) =
      (b • (φ (Matrix.single p p 1) (Matrix.single p m 1) +
          (2 : R) • φ (Matrix.single q p 1) (Matrix.single q m 1)) +
        (φ (Matrix.single p p 1) (Matrix.single p m 1) +
          (2 : R) • φ (Matrix.single q p 1) (Matrix.single p m 1)) +
        ((2 : R) * -1) • φ (Matrix.single m m 1) (Matrix.single q m 1) +
        ((2 : R) * a) • φ (Matrix.single p p 1) (Matrix.single p m 1)) -
      ((1 : R) + b + (2 : R) * a) • φ (Matrix.single p p 1) (Matrix.single p m 1) := by
    simp only [smul_add, smul_sub, smul_smul, add_smul, one_smul]
    module
  rw [hcomb, h2phi0, hzero, sub_zero]

private theorem step4_case44_aux (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {m : Fin n} (hmp : m ≠ p) (hmq : m ≠ q) :
    φ (Matrix.single q p 1) (Matrix.single q m 1) = 0 ∧
      φ (Matrix.single q p 1) (Matrix.single p m 1) =
        φ (Matrix.single m m 1) (Matrix.single q m 1) := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  have heq1 := step4_case44_eq hn hpq φ hsymm w hw h2 hc2 hmp hmq (-1) 1
    (by
      rw [mul_one, ← two_mul, hc2, add_neg_cancel])
    (by ring)
  have heq2 := step4_case44_eq hn hpq φ hsymm w hw h2 hc2 hmp hmq c2 (-2)
    (by ring)
    (by
      rw [mul_neg, mul_comm c2 2, hc2, add_neg_cancel])
  simp only [one_smul] at heq1
  have hqm : φ (Matrix.single q p 1) (Matrix.single q m 1) = 0 := by
    apply eq_zero_of_three_smul_eq_zero h3
    have hsub : (3 : R) • φ (Matrix.single q p 1) (Matrix.single q m 1) =
        (φ (Matrix.single q p 1) (Matrix.single p m 1) +
          (1 : R) • φ (Matrix.single q p 1) (Matrix.single q m 1) -
          φ (Matrix.single m m 1) (Matrix.single q m 1)) -
        (φ (Matrix.single q p 1) (Matrix.single p m 1) +
          (-2 : R) • φ (Matrix.single q p 1) (Matrix.single q m 1) -
          φ (Matrix.single m m 1) (Matrix.single q m 1)) := by
      simp only [one_smul]
      module
    simp only [one_smul] at hsub
    rw [hsub, heq1, heq2, sub_zero]
  refine ⟨hqm, ?_⟩
  rw [hqm, add_zero, sub_eq_zero] at heq1
  exact heq1

/-- Vanishing identity `φ (Matrix.single q p 1) (Matrix.single q m 1) = 0` when `3 ≤ n`, `p ≠ q`,
`2` and `3` are invertible, `m ≠ p`, and `m ≠ q`. -/
theorem phi_single_qp_qm_eq_zero (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {m : Fin n} (hmp : m ≠ p) (hmq : m ≠ q) :
    φ (Matrix.single q p 1) (Matrix.single q m 1) = 0 :=
  (step4_case44_aux hn hpq φ hsymm w hw h2 h3 hmp hmq).1

/-- Chain identity
`φ (Matrix.single q p 1) (Matrix.single p m 1) = φ (Matrix.single q m 1) (Matrix.single m m 1)`
when `3 ≤ n`, `p ≠ q`, `2` and `3` are invertible, `m ≠ p`, and `m ≠ q`. -/
theorem phi_single_qp_pm_eq_qm_mm (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {m : Fin n} (hmp : m ≠ p) (hmq : m ≠ q) :
    φ (Matrix.single q p 1) (Matrix.single p m 1) =
      φ (Matrix.single q m 1) (Matrix.single m m 1) :=
  (step4_case44_aux hn hpq φ hsymm w hw h2 h3 hmp hmq).2.trans (hsymm _ _)

end Steps

end Papers.arxiv_1111_4108
