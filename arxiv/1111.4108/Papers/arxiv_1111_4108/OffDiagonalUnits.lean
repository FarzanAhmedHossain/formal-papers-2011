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

import Papers.arxiv_1111_4108.OffDiagonalSteps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Off-Diagonal Matrix Units (Theorem 2.3)

This module completes the proof of Theorem 2.3 from Yang Wenlei and Zhu Jun, *Jordan product
determined points in matrix algebras* (`arXiv:1111.4108`), proving that every off-diagonal
matrix unit `Matrix.single p q (1 : R)` (`p ≠ q`) is a Jordan product determined point in
`Matrix (Fin n) (Fin n) R` when `3 ≤ n` and `6` is a unit in `R`.

## Main declarations

* `Papers.arxiv_1111_4108.isJordanProductDeterminedPoint_single_ne`: Theorem 2.3.

## Source correspondence

* `main.tex` lines 176-398: Theorem 2.3, Steps 1-11, equations
  (25)-(66). Steps 1-4 live in `Papers/arxiv_1111_4108/OffDiagonalSteps.lean`, and Steps 5-11
  together with Theorem 2.3 are proved here.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1111_4108

section OffDiagonalSteps5To11

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] {n : ℕ} {p q : Fin n}

private theorem four_mul_c4 {c2 : R} (hc2 : (2 : R) * c2 = 1) :
    (4 : R) * (c2 * c2) = 1 := by
  calc
    (4 : R) * (c2 * c2) = ((2 : R) * c2) * ((2 : R) * c2) := by ring
    _ = 1 := by rw [hc2, one_mul]

/-! ### Step 5: equations (43)-(51) -/

private theorem step5_case51 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i j k : Fin n} (hjp : j ≠ p) (hkq : k ≠ q) (hip : i ≠ p) (hjk : j ≠ k) :
    φ (Matrix.single i j 1) (Matrix.single k p 1) = 0 := by
  rw [hsymm]
  exact phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hkq hjp hjk.symm hip.symm

private theorem step5_case52 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i k : Fin n} (hiq : i ≠ q) (hkq : k ≠ q) (hip : i ≠ p) (hkp : k ≠ p) :
    φ (Matrix.single i p 1) (Matrix.single k p 1) = 0 := by
  have hjord : (Matrix.single p q (1 : R) + Matrix.single i p 1 - Matrix.single k q 1) *
      (Matrix.single q q 1 + Matrix.single k p 1) +
      (Matrix.single q q 1 + Matrix.single k p 1) *
      (Matrix.single p q 1 + Matrix.single i p 1 - Matrix.single k q 1) =
      Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hkq.symm, hpq, hiq.symm, hkp.symm, hip.symm]
    abel
  have hphi := hw _ _ hjord
  have hpkq : φ (Matrix.single p q 1) (Matrix.single k p 1) =
      φ (Matrix.single k q 1) (Matrix.single q q 1) := by
    rw [hsymm]
    exact (phi_single_chain_of_ne_q_ne_p hn hpq φ hsymm w hw hkq hpq.symm hpq hkq).1
  have hkqkp : φ (Matrix.single k q 1) (Matrix.single k p 1) = 0 := by
    rw [hsymm]
    exact phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hkq hpq.symm hkq hkp.symm
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    phi_single_pq_chain hpq φ w hw q,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hpq.symm hiq hpq,
    hpkq, hkqkp, add_zero, sub_zero] at hphi
  have hsub := congrArg (· - w) hphi
  rw [sub_self] at hsub
  rw [← hsub]
  abel

private theorem step5_case53 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) {i j : Fin n}
    (hiq : i ≠ q) (hjp : j ≠ p) (hip : i ≠ p) (hjq : j ≠ q) :
    φ (Matrix.single i j 1) (Matrix.single q p 1) = 0 := by
  rw [hsymm]
  exact phi_single_qp_ne_pq_eq_zero hn hpq φ w hw h2 hip hiq hjp hjq

private theorem step5_base_jord (h2 : IsUnit (2 : R)) {c2 : R} (hc2 : (2 : R) * c2 = 1)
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

private theorem step5_case54_eq (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) {c2 : R} (hc2 : (2 : R) * c2 = 1)
    {i : Fin n} (hip : i ≠ p) (hiq : i ≠ q)
    (a b : R) (hab1 : b * c2 + a = 0) (hab2 : b * c2 + 1 + a * b = 0) :
    b • φ (Matrix.single p p 1) (Matrix.single i p 1) +
      ((2 : R) * b) • φ (Matrix.single q p 1) (Matrix.single i p 1) +
      (2 : R) • φ (Matrix.single q p 1) (Matrix.single i q 1) +
      ((2 : R) * (a * b)) • φ (Matrix.single i i 1) (Matrix.single i p 1) = 0 := by
  let L : Matrix (Fin n) (Fin n) R :=
    c2 • Matrix.single p p (1 : R) + c2 • Matrix.single p q 1 + Matrix.single q p 1
  let R0 : Matrix (Fin n) (Fin n) R :=
    Matrix.single p q (1 : R) - (2 : R) • Matrix.single q p 1 + Matrix.single q q 1
  have hbase : L * R0 + R0 * L = Matrix.single p q 1 := step5_base_jord h2 hc2 hpq
  have hab1' : b + (2 : R) * a = 0 := by
    rw [← two_mul_mul_c2 hc2 b, ← mul_add, hab1, mul_zero]
  have hab2' : b + (2 : R) + (2 : R) * (a * b) = 0 := by
    have h := congrArg ((2 : R) * ·) hab2
    rw [mul_add, mul_add, two_mul_mul_c2 hc2, mul_one, mul_zero] at h
    rw [← h]
  have hjord : (L + a • Matrix.single i i 1) *
      (R0 + b • Matrix.single i p 1 + Matrix.single i q 1) +
      (R0 + b • Matrix.single i p 1 + Matrix.single i q 1) *
      (L + a • Matrix.single i i 1) = Matrix.single p q 1 := by
    have hrest :
        (L * (b • Matrix.single i p (1 : R) + Matrix.single i q 1) +
          (b • Matrix.single i p 1 + Matrix.single i q 1) * L) +
        ((a • Matrix.single i i 1) * R0 + R0 * (a • Matrix.single i i 1)) +
        ((a • Matrix.single i i 1) * (b • Matrix.single i p 1 + Matrix.single i q 1) +
          (b • Matrix.single i p 1 + Matrix.single i q 1) * (a • Matrix.single i i 1)) = 0 := by
      apply smul_two_cancel h2
      simp only [L, R0, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        single_one_mul_single_one, ite_true, ite_false,
        hpq, hpq.symm, hip, hip.symm, hiq, hiq.symm,
        smul_add, smul_sub, smul_zero, smul_smul, two_mul_c2_mul hc2]
      have hipm : (b + (2 : R) + (2 : R) * (a * b)) • Matrix.single i p (1 : R) = 0 := by
        rw [hab2', zero_smul]
      have hiqm : (b + (2 : R) * a) • Matrix.single i q (1 : R) = 0 := by
        rw [hab1', zero_smul]
      have hsum := congrArg₂ (· + ·) hipm hiqm
      rw [add_zero] at hsum
      conv_rhs => rw [← hsum]
      simp only [add_smul]
      module
    have heq : (L + a • Matrix.single i i 1) *
          (R0 + b • Matrix.single i p 1 + Matrix.single i q 1) +
          (R0 + b • Matrix.single i p 1 + Matrix.single i q 1) *
          (L + a • Matrix.single i i 1) =
        (L * R0 + R0 * L) +
          ((L * (b • Matrix.single i p 1 + Matrix.single i q 1) +
            (b • Matrix.single i p 1 + Matrix.single i q 1) * L) +
          ((a • Matrix.single i i 1) * R0 + R0 * (a • Matrix.single i i 1)) +
          ((a • Matrix.single i i 1) * (b • Matrix.single i p 1 + Matrix.single i q 1) +
            (b • Matrix.single i p 1 + Matrix.single i q 1) * (a • Matrix.single i i 1))) := by
      simp only [add_mul, mul_add, add_assoc]
      abel
    rw [heq, hbase, hrest, add_zero]
  have hiiqp : φ (Matrix.single i i 1) (Matrix.single q p 1) = 0 := by
    rw [hsymm]
    exact phi_single_qp_ne_pq_eq_zero hn hpq φ w hw h2 hip hiq hip hiq
  have hiiR0 : φ (Matrix.single i i 1) R0 = 0 := by
    simp only [R0, map_add, map_sub, map_smul,
      phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hpq.symm hiq hip,
      hiiqp, phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hpq.symm hiq hiq,
      smul_zero, sub_zero, add_zero]
  have hpqip : φ (Matrix.single p q 1) (Matrix.single i p 1) =
      φ (Matrix.single i i 1) (Matrix.single i q 1) := by
    rw [hsymm]
    have h31 := phi_single_chain_of_ne_q_ne_p hn hpq φ hsymm w hw hiq hpq.symm hpq hiq
    exact h31.1.trans h31.2
  have h2Lip : (2 : R) • φ L (Matrix.single i p 1) =
      φ (Matrix.single p p 1) (Matrix.single i p 1) +
        φ (Matrix.single i i 1) (Matrix.single i q 1) +
        (2 : R) • φ (Matrix.single q p 1) (Matrix.single i p 1) := by
    simp only [L, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
      smul_smul, hc2, one_smul, hpqip]
  have h2Liq : (2 : R) • φ L (Matrix.single i q 1) =
      (2 : R) • φ (Matrix.single q p 1) (Matrix.single i q 1) := by
    simp only [L, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
      smul_smul, hc2, one_smul,
      phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hip.symm,
      phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hiq.symm,
      zero_add]
  have hphi0 : b • φ L (Matrix.single i p 1) + φ L (Matrix.single i q 1) +
      (a * b) • φ (Matrix.single i i 1) (Matrix.single i p 1) +
      a • φ (Matrix.single i i 1) (Matrix.single i q 1) = 0 := by
    have hw1 := hw _ _ hjord
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hw _ _ hbase, hiiR0, smul_add, smul_smul, smul_zero, add_zero] at hw1
    rw [mul_comm b a] at hw1
    have hsub := congrArg (· - w) hw1
    rw [sub_self] at hsub
    rw [← hsub]
    module
  have h2phi0 := congrArg (fun z : X ↦ (2 : R) • z) hphi0
  simp only [smul_add, smul_zero] at h2phi0
  rw [smul_comm (2 : R) b, h2Lip, h2Liq, ← smul_assoc, ← smul_assoc,
    smul_eq_mul, smul_eq_mul] at h2phi0
  have hzero : (b + (2 : R) * a) • φ (Matrix.single i i 1) (Matrix.single i q 1) = 0 := by
    rw [hab1', zero_smul]
  have hsub := congrArg₂ (· - ·) h2phi0 hzero
  rw [sub_zero] at hsub
  rw [← hsub]
  simp only [smul_add, smul_smul, add_smul]
  module

private theorem step5_eq46 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) {i : Fin n} (hip : i ≠ p) (hiq : i ≠ q) :
    φ (Matrix.single p p 1) (Matrix.single i p 1) +
      φ (Matrix.single q p 1) (Matrix.single i q 1) -
      (2 : R) • φ (Matrix.single i i 1) (Matrix.single i p 1) +
      (2 : R) • φ (Matrix.single q p 1) (Matrix.single i p 1) = 0 := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  have heq := step5_case54_eq hn hpq φ hsymm w hw h2 hc2 hip hiq (-1) 2
    (by rw [hc2, add_neg_cancel]) (by rw [hc2]; ring)
  apply eq_zero_of_two_smul_eq_zero h2
  rw [← heq]
  simp only [smul_add, smul_sub, smul_smul]
  module

private theorem step5_eq47 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) {i : Fin n} (hip : i ≠ p) (hiq : i ≠ q) :
    φ (Matrix.single p p 1) (Matrix.single i p 1) -
      (2 : R) • φ (Matrix.single q p 1) (Matrix.single i q 1) +
      φ (Matrix.single i i 1) (Matrix.single i p 1) +
      (2 : R) • φ (Matrix.single q p 1) (Matrix.single i p 1) = 0 := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  have h1c : (-1 : R) * c2 + 1 + c2 * -1 = 0 := by
    calc
      (-1 : R) * c2 + 1 + c2 * -1 = 1 - (2 : R) * c2 := by ring
      _ = 0 := by rw [hc2, sub_self]
  have heq := step5_case54_eq hn hpq φ hsymm w hw h2 hc2 hip hiq c2 (-1) (by ring) h1c
  have h2c : (2 : R) * (c2 * -1) = -1 := by rw [mul_neg_one, ← neg_mul_eq_mul_neg, hc2]
  rw [h2c] at heq
  rw [← neg_eq_zero, ← heq]
  simp only [mul_neg_one, neg_smul]
  module

private theorem step5_eq48 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) {i : Fin n} (hip : i ≠ p) (hiq : i ≠ q) :
    φ (Matrix.single q p 1) (Matrix.single i q 1) =
      φ (Matrix.single i i 1) (Matrix.single i p 1) := by
  have h46 := step5_eq46 hn hpq φ hsymm w hw h2 hip hiq
  have h47 := step5_eq47 hn hpq φ hsymm w hw h2 hip hiq
  have hsub := congrArg₂ (· - ·) h46 h47
  rw [sub_zero] at hsub
  rw [← sub_eq_zero]
  apply eq_zero_of_three_smul_eq_zero h3
  rw [← hsub, smul_sub]
  module

private theorem step5_eq50 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i : Fin n} (hip : i ≠ p) (hiq : i ≠ q) :
    φ (Matrix.single i p 1) (Matrix.single i i 1) =
      φ (Matrix.single i p 1) (Matrix.single p p 1) := by
  have hjord : (Matrix.single p q (1 : R) + Matrix.single i p 1) *
      (Matrix.single i i 1 - Matrix.single p p 1 + (2 : R) • Matrix.single q q 1) +
      (Matrix.single i i 1 - Matrix.single p p 1 + (2 : R) • Matrix.single q q 1) *
      (Matrix.single p q 1 + Matrix.single i p 1) = Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, ite_true, ite_false,
      hpq, hpq.symm, hip, hip.symm, hiq.symm]
    module
  have hphi := hw _ _ hjord
  have hpqpp : φ (Matrix.single p q 1) (Matrix.single p p 1) = w := by
    rw [hsymm]
    exact phi_single_pq_chain hpq φ w hw p
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    phi_single_pq_chain hpq φ w hw q, hpqpp,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hip hip.symm hiq.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hpq.symm hiq hpq,
    zero_add, add_zero] at hphi
  have hsub := congrArg (· - w) hphi
  rw [sub_self] at hsub
  rw [← sub_eq_zero, ← hsub]
  module

private theorem step5_eq51 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) {i : Fin n} (hip : i ≠ p) (hiq : i ≠ q) :
    φ (Matrix.single q p 1) (Matrix.single i p 1) = 0 := by
  have h46 := step5_eq46 hn hpq φ hsymm w hw h2 hip hiq
  have h48 := step5_eq48 hn hpq φ hsymm w hw h2 h3 hip hiq
  have h50 : φ (Matrix.single p p 1) (Matrix.single i p 1) =
      φ (Matrix.single i i 1) (Matrix.single i p 1) := by
    rw [hsymm, ← step5_eq50 hn hpq φ hsymm w hw hip hiq, hsymm]
  apply eq_zero_of_two_smul_eq_zero h2
  rw [← h46, h48, h50]
  module

/-! ### Step 6: equations (52)-(55) -/

private theorem step6_eq52 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {j k : Fin n} (hjp : j ≠ p) (hkq : k ≠ q) (hjk : j ≠ k) :
    φ (Matrix.single q j 1) (Matrix.single k p 1) = 0 := by
  rw [hsymm]
  exact phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hkq hjp hjk.symm hpq

/-! ### Step 7: equations (56)-(57) -/

private theorem step7_eq56 (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {j m : Fin n} (hjp : j ≠ p) (hjq : j ≠ q) (hjm : j ≠ m) (hmp : m ≠ p) (hmq : m ≠ q) :
    φ (Matrix.single m m 1) (Matrix.single q m 1) =
      φ (Matrix.single j m 1) (Matrix.single q j 1) := by
  have h4n : 4 ≤ n :=
    four_le_of_four_distinct hpq.symm hjq.symm hmq.symm hjp.symm hmp.symm hjm
  have hn : 3 ≤ n := Nat.le_trans (by decide : 3 ≤ 4) h4n
  obtain ⟨s, hsq, hsm⟩ := exists_ne_ne hn q m
  have hjord : (Matrix.single p s (1 : R) + Matrix.single m m 1 - Matrix.single j m 1) *
      (Matrix.single s q 1 + Matrix.single q m 1 + Matrix.single q j 1) +
      (Matrix.single s q 1 + Matrix.single q m 1 + Matrix.single q j 1) *
      (Matrix.single p s 1 + Matrix.single m m 1 - Matrix.single j m 1) =
      Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hsq, hmp, hjp, hsm.symm, hmq, hmq.symm, hjm, hjm.symm, hjq.symm]
    abel
  have hphi := hw _ _ hjord
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    phi_single_pq_chain hpq φ w hw s,
    phi_single_p_left_eq_zero hpq φ w hw hmp hsq,
    phi_single_p_left_eq_zero hpq φ w hw hjp hsq,
    phi_single_q_right_eq_zero hpq φ w hw hmq hsm,
    phi_single_q_right_eq_zero hpq φ w hw hjq hsm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hmq hjp hjm.symm hmq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hjq hmp hjm hmq,
    add_zero, zero_add] at hphi
  have hsub := congrArg (· - w) hphi
  rw [sub_self] at hsub
  rw [← sub_eq_zero, ← hsub]
  abel

private theorem step7_eq57 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {j m : Fin n} (hjq : j ≠ q) (hjm : j ≠ m) (hmq : m ≠ q) (hmp : m ≠ p) :
    φ (Matrix.single q j 1) (Matrix.single j m 1) =
        φ (Matrix.single q m 1) (Matrix.single m m 1) ∧
      φ (Matrix.single q m 1) (Matrix.single m m 1) =
        φ (Matrix.single q q 1) (Matrix.single q m 1) := by
  have h34 : φ (Matrix.single q m 1) (Matrix.single m m 1) =
      φ (Matrix.single q q 1) (Matrix.single q m 1) := by
    rw [hsymm (Matrix.single q q 1) (Matrix.single q m 1)]
    exact (phi_single_q_diag_eq hpq φ w hw hmp hmq).symm
  refine ⟨?_, h34⟩
  by_cases hjp : j = p
  · subst j
    exact phi_single_qp_pm_eq_qm_mm hn hpq φ hsymm w hw h2 h3 hmp hmq
  · rw [hsymm (Matrix.single q j 1) (Matrix.single j m 1),
      ← step7_eq56 hpq φ w hw hjp hjq hjm hmp hmq, hsymm]

/-! ### Step 8: equations (58)-(59) -/

private theorem step8_eq58 (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (w : X) (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    {i j : Fin n} (hip : i ≠ p) (hiq : i ≠ q) (hij : i ≠ j) (hjp : j ≠ p) (hjq : j ≠ q) :
    φ (Matrix.single j p 1) (Matrix.single i j 1) =
      φ (Matrix.single i p 1) (Matrix.single i i 1) := by
  have h4n : 4 ≤ n :=
    four_le_of_four_distinct hpq hip.symm hjp.symm hiq.symm hjq.symm hij
  have hn : 3 ≤ n := Nat.le_trans (by decide : 3 ≤ 4) h4n
  obtain ⟨s, hsp, hsi⟩ := exists_ne_ne hn p i
  have hjord : (Matrix.single p s (1 : R) + Matrix.single j p 1 - Matrix.single i p 1) *
      (Matrix.single s q 1 + Matrix.single i j 1 + Matrix.single i i 1) +
      (Matrix.single s q 1 + Matrix.single i j 1 + Matrix.single i i 1) *
      (Matrix.single p s 1 + Matrix.single j p 1 - Matrix.single i p 1) =
      Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hsi, hjp, hip, hsp.symm, hjq.symm, hij, hij.symm, hip.symm, hiq.symm]
    abel
  have hphi := hw _ _ hjord
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    phi_single_pq_chain hpq φ w hw s,
    phi_single_p_left_eq_zero hpq φ w hw hjp hsi,
    phi_single_p_left_eq_zero hpq φ w hw hip hsi,
    phi_single_q_right_eq_zero hpq φ w hw hjq hsp,
    phi_single_q_right_eq_zero hpq φ w hw hiq hsp,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hjq hip hij.symm hip.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hjp hij hip.symm,
    add_zero, zero_add] at hphi
  have hsub := congrArg (· - w) hphi
  rw [sub_self] at hsub
  rw [← sub_eq_zero, ← hsub]
  abel

private theorem step8_eq59 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {i j : Fin n} (hij : i ≠ j) (hjp : j ≠ p) (hip : i ≠ p) (hiq : i ≠ q) :
    φ (Matrix.single i j 1) (Matrix.single j p 1) =
        φ (Matrix.single i p 1) (Matrix.single p p 1) ∧
      φ (Matrix.single i p 1) (Matrix.single p p 1) =
        φ (Matrix.single i i 1) (Matrix.single i p 1) := by
  have h50 : φ (Matrix.single i p 1) (Matrix.single p p 1) =
      φ (Matrix.single i i 1) (Matrix.single i p 1) := by
    rw [← step5_eq50 hn hpq φ hsymm w hw hip hiq, hsymm]
  refine ⟨?_, h50⟩
  by_cases hjq : j = q
  · subst j
    rw [hsymm (Matrix.single i q 1) (Matrix.single q p 1),
      step5_eq48 hn hpq φ hsymm w hw h2 h3 hip hiq, ← h50, hsymm]
  · rw [hsymm (Matrix.single i j 1) (Matrix.single j p 1),
      step8_eq58 hpq φ w hw hip hiq hij hjp hjq,
      step5_eq50 hn hpq φ hsymm w hw hip hiq]

/-! ### Step 9: equations (60)-(62) -/

private theorem step9_eq60 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) {m : Fin n} (hmp : m ≠ p) (hmq : m ≠ q) :
    (2 : R) • φ (Matrix.single m p 1) (Matrix.single p m 1) =
      φ (Matrix.single p p 1) (Matrix.single p p 1) +
        φ (Matrix.single m m 1) (Matrix.single m m 1) := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  obtain ⟨s, hsp, hsm⟩ := exists_ne_ne hn p m
  have hjord : (Matrix.single p s (1 : R) + c2 • Matrix.single p p 1 + Matrix.single m p 1 -
      c2 • Matrix.single m m 1) *
      (Matrix.single s q 1 + Matrix.single s s 1 + Matrix.single p m 1 -
        Matrix.single p p 1 + Matrix.single m m 1) +
      (Matrix.single s q 1 + Matrix.single s s 1 + Matrix.single p m 1 -
        Matrix.single p p 1 + Matrix.single m m 1) *
      (Matrix.single p s 1 + c2 • Matrix.single p p 1 + Matrix.single m p 1 -
        c2 • Matrix.single m m 1) = Matrix.single p q 1 := by
    apply smul_two_cancel h2
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hsp, hsm, hmp, hmp.symm, hsp.symm, hsm.symm, hmq.symm,
      smul_add, smul_sub, smul_zero, smul_smul, hc2, one_smul]
    module
  have hphi := congrArg (fun z : X ↦ (2 : R) • z) (hw _ _ hjord)
  have hps_ss : φ (Matrix.single p s 1) (Matrix.single s s 1) =
      φ (Matrix.single p s 1) (Matrix.single p p 1) :=
    phi_single_diag_right_eq_left hn hpq φ w hw hpq hsp hsp.symm
  have hpp_pm : φ (Matrix.single p p 1) (Matrix.single p m 1) =
      φ (Matrix.single m m 1) (Matrix.single p m 1) := by
    rw [hsymm, ← phi_single_diag_right_eq_left hn hpq φ w hw hpq hmp hmp.symm, hsymm]
  have hmp_pp : φ (Matrix.single m p 1) (Matrix.single p p 1) =
      φ (Matrix.single m p 1) (Matrix.single m m 1) :=
    (step5_eq50 hn hpq φ hsymm w hw hmp hmq).symm
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_add, smul_sub, smul_smul, hc2, one_smul,
    phi_single_pq_chain hpq φ w hw s, hps_ss, hpp_pm, hmp_pp,
    phi_single_p_left_eq_zero hpq φ w hw hmp hsp,
    phi_single_p_left_eq_zero hpq φ w hw hmp hsm,
    phi_single_q_right_eq_zero hpq φ w hw hpq hsp,
    phi_single_q_right_eq_zero hpq φ w hw hmq hsp,
    phi_single_q_right_eq_zero hpq φ w hw hmq hsm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hsp hsp.symm hsp.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hmp hmp.symm hmp.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hmq hsp hsm.symm hsp.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hmq hsp hsm.symm hsm.symm,
    hsymm (Matrix.single m m 1) (Matrix.single p p 1),
    smul_zero, add_zero, zero_add, sub_zero] at hphi
  have hsub := congrArg (· - (2 : R) • w) hphi
  rw [sub_self] at hsub
  rw [← sub_eq_zero, ← hsub]
  module

private theorem step9_eq61 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) {m : Fin n} (hmp : m ≠ p) (hmq : m ≠ q) :
    (2 : R) • φ (Matrix.single m q 1) (Matrix.single q m 1) =
      φ (Matrix.single m m 1) (Matrix.single m m 1) +
        φ (Matrix.single q q 1) (Matrix.single q q 1) := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  obtain ⟨s, hsq, hsm⟩ := exists_ne_ne hn q m
  have hjord : (Matrix.single p s (1 : R) + Matrix.single m q 1 + c2 • Matrix.single q q 1 -
      c2 • Matrix.single s s 1 - c2 • Matrix.single m m 1) *
      (Matrix.single s q 1 + Matrix.single q m 1 - Matrix.single q q 1 + Matrix.single m m 1) +
      (Matrix.single s q 1 + Matrix.single q m 1 - Matrix.single q q 1 + Matrix.single m m 1) *
      (Matrix.single p s 1 + Matrix.single m q 1 + c2 • Matrix.single q q 1 -
        c2 • Matrix.single s s 1 - c2 • Matrix.single m m 1) = Matrix.single p q 1 := by
    apply smul_two_cancel h2
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, ite_true, ite_false,
      hpq.symm, hsq, hsq.symm, hsm, hsm.symm, hmp, hmq, hmq.symm,
      smul_add, smul_sub, smul_zero, smul_smul, hc2, one_smul]
    module
  have hphi := congrArg (fun z : X ↦ (2 : R) • z) (hw _ _ hjord)
  have hmq_qq : φ (Matrix.single m q 1) (Matrix.single q q 1) =
      φ (Matrix.single m q 1) (Matrix.single m m 1) :=
    phi_single_diag_right_eq_left hn hpq φ w hw hmq hpq.symm hmq
  have hqq_sq : φ (Matrix.single q q 1) (Matrix.single s q 1) =
      φ (Matrix.single s s 1) (Matrix.single s q 1) := by
    rw [hsymm (Matrix.single q q 1), hsymm (Matrix.single s s 1)]
    exact phi_single_diag_right_eq_left hn hpq φ w hw hsq hpq.symm hsq
  have hqq_qm : φ (Matrix.single q q 1) (Matrix.single q m 1) =
      φ (Matrix.single m m 1) (Matrix.single q m 1) := by
    rw [hsymm (Matrix.single q q 1), hsymm (Matrix.single m m 1)]
    exact phi_single_q_diag_eq hpq φ w hw hmp hmq
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_add, smul_sub, smul_smul, hc2, one_smul,
    phi_single_pq_chain hpq φ w hw s, hmq_qq, hqq_sq, hqq_qm,
    phi_single_p_left_eq_zero hpq φ w hw hmp hsq,
    phi_single_p_left_eq_zero hpq φ w hw hpq.symm hsq,
    phi_single_p_left_eq_zero hpq φ w hw hmp hsm,
    phi_single_q_right_eq_zero hpq φ w hw hmq hsq,
    phi_single_q_right_eq_zero hpq φ w hw hmq hsm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hmq hpq.symm hmq hmq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hsq hmp hsm hsq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hsq hpq.symm hsq hsq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hsq hmp hsm hsm,
    hsymm (Matrix.single q q 1) (Matrix.single m m 1),
    smul_zero, add_zero, zero_add, sub_zero] at hphi
  have hsub := congrArg (· - (2 : R) • w) hphi
  rw [sub_self] at hsub
  rw [← sub_eq_zero, ← hsub]
  module

private theorem step9_eq62 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h4 : IsUnit (4 : R)) :
    (2 : R) • φ (Matrix.single p q 1) (Matrix.single q p 1) =
      φ (Matrix.single p p 1) (Matrix.single p p 1) +
        φ (Matrix.single q q 1) (Matrix.single q q 1) := by
  obtain ⟨c2, hc2⟩ := exists_two_inv h2
  let c4 : R := c2 * c2
  have h45 : (4 : R) * ((5 : R) * c4) = 5 := by rw [mul_left_comm, four_mul_c4 hc2, mul_one]
  have h43 : (4 : R) * ((3 : R) * c4) = 3 := by rw [mul_left_comm, four_mul_c4 hc2, mul_one]
  have hjord : (Matrix.single p p (1 : R) + ((5 : R) * c4) • Matrix.single p q 1 +
      Matrix.single q p 1 + Matrix.single q q 1) *
      (Matrix.single p p 1 - ((3 : R) * c4) • Matrix.single p q 1 -
        Matrix.single q p 1 + Matrix.single q q 1) +
      (Matrix.single p p 1 - ((3 : R) * c4) • Matrix.single p q 1 -
        Matrix.single q p 1 + Matrix.single q q 1) *
      (Matrix.single p p 1 + ((5 : R) * c4) • Matrix.single p q 1 +
        Matrix.single q p 1 + Matrix.single q q 1) = Matrix.single p q 1 := by
    apply smul_four_cancel h4
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, ite_true, ite_false, hpq, hpq.symm,
      smul_add, smul_sub, smul_zero, smul_smul, h45, h43]
    module
  have hphi := congrArg (fun z : X ↦ (4 : R) • z) (hw _ _ hjord)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_add, smul_sub, smul_smul, h45, h43,
    hsymm (Matrix.single q p 1) (Matrix.single p q 1),
    hsymm (Matrix.single q q 1) (Matrix.single p q 1),
    hsymm (Matrix.single p q 1) (Matrix.single p p 1),
    hsymm (Matrix.single q q 1) (Matrix.single p p 1),
    hsymm (Matrix.single q q 1) (Matrix.single q p 1),
    hsymm (Matrix.single q p 1) (Matrix.single p p 1),
    phi_single_pq_chain hpq φ w hw p, phi_single_pq_chain hpq φ w hw q,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hpq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hpq.symm,
    phi_single_qp_qp_eq_zero hn hpq φ hsymm w hw h2,
    phi_single_qp_qq_eq_pp_qp hn hpq φ hsymm w hw h2,
    smul_zero, add_zero, zero_add] at hphi
  have hsub := congrArg (· - (4 : R) • w) hphi
  rw [sub_self] at hsub
  rw [← sub_eq_zero]
  apply eq_zero_of_four_smul_eq_zero h4
  rw [← neg_eq_zero, ← hsub]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-! ### Step 10: equation (63) -/

private theorem step10_eq63 (hn : 3 ≤ n) (hpq : p ≠ q)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x) (w : X)
    (hw : ∀ x y, x * y + y * x = Matrix.single p q (1 : R) → φ x y = w)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h4 : IsUnit (4 : R))
    {j : Fin n} (hjp : j ≠ p) (hjq : j ≠ q) :
    φ (Matrix.single q j 1) (Matrix.single j p 1) =
        φ (Matrix.single q p 1) (Matrix.single q q 1) ∧
      φ (Matrix.single q p 1) (Matrix.single q q 1) =
        φ (Matrix.single p p 1) (Matrix.single q p 1) := by
  have h39 : φ (Matrix.single q p 1) (Matrix.single q q 1) =
      φ (Matrix.single p p 1) (Matrix.single q p 1) :=
    phi_single_qp_qq_eq_pp_qp hn hpq φ hsymm w hw h2
  refine ⟨?_, h39⟩
  have hjord : (Matrix.single p p (1 : R) + Matrix.single p q 1 -
      (4 : R) • Matrix.single q p 1 - (3 : R) • Matrix.single q q 1 +
      Matrix.single q j 1 + Matrix.single j j 1) *
      ((2 : R) • Matrix.single p p 1 - (4 : R) • Matrix.single q p 1 -
        Matrix.single q q 1 - (4 : R) • Matrix.single j p 1 -
        (2 : R) • Matrix.single j q 1 + Matrix.single j j 1) +
      ((2 : R) • Matrix.single p p 1 - (4 : R) • Matrix.single q p 1 -
        Matrix.single q q 1 - (4 : R) • Matrix.single j p 1 -
        (2 : R) • Matrix.single j q 1 + Matrix.single j j 1) *
      (Matrix.single p p 1 + Matrix.single p q 1 - (4 : R) • Matrix.single q p 1 -
        (3 : R) • Matrix.single q q 1 + Matrix.single q j 1 + Matrix.single j j 1) =
      Matrix.single p q 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      single_one_mul_single_one, ite_true, ite_false,
      hpq, hpq.symm, hjp, hjp.symm, hjq, hjq.symm]
    module
  have hphi := hw _ _ hjord
  have hpq_jp : φ (Matrix.single p q 1) (Matrix.single j p 1) =
      φ (Matrix.single j q 1) (Matrix.single q q 1) := by
    rw [hsymm]
    exact (phi_single_chain_of_ne_q_ne_p hn hpq φ hsymm w hw hjq hpq.symm hpq hjq).1
  have hqp_jq : φ (Matrix.single q p 1) (Matrix.single j q 1) =
      φ (Matrix.single p p 1) (Matrix.single j p 1) := by
    rw [step5_eq48 hn hpq φ hsymm w hw h2 h3 hjp hjq, hsymm (Matrix.single j j 1),
      step5_eq50 hn hpq φ hsymm w hw hjp hjq, hsymm]
  have hjj_jp : φ (Matrix.single j j 1) (Matrix.single j p 1) =
      φ (Matrix.single p p 1) (Matrix.single j p 1) := by
    rw [hsymm, step5_eq50 hn hpq φ hsymm w hw hjp hjq, hsymm]
  have hjj_jq : φ (Matrix.single j j 1) (Matrix.single j q 1) =
      φ (Matrix.single j q 1) (Matrix.single q q 1) := by
    rw [hsymm (Matrix.single j j 1),
      ← phi_single_diag_right_eq_left hn hpq φ w hw hjq hpq.symm hjq]
  have hqj_qp : φ (Matrix.single q j 1) (Matrix.single q p 1) = 0 := by
    rw [hsymm]
    exact phi_single_qp_qm_eq_zero hn hpq φ hsymm w hw h2 h3 hjp hjq
  have h4pq : (4 : R) • φ (Matrix.single p q 1) (Matrix.single q p 1) =
      (2 : R) • (φ (Matrix.single p p 1) (Matrix.single p p 1) +
        φ (Matrix.single q q 1) (Matrix.single q q 1)) := by
    have h42 : (4 : R) = (2 : R) * 2 := by ring
    rw [h42, ← smul_smul, step9_eq62 hn hpq φ hsymm w hw h2 h4]
  have h2jq := step9_eq61 hn hpq φ hsymm w hw h2 hjp hjq
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_add, smul_sub, smul_smul,
    hsymm (Matrix.single p q 1) (Matrix.single p p 1),
    hsymm (Matrix.single q p 1) (Matrix.single p p 1),
    hsymm (Matrix.single q j 1) (Matrix.single p p 1),
    hsymm (Matrix.single q q 1) (Matrix.single j j 1),
    hsymm (Matrix.single q j 1) (Matrix.single j q 1),
    hsymm (Matrix.single q q 1) (Matrix.single q p 1),
    hsymm (Matrix.single q q 1) (Matrix.single p p 1),
    hsymm (Matrix.single q q 1) (Matrix.single j p 1),
    hsymm (Matrix.single q q 1) (Matrix.single j q 1),
    hsymm (Matrix.single j j 1) (Matrix.single p p 1),
    hsymm (Matrix.single j j 1) (Matrix.single q p 1),
    phi_single_pq_chain hpq φ w hw p, phi_single_pq_chain hpq φ w hw q,
    phi_single_p_left_eq_zero hpq φ w hw hpq.symm hjq.symm,
    phi_single_p_left_eq_zero hpq φ w hw hjp hjq.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hpq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hpq.symm hpq hjp.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hjp hjp.symm hjp.symm,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hpq hjp hjp.symm hpq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hjq hpq.symm hjq hpq,
    phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hjq hpq.symm hjq hjq,
    phi_single_qp_qp_eq_zero hn hpq φ hsymm w hw h2,
    hqj_qp,
    phi_single_qp_ne_pq_eq_zero hn hpq φ w hw h2 hjp hjq hjp hjq,
    step5_eq51 hn hpq φ hsymm w hw h2 h3 hjp hjq,
    hpq_jp, hqp_jq, hjj_jp, hjj_jq,
    phi_single_q_diag_eq hpq φ w hw hjp hjq, h39,
    smul_zero, add_zero, zero_add, sub_zero, zero_sub] at hphi
  rw [h4pq, h2jq] at hphi
  have hsub := congrArg (· - w) hphi
  rw [sub_self] at hsub
  rw [← sub_eq_zero]
  apply smul_four_cancel h4
  rw [smul_zero, smul_sub, h39, ← neg_eq_zero, ← hsub]
  simp only [smul_add]
  module

end OffDiagonalSteps5To11

/-! ### Theorem 2.3 -/

/-- Theorem 2.3 (`main.tex:176-398`): over any commutative ring `R` with `6` invertible and
`3 ≤ n`, every off-diagonal matrix unit `Matrix.single p q (1 : R)` (`p ≠ q`) is a Jordan product
determined point in `Matrix (Fin n) (Fin n) R`. -/
theorem isJordanProductDeterminedPoint_single_ne.{u, v} {R : Type u} [CommRing R]
    (h6 : IsUnit (6 : R)) {n : ℕ} (hn : 3 ≤ n) {p q : Fin n} (hpq : p ≠ q) :
    IsJordanProductDeterminedPoint.{u, v} (Matrix.single p q (1 : R)) := by
  have h2 : IsUnit (2 : R) := isUnit_two_of_isUnit_six h6
  have h3 : IsUnit (3 : R) := isUnit_three_of_isUnit_six h6
  have h4 : IsUnit (4 : R) := isUnit_four_of_isUnit_six h6
  rw [isJordanProductDeterminedPoint_iff_of_isUnit_six h6 (Matrix.single p q 1)]
  intro X _ _ φ hsymm hconst l x y hsum
  obtain ⟨w, hw⟩ := hconst
  have h21 : ∀ i j k m : Fin n, i ≠ m → j ≠ k →
      φ (Matrix.single i j (1 : R)) (Matrix.single k m 1) = 0 := by
    intro i j k m him hjk
    by_cases hiq : i = q
    · subst i
      by_cases hmp : m = p
      · subst m
        by_cases hjp : j = p
        · subst j
          by_cases hkq : k = q
          · subst k; exact phi_single_qp_qp_eq_zero hn hpq φ hsymm w hw h2
          · exact step5_eq51 hn hpq φ hsymm w hw h2 h3 hjk.symm hkq
        · by_cases hkq : k = q
          · subst k; rw [hsymm]; exact phi_single_qp_qm_eq_zero hn hpq φ hsymm w hw h2 h3 hjp hjk
          · exact step6_eq52 hn hpq φ hsymm w hw hjp hkq hjk
      · by_cases hjp : j = p
        · subst j
          by_cases hkq : k = q
          · subst k; exact phi_single_qp_qm_eq_zero hn hpq φ hsymm w hw h2 h3 hmp him.symm
          · exact phi_single_qp_ne_pq_eq_zero hn hpq φ w hw h2 hjk.symm hkq hmp him.symm
        · by_cases hkq : k = q
          · subst k; exact phi_single_q_q_eq_zero hn hpq φ hsymm w hw hjp hjk hmp him.symm
          · exact phi_single_q_ne_qp hn hpq φ hsymm w hw hjp hkq him.symm hjk
    · by_cases hmp : m = p
      · subst m
        by_cases hjp : j = p
        · subst j
          by_cases hkq : k = q
          · subst k; rw [hsymm]; exact step5_eq51 hn hpq φ hsymm w hw h2 h3 him hiq
          · exact step5_case52 hn hpq φ hsymm w hw hiq hkq him hjk.symm
        · by_cases hkq : k = q
          · subst k; exact step5_case53 hn hpq φ hsymm w hw h2 hiq hjp him hjk
          · exact step5_case51 hn hpq φ hsymm w hw hjp hkq him hjk
      · exact phi_single_eq_zero_of_ne_q_ne_p hn hpq φ w hw hiq hmp him hjk
  have h22 : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      φ (Matrix.single i j (1 : R)) (Matrix.single j k 1) =
        φ (Matrix.single i k 1) (Matrix.single k k 1) ∧
      φ (Matrix.single i k 1) (Matrix.single k k 1) =
        φ (Matrix.single i i 1) (Matrix.single i k 1) := by
    intro i j k hij hjk hik
    by_cases hiq : i = q
    · subst i
      by_cases hkp : k = p
      · subst k
        have h10 := step10_eq63 hn hpq φ hsymm w hw h2 h3 h4 hjk hij.symm
        exact ⟨h10.1.trans (h10.2.trans (hsymm _ _)),
          (hsymm _ _).trans (h10.2.symm.trans (hsymm _ _))⟩
      · exact step7_eq57 hn hpq φ hsymm w hw h2 h3 hij.symm hjk hik.symm hkp
    · by_cases hkp : k = p
      · subst k; exact step8_eq59 hn hpq φ hsymm w hw h2 h3 hij hjk hik hiq
      · exact phi_single_chain_of_ne_q_ne_p hn hpq φ hsymm w hw hiq hkp hjk hik
  have h23 : ∀ i j : Fin n, i ≠ j →
      (2 : R) • φ (Matrix.single i j (1 : R)) (Matrix.single j i 1) =
        φ (Matrix.single i i 1) (Matrix.single i i 1) +
          φ (Matrix.single j j 1) (Matrix.single j j 1) := by
    intro i j hij
    by_cases hip : i = p
    · subst i
      by_cases hjq : j = q
      · subst j; exact step9_eq62 hn hpq φ hsymm w hw h2 h4
      · rw [hsymm (Matrix.single p j 1), step9_eq60 hn hpq φ hsymm w hw h2 hij.symm hjq]
    · by_cases hiq : i = q
      · subst i
        by_cases hjp : j = p
        · subst j; rw [hsymm (Matrix.single q p 1), step9_eq62 hn hpq φ hsymm w hw h2 h4,
            add_comm]
        · rw [hsymm (Matrix.single q j 1), step9_eq61 hn hpq φ hsymm w hw h2 hjp hij.symm,
            add_comm]
      · by_cases hjp : j = p
        · subst j; rw [step9_eq60 hn hpq φ hsymm w hw h2 hip hiq, add_comm]
        · by_cases hjq : j = q
          · subst j; exact step9_eq61 hn hpq φ hsymm w hw h2 hip hiq
          · exact two_smul_phi_single_swap_of_distinct hpq φ hsymm w hw h2 hiq hjp hip hij hjq
  exact sum_apply_eq_zero_of_single_relations h2 hn φ hsymm h21 h22 h23 x y hsum

end Papers.arxiv_1111_4108
