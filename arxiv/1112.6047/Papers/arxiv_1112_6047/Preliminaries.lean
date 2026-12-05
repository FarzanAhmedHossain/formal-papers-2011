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

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Algebraic Characterization, Games–Chan, LFSRs, and Lemmas 2.1–3.2

This module establishes the algebraic theory of linear complexity for $2^n$-periodic binary
sequences over `ZMod 2` and proves all preliminary results from Sections 2 and 3 of
`arXiv:1112.6047`:

* Equivalence between the minimal-polynomial degree `linearComplexity s`, the $(1+X)$-adic
  divisibility filtration `(1 + X) ^ (2^n - c) ∣ seqPoly s` (via `one_sub_X_pow_two_pow`), the
  Games–Chan recursion `gamesChan s`, and the shortest LFSR recurrence length
  (`linearComplexity_eq_sInf_generatesLFSR`).
* **Lemma 2.1** (`lemma_2_1`): $L(s) = 2^n \iff W(s)$ is odd (`main.tex:213-215`).
* **Lemma 2.2** (`lemma_2_2_ne`, `lemma_2_2_eq`, `lemma_2_2_zero_counterexample`): ultrametric
  property of $L(s_1 + s_2)$ (`main.tex:225-228`), including the $L = 0$ counterexample showing
  the strict inequality requires $0 < L(s_1)$.
* **Lemma 2.3** (`lemma_2_3`): $L(E_i + E_j) = 2^n - 2^r$ for $j - i = 2^r(1 + 2a)$
  (`main.tex:240-243`).
* **Lemma 3.1** (`lemma_3_1_weight_le`, `lemma_3_1_weight_parity`, `lemma_3_1_preimage_card`):
  weight monotonicity, weight parity preservation, and preimage cardinality $2^{2^n}$ of
  $\varphi_{n+1}$ (`main.tex:277-297`).
* **Lemma 3.2** (`lemma_3_2`): Rueppel's counting formula $N(L)$ (`main.tex:302-307`).
* Parity invariance of $L_k(s)$ across $k \mapsto k + 1$ when $L(s) < 2^n$ ($k$ even) or
  $L(s) = 2^n$ ($k$ odd) (`main.tex:139-143`, `251-262`, `652-656`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_1112_6047

/-! ### 1. Polynomial Arithmetic in `(ZMod 2)[X]` and $(1 + X)$-Adic Filtration -/

private lemma poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 :=
  CharTwo.add_self_eq_zero p

private lemma poly_sub_eq_add (p q : Polynomial (ZMod 2)) : p - q = p + q :=
  CharTwo.sub_eq_add p q

private lemma poly_add_pow_two (p q : Polynomial (ZMod 2)) :
    (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero
  rw [add_pow_two, show (2 : Polynomial (ZMod 2)) * p * q = 0 by rw [h2, zero_mul, zero_mul],
    add_zero]

private lemma poly_one_add_pow_two_pow (p : Polynomial (ZMod 2)) (m : ℕ) :
    (1 + p) ^ (2 ^ m) = 1 + p ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, poly_add_pow_two, one_pow, ← pow_mul, ← pow_succ]

private lemma poly_mul_div_cancel_left {a b : Polynomial (ZMod 2)} (ha : a ≠ 0) :
    a * b / a = b := by
  have hmod : (a * b) % a = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right a b)
  have hda := EuclideanDomain.div_add_mod (a * b) a
  rw [hmod, add_zero] at hda
  exact mul_left_cancel₀ ha hda

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (ZMod 2)) (x : ZMod 2) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma finset_sum_modByMonic {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (ZMod 2)) (q : Polynomial (ZMod 2)) :
    (∑ i ∈ s, f i) %ₘ q = ∑ i ∈ s, (f i %ₘ q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.zero_modByMonic]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

/-- In `(ZMod 2)[X]`, $1 - X^{2^n} = (1 + X)^{2^n}$. -/
theorem one_sub_X_pow_two_pow (n : ℕ) :
    (1 - Polynomial.X ^ (2 ^ n) : Polynomial (ZMod 2)) = (1 + Polynomial.X) ^ (2 ^ n) := by
  rw [poly_sub_eq_add, poly_one_add_pow_two_pow]

/-- The only unit in `(ZMod 2)[X]` is `1`. -/
theorem isUnit_poly_zmod2_iff (p : Polynomial (ZMod 2)) : IsUnit p ↔ p = 1 := by
  constructor
  · intro hp
    rw [Polynomial.isUnit_iff] at hp
    rcases hp with ⟨r, hr, rfl⟩
    have hr1 : r = 1 := (zmod2_ne_zero_iff_eq_one r).mp hr.ne_zero
    simp [hr1]
  · rintro rfl
    exact isUnit_one

/-- In `(ZMod 2)[X]`, associated polynomials are equal. -/
theorem associated_poly_zmod2_iff {p q : Polynomial (ZMod 2)} : Associated p q ↔ p = q := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : Polynomial (ZMod 2)) = 1 := (isUnit_poly_zmod2_iff u).mp u.isUnit
    simp [hu]
  · rintro rfl
    exact Associated.refl p

/-- `1 + X` is prime in `(ZMod 2)[X]`. -/
theorem prime_one_add_X : Prime (1 + Polynomial.X : Polynomial (ZMod 2)) := by
  have hdeg : (1 + Polynomial.X : Polynomial (ZMod 2)).degree = 1 := by
    rw [add_comm]
    exact Polynomial.degree_X_add_C 1
  exact (Polynomial.irreducible_of_degree_eq_one hdeg).prime

/-- `1 + X` is monic of degree `1` in `(ZMod 2)[X]`. -/
theorem monic_one_add_X : (1 + Polynomial.X : Polynomial (ZMod 2)).Monic := by
  rw [add_comm]
  exact Polynomial.monic_X_add_C 1

theorem natDegree_one_add_X_pow (k : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ k).natDegree = k := by
  rw [monic_one_add_X.natDegree_pow]
  have h1 : (1 + Polynomial.X : Polynomial (ZMod 2)).natDegree = 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_X_add_C 1
  simp [h1]

theorem one_add_X_pow_ne_zero (k : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ k) ≠ 0 :=
  pow_ne_zero k monic_one_add_X.ne_zero

/-- Every divisor of `(1 + X)^N` in `(ZMod 2)[X]` equals `(1 + X)^k` for some `k ≤ N`. -/
theorem eq_one_add_X_pow_of_dvd {p : Polynomial (ZMod 2)} {N : ℕ}
    (hp : p ∣ (1 + Polynomial.X) ^ N) :
    ∃ k ≤ N, p = (1 + Polynomial.X) ^ k := by
  obtain ⟨k, hk, hassoc⟩ := (dvd_prime_pow prime_one_add_X N).mp hp
  exact ⟨k, hk, associated_poly_zmod2_iff.mp hassoc⟩

private lemma exists_gcd_seqPoly_eq_one_add_X_pow {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    ∃ k ≤ 2 ^ n,
      EuclideanDomain.gcd (seqPoly s) (1 - Polynomial.X ^ (2 ^ n)) = (1 + Polynomial.X) ^ k := by
  have hgcd_dvd :
      EuclideanDomain.gcd (seqPoly s) (1 - Polynomial.X ^ (2 ^ n)) ∣
        (1 + Polynomial.X) ^ (2 ^ n) := by
    rw [← one_sub_X_pow_two_pow]
    exact EuclideanDomain.gcd_dvd_right _ _
  exact eq_one_add_X_pow_of_dvd hgcd_dvd

/-- `minimalPoly s` equals `(1 + X) ^ (linearComplexity s)`. -/
theorem minimalPoly_eq_one_add_X_pow {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    minimalPoly s = (1 + Polynomial.X) ^ linearComplexity s := by
  obtain ⟨k, hk, hgcd_eq⟩ := exists_gcd_seqPoly_eq_one_add_X_pow s
  have hmin : minimalPoly s = (1 + Polynomial.X) ^ (2 ^ n - k) := by
    rw [minimalPoly_eq, hgcd_eq, one_sub_X_pow_two_pow]
    have hmul :
        (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ n) =
          (1 + Polynomial.X) ^ k * (1 + Polynomial.X) ^ (2 ^ n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hmul, poly_mul_div_cancel_left (one_add_X_pow_ne_zero k)]
  have hdeg : linearComplexity s = 2 ^ n - k := by
    rw [linearComplexity_eq_natDegree_minimalPoly, hmin, natDegree_one_add_X_pow]
  rw [hmin, hdeg]

/-- Exact GCD degree formula: $L(s) = 2^n - \deg\gcd(s^{2^n}(X), 1 - X^{2^n})$. -/
theorem linearComplexity_eq_sub_natDegree_gcd {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s =
      2 ^ n - (EuclideanDomain.gcd (seqPoly s) (1 - Polynomial.X ^ (2 ^ n))).natDegree := by
  obtain ⟨k, hk, hgcd_eq⟩ := exists_gcd_seqPoly_eq_one_add_X_pow s
  rw [linearComplexity_eq_natDegree_minimalPoly, minimalPoly_eq, hgcd_eq,
    one_sub_X_pow_two_pow, natDegree_one_add_X_pow]
  have hmul :
      (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ n) =
        (1 + Polynomial.X) ^ k * (1 + Polynomial.X) ^ (2 ^ n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hmul, poly_mul_div_cancel_left (one_add_X_pow_ne_zero k), natDegree_one_add_X_pow]

/-- Every $2^n$-periodic binary sequence has linear complexity at most $2^n$. -/
theorem linearComplexity_le_two_pow {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s ≤ 2 ^ n := by
  rw [linearComplexity_eq_sub_natDegree_gcd]
  exact Nat.sub_le _ _

/-- Fundamental $(1 + X)$-adic characterization: for $c \le 2^n$,
$L(s) \le c \iff (1 + X)^{2^n - c} \mid s^{2^n}(X)$. -/
theorem linearComplexity_le_iff_dvd {n c : ℕ} (hc : c ≤ 2 ^ n) (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s ≤ c ↔ (1 + Polynomial.X) ^ (2 ^ n - c) ∣ seqPoly s := by
  obtain ⟨k, hk, hgcd_eq⟩ := exists_gcd_seqPoly_eq_one_add_X_pow s
  have hL : linearComplexity s = 2 ^ n - k := by
    rw [linearComplexity_eq_sub_natDegree_gcd, hgcd_eq, natDegree_one_add_X_pow]
  rw [hL]
  constructor
  · intro hle
    have hck : 2 ^ n - c ≤ k := by omega
    have hpow : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ n - c) ∣
        (1 + Polynomial.X) ^ k := pow_dvd_pow _ hck
    rw [← hgcd_eq] at hpow
    exact hpow.trans (EuclideanDomain.gcd_dvd_left _ _)
  · intro hdvd
    have hdvd_gcd :
        (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ n - c) ∣
          EuclideanDomain.gcd (seqPoly s) (1 - Polynomial.X ^ (2 ^ n)) := by
      refine EuclideanDomain.dvd_gcd hdvd ?_
      rw [one_sub_X_pow_two_pow]
      exact pow_dvd_pow _ (Nat.sub_le _ _)
    rw [hgcd_eq] at hdvd_gcd
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd_gcd (one_add_X_pow_ne_zero k)
    simp only [natDegree_one_add_X_pow] at hdeg
    omega

/-- Exact $(1 + X)$-adic valuation characterization for $1 \le c \le 2^n$:
$L(s) = c \iff (1 + X)^{2^n - c} \mid s^{2^n}(X) \land (1 + X)^{2^n - c + 1} \nmid s^{2^n}(X)$. -/
theorem linearComplexity_eq_iff_dvd {n c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ n)
    (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s = c ↔
      (1 + Polynomial.X) ^ (2 ^ n - c) ∣ seqPoly s ∧
        ¬ ((1 + Polynomial.X) ^ (2 ^ n - c + 1) ∣ seqPoly s) := by
  have hc' : c - 1 ≤ 2 ^ n := by omega
  have hsub : 2 ^ n - (c - 1) = 2 ^ n - c + 1 := by omega
  rw [← linearComplexity_le_iff_dvd hc2 s, ← hsub, ← linearComplexity_le_iff_dvd hc' s]
  omega

/-- A $2^n$-periodic binary sequence has linear complexity $0$ if and only if it is zero. -/
theorem linearComplexity_eq_zero_iff {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s = 0 ↔ s = 0 := by
  constructor
  · intro h0
    have hdvd : (1 + Polynomial.X) ^ (2 ^ n) ∣ seqPoly s := by
      have := (linearComplexity_le_iff_dvd (Nat.zero_le _) s).mp (by omega)
      simpa using this
    by_contra hs
    have hlt := natDegree_seqPoly_lt hs
    have hle := Polynomial.natDegree_le_of_dvd hdvd (mt (seqPoly_eq_zero_iff s).mp hs)
    rw [natDegree_one_add_X_pow] at hle
    omega
  · rintro rfl
    have hle := (linearComplexity_le_iff_dvd (Nat.zero_le _) (0 : Fin (2 ^ n) → ZMod 2)).mpr
      (by simp)
    omega

@[simp]
theorem linearComplexity_zero {n : ℕ} :
    linearComplexity (0 : Fin (2 ^ n) → ZMod 2) = 0 :=
  (linearComplexity_eq_zero_iff _).mpr rfl

/-! ### 2. Splitting Identity and Equivalence with Games–Chan -/

/-- Polynomial splitting identity
$s^{2^{n+1}}(X) = \mathrm{Left}(s)(X) + X^{2^n} \mathrm{Right}(s)(X)$. -/
theorem seqPoly_split {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    seqPoly s =
      seqPoly (leftHalf s) + Polynomial.X ^ (2 ^ n) * seqPoly (rightHalf s) := by
  ext k
  rw [Polynomial.coeff_add, coeff_seqPoly, coeff_seqPoly, Polynomial.coeff_X_pow_mul']
  by_cases hk : k < 2 ^ n
  · have hk2 : k < 2 ^ (n + 1) := by rw [pow_succ']; omega
    have hnot : ¬ (2 ^ n ≤ k) := by omega
    simp [hk, hk2, hnot, leftHalf_apply]
  · simp only [dite_eq_right hk, zero_add, ite_eq_left (Nat.not_lt.mp hk)]
    rw [coeff_seqPoly]
    by_cases hk2 : k < 2 ^ (n + 1)
    · have hksub : k - 2 ^ n < 2 ^ n := by rw [pow_succ'] at hk2; omega
      rw [dite_eq_left hk2, dite_eq_left hksub, rightHalf_apply]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · have hksub : ¬ (k - 2 ^ n < 2 ^ n) := by rw [pow_succ'] at hk2; omega
      rw [dite_eq_right hk2, dite_eq_right hksub]

/-- Folded polynomial splitting identity
$s^{2^{n+1}}(X) = \varphi_{n+1}(s)(X) + (1 + X)^{2^n} \mathrm{Right}(s)(X)$. -/
theorem seqPoly_split_phiMap {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    seqPoly s =
      seqPoly (phiMap s) + (1 + Polynomial.X) ^ (2 ^ n) * seqPoly (rightHalf s) := by
  rw [seqPoly_split, phiMap_eq_add, seqPoly_add, ← one_sub_X_pow_two_pow, poly_sub_eq_add]
  have h : seqPoly (leftHalf s) + Polynomial.X ^ (2 ^ n) * seqPoly (rightHalf s) =
      seqPoly (leftHalf s) + (seqPoly (rightHalf s) + seqPoly (rightHalf s)) +
        Polynomial.X ^ (2 ^ n) * seqPoly (rightHalf s) := by
    rw [poly_add_self, add_zero]
  rw [h]
  ring

/-- If $\mathrm{Left}(s) = \mathrm{Right}(s)$, then $L(s) = L(\mathrm{Left}(s))$. -/
theorem linearComplexity_of_leftHalf_eq_rightHalf {n : ℕ}
    {s : Fin (2 ^ (n + 1)) → ZMod 2} (h : leftHalf s = rightHalf s) :
    linearComplexity s = linearComplexity (leftHalf s) := by
  have hphi : phiMap s = 0 := by
    rw [phiMap_eq_add, h, add_self_zmod2]
  have hpoly : seqPoly s = (1 + Polynomial.X) ^ (2 ^ n) * seqPoly (leftHalf s) := by
    rw [seqPoly_split_phiMap, hphi, seqPoly_zero, zero_add, h]
  have hle_half : linearComplexity (leftHalf s) ≤ 2 ^ n := linearComplexity_le_two_pow _
  have hle_full : linearComplexity (leftHalf s) ≤ 2 ^ (n + 1) :=
    hle_half.trans (by rw [pow_succ']; omega)
  have hpow_sub : 2 ^ (n + 1) - linearComplexity (leftHalf s) =
      2 ^ n + (2 ^ n - linearComplexity (leftHalf s)) := by
    rw [pow_succ']; omega
  by_cases h0 : leftHalf s = 0
  · have hs0 : s = 0 := by
      rw [← joinHalves_leftHalf_rightHalf s, ← h, h0, joinHalves_zero_zero]
    simp [hs0]
  · have hpos : 1 ≤ linearComplexity (leftHalf s) := by
      have hne := mt (linearComplexity_eq_zero_iff (leftHalf s)).mp h0
      omega
    rw [linearComplexity_eq_iff_dvd hpos hle_full, hpoly, hpow_sub, pow_add,
      add_assoc, pow_add, mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ n)),
      mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ n))]
    exact (linearComplexity_eq_iff_dvd hpos hle_half (leftHalf s)).mp rfl

/-- If $\mathrm{Left}(s) \ne \mathrm{Right}(s)$, then $L(s) = 2^n + L(\varphi_{n+1}(s))$. -/
theorem linearComplexity_of_leftHalf_ne_rightHalf {n : ℕ}
    {s : Fin (2 ^ (n + 1)) → ZMod 2} (h : leftHalf s ≠ rightHalf s) :
    linearComplexity s = 2 ^ n + linearComplexity (phiMap s) := by
  have hphi_ne : phiMap s ≠ 0 := by
    intro h0
    apply h
    have := congr_arg (fun v ↦ v + rightHalf s) h0
    simpa [phiMap_eq_add, add_assoc] using this
  have hphi_pos : 1 ≤ linearComplexity (phiMap s) := by
    have hne := mt (linearComplexity_eq_zero_iff (phiMap s)).mp hphi_ne
    omega
  have hphi_le : linearComplexity (phiMap s) ≤ 2 ^ n := linearComplexity_le_two_pow _
  have hfull_le : 2 ^ n + linearComplexity (phiMap s) ≤ 2 ^ (n + 1) := by
    rw [pow_succ']; omega
  have hsub : 2 ^ (n + 1) - (2 ^ n + linearComplexity (phiMap s)) =
      2 ^ n - linearComplexity (phiMap s) := by
    rw [pow_succ']; omega
  have hle1 : 2 ^ n - linearComplexity (phiMap s) ≤ 2 ^ n := Nat.sub_le _ _
  have hle2 : 2 ^ n - linearComplexity (phiMap s) + 1 ≤ 2 ^ n := by omega
  have hdiv_term :
      (1 + Polynomial.X) ^ (2 ^ n - linearComplexity (phiMap s)) ∣
        (1 + Polynomial.X) ^ (2 ^ n) * seqPoly (rightHalf s) :=
    (pow_dvd_pow _ hle1).trans (dvd_mul_right _ _)
  have hdiv_term2 :
      (1 + Polynomial.X) ^ (2 ^ n - linearComplexity (phiMap s) + 1) ∣
        (1 + Polynomial.X) ^ (2 ^ n) * seqPoly (rightHalf s) :=
    (pow_dvd_pow _ hle2).trans (dvd_mul_right _ _)
  rw [linearComplexity_eq_iff_dvd (by omega) hfull_le, hsub, seqPoly_split_phiMap,
    dvd_add_left hdiv_term, dvd_add_left hdiv_term2]
  exact (linearComplexity_eq_iff_dvd hphi_pos hphi_le (phiMap s)).mp rfl

/-- Exact agreement between `linearComplexity s` and the Games–Chan algorithm `gamesChan s`. -/
theorem linearComplexity_eq_gamesChan :
    ∀ {n : ℕ} (s : Fin (2 ^ n) → ZMod 2), linearComplexity s = gamesChan s
  | 0, s => by
    rw [gamesChan_zero]
    by_cases h0 : s ⟨0, by norm_num⟩ = 0
    · have hs0 : s = 0 := by
        ext i
        have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by omega)
        rw [hi, h0]; rfl
      rw [ite_eq_left h0, hs0, linearComplexity_zero]
    · have hsne : s ≠ 0 := fun h ↦ h0 (by simp [h])
      have hne0 : linearComplexity s ≠ 0 := mt (linearComplexity_eq_zero_iff s).mp hsne
      have hle1 : linearComplexity s ≤ 1 := by simpa using linearComplexity_le_two_pow s
      rw [ite_eq_right h0]
      omega
  | n + 1, s => by
    rw [gamesChan_succ]
    split_ifs with h
    · rw [linearComplexity_of_leftHalf_eq_rightHalf h, linearComplexity_eq_gamesChan]
    · rw [linearComplexity_of_leftHalf_ne_rightHalf h, linearComplexity_eq_gamesChan]

/-! ### 3. Equivalence with Shortest LFSR Length -/

private lemma coeff_one_add_X_pow_symm (L j : ℕ) (hj : j ≤ L) :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ L).coeff (L - j) =
      ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ L).coeff j := by
  have hcomm : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ L =
      (Polynomial.X + 1) ^ L := by rw [add_comm]
  rw [hcomm, Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_add_one_pow,
    Nat.choose_symm hj]

private lemma lfsr_of_dvd_mul_seqPoly {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) (hs0 : s ≠ 0)
    (f : Polynomial (ZMod 2)) (hf0 : f ≠ 0) (hf_rev : f.reverse = f)
    (hdvd : (1 - Polynomial.X ^ (2 ^ n)) ∣ f * seqPoly s) :
    ∀ m : ℕ, ∑ j ∈ Finset.range (f.natDegree + 1),
      f.coeff j * periodicExtend s (m + j) = 0 := by
  have hNpos : 0 < 2 ^ n := by positivity
  have : NeZero (2 ^ n) := ⟨hNpos.ne'⟩
  set L : ℕ := f.natDegree
  rcases hdvd with ⟨q, hq⟩
  have hmod_sum : ∀ r : ℕ, r < 2 ^ n →
      ∀ M : ℕ, (f * seqPoly s).natDegree < M * 2 ^ n →
      ∑ t ∈ Finset.range M, (f * seqPoly s).coeff (r + t * 2 ^ n) = 0 := by
    intro r hr M hM
    have hq_sum : ∀ a : ℕ,
        ((1 - Polynomial.X ^ (2 ^ n)) * q).coeff a =
          q.coeff a + (if 2 ^ n ≤ a then q.coeff (a - 2 ^ n) else 0) := by
      intro a
      rw [poly_sub_eq_add, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    have hstep :
        ∑ t ∈ Finset.range M, ((1 - Polynomial.X ^ (2 ^ n)) * q).coeff (r + t * 2 ^ n) =
          q.coeff (r + (M - 1) * 2 ^ n) := by
      cases M with
      | zero => simp at hM
      | succ M =>
        clear hM
        induction M with
        | zero =>
          simp [hq_sum, Nat.not_le.mpr hr]
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, hq_sum]
          have hge : 2 ^ n ≤ r + (M + 1) * 2 ^ n := by nlinarith
          have hsub : r + (M + 1) * 2 ^ n - 2 ^ n = r + M * 2 ^ n := by
            rw [add_mul, one_mul]; omega
          rw [ite_eq_left hge, hsub, Nat.add_sub_cancel, Nat.add_sub_cancel]
          have hcancel : q.coeff (r + M * 2 ^ n) + q.coeff (r + M * 2 ^ n) = 0 :=
            CharTwo.add_self_eq_zero _
          rw [add_comm (q.coeff (r + (M + 1) * 2 ^ n)), ← add_assoc, hcancel, zero_add]
    rw [hq, hstep]
    by_cases hq0 : q = 0
    · simp [hq0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg_eq : (f * seqPoly s).natDegree = 2 ^ n + q.natDegree := by
        rw [hq, one_sub_X_pow_two_pow,
          Polynomial.natDegree_mul (one_add_X_pow_ne_zero (2 ^ n)) hq0, natDegree_one_add_X_pow]
      cases M with
      | zero => simp at hM
      | succ M =>
        rw [Nat.add_sub_cancel]
        have : 2 ^ n + q.natDegree < (M + 1) * 2 ^ n := hdeg_eq ▸ hM
        nlinarith
  intro m
  set r : ℕ := (m + L) % 2 ^ n
  have hr : r < 2 ^ n := Nat.mod_lt _ hNpos
  set M : ℕ := (f * seqPoly s).natDegree / 2 ^ n + 2
  have hM : (f * seqPoly s).natDegree < M * 2 ^ n := by
    have hlt := Nat.lt_div_mul_add (a := (f * seqPoly s).natDegree) hNpos
    have h2 : M * 2 ^ n = ((f * seqPoly s).natDegree / 2 ^ n + 1) * 2 ^ n + 2 ^ n := by
      dsimp only [M]; ring
    linarith
  have hzero := hmod_sum r hr M hM
  have hcoeff : ∀ k : ℕ,
      (f * seqPoly s).coeff k =
        ∑ j ∈ Finset.range (L + 1),
          f.coeff (L - j) *
            (if h : k - (L - j) < 2 ^ n ∧ L - j ≤ k then s ⟨k - (L - j), h.1⟩ else 0) := by
    intro k
    rw [Polynomial.coeff_mul]
    have h1 :
        ∑ x ∈ Finset.antidiagonal k, f.coeff x.1 * (seqPoly s).coeff x.2 =
          ∑ i ∈ Finset.range (L + 1),
            if i ≤ k then f.coeff i * (seqPoly s).coeff (k - i) else 0 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ f.coeff i * (seqPoly s).coeff j)]
      by_cases hkL : k ≤ L
      · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkL))]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [ite_eq_left hik]
        · intro i _ hni
          have hik : ¬ (i ≤ k) := fun h ↦ hni (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          rw [ite_eq_right hik]
      · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_not_ge hkL)))]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hik : i ≤ k := hiL.trans (Nat.le_of_not_ge hkL)
          rw [ite_eq_left hik]
        · intro i _ hni
          have hiL : L < i := Nat.lt_of_not_ge fun h ↦
            hni (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hiL, zero_mul]
    rw [h1, ← Finset.sum_range_reflect
      (fun i ↦ if i ≤ k then f.coeff i * (seqPoly s).coeff (k - i) else 0) (L + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : L + 1 - 1 - j = L - j := by omega
    rw [hsub, coeff_seqPoly]
    by_cases h1' : L - j ≤ k
    · by_cases h2' : k - (L - j) < 2 ^ n
      · simp [h1', h2']
      · simp [h1', h2']
    · simp [h1']
  simp_rw [hcoeff] at hzero
  rw [Finset.sum_comm] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hf_symm : f.coeff (L - j) = f.coeff j := by
    have hrev := congr_arg (fun p ↦ p.coeff j) hf_rev
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hjL] at hrev
    exact hrev
  rw [← Finset.mul_sum, hf_symm]
  congr 1
  set p : ℕ := (m + j) % 2 ^ n
  have hp : p < 2 ^ n := Nat.mod_lt _ hNpos
  have hmod_eq : (p + (L - j)) % 2 ^ n = r := by
    dsimp only [p, r]
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hjL]
  set t₀ : ℕ := (p + (L - j)) / 2 ^ n
  have ht₀_eq : r + t₀ * 2 ^ n = p + (L - j) := by
    have := Nat.mod_add_div (p + (L - j)) (2 ^ n)
    rw [hmod_eq, mul_comm] at this
    exact this
  have ht₀_lt : t₀ < M := by
    have hdeg_mul : (f * seqPoly s).natDegree = L + (seqPoly s).natDegree :=
      Polynomial.natDegree_mul hf0 (mt (seqPoly_eq_zero_iff s).mp hs0)
    have h1 : L ≤ (f * seqPoly s).natDegree := by omega
    have hdiv := Nat.lt_div_mul_add (a := (f * seqPoly s).natDegree) hNpos
    have hM' : M * 2 ^ n = ((f * seqPoly s).natDegree / 2 ^ n + 1) * 2 ^ n + 2 ^ n := by
      dsimp only [M]; ring
    have hlt : t₀ * 2 ^ n < M * 2 ^ n := by
      have hLj : L - j ≤ L := Nat.sub_le L j
      linarith
    exact lt_of_mul_lt_mul_right hlt (Nat.zero_le (2 ^ n))
  rw [Finset.sum_eq_single t₀]
  · have hcond : r + t₀ * 2 ^ n - (L - j) < 2 ^ n ∧ L - j ≤ r + t₀ * 2 ^ n := by omega
    rw [dite_eq_left hcond, periodicExtend_apply]
    congr 1
    apply Fin.ext
    dsimp only [p] at ht₀_eq ⊢
    omega
  · intro t _ htt₀
    have hnot : ¬ (r + t * 2 ^ n - (L - j) < 2 ^ n ∧ L - j ≤ r + t * 2 ^ n) := by
      intro ⟨h1, h2⟩
      apply htt₀
      have hlt1 : t * 2 ^ n < (t₀ + 1) * 2 ^ n := by
        have hstep1 : r + t * 2 ^ n < 2 ^ n + (L - j) := by omega
        rw [add_mul, one_mul]
        omega
      have hlt2 : t₀ * 2 ^ n < (t + 1) * 2 ^ n := by
        rw [add_mul, one_mul]
        omega
      have h1' : t < t₀ + 1 := lt_of_mul_lt_mul_right hlt1 (Nat.zero_le (2 ^ n))
      have h2' : t₀ < t + 1 := lt_of_mul_lt_mul_right hlt2 (Nat.zero_le (2 ^ n))
      omega
    rw [dite_eq_right hnot]
  · intro hnot
    exact absurd (Finset.mem_range.mpr ht₀_lt) hnot

/-- The minimal polynomial `minimalPoly s` generates the $2^n$-periodic sequence
`periodicExtend s` as an LFSR. -/
theorem generatesLFSR_minimalPoly {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    GeneratesLFSR (minimalPoly s) (periodicExtend s) := by
  have : NeZero (2 ^ n) := ⟨(by positivity : 0 < 2 ^ n).ne'⟩
  rw [generatesLFSR_iff, minimalPoly_eq_one_add_X_pow]
  refine ⟨monic_one_add_X.pow _, ?_⟩
  by_cases hs0 : s = 0
  · intro m
    simp [hs0, periodicExtend_apply]
  · refine lfsr_of_dvd_mul_seqPoly s hs0 ((1 + Polynomial.X) ^ linearComplexity s)
      (one_add_X_pow_ne_zero _) ?_ ?_
    · ext k
      rw [Polynomial.coeff_reverse]
      by_cases hk : k ≤ linearComplexity s
      · rw [Polynomial.revAt_le (by simpa [natDegree_one_add_X_pow] using hk),
          natDegree_one_add_X_pow, coeff_one_add_X_pow_symm _ _ hk]
      · have hgt :
            ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ linearComplexity s).natDegree < k := by
          rw [natDegree_one_add_X_pow]; omega
        rw [Polynomial.revAt_eq_self_of_lt hgt]
    · rw [one_sub_X_pow_two_pow]
      have hdvd := (linearComplexity_le_iff_dvd (linearComplexity_le_two_pow s) s).mp le_rfl
      have hpow : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ n) =
          (1 + Polynomial.X) ^ linearComplexity s *
            (1 + Polynomial.X) ^ (2 ^ n - linearComplexity s) := by
        rw [← pow_add, Nat.add_sub_of_le (linearComplexity_le_two_pow s)]
      rw [hpow]
      exact mul_dvd_mul_left _ hdvd

/-- Any monic LFSR generating `periodicExtend s` has degree at least `linearComplexity s`. -/
theorem linearComplexity_le_of_generatesLFSR {n : ℕ} {f : Polynomial (ZMod 2)}
    {s : Fin (2 ^ n) → ZMod 2} (hf : GeneratesLFSR f (periodicExtend s)) :
    linearComplexity s ≤ f.natDegree := by
  have hNpos : 0 < 2 ^ n := by positivity
  have : NeZero (2 ^ n) := ⟨hNpos.ne'⟩
  rw [generatesLFSR_iff] at hf
  rcases hf with ⟨hmon, hrec⟩
  set h : Polynomial (ZMod 2) := f.reverse
  set d : ℕ := f.natDegree
  have hdvd : (1 - Polynomial.X ^ (2 ^ n)) ∣ h * seqPoly s := by
    have hmonXN : (Polynomial.X ^ (2 ^ n) - 1 : Polynomial (ZMod 2)).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hNpos.ne'
    have heqXN : (1 - Polynomial.X ^ (2 ^ n) : Polynomial (ZMod 2)) =
        Polynomial.X ^ (2 ^ n) - 1 := by
      rw [poly_sub_eq_add, poly_sub_eq_add, add_comm]
    rw [heqXN, ← Polynomial.modByMonic_eq_zero_iff_dvd hmonXN]
    have hXpow_mod : ∀ k : ℕ,
        (Polynomial.X ^ k : Polynomial (ZMod 2)) %ₘ (Polynomial.X ^ (2 ^ n) - 1) =
          Polynomial.X ^ (k % 2 ^ n) := by
      intro k
      have hdiv : (Polynomial.X ^ (2 ^ n) - 1 : Polynomial (ZMod 2)) ∣
          Polynomial.X ^ k - Polynomial.X ^ (k % 2 ^ n) := by
        have h1 : (Polynomial.X : Polynomial (ZMod 2)) ^ k =
            Polynomial.X ^ (k % 2 ^ n) * (Polynomial.X ^ (2 ^ n)) ^ (k / 2 ^ n) := by
          rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        have hfac : (Polynomial.X ^ k - Polynomial.X ^ (k % 2 ^ n) : Polynomial (ZMod 2)) =
            Polynomial.X ^ (k % 2 ^ n) * ((Polynomial.X ^ (2 ^ n)) ^ (k / 2 ^ n) - 1) := by
          rw [h1]; ring
        have hsub := sub_dvd_pow_sub_pow (Polynomial.X ^ (2 ^ n) : Polynomial (ZMod 2)) 1
          (k / 2 ^ n)
        rw [one_pow] at hsub
        rw [hfac]
        exact hsub.trans (dvd_mul_left _ _)
      have hlt : (Polynomial.X ^ (k % 2 ^ n) : Polynomial (ZMod 2)).degree <
          (Polynomial.X ^ (2 ^ n) - 1 : Polynomial (ZMod 2)).degree := by
        rw [Polynomial.degree_X_pow,
          show (Polynomial.X ^ (2 ^ n) - 1 : Polynomial (ZMod 2)) =
            Polynomial.X ^ (2 ^ n) - Polynomial.C 1 by simp,
          Polynomial.degree_X_pow_sub_C hNpos (1 : ZMod 2)]
        exact WithBot.coe_lt_coe.mpr (Nat.mod_lt k hNpos)
      have hmod_eq := Polynomial.modByMonic_eq_of_dvd_sub hmonXN hdiv
      rwa [(Polynomial.modByMonic_eq_self_iff hmonXN).mpr hlt] at hmod_eq
    have hmod_expand :
        (h * seqPoly s) %ₘ (Polynomial.X ^ (2 ^ n) - 1) =
          ∑ i ∈ Finset.range (d + 1), ∑ j : Fin (2 ^ n),
            Polynomial.C (h.coeff i * s j) * Polynomial.X ^ ((i + j.1) % 2 ^ n) := by
      have hh_eq :
          h = ∑ i ∈ Finset.range (d + 1), Polynomial.C (h.coeff i) * Polynomial.X ^ i := by
        ext k
        rw [Polynomial.finsetSum_coeff]
        by_cases hk : k ≤ d
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbk]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
        · have hgt : h.natDegree < k :=
            lt_of_le_of_lt (Polynomial.reverse_natDegree_le f) (Nat.lt_of_not_ge hk)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          symm
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hbk : k ≠ b := by
            have := Finset.mem_range.mp hb; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hbk]
      conv_lhs => rw [hh_eq]
      rw [seqPoly_eq_sum, Finset.sum_mul, finset_sum_modByMonic]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, finset_sum_modByMonic]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm :
          Polynomial.C (h.coeff i) * Polynomial.X ^ i * (Polynomial.C (s j) * Polynomial.X ^ j.1) =
            Polynomial.C (h.coeff i * s j) * Polynomial.X ^ (i + j.1) := by
        rw [map_mul, pow_add]; ring
      have hCmod : ∀ (c : ZMod 2) (p : Polynomial (ZMod 2)),
          (Polynomial.C c * p) %ₘ (Polynomial.X ^ (2 ^ n) - 1) =
            Polynomial.C c * (p %ₘ (Polynomial.X ^ (2 ^ n) - 1)) := by
        intro c p
        by_cases hc : c = 0
        · simp [hc]
        · rw [(zmod2_ne_zero_iff_eq_one c).mp hc]
          simp
      rw [hterm, hCmod, hXpow_mod]
    rw [hmod_expand]
    ext r
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hr : r < 2 ^ n
    · have hinner : ∀ i ∈ Finset.range (d + 1),
          (∑ j : Fin (2 ^ n), h.coeff i * s j * if r = (i + j.1) % 2 ^ n then 1 else 0) =
            f.coeff (d - i) * periodicExtend s (r + 2 ^ n * (d + 1) - d + (d - i)) := by
        intro i hi
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        set j₀ : Fin (2 ^ n) := ⟨(r + 2 ^ n * (d + 1) - i) % 2 ^ n, Nat.mod_lt _ hNpos⟩
        rw [Finset.sum_eq_single j₀]
        · have hmod : (i + j₀.1) % 2 ^ n = r := by
            dsimp only [j₀]
            rw [Nat.add_mod_mod]
            have hle : i ≤ r + 2 ^ n * (d + 1) := by nlinarith
            rw [Nat.add_sub_of_le hle, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
          rw [ite_eq_left hmod.symm, mul_one, periodicExtend_apply]
          have hrev : h.coeff i = f.coeff (d - i) := by
            rw [Polynomial.coeff_reverse, Polynomial.revAt_le hid]
          rw [hrev]
          congr 1
          congr 1
          apply Fin.ext
          dsimp only [j₀]
          congr 1
          have : d ≤ r + 2 ^ n * (d + 1) := by nlinarith
          omega
        · intro j _ hjj₀
          have hne : r ≠ (i + j.1) % 2 ^ n := by
            intro heq
            apply hjj₀
            apply Fin.ext
            dsimp only [j₀]
            have hle : i ≤ r + 2 ^ n * (d + 1) := by nlinarith
            have h1 : (i + j.1) % 2 ^ n = (i + (r + 2 ^ n * (d + 1) - i)) % 2 ^ n := by
              rw [Nat.add_sub_of_le hle, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, ← heq]
            have h2 : j.1 % 2 ^ n = (r + 2 ^ n * (d + 1) - i) % 2 ^ n :=
              Nat.ModEq.add_left_cancel' i h1
            rwa [Nat.mod_eq_of_lt j.2] at h2
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ j₀) hnot
      rw [Finset.sum_congr rfl hinner]
      have hrefl := Finset.sum_range_reflect
        (fun j ↦ f.coeff j * periodicExtend s (r + 2 ^ n * (d + 1) - d + j)) (d + 1)
      have hcongr :
          (∑ i ∈ Finset.range (d + 1),
              f.coeff (d - i) * periodicExtend s (r + 2 ^ n * (d + 1) - d + (d - i))) =
            ∑ i ∈ Finset.range (d + 1),
              f.coeff (d + 1 - 1 - i) *
                periodicExtend s (r + 2 ^ n * (d + 1) - d + (d + 1 - 1 - i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_sub_cancel]
      rw [hcongr, hrefl]
      exact hrec (r + 2 ^ n * (d + 1) - d)
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : r ≠ (i + j.1) % 2 ^ n := by
        have := Nat.mod_lt (i + j.1) hNpos; omega
      simp [hne]
  have hmin_dvd : minimalPoly s ∣ h := by
    rw [minimalPoly_eq_one_add_X_pow]
    have hL := linearComplexity_le_two_pow s
    rw [one_sub_X_pow_two_pow] at hdvd
    by_cases hs0 : s = 0
    · simp [hs0]
    · have hLpos : 1 ≤ linearComplexity s := by
        have hne := mt (linearComplexity_eq_zero_iff s).mp hs0
        omega
      have ⟨hdvd1, hndvd1⟩ := (linearComplexity_eq_iff_dvd hLpos hL s).mp rfl
      rcases hdvd1 with ⟨u, hu⟩
      have hndvd_u : ¬ ((1 + Polynomial.X : Polynomial (ZMod 2)) ∣ u) := by
        intro hdu
        apply hndvd1
        rcases hdu with ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        rw [hu, pow_succ]; ring
      have hmul : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ n) =
          (1 + Polynomial.X) ^ (2 ^ n - linearComplexity s) *
            (1 + Polynomial.X) ^ linearComplexity s := by
        rw [← pow_add, Nat.sub_add_cancel hL]
      rw [hmul, hu] at hdvd
      have hdvd2 : (1 + Polynomial.X) ^ linearComplexity s ∣ h * u := by
        have hdvd' :
            (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ n - linearComplexity s) *
              (1 + Polynomial.X) ^ linearComplexity s ∣
            (1 + Polynomial.X) ^ (2 ^ n - linearComplexity s) * (h * u) := by
          have hrew : h * ((1 + Polynomial.X) ^ (2 ^ n - linearComplexity s) * u) =
              (1 + Polynomial.X) ^ (2 ^ n - linearComplexity s) * (h * u) := by ring
          rwa [hrew] at hdvd
        exact (mul_dvd_mul_iff_left (one_add_X_pow_ne_zero _)).mp hdvd'
      have hcop : IsCoprime ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ linearComplexity s) u :=
        (prime_one_add_X.irreducible.coprime_iff_not_dvd.mpr hndvd_u).pow_left
      exact hcop.dvd_of_dvd_mul_right hdvd2
  have hh0 : h ≠ 0 := by
    intro hh0
    have hc0 := congr_arg (fun p ↦ p.coeff 0) hh0
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero,
      Polynomial.coeff_natDegree, hmon.leadingCoeff, Polynomial.coeff_zero] at hc0
    exact one_ne_zero hc0
  have hdeg_le := Polynomial.natDegree_le_of_dvd hmin_dvd hh0
  rw [minimalPoly_eq_one_add_X_pow, natDegree_one_add_X_pow] at hdeg_le
  exact hdeg_le.trans (Polynomial.reverse_natDegree_le f)

/-- `linearComplexity s` equals the minimum degree of a monic LFSR generating
`periodicExtend s`. -/
theorem linearComplexity_eq_sInf_generatesLFSR {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s =
      sInf {L : ℕ | ∃ f : Polynomial (ZMod 2), f.natDegree = L ∧
        GeneratesLFSR f (periodicExtend s)} := by
  have hmem : linearComplexity s ∈
      {L : ℕ | ∃ f : Polynomial (ZMod 2), f.natDegree = L ∧
        GeneratesLFSR f (periodicExtend s)} :=
    ⟨minimalPoly s, (linearComplexity_eq_natDegree_minimalPoly s).symm,
      generatesLFSR_minimalPoly s⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro L ⟨f, rfl, hf⟩
  exact linearComplexity_le_of_generatesLFSR hf

/-! ### 4. Lemmas 2.1, 2.2, and 2.3 (Section 2) -/

/-- Evaluating `seqPoly s` at `1` gives the mod-2 Hamming weight of `s`. -/
theorem eval_one_seqPoly {N : ℕ} (s : Fin N → ZMod 2) :
    (seqPoly s).eval 1 = (hammingNorm s : ZMod 2) := by
  rw [seqPoly_eq_sum, eval_finset_sum_poly]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]
  rw [← card_seqSupport_eq_hammingNorm,
    ← Finset.sum_subset (Finset.subset_univ (seqSupport s))
      (fun i _ hi ↦ by simpa [mem_seqSupport] using hi)]
  have h1 : ∀ i ∈ seqSupport s, s i = 1 := fun i hi ↦
    (zmod2_ne_zero_iff_eq_one (s i)).mp (mem_seqSupport.mp hi)
  rw [Finset.sum_congr rfl h1]
  simp

/-- **Lemma 2.1** (`main.tex:213-215`): A $2^n$-periodic binary sequence $s$ has linear complexity
$2^n$ if and only if its Hamming weight per period is odd. -/
theorem lemma_2_1 {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s = 2 ^ n ↔ Odd (hammingNorm s) := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hle : linearComplexity s ≤ 2 ^ n := linearComplexity_le_two_pow s
  have hlt_iff :
      linearComplexity s < 2 ^ n ↔ (1 + Polynomial.X : Polynomial (ZMod 2)) ∣ seqPoly s := by
    have hc : 2 ^ n - 1 ≤ 2 ^ n := Nat.sub_le _ _
    have hsub : 2 ^ n - (2 ^ n - 1) = 1 := by omega
    rw [show linearComplexity s < 2 ^ n ↔ linearComplexity s ≤ 2 ^ n - 1 by omega,
      linearComplexity_le_iff_dvd hc, hsub, pow_one]
  have hdvd_iff :
      (1 + Polynomial.X : Polynomial (ZMod 2)) ∣ seqPoly s ↔ (seqPoly s).eval 1 = 0 := by
    have hsub : (1 + Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X - Polynomial.C 1 := by
      rw [map_one, poly_sub_eq_add, add_comm]
    rw [hsub, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  have heq_iff : linearComplexity s = 2 ^ n ↔ ¬ (linearComplexity s < 2 ^ n) := by omega
  rw [heq_iff, hlt_iff, hdvd_iff, eval_one_seqPoly, ZMod.natCast_eq_zero_iff,
    Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
  omega

/-- Corollary of Lemma 2.1: $L(s) < 2^n \iff W(s)$ is even. -/
theorem linearComplexity_lt_two_pow_iff_even {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s < 2 ^ n ↔ Even (hammingNorm s) := by
  have hle := linearComplexity_le_two_pow s
  rw [← Nat.not_odd_iff_even, ← lemma_2_1]
  omega

/-- **Lemma 2.2 (distinct complexities)** (`main.tex:225-228`): If $L(s_1) \ne L(s_2)$, then
$L(s_1 + s_2) = \max(L(s_1), L(s_2))$. -/
theorem lemma_2_2_ne {n : ℕ} {s₁ s₂ : Fin (2 ^ n) → ZMod 2}
    (hne : linearComplexity s₁ ≠ linearComplexity s₂) :
    linearComplexity (s₁ + s₂) = max (linearComplexity s₁) (linearComplexity s₂) := by
  wlog hlt : linearComplexity s₁ < linearComplexity s₂ generalizing s₁ s₂
  · have hlt' : linearComplexity s₂ < linearComplexity s₁ := by omega
    rw [add_comm, max_comm]
    exact this hne.symm hlt'
  rw [max_eq_right hlt.le]
  have h2le : linearComplexity s₂ ≤ 2 ^ n := linearComplexity_le_two_pow s₂
  have h2pos : 1 ≤ linearComplexity s₂ := by omega
  have h1le : linearComplexity s₁ ≤ linearComplexity s₂ - 1 := by omega
  have hsub_le : linearComplexity s₂ - 1 ≤ 2 ^ n := by omega
  have hdvd1 : (1 + Polynomial.X) ^ (2 ^ n - linearComplexity s₂ + 1) ∣ seqPoly s₁ := by
    have h := (linearComplexity_le_iff_dvd hsub_le s₁).mp h1le
    rwa [show 2 ^ n - (linearComplexity s₂ - 1) = 2 ^ n - linearComplexity s₂ + 1 by omega] at h
  have hdvd1' : (1 + Polynomial.X) ^ (2 ^ n - linearComplexity s₂) ∣ seqPoly s₁ :=
    (pow_dvd_pow _ (Nat.le_succ _)).trans hdvd1
  have ⟨hdvd2, hndvd2⟩ := (linearComplexity_eq_iff_dvd h2pos h2le s₂).mp rfl
  rw [linearComplexity_eq_iff_dvd h2pos h2le, seqPoly_add]
  exact ⟨dvd_add hdvd1' hdvd2, by rwa [dvd_add_right hdvd1]⟩

/-- **Lemma 2.2 (equal nonzero complexities)** (`main.tex:225-228`, clarified with $0 < L(s_1)$):
If $L(s_1) = L(s_2) > 0$, then $L(s_1 + s_2) < L(s_1)$. -/
theorem lemma_2_2_eq {n : ℕ} {s₁ s₂ : Fin (2 ^ n) → ZMod 2}
    (heq : linearComplexity s₁ = linearComplexity s₂) (hpos : 0 < linearComplexity s₁) :
    linearComplexity (s₁ + s₂) < linearComplexity s₁ := by
  set L : ℕ := linearComplexity s₁
  have hLle : L ≤ 2 ^ n := linearComplexity_le_two_pow s₁
  have ⟨hdvd1, hndvd1⟩ := (linearComplexity_eq_iff_dvd hpos hLle s₁).mp rfl
  have ⟨hdvd2, hndvd2⟩ := (linearComplexity_eq_iff_dvd hpos hLle s₂).mp heq.symm
  rcases hdvd1 with ⟨q₁, hq₁⟩
  rcases hdvd2 with ⟨q₂, hq₂⟩
  have hq1_eval : q₁.eval 1 = 1 := by
    have hne : q₁.eval 1 ≠ 0 := by
      intro h0
      apply hndvd1
      have hroot : (1 + Polynomial.X : Polynomial (ZMod 2)) ∣ q₁ := by
        rw [show (1 + Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X - Polynomial.C 1 by
          rw [map_one, poly_sub_eq_add, add_comm], Polynomial.dvd_iff_isRoot]
        exact h0
      rcases hroot with ⟨w, rfl⟩
      exact ⟨w, by rw [hq₁, pow_succ]; ring⟩
    exact (zmod2_ne_zero_iff_eq_one _).mp hne
  have hq2_eval : q₂.eval 1 = 1 := by
    have hne : q₂.eval 1 ≠ 0 := by
      intro h0
      apply hndvd2
      have hroot : (1 + Polynomial.X : Polynomial (ZMod 2)) ∣ q₂ := by
        rw [show (1 + Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X - Polynomial.C 1 by
          rw [map_one, poly_sub_eq_add, add_comm], Polynomial.dvd_iff_isRoot]
        exact h0
      rcases hroot with ⟨w, rfl⟩
      exact ⟨w, by rw [hq₂, pow_succ]; ring⟩
    exact (zmod2_ne_zero_iff_eq_one _).mp hne
  have hsum_eval : (q₁ + q₂).eval 1 = 0 := by
    rw [Polynomial.eval_add, hq1_eval, hq2_eval]
    exact CharTwo.add_self_eq_zero 1
  have hsum_dvd : (1 + Polynomial.X : Polynomial (ZMod 2)) ∣ (q₁ + q₂) := by
    rw [show (1 + Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X - Polynomial.C 1 by
      rw [map_one, poly_sub_eq_add, add_comm], Polynomial.dvd_iff_isRoot]
    exact hsum_eval
  rcases hsum_dvd with ⟨w, hw⟩
  have hfinal : (1 + Polynomial.X) ^ (2 ^ n - (L - 1)) ∣ seqPoly (s₁ + s₂) := by
    rw [show 2 ^ n - (L - 1) = 2 ^ n - L + 1 by omega, seqPoly_add, hq₁, hq₂, ← mul_add, hw,
      pow_succ]
    exact ⟨w, by ring⟩
  have hle_sub := (linearComplexity_le_iff_dvd (by omega) (s₁ + s₂)).mpr hfinal
  omega

/-- Counterexample showing that the literal strict inequality in Lemma 2.2 (`main.tex:225-228`)
fails when $s_1 = s_2 = 0$ ($L(s_1) = L(s_2) = 0$). -/
theorem lemma_2_2_zero_counterexample (n : ℕ) :
    ∃ s₁ s₂ : Fin (2 ^ n) → ZMod 2,
      linearComplexity s₁ = linearComplexity s₂ ∧
        ¬ (linearComplexity (s₁ + s₂) < linearComplexity s₁) :=
  ⟨0, 0, rfl, by simp⟩

/-- Ultrametric inequality for all binary sequences: $L(s_1 + s_2) \le \max(L(s_1), L(s_2))$. -/
theorem linearComplexity_add_le_max {n : ℕ} (s₁ s₂ : Fin (2 ^ n) → ZMod 2) :
    linearComplexity (s₁ + s₂) ≤ max (linearComplexity s₁) (linearComplexity s₂) := by
  by_cases h : linearComplexity s₁ = linearComplexity s₂
  · by_cases h0 : linearComplexity s₁ = 0
    · have hs1 : s₁ = 0 := (linearComplexity_eq_zero_iff s₁).mp h0
      have hs2 : s₂ = 0 := (linearComplexity_eq_zero_iff s₂).mp (h.symm.trans h0)
      simp [hs1, hs2]
    · have hlt := lemma_2_2_eq h (Nat.pos_of_ne_zero h0)
      rw [h, max_self]
      omega
  · rw [lemma_2_2_ne h]

/-- **Lemma 2.3** (`main.tex:240-243`): For $0 \le i < j < 2^n$ with $j - i = 2^r(1 + 2a)$,
the weight-2 sequence $E_i + E_j$ has linear complexity $2^n - 2^r$. -/
theorem lemma_2_3 {n r a : ℕ} {i j : Fin (2 ^ n)} (hij : i.1 < j.1)
    (hdiff : j.1 - i.1 = 2 ^ r * (1 + 2 * a)) :
    linearComplexity (unitSeq i + unitSeq j) = 2 ^ n - 2 ^ r := by
  have hr_lt : 2 ^ r < 2 ^ n := by
    have h1 : 2 ^ r ≤ 2 ^ r * (1 + 2 * a) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : j.1 - i.1 < 2 ^ n := by omega
    omega
  have hc1 : 1 ≤ 2 ^ n - 2 ^ r := by omega
  have hc2 : 2 ^ n - 2 ^ r ≤ 2 ^ n := Nat.sub_le _ _
  have hsub : 2 ^ n - (2 ^ n - 2 ^ r) = 2 ^ r := by omega
  rw [linearComplexity_eq_iff_dvd hc1 hc2, hsub, seqPoly_add, seqPoly_unitSeq, seqPoly_unitSeq]
  have hfactor :
      (Polynomial.X ^ i.1 + Polynomial.X ^ j.1 : Polynomial (ZMod 2)) =
        Polynomial.X ^ i.1 *
          ((1 + Polynomial.X) ^ (2 ^ r) *
            (∑ t ∈ Finset.range (1 + 2 * a), Polynomial.X ^ t) ^ (2 ^ r)) := by
    have hj : j.1 = i.1 + (j.1 - i.1) := by omega
    conv_lhs => rw [hj, pow_add]
    rw [← mul_one_add, hdiff, mul_comm (2 ^ r) (1 + 2 * a), pow_mul,
      ← poly_one_add_pow_two_pow, ← mul_pow]
    congr 2
    have hgeom := geom_sum_mul (Polynomial.X : Polynomial (ZMod 2)) (1 + 2 * a)
    rw [poly_sub_eq_add, poly_sub_eq_add, add_comm (Polynomial.X : Polynomial (ZMod 2)) 1,
      add_comm (Polynomial.X ^ (1 + 2 * a)) 1, mul_comm] at hgeom
    exact hgeom.symm
  rw [hfactor]
  set q : Polynomial (ZMod 2) := ∑ t ∈ Finset.range (1 + 2 * a), Polynomial.X ^ t
  refine ⟨⟨Polynomial.X ^ i.1 * q ^ (2 ^ r), by ring⟩, ?_⟩
  intro hdvd
  have h1 : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ r) * (1 + Polynomial.X) ∣
      (1 + Polynomial.X) ^ (2 ^ r) * (Polynomial.X ^ i.1 * q ^ (2 ^ r)) := by
    simpa [pow_succ, mul_left_comm, mul_comm] using hdvd
  have h2 : (1 + Polynomial.X : Polynomial (ZMod 2)) ∣ Polynomial.X ^ i.1 * q ^ (2 ^ r) :=
    (mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ r))).mp h1
  have heval : (Polynomial.X ^ i.1 * q ^ (2 ^ r) : Polynomial (ZMod 2)).eval 1 = 0 := by
    rcases h2 with ⟨w, hw⟩
    rw [hw, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      CharTwo.add_self_eq_zero, zero_mul]
  have hq_eval : q.eval 1 = 1 := by
    dsimp only [q]
    rw [eval_finset_sum_poly]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat]
    have h2z : (2 : ZMod 2) = 0 := rfl
    simp [h2z]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
    Polynomial.eval_pow, hq_eval, one_pow] at heval
  exact one_ne_zero heval

/-! ### 5. Lemmas 3.1 and 3.2 (Section 3) -/

/-- Exact Hamming weight relation for `phiMap`:
$W(\varphi_{n+1}(s)) + 2 |\mathrm{supp}(\mathrm{Left}) \cap \mathrm{supp}(\mathrm{Right})| =
W(s)$. -/
theorem hammingNorm_phiMap_add_two_mul {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    hammingNorm (phiMap s) + 2 * (seqSupport (leftHalf s) ∩ seqSupport (rightHalf s)).card =
      hammingNorm s := by
  rw [hammingNorm_eq_leftHalf_add_rightHalf, ← card_seqSupport_eq_hammingNorm,
    ← card_seqSupport_eq_hammingNorm, ← card_seqSupport_eq_hammingNorm]
  have hsymm :
      seqSupport (phiMap s) = symmDiff (seqSupport (leftHalf s)) (seqSupport (rightHalf s)) := by
    ext i
    simp only [mem_seqSupport, phiMap_apply, Finset.mem_symmDiff]
    have hbit : ∀ a b : ZMod 2, a + b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = 0) := by
      intro a b
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · have ha1 := (zmod2_ne_zero_iff_eq_one a).mp ha
        have hb1 := (zmod2_ne_zero_iff_eq_one b).mp hb
        simp [ha1, hb1, CharTwo.add_self_eq_zero]
    simpa only [not_not] using hbit (leftHalf s i) (rightHalf s i)
  rw [hsymm]
  have hunion :
      (symmDiff (seqSupport (leftHalf s)) (seqSupport (rightHalf s))).card +
        (seqSupport (leftHalf s) ∩ seqSupport (rightHalf s)).card =
      (seqSupport (leftHalf s) ∪ seqSupport (rightHalf s)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
      tauto
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_symmDiff, Finset.mem_inter] at hi1 hi2
      tauto
  have hinc := Finset.card_union_add_card_inter (seqSupport (leftHalf s)) (seqSupport (rightHalf s))
  omega

/-- **Lemma 3.1 (1)** (`main.tex:290`): $W(\varphi_{n+1}(s)) \le W(s)$. -/
theorem lemma_3_1_weight_le {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    hammingNorm (phiMap s) ≤ hammingNorm s := by
  have h := hammingNorm_phiMap_add_two_mul s
  omega

/-- **Lemma 3.1 (2)** (`main.tex:292-293`): $W(\varphi_{n+1}(s))$ and $W(s)$ have the same parity
(holds for all $n \ge 0$, hence in particular for length $2^m$ with $m \ge 2$). -/
theorem lemma_3_1_weight_parity {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    (Odd (hammingNorm (phiMap s)) ↔ Odd (hammingNorm s)) ∧
      (Even (hammingNorm (phiMap s)) ↔ Even (hammingNorm s)) := by
  have h := hammingNorm_phiMap_add_two_mul s
  constructor <;> simp only [Nat.odd_iff, Nat.even_iff] <;> omega

/-- **Lemma 3.1 (3)** (`main.tex:295-297`): The preimage $\varphi_{n+1}^{-1}(t)$ of any
$t \in \mathbb{F}_2^{2^n}$ has cardinality $2^{2^n}$. -/
theorem lemma_3_1_preimage_card {n : ℕ} (t : Fin (2 ^ n) → ZMod 2) :
    (Finset.univ.filter fun v : Fin (2 ^ (n + 1)) → ZMod 2 ↦ phiMap v = t).card =
      2 ^ (2 ^ n) := by
  have hbij :
      (Finset.univ.filter fun v : Fin (2 ^ (n + 1)) → ZMod 2 ↦ phiMap v = t).card =
        (Finset.univ : Finset (Fin (2 ^ n) → ZMod 2)).card := by
    refine Finset.card_bij (fun v _ ↦ rightHalf v) ?_ ?_ ?_
    · intro v _
      exact Finset.mem_univ _
    · intro v₁ hv₁ v₂ hv₂ heq
      have hp1 : phiMap v₁ = t := (Finset.mem_filter.mp hv₁).2
      have hp2 : phiMap v₂ = t := (Finset.mem_filter.mp hv₂).2
      have hL : leftHalf v₁ = leftHalf v₂ := by
        have h1 : leftHalf v₁ = t + rightHalf v₁ := by
          rw [← hp1, phiMap_eq_add, add_assoc, add_self_zmod2, add_zero]
        have h2 : leftHalf v₂ = t + rightHalf v₂ := by
          rw [← hp2, phiMap_eq_add, add_assoc, add_self_zmod2, add_zero]
        rw [h1, h2, heq]
      rw [← joinHalves_leftHalf_rightHalf v₁, ← joinHalves_leftHalf_rightHalf v₂, hL, heq]
    · intro b _
      refine ⟨joinHalves (t + b) b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [phiMap_joinHalves, add_assoc, add_self_zmod2, add_zero]
      · exact rightHalf_joinHalves (t + b) b
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Lemma 3.2** (Rueppel, `main.tex:302-307`): The number $N(L)$ of $2^n$-periodic binary
sequences with linear complexity $L$ ($0 \le L \le 2^n$) is $1$ if $L = 0$, and $2^{L-1}$ if
$1 \le L \le 2^n$. -/
theorem lemma_3_2 :
    ∀ (n L : ℕ), L ≤ 2 ^ n →
      countLinearComplexity n L = if L = 0 then 1 else 2 ^ (L - 1)
  | 0, L, hL => by
    rw [countLinearComplexity_eq]
    have hL' : L = 0 ∨ L = 1 := by simp at hL; omega
    rcases hL' with rfl | rfl
    · simp only [ite_true]
      have hfilt :
          (Finset.univ.filter fun s : Fin (2 ^ 0) → ZMod 2 ↦ linearComplexity s = 0) = {0} := by
        ext s
        simp [linearComplexity_eq_zero_iff]
      rw [hfilt, Finset.card_singleton]
    · simp only [Nat.one_ne_zero, ite_false, Nat.sub_self, pow_zero]
      have hfilt :
          (Finset.univ.filter fun s : Fin (2 ^ 0) → ZMod 2 ↦ linearComplexity s = 1) =
            {fun _ ↦ 1} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h1
          have hne : s ≠ 0 := fun h ↦ by simp [h] at h1
          ext i
          have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by omega)
          rw [hi]
          by_contra h0
          apply hne
          ext j
          have hj : j = ⟨0, by norm_num⟩ := Fin.ext (by omega)
          rw [hj]
          exact not_not.mp ((zmod2_ne_zero_iff_eq_one (s ⟨0, by norm_num⟩)).not.mpr h0)
        · rintro rfl
          have hne : (fun _ : Fin (2 ^ 0) ↦ (1 : ZMod 2)) ≠ 0 := by
            intro h
            have := congr_fun h ⟨0, by norm_num⟩
            exact one_ne_zero this
          have hne0 : linearComplexity (fun _ : Fin (2 ^ 0) ↦ (1 : ZMod 2)) ≠ 0 :=
            mt (linearComplexity_eq_zero_iff _).mp hne
          have hle1 : linearComplexity (fun _ : Fin (2 ^ 0) ↦ (1 : ZMod 2)) ≤ 1 := by
            simpa using linearComplexity_le_two_pow (fun _ : Fin (2 ^ 0) ↦ (1 : ZMod 2))
          omega
      rw [hfilt, Finset.card_singleton]
  | n + 1, L, hL => by
    by_cases hle : L ≤ 2 ^ n
    · have heq_card : countLinearComplexity (n + 1) L = countLinearComplexity n L := by
        rw [countLinearComplexity_eq, countLinearComplexity_eq]
        refine Finset.card_bij (fun s _ ↦ leftHalf s) ?_ ?_ ?_
        · intro s hs
          have hLs : linearComplexity s = L := (Finset.mem_filter.mp hs).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases heq : leftHalf s = rightHalf s
          · rw [← linearComplexity_of_leftHalf_eq_rightHalf heq, hLs]
          · exfalso
            have hne := linearComplexity_of_leftHalf_ne_rightHalf heq
            have hphi_ne : phiMap s ≠ 0 := by
              intro h0; apply heq
              have := congr_arg (fun v ↦ v + rightHalf s) h0
              simpa [phiMap_eq_add, add_assoc] using this
            have hpos : 0 < linearComplexity (phiMap s) :=
              Nat.pos_of_ne_zero (mt (linearComplexity_eq_zero_iff _).mp hphi_ne)
            omega
        · intro s₁ hs₁ s₂ hs₂ hleft
          have hL1 : linearComplexity s₁ = L := (Finset.mem_filter.mp hs₁).2
          have hL2 : linearComplexity s₂ = L := (Finset.mem_filter.mp hs₂).2
          have heq1 : leftHalf s₁ = rightHalf s₁ := by
            by_contra hne
            have h1 := linearComplexity_of_leftHalf_ne_rightHalf hne
            have hphi_ne : phiMap s₁ ≠ 0 := by
              intro h0; apply hne
              have := congr_arg (fun v ↦ v + rightHalf s₁) h0
              simpa [phiMap_eq_add, add_assoc] using this
            have hpos : 0 < linearComplexity (phiMap s₁) :=
              Nat.pos_of_ne_zero (mt (linearComplexity_eq_zero_iff _).mp hphi_ne)
            omega
          have heq2 : leftHalf s₂ = rightHalf s₂ := by
            by_contra hne
            have h2 := linearComplexity_of_leftHalf_ne_rightHalf hne
            have hphi_ne : phiMap s₂ ≠ 0 := by
              intro h0; apply hne
              have := congr_arg (fun v ↦ v + rightHalf s₂) h0
              simpa [phiMap_eq_add, add_assoc] using this
            have hpos : 0 < linearComplexity (phiMap s₂) :=
              Nat.pos_of_ne_zero (mt (linearComplexity_eq_zero_iff _).mp hphi_ne)
            omega
          rw [← joinHalves_leftHalf_rightHalf s₁, ← joinHalves_leftHalf_rightHalf s₂,
            ← heq1, ← heq2, hleft]
        · intro a ha
          have hLa : linearComplexity a = L := (Finset.mem_filter.mp ha).2
          refine ⟨joinHalves a a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            leftHalf_joinHalves a a⟩
          rw [linearComplexity_of_leftHalf_eq_rightHalf (by simp), leftHalf_joinHalves, hLa]
      rw [heq_card]
      exact lemma_3_2 n L hle
    · have hgt : 2 ^ n < L := Nat.lt_of_not_ge hle
      have hLne : L ≠ 0 := by omega
      simp only [hLne, ite_false]
      have hsub_le : L - 2 ^ n ≤ 2 ^ n := by rw [pow_succ'] at hL; omega
      have hsub_ne : L - 2 ^ n ≠ 0 := by omega
      have hfilt_eq :
          (Finset.univ.filter fun s : Fin (2 ^ (n + 1)) → ZMod 2 ↦ linearComplexity s = L) =
            (Finset.univ.filter fun t : Fin (2 ^ n) → ZMod 2 ↦
              linearComplexity t = L - 2 ^ n).biUnion
              fun t ↦ Finset.univ.filter fun s : Fin (2 ^ (n + 1)) → ZMod 2 ↦
                phiMap s = t := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hLs
          have hne : leftHalf s ≠ rightHalf s := by
            intro heq
            have := linearComplexity_of_leftHalf_eq_rightHalf heq
            have := linearComplexity_le_two_pow (leftHalf s)
            omega
          have hstep := linearComplexity_of_leftHalf_ne_rightHalf hne
          exact ⟨phiMap s, by omega, rfl⟩
        · rintro ⟨t, hLt, rfl⟩
          have hphi_ne : phiMap s ≠ 0 := by
            intro h0
            rw [h0, linearComplexity_zero] at hLt
            exact hsub_ne hLt.symm
          have hne : leftHalf s ≠ rightHalf s := by
            intro heq
            apply hphi_ne
            rw [phiMap_eq_add, heq, add_self_zmod2]
          rw [linearComplexity_of_leftHalf_ne_rightHalf hne, hLt]
          omega
      rw [countLinearComplexity_eq, hfilt_eq, Finset.card_biUnion]
      · simp_rw [lemma_3_1_preimage_card]
        rw [Finset.sum_const, smul_eq_mul, ← countLinearComplexity_eq,
          lemma_3_2 n (L - 2 ^ n) hsub_le]
        simp only [hsub_ne, ite_false, ← pow_add]
        congr 1
        omega
      · intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        have h1 : phiMap s = t₁ := (Finset.mem_filter.mp hs1).2
        have h2 : phiMap s = t₂ := (Finset.mem_filter.mp hs2).2
        exact hne (h1.symm.trans h2)

/-! ### 6. Parity Invariance of $k$-Error Linear Complexity -/

private lemma odd_of_natCast_zmod2_eq_one {m : ℕ} (h : (m : ZMod 2) = 1) : Odd m := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, h]
  exact one_ne_zero

/-- For a sequence with $L(s) < 2^n$ (even Hamming weight), changing an odd number of bits always
produces linear complexity $2^n$; hence for even $k$, $L_{k+1}(s) = L_k(s)$
(`main.tex:141-143`, `251-262`, `652-656`). -/
theorem kErrorLinearComplexity_succ_of_lt {n k : ℕ} {s : Fin (2 ^ n) → ZMod 2}
    (hs : linearComplexity s < 2 ^ n) (hk : Even k) :
    kErrorLinearComplexity (k + 1) s = kErrorLinearComplexity k s := by
  have heven_s : Even (hammingNorm s) := (linearComplexity_lt_two_pow_iff_even s).mp hs
  apply le_antisymm
  · rw [kErrorLinearComplexity_le_iff]
    obtain ⟨e, he, hle⟩ :=
      kErrorLinearComplexity_le_iff.mp (le_refl (kErrorLinearComplexity k s))
    exact ⟨e, he.trans (Nat.le_succ k), hle⟩
  · rw [le_kErrorLinearComplexity_iff]
    intro e he
    by_cases hle : hammingNorm e ≤ k
    · exact le_kErrorLinearComplexity_iff.mp le_rfl e hle
    · have heq : hammingNorm e = k + 1 := by omega
      have hodd_e : Odd (hammingNorm e) := by
        rw [heq]
        exact hk.add_one
      have hparity :
          (hammingNorm (s + e) : ZMod 2) =
            (hammingNorm s : ZMod 2) + (hammingNorm e : ZMod 2) := by
        rw [← eval_one_seqPoly, ← eval_one_seqPoly, ← eval_one_seqPoly, seqPoly_add,
          Polynomial.eval_add]
      have hs0 : (hammingNorm s : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp heven_s
      have he1 : (hammingNorm e : ZMod 2) = 1 := by
        have hne : (hammingNorm e : ZMod 2) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]
          exact hodd_e
        exact (zmod2_ne_zero_iff_eq_one _).mp hne
      rw [hs0, he1, zero_add] at hparity
      have hLse : linearComplexity (s + e) = 2 ^ n :=
        (lemma_2_1 (s + e)).mpr (odd_of_natCast_zmod2_eq_one hparity)
      rw [hLse]
      exact (kErrorLinearComplexity_le_linearComplexity s).trans (linearComplexity_le_two_pow s)

/-- For a sequence with $L(s) = 2^n$ (odd Hamming weight), changing an even number of bits leaves
the linear complexity at $2^n$; hence for odd $k$, $L_{k+1}(s) = L_k(s)$ (`main.tex:139-141`). -/
theorem kErrorLinearComplexity_succ_of_eq {n k : ℕ} {s : Fin (2 ^ n) → ZMod 2}
    (hs : linearComplexity s = 2 ^ n) (hk : Odd k) :
    kErrorLinearComplexity (k + 1) s = kErrorLinearComplexity k s := by
  have hodd_s : Odd (hammingNorm s) := (lemma_2_1 s).mp hs
  apply le_antisymm
  · rw [kErrorLinearComplexity_le_iff]
    obtain ⟨e, he, hle⟩ :=
      kErrorLinearComplexity_le_iff.mp (le_refl (kErrorLinearComplexity k s))
    exact ⟨e, he.trans (Nat.le_succ k), hle⟩
  · rw [le_kErrorLinearComplexity_iff]
    intro e he
    by_cases hle : hammingNorm e ≤ k
    · exact le_kErrorLinearComplexity_iff.mp le_rfl e hle
    · have heq : hammingNorm e = k + 1 := by omega
      have heven_e : Even (hammingNorm e) := by
        rw [heq]
        exact hk.add_odd odd_one
      have hparity :
          (hammingNorm (s + e) : ZMod 2) =
            (hammingNorm s : ZMod 2) + (hammingNorm e : ZMod 2) := by
        rw [← eval_one_seqPoly, ← eval_one_seqPoly, ← eval_one_seqPoly, seqPoly_add,
          Polynomial.eval_add]
      have hs1 : (hammingNorm s : ZMod 2) = 1 := by
        have hne : (hammingNorm s : ZMod 2) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]
          exact hodd_s
        exact (zmod2_ne_zero_iff_eq_one _).mp hne
      have he0 : (hammingNorm e : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp heven_e
      rw [hs1, he0, add_zero] at hparity
      have hLse : linearComplexity (s + e) = 2 ^ n :=
        (lemma_2_1 (s + e)).mpr (odd_of_natCast_zmod2_eq_one hparity)
      rw [hLse]
      exact (kErrorLinearComplexity_le_linearComplexity s).trans (linearComplexity_le_two_pow s)

/-- For even $k$, the counting function on sequences with $L(s) < 2^n$ is identical for $k$ and
$k + 1$ errors. -/
theorem countKErrorLinearComplexityLt_succ_of_even (n k L : ℕ) (hk : Even k) :
    countKErrorLinearComplexityLt n (k + 1) L = countKErrorLinearComplexityLt n k L := by
  rw [countKErrorLinearComplexityLt_eq, countKErrorLinearComplexityLt_eq]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hs ↦ by rw [kErrorLinearComplexity_succ_of_lt hs hk]

/-- For odd $k$, the counting function on sequences with $L(s) = 2^n$ is identical for $k$ and
$k + 1$ errors. -/
theorem countKErrorLinearComplexityEq_succ_of_odd (n k L : ℕ) (hk : Odd k) :
    countKErrorLinearComplexityEq n (k + 1) L = countKErrorLinearComplexityEq n k L := by
  rw [countKErrorLinearComplexityEq_eq, countKErrorLinearComplexityEq_eq]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hs ↦ by rw [kErrorLinearComplexity_succ_of_eq hs hk]

/-- Decomposition of the total $k$-error linear complexity counting function into the two
disjoint regimes $L(s) < 2^n$ and $L(s) = 2^n$. -/
theorem countKErrorLinearComplexity_eq_lt_add_eq (n k L : ℕ) :
    countKErrorLinearComplexity n k L =
      countKErrorLinearComplexityLt n k L + countKErrorLinearComplexityEq n k L := by
  rw [countKErrorLinearComplexity_eq, countKErrorLinearComplexityLt_eq,
    countKErrorLinearComplexityEq_eq, ← Finset.card_union_of_disjoint]
  · congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hle := linearComplexity_le_two_pow s
    constructor
    · intro h
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨heq, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    have h1 := (Finset.mem_filter.mp hs1).2.1
    have h2 := (Finset.mem_filter.mp hs2).2.1
    omega

end Papers.arxiv_1112_6047
