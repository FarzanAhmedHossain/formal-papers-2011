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

public import Papers.arxiv_1112_6047.QuotientFramework

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic $(1 + X)$-Adic Divisibility Maps, Games–Chan Reduction, and Fiber Splitting

This module develops the dyadic $(1 + X)$-adic structure on $\mathbb{F}_2^{2^n}$ used throughout
`TwoAndThreeError` and `FourError` for `arXiv:1112.6047`:

1. **Dyadic linear maps**: `dyadicPhi` ($\Phi_{n, t}$), `dyadicTau` ($\tau_{n, t}$), and
   `dyadicSigma` ($\sigma_{n, t}$), their additive homomorphism wrappers, and unit-vector
   evaluations.
2. **Master dyadic Taylor expansion** (`seqPoly_dyadic_expansion`):
   $v(X) = \Phi_{n,t}(v)(X) + (1 + X)^{2^t} \tau_{n,t}(v)(X) + (1 + X)^{2^{t+1}} R(X)$,
   yielding exact characterizations of divisibility by $(1 + X)^{2^t}$, $(1 + X)^{2^t + 1}$,
   $(1 + X)^{2^{t_1} + 2^{t_2}}$, and $(1 + X)^{2^{t_1} + 2^{t_2} + 1}$.
3. **Universal Games–Chan reduction**: `countKErrorLinearComplexityLt_reduction` and
   `countKErrorLinearComplexityEq_reduction` relating $L(r, c) = 2^n - 2^r + c$ to level $r$.
4. **Half-length fiber splitting**: `halfFiber`, `countKErrorLinearComplexityLt_fiber_split`,
   and `countKErrorLinearComplexityEq_fiber_split`.
5. **Pair divisibility for non-power-of-two exponents**: `dvd_seqPoly_unitSeq_add_iff_mod_eq`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_1112_6047

/-! ### 1. Dyadic Maps `dyadicPhi`, `dyadicTau`, `dyadicSigma` -/

private lemma dyadic_index_lt {n t : ℕ} (ht : t ≤ n) (r : Fin (2 ^ t)) (q : Fin (2 ^ (n - t))) :
    r.1 + q.1 * 2 ^ t < 2 ^ n := by
  have hpow : 2 ^ t * 2 ^ (n - t) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le ht]
  have h1 : (q.1 + 1) * 2 ^ t ≤ 2 ^ (n - t) * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) q.2
  rw [add_mul, one_mul] at h1
  nlinarith [r.2]

/-- Iterated dyadic folding $\Phi_{n, t} : \mathbb{F}_2^{2^n} \to \mathbb{F}_2^{2^t}$ summing each
mod-$2^t$ residue class ($t \le n$). -/
def dyadicPhi (n t : ℕ) (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) : Fin (2 ^ t) → ZMod 2 :=
  fun r ↦ ∑ q : Fin (2 ^ (n - t)), v ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩

/-- First-order dyadic quotient map $\tau_{n, t} : \mathbb{F}_2^{2^n} \to \mathbb{F}_2^{2^t}$
summing the odd-quotient half $q \equiv 1 \pmod 2$ of each mod-$2^t$ residue class ($t \le n$). -/
def dyadicTau (n t : ℕ) (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) : Fin (2 ^ t) → ZMod 2 :=
  fun r ↦
    ∑ q : Fin (2 ^ (n - t)), (q.1 : ZMod 2) * v ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩

/-- Scalar parity functional $\sigma_{n, t} : \mathbb{F}_2^{2^n} \to \mathbb{F}_2$ counting the
support parity on positions whose $t$-th binary bit is $1$. -/
def dyadicSigma (n t : ℕ) (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) : ZMod 2 :=
  ∑ r : Fin (2 ^ t), dyadicTau n t ht v r

/-- Zero-padding right inverse of `dyadicPhi n t ht`. -/
def padZero (n t : ℕ) (u : Fin (2 ^ t) → ZMod 2) : Fin (2 ^ n) → ZMod 2 :=
  fun i ↦ if h : i.1 < 2 ^ t then u ⟨i.1, h⟩ else 0

@[simp]
theorem dyadicPhi_zero (n t : ℕ) (ht : t ≤ n) : dyadicPhi n t ht 0 = 0 := by
  ext r; simp [dyadicPhi]

@[simp]
theorem dyadicPhi_add (n t : ℕ) (ht : t ≤ n) (u v : Fin (2 ^ n) → ZMod 2) :
    dyadicPhi n t ht (u + v) = dyadicPhi n t ht u + dyadicPhi n t ht v := by
  ext r; simp [dyadicPhi, Finset.sum_add_distrib]

@[simp]
theorem dyadicTau_zero (n t : ℕ) (ht : t ≤ n) : dyadicTau n t ht 0 = 0 := by
  ext r; simp [dyadicTau]

@[simp]
theorem dyadicTau_add (n t : ℕ) (ht : t ≤ n) (u v : Fin (2 ^ n) → ZMod 2) :
    dyadicTau n t ht (u + v) = dyadicTau n t ht u + dyadicTau n t ht v := by
  ext r; simp [dyadicTau, mul_add, Finset.sum_add_distrib]

@[simp]
theorem dyadicSigma_zero (n t : ℕ) (ht : t ≤ n) : dyadicSigma n t ht 0 = 0 := by
  simp [dyadicSigma]

@[simp]
theorem dyadicSigma_add (n t : ℕ) (ht : t ≤ n) (u v : Fin (2 ^ n) → ZMod 2) :
    dyadicSigma n t ht (u + v) = dyadicSigma n t ht u + dyadicSigma n t ht v := by
  simp [dyadicSigma, Finset.sum_add_distrib]

/-- `dyadicPhi` as an additive homomorphism. -/
def dyadicPhiHom (n t : ℕ) (ht : t ≤ n) :
    (Fin (2 ^ n) → ZMod 2) →+ (Fin (2 ^ t) → ZMod 2) where
  toFun := dyadicPhi n t ht
  map_zero' := dyadicPhi_zero n t ht
  map_add' := dyadicPhi_add n t ht

@[simp]
theorem dyadicPhiHom_apply (n t : ℕ) (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) :
    dyadicPhiHom n t ht v = dyadicPhi n t ht v := by
  rfl

/-- `dyadicTau` as an additive homomorphism. -/
def dyadicTauHom (n t : ℕ) (ht : t ≤ n) :
    (Fin (2 ^ n) → ZMod 2) →+ (Fin (2 ^ t) → ZMod 2) where
  toFun := dyadicTau n t ht
  map_zero' := dyadicTau_zero n t ht
  map_add' := dyadicTau_add n t ht

@[simp]
theorem dyadicTauHom_apply (n t : ℕ) (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) :
    dyadicTauHom n t ht v = dyadicTau n t ht v := by
  rfl

/-- `dyadicSigma` as an additive homomorphism. -/
def dyadicSigmaHom (n t : ℕ) (ht : t ≤ n) :
    (Fin (2 ^ n) → ZMod 2) →+ ZMod 2 where
  toFun := dyadicSigma n t ht
  map_zero' := dyadicSigma_zero n t ht
  map_add' := dyadicSigma_add n t ht

@[simp]
theorem dyadicSigmaHom_apply (n t : ℕ) (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) :
    dyadicSigmaHom n t ht v = dyadicSigma n t ht v := by
  rfl

@[simp]
theorem dyadicPhi_unitSeq {n t : ℕ} (ht : t ≤ n) (i : Fin (2 ^ n)) :
    dyadicPhi n t ht (unitSeq i) = unitSeq ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ := by
  ext r
  simp only [dyadicPhi, unitSeq_apply]
  by_cases hr : r = ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩
  · rw [ite_eq_left hr]
    have hq_lt : i.1 / 2 ^ t < 2 ^ (n - t) := by
      have hpow : 2 ^ t * 2 ^ (n - t) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le ht]
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith [i.2]
    set q₀ : Fin (2 ^ (n - t)) := ⟨i.1 / 2 ^ t, hq_lt⟩
    rw [Finset.sum_eq_single q₀]
    · have heq : (⟨r.1 + q₀.1 * 2 ^ t, dyadic_index_lt ht r q₀⟩ : Fin (2 ^ n)) = i := by
        apply Fin.ext
        have hrval : r.1 = i.1 % 2 ^ t := congr_arg Fin.val hr
        dsimp only [q₀]
        rw [hrval, mul_comm, Nat.mod_add_div]
      rw [ite_eq_left heq]
    · intro q _ hqq₀
      have hne : (⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩ : Fin (2 ^ n)) ≠ i := by
        intro heq
        apply hqq₀
        have hv := congr_arg Fin.val heq
        have hrval : r.1 = i.1 % 2 ^ t := congr_arg Fin.val hr
        apply Fin.ext
        dsimp only [q₀] at hv ⊢
        have hdiv := Nat.mod_add_div i.1 (2 ^ t)
        have hpos : 0 < 2 ^ t := by positivity
        have : q.1 * 2 ^ t = (i.1 / 2 ^ t) * 2 ^ t := by linarith
        exact Nat.eq_of_mul_eq_mul_right hpos this
      rw [ite_eq_right hne]
    · intro hnot
      exact absurd (Finset.mem_univ q₀) hnot
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : (⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩ : Fin (2 ^ n)) ≠ i := by
      intro heq
      apply hr
      have hv := congr_arg Fin.val heq
      apply Fin.ext
      dsimp only at hv ⊢
      rw [← hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    rw [ite_eq_right hne]

@[simp]
theorem dyadicTau_unitSeq {n t : ℕ} (ht : t ≤ n) (i : Fin (2 ^ n)) :
    dyadicTau n t ht (unitSeq i) =
      if Odd (i.1 / 2 ^ t) then unitSeq ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ else 0 := by
  ext r
  simp only [dyadicTau]
  have hcast : ((i.1 / 2 ^ t : ℕ) : ZMod 2) = if Odd (i.1 / 2 ^ t) then 1 else 0 := by
    split_ifs with hodd
    · have hne : ((i.1 / 2 ^ t : ℕ) : ZMod 2) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]
        exact hodd
      exact (zmod2_ne_zero_iff_eq_one _).mp hne
    · rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, ← Nat.not_odd_iff_even]
      exact hodd
  by_cases hr : r = ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩
  · have hq_lt : i.1 / 2 ^ t < 2 ^ (n - t) := by
      have hpow : 2 ^ t * 2 ^ (n - t) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le ht]
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith [i.2]
    set q₀ : Fin (2 ^ (n - t)) := ⟨i.1 / 2 ^ t, hq_lt⟩
    rw [Finset.sum_eq_single q₀]
    · have heq : (⟨r.1 + q₀.1 * 2 ^ t, dyadic_index_lt ht r q₀⟩ : Fin (2 ^ n)) = i := by
        apply Fin.ext
        have hrval : r.1 = i.1 % 2 ^ t := congr_arg Fin.val hr
        dsimp only [q₀]
        rw [hrval, mul_comm, Nat.mod_add_div]
      rw [unitSeq_apply, ite_eq_left heq, mul_one]
      dsimp only [q₀]
      rw [hcast]
      split_ifs <;> simp [unitSeq_apply, hr]
    · intro q _ hqq₀
      have hne : (⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩ : Fin (2 ^ n)) ≠ i := by
        intro heq
        apply hqq₀
        have hv := congr_arg Fin.val heq
        have hrval : r.1 = i.1 % 2 ^ t := congr_arg Fin.val hr
        apply Fin.ext
        dsimp only [q₀] at hv ⊢
        have hdiv := Nat.mod_add_div i.1 (2 ^ t)
        have hpos : 0 < 2 ^ t := by positivity
        have : q.1 * 2 ^ t = (i.1 / 2 ^ t) * 2 ^ t := by linarith
        exact Nat.eq_of_mul_eq_mul_right hpos this
      rw [unitSeq_apply, ite_eq_right hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ q₀) hnot
  · have hsum0 :
        ∑ q : Fin (2 ^ (n - t)),
          (q.1 : ZMod 2) * unitSeq i ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩ = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hne : (⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩ : Fin (2 ^ n)) ≠ i := by
        intro heq
        apply hr
        have hv := congr_arg Fin.val heq
        apply Fin.ext
        dsimp only at hv ⊢
        rw [← hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
      rw [unitSeq_apply, ite_eq_right hne, mul_zero]
    rw [hsum0]
    split_ifs <;> simp [unitSeq_apply, hr]

@[simp]
theorem dyadicSigma_unitSeq {n t : ℕ} (ht : t ≤ n) (i : Fin (2 ^ n)) :
    dyadicSigma n t ht (unitSeq i) = if Odd (i.1 / 2 ^ t) then 1 else 0 := by
  simp only [dyadicSigma, dyadicTau_unitSeq]
  split_ifs with hodd
  · rw [Finset.sum_eq_single ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩]
    · simp [unitSeq_apply]
    · intro r _ hr
      simp [unitSeq_apply, hr]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · simp

/-! ### 2. Master Dyadic Expansion and $(1 + X)$-Adic Divisibility Characterizations -/

private lemma one_add_pow_taylor (Y : Polynomial (ZMod 2)) (q : ℕ) :
    ∃ R : Polynomial (ZMod 2), (1 + Y) ^ q = 1 + (q : Polynomial (ZMod 2)) * Y + Y ^ 2 * R := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    rcases ih with ⟨R, hR⟩
    refine ⟨(q : Polynomial (ZMod 2)) + (1 + Y) * R, ?_⟩
    rw [pow_succ, hR, Nat.cast_succ]
    ring

/-- **Master Dyadic Expansion**: for every $t \le n$ and $v \in \mathbb{F}_2^{2^n}$,
$v(X) = \Phi_{n,t}(v)(X) + (1 + X)^{2^t} \tau_{n,t}(v)(X) + (1 + X)^{2^{t+1}} R(X)$
for some polynomial $R(X) \in (\mathrm{ZMod}\,2)[X]$. -/
theorem seqPoly_dyadic_expansion {n t : ℕ} (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) :
    ∃ R : Polynomial (ZMod 2),
      seqPoly v =
        seqPoly (dyadicPhi n t ht v) +
          (1 + Polynomial.X) ^ (2 ^ t) * seqPoly (dyadicTau n t ht v) +
          (1 + Polynomial.X) ^ (2 ^ (t + 1)) * R := by
  set Y : Polynomial (ZMod 2) := (1 + Polynomial.X) ^ (2 ^ t)
  have hY2 : Y ^ 2 = (1 + Polynomial.X) ^ (2 ^ (t + 1)) := by
    dsimp only [Y]; rw [← pow_mul, ← pow_succ]
  have hXpow : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ t) = 1 + Y := by
    dsimp only [Y]
    rw [← one_sub_X_pow_two_pow, CharTwo.sub_eq_add, ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]
  have hreindex :
      seqPoly v =
        ∑ r : Fin (2 ^ t), ∑ q : Fin (2 ^ (n - t)),
          Polynomial.C (v ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩) *
            Polynomial.X ^ (r.1 + q.1 * 2 ^ t) := by
    rw [seqPoly_eq_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij
      (fun (p : Fin (2 ^ t) × Fin (2 ^ (n - t))) _ ↦
        (⟨p.1.1 + p.2.1 * 2 ^ t, dyadic_index_lt ht p.1 p.2⟩ : Fin (2 ^ n)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro p₁ _ p₂ _ heq
      have hv := congr_arg Fin.val heq
      dsimp only at hv
      have hr : p₁.1.1 = p₂.1.1 := by
        have h1 := congr_arg (· % 2 ^ t) hv
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt p₁.1.2, Nat.mod_eq_of_lt p₂.1.2] at h1
      have hq : p₁.2.1 = p₂.2.1 := by
        have hpos : 0 < 2 ^ t := by positivity
        have : p₁.2.1 * 2 ^ t = p₂.2.1 * 2 ^ t := by omega
        exact Nat.eq_of_mul_eq_mul_right hpos this
      exact Prod.ext (Fin.ext hr) (Fin.ext hq)
    · intro i _
      have hq_lt : i.1 / 2 ^ t < 2 ^ (n - t) := by
        have hpow : 2 ^ t * 2 ^ (n - t) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le ht]
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        linarith [i.2]
      refine ⟨(⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩, ⟨i.1 / 2 ^ t, hq_lt⟩),
        Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [mul_comm, Nat.mod_add_div]
  choose Rq hRq using fun q : ℕ ↦ one_add_pow_taylor Y q
  refine ⟨∑ r : Fin (2 ^ t), ∑ q : Fin (2 ^ (n - t)),
      Polynomial.C (v ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩) *
        Polynomial.X ^ r.1 * Rq q.1, ?_⟩
  rw [hreindex, ← hY2]
  have hterm : ∀ (r : Fin (2 ^ t)) (q : Fin (2 ^ (n - t))),
      Polynomial.C (v ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩) *
          Polynomial.X ^ (r.1 + q.1 * 2 ^ t) =
        Polynomial.C (v ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩) * Polynomial.X ^ r.1 +
          Y * (Polynomial.C ((q.1 : ZMod 2) * v ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩) *
            Polynomial.X ^ r.1) +
          Y ^ 2 * (Polynomial.C (v ⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩) *
            Polynomial.X ^ r.1 * Rq q.1) := by
    intro r q
    have hX : (Polynomial.X : Polynomial (ZMod 2)) ^ (q.1 * 2 ^ t) = (1 + Y) ^ q.1 := by
      rw [mul_comm, pow_mul, hXpow]
    rw [pow_add, hX, hRq q.1, map_mul, map_natCast]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  · rw [seqPoly_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [dyadicPhi, map_sum, Finset.sum_mul]
  · congr 1
    rw [seqPoly_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [dyadicTau, map_sum, Finset.sum_mul]

/-- Exact characterization of $(1 + X)^{2^t} \mid v(X)$: $\Phi_{n, t}(v) = 0$. -/
theorem dvd_one_add_X_pow_two_pow_iff {n t : ℕ} (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) :
    (1 + Polynomial.X) ^ (2 ^ t) ∣ seqPoly v ↔ dyadicPhi n t ht v = 0 := by
  obtain ⟨R, hR⟩ := seqPoly_dyadic_expansion ht v
  have hpow : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ t) ∣
      (1 + Polynomial.X) ^ (2 ^ (t + 1)) :=
    pow_dvd_pow _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))
  rw [hR, dvd_add_left (hpow.trans (dvd_mul_right _ _)), dvd_add_left (dvd_mul_right _ _)]
  constructor
  · intro hdvd
    by_contra hne
    have hlt := natDegree_seqPoly_lt hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd (mt (seqPoly_eq_zero_iff _).mp hne)
    rw [natDegree_one_add_X_pow] at hle
    omega
  · intro h0
    simp [h0]

/-- Exact characterization of $(1 + X)^{2^t + k} \mid v(X)$ for $k \le 2^t$:
$\Phi_{n, t}(v) = 0 \land (1 + X)^k \mid \tau_{n, t}(v)(X)$. -/
theorem dvd_one_add_X_pow_two_pow_add_iff {n t k : ℕ} (ht : t ≤ n) (hk : k ≤ 2 ^ t)
    (v : Fin (2 ^ n) → ZMod 2) :
    (1 + Polynomial.X) ^ (2 ^ t + k) ∣ seqPoly v ↔
      dyadicPhi n t ht v = 0 ∧ (1 + Polynomial.X) ^ k ∣ seqPoly (dyadicTau n t ht v) := by
  constructor
  · intro hdvd
    have hphi : dyadicPhi n t ht v = 0 :=
      (dvd_one_add_X_pow_two_pow_iff ht v).mp
        ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans hdvd)
    refine ⟨hphi, ?_⟩
    obtain ⟨R, hR⟩ := seqPoly_dyadic_expansion ht v
    rw [hphi, seqPoly_zero, zero_add] at hR
    have hpow2 : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (t + 1)) =
        (1 + Polynomial.X) ^ (2 ^ t) * (1 + Polynomial.X) ^ (2 ^ t) := by
      rw [← pow_add, pow_succ']
      congr 1; omega
    rw [hR, hpow2, mul_assoc, ← mul_add, pow_add,
      mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ t))] at hdvd
    have hdivR : (1 + Polynomial.X) ^ k ∣ (1 + Polynomial.X) ^ (2 ^ t) * R :=
      (pow_dvd_pow _ hk).trans (dvd_mul_right _ _)
    exact (dvd_add_left hdivR).mp hdvd
  · rintro ⟨hphi, htau⟩
    obtain ⟨R, hR⟩ := seqPoly_dyadic_expansion ht v
    rw [hR, hphi, seqPoly_zero, zero_add]
    have hpow2 : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (t + 1)) =
        (1 + Polynomial.X) ^ (2 ^ t) * (1 + Polynomial.X) ^ (2 ^ t) := by
      rw [← pow_add, pow_succ']
      congr 1; omega
    rw [hpow2, mul_assoc, ← mul_add, pow_add,
      mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ t))]
    exact dvd_add htau ((pow_dvd_pow _ hk).trans (dvd_mul_right _ _))

/-- Exact characterization of $(1 + X)^{2^t + 1} \mid v(X)$:
$\Phi_{n, t}(v) = 0 \land \sigma_{n, t}(v) = 0$. -/
theorem dvd_one_add_X_pow_two_pow_add_one_iff {n t : ℕ} (ht : t ≤ n)
    (v : Fin (2 ^ n) → ZMod 2) :
    (1 + Polynomial.X) ^ (2 ^ t + 1) ∣ seqPoly v ↔
      dyadicPhi n t ht v = 0 ∧ dyadicSigma n t ht v = 0 := by
  rw [dvd_one_add_X_pow_two_pow_add_iff ht Nat.one_le_two_pow v, pow_one]
  refine and_congr_right fun _ ↦ ?_
  have hsub : (1 + Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X - Polynomial.C 1 := by
    rw [map_one, CharTwo.sub_eq_add, add_comm]
  rw [hsub, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, seqPoly_eq_sum]
  have heval :
      (∑ r : Fin (2 ^ t),
          Polynomial.C (dyadicTau n t ht v r) * Polynomial.X ^ (r : ℕ)).eval 1 =
        dyadicSigma n t ht v := by
    rw [show ∀ p : Polynomial (ZMod 2), p.eval 1 = Polynomial.evalRingHom 1 p from fun _ ↦ rfl,
      map_sum]
    simp [dyadicSigma]
  rw [heval]

/-- Exact characterization of $(1 + X)^{2^{t_1} + 2^{t_2}} \mid v(X)$ for $t_2 < t_1 \le n$:
$\Phi_{n, t_1}(v) = 0 \land \Phi_{t_1, t_2}(\tau_{n, t_1}(v)) = 0$. -/
theorem dvd_one_add_X_pow_sum_two_pow_iff {n t₁ t₂ : ℕ}
    (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ n) (v : Fin (2 ^ n) → ZMod 2) :
    (1 + Polynomial.X) ^ (2 ^ t₁ + 2 ^ t₂) ∣ seqPoly v ↔
      dyadicPhi n t₁ ht₁ v = 0 ∧
        dyadicPhi t₁ t₂ ht₂.le (dyadicTau n t₁ ht₁ v) = 0 := by
  have hk : 2 ^ t₂ ≤ 2 ^ t₁ := Nat.pow_le_pow_right (by decide) ht₂.le
  rw [dvd_one_add_X_pow_two_pow_add_iff ht₁ hk v, dvd_one_add_X_pow_two_pow_iff ht₂.le]

/-- Exact characterization of $(1 + X)^{2^{t_1} + 2^{t_2} + 1} \mid v(X)$ for $t_2 < t_1 \le n$:
$\Phi_{n, t_1}(v) = 0$, $\Phi_{t_1, t_2}(\tau_{n, t_1}(v)) = 0$, and
$\sigma_{t_1, t_2}(\tau_{n, t_1}(v)) = 0$. -/
theorem dvd_one_add_X_pow_sum_two_pow_add_one_iff {n t₁ t₂ : ℕ}
    (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ n) (v : Fin (2 ^ n) → ZMod 2) :
    (1 + Polynomial.X) ^ (2 ^ t₁ + 2 ^ t₂ + 1) ∣ seqPoly v ↔
      dyadicPhi n t₁ ht₁ v = 0 ∧
        dyadicPhi t₁ t₂ ht₂.le (dyadicTau n t₁ ht₁ v) = 0 ∧
        dyadicSigma t₁ t₂ ht₂.le (dyadicTau n t₁ ht₁ v) = 0 := by
  have hk : 2 ^ t₂ + 1 ≤ 2 ^ t₁ := by
    have h1 : 2 ^ (t₂ + 1) ≤ 2 ^ t₁ := Nat.pow_le_pow_right (by decide) ht₂
    have h2 : 1 ≤ 2 ^ t₂ := Nat.one_le_two_pow
    rw [pow_succ'] at h1
    omega
  rw [add_assoc, dvd_one_add_X_pow_two_pow_add_iff ht₁ hk v,
    dvd_one_add_X_pow_two_pow_add_one_iff ht₂.le]

/-! ### 3. Weight/Parity Properties of `dyadicPhi` and Universal Games–Chan Reduction -/

theorem dyadicPhi_padZero {n t : ℕ} (ht : t ≤ n) (u : Fin (2 ^ t) → ZMod 2) :
    dyadicPhi n t ht (padZero n t u) = u := by
  ext r
  simp only [dyadicPhi]
  have h0 : (0 : ℕ) < 2 ^ (n - t) := by positivity
  rw [Finset.sum_eq_single ⟨0, h0⟩]
  · simp [padZero, r.2]
  · intro q _ hq
    have hqne : q.1 ≠ 0 := fun h ↦ hq (Fin.ext h)
    have hq1 : 1 ≤ q.1 := Nat.pos_of_ne_zero hqne
    have hmul : 1 * 2 ^ t ≤ q.1 * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) hq1
    have hge : ¬ (r.1 + q.1 * 2 ^ t < 2 ^ t) := by omega
    simp [padZero, hge]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

theorem hammingNorm_padZero {n t : ℕ} (ht : t ≤ n) (u : Fin (2 ^ t) → ZMod 2) :
    hammingNorm (padZero n t u) = hammingNorm u := by
  rw [← card_seqSupport_eq_hammingNorm, ← card_seqSupport_eq_hammingNorm]
  symm
  refine Finset.card_bij
    (fun r _ ↦
      (⟨r.1, lt_of_lt_of_le r.2 (Nat.pow_le_pow_right (by decide) ht)⟩ : Fin (2 ^ n)))
    ?_ ?_ ?_
  · intro r hr
    simp only [mem_seqSupport, padZero, r.2, dite_true]
    exact mem_seqSupport.mp hr
  · intro r₁ _ r₂ _ heq
    exact Fin.ext (by simpa using congr_arg Fin.val heq)
  · intro i hi
    have hne := mem_seqSupport.mp hi
    by_cases hlt : i.1 < 2 ^ t
    · refine ⟨⟨i.1, hlt⟩, mem_seqSupport.mpr ?_, Fin.ext rfl⟩
      simpa [padZero, hlt] using hne
    · exfalso
      simp [padZero, hlt] at hne

/-- `dyadicPhi n t ht` never increases Hamming weight and preserves its parity. -/
theorem dyadicPhi_weight_and_parity {n t : ℕ} (ht : t ≤ n) (v : Fin (2 ^ n) → ZMod 2) :
    hammingNorm (dyadicPhi n t ht v) ≤ hammingNorm v ∧
      (Even (hammingNorm (dyadicPhi n t ht v)) ↔ Even (hammingNorm v)) := by
  have hle : hammingNorm (dyadicPhi n t ht v) ≤ hammingNorm v := by
    rw [← card_seqSupport_eq_hammingNorm, ← card_seqSupport_eq_hammingNorm]
    have hcard_le :
        (seqSupport (dyadicPhi n t ht v)).card ≤
          ((seqSupport v).image fun i : Fin (2 ^ n) ↦
            (⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ t))).card := by
      refine Finset.card_le_card fun r hr ↦ ?_
      have hne : dyadicPhi n t ht v r ≠ 0 := mem_seqSupport.mp hr
      simp only [dyadicPhi] at hne
      obtain ⟨q, _, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine Finset.mem_image.mpr ⟨⟨r.1 + q.1 * 2 ^ t, dyadic_index_lt ht r q⟩,
        mem_seqSupport.mpr hqne, Fin.ext ?_⟩
      dsimp only
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    exact hcard_le.trans Finset.card_image_le
  have hpar : (hammingNorm (dyadicPhi n t ht v) : ZMod 2) = (hammingNorm v : ZMod 2) := by
    rw [← eval_one_seqPoly, ← eval_one_seqPoly]
    obtain ⟨R, hR⟩ := seqPoly_dyadic_expansion ht v
    rw [hR]
    have h1 : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ t)).eval 1 = 0 := by
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        CharTwo.add_self_eq_zero, zero_pow (by positivity)]
    have h2 : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (t + 1))).eval 1 = 0 := by
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        CharTwo.add_self_eq_zero, zero_pow (by positivity)]
    simp [Polynomial.eval_add, Polynomial.eval_mul, h1, h2]
  refine ⟨hle, ?_⟩
  simp only [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, hpar]

theorem image_dyadicPhi_ballEven {n r k : ℕ} (hr : r ≤ n) :
    (ballEven n k).image (dyadicPhi n r hr) = ballEven r k := by
  ext u
  simp only [Finset.mem_image, mem_ballEven]
  constructor
  · rintro ⟨v, ⟨hv_le, hv_ev⟩, rfl⟩
    have ⟨hw, hp⟩ := dyadicPhi_weight_and_parity hr v
    exact ⟨hw.trans hv_le, hp.mpr hv_ev⟩
  · rintro ⟨hu_le, hu_ev⟩
    refine ⟨padZero n r u, ⟨?_, ?_⟩, dyadicPhi_padZero hr u⟩
    · rwa [hammingNorm_padZero hr]
    · rwa [hammingNorm_padZero hr]

theorem image_dyadicPhi_ballOdd {n r k : ℕ} (hr : r ≤ n) :
    (ballOdd n k).image (dyadicPhi n r hr) = ballOdd r k := by
  ext u
  simp only [Finset.mem_image, mem_ballOdd]
  constructor
  · rintro ⟨v, ⟨hv_le, hv_odd⟩, rfl⟩
    have ⟨hw, hp⟩ := dyadicPhi_weight_and_parity hr v
    refine ⟨hw.trans hv_le, ?_⟩
    rwa [← Nat.not_even_iff_odd, hp, Nat.not_even_iff_odd]
  · rintro ⟨hu_le, hu_odd⟩
    refine ⟨padZero n r u, ⟨?_, ?_⟩, dyadicPhi_padZero hr u⟩
    · rwa [hammingNorm_padZero hr]
    · rwa [hammingNorm_padZero hr]

/-- For $d \le 2^r$ and $r \le n$, `polyMod d v = polyMod d (dyadicPhi n r hr v)`. -/
theorem polyMod_eq_polyMod_dyadicPhi {n r d : ℕ} (hr : r ≤ n) (hd : d ≤ 2 ^ r)
    (v : Fin (2 ^ n) → ZMod 2) :
    polyMod d v = polyMod d (dyadicPhi n r hr v) := by
  obtain ⟨R, hR⟩ := seqPoly_dyadic_expansion hr v
  have hdiv : (1 + Polynomial.X) ^ d ∣ seqPoly v - seqPoly (dyadicPhi n r hr v) := by
    rw [hR]
    have hsub :
        seqPoly (dyadicPhi n r hr v) +
            (1 + Polynomial.X) ^ (2 ^ r) * seqPoly (dyadicTau n r hr v) +
            (1 + Polynomial.X) ^ (2 ^ (r + 1)) * R - seqPoly (dyadicPhi n r hr v) =
          (1 + Polynomial.X) ^ (2 ^ r) * seqPoly (dyadicTau n r hr v) +
            (1 + Polynomial.X) ^ (2 ^ (r + 1)) * R := by ring
    rw [hsub]
    have hd1 : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ d ∣ (1 + Polynomial.X) ^ (2 ^ r) :=
      pow_dvd_pow _ hd
    have hd2 :
        (1 + Polynomial.X : Polynomial (ZMod 2)) ^ d ∣ (1 + Polynomial.X) ^ (2 ^ (r + 1)) :=
      hd1.trans (pow_dvd_pow _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ r)))
    exact dvd_add (hd1.trans (dvd_mul_right _ _)) (hd2.trans (dvd_mul_right _ _))
  exact polyMod_eq_of_dvd_sub hdiv

/-- **Universal Games–Chan Reduction ($L < 2^n$)**: for $r \le n$ and $1 \le c < 2^r$,
$N_k^{\mathrm{lt},(n)}(2^n - 2^r + c) = 2^{2^n - 2^r} \cdot N_k^{\mathrm{lt},(r)}(c)$. -/
theorem countKErrorLinearComplexityLt_reduction {n r k c : ℕ} (hr : r ≤ n)
    (hc1 : 1 ≤ c) (hc2 : c < 2 ^ r) :
    countKErrorLinearComplexityLt n k (LParam n r c) =
      2 ^ (2 ^ n - 2 ^ r) * countKErrorLinearComplexityLt r k c := by
  have hpow_le : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hr
  have hL1 : 1 ≤ LParam n r c := by rw [LParam_eq]; omega
  have hL2 : LParam n r c < 2 ^ n := by rw [LParam_eq]; omega
  have hsub1 : 2 ^ n - LParam n r c = 2 ^ r - c := by rw [LParam_eq]; omega
  rw [countKErrorLinearComplexityLt_eq_goodCosetCard hL1 hL2,
    countKErrorLinearComplexityLt_eq_goodCosetCard hc1 hc2, hsub1]
  have hd1 : 2 ^ r - c ≤ 2 ^ r := Nat.sub_le _ _
  have hd2 : 2 ^ r - c + 1 ≤ 2 ^ r := by omega
  have hgc :
      goodCosetCard (ballEven n k) (polyMod (2 ^ r - c)) (polyMod (2 ^ r - c + 1)) =
        goodCosetCard (ballEven r k) (polyMod (2 ^ r - c)) (polyMod (2 ^ r - c + 1)) := by
    rw [← image_dyadicPhi_ballEven hr, ← goodCosetCard_image_factor]
    refine goodCosetCard_congr (ballEven n k) _ _ _ _ ?_ ?_
    · intro a _ b _
      rw [polyMod_eq_polyMod_dyadicPhi hr hd1 a, polyMod_eq_polyMod_dyadicPhi hr hd1 b]
    · intro a _ b _ _
      rw [polyMod_eq_polyMod_dyadicPhi hr hd2 a, polyMod_eq_polyMod_dyadicPhi hr hd2 b]
  rw [hgc, ← mul_assoc, ← pow_add]
  congr 2
  rw [LParam_eq]
  omega

/-- **Universal Games–Chan Reduction ($L = 2^n$)**: for $r \le n$ and $1 \le c < 2^r$,
$N_k^{\mathrm{eq},(n)}(2^n - 2^r + c) = 2^{2^n - 2^r} \cdot N_k^{\mathrm{eq},(r)}(c)$. -/
theorem countKErrorLinearComplexityEq_reduction {n r k c : ℕ} (hr : r ≤ n)
    (hc1 : 1 ≤ c) (hc2 : c < 2 ^ r) :
    countKErrorLinearComplexityEq n k (LParam n r c) =
      2 ^ (2 ^ n - 2 ^ r) * countKErrorLinearComplexityEq r k c := by
  have hpow_le : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hr
  have hL1 : 1 ≤ LParam n r c := by rw [LParam_eq]; omega
  have hL2 : LParam n r c < 2 ^ n := by rw [LParam_eq]; omega
  have hsub1 : 2 ^ n - LParam n r c = 2 ^ r - c := by rw [LParam_eq]; omega
  rw [countKErrorLinearComplexityEq_eq_goodCosetCard hL1 hL2,
    countKErrorLinearComplexityEq_eq_goodCosetCard hc1 hc2, hsub1]
  have hd1 : 2 ^ r - c ≤ 2 ^ r := Nat.sub_le _ _
  have hd2 : 2 ^ r - c + 1 ≤ 2 ^ r := by omega
  have hgc :
      goodCosetCard (ballOdd n k) (polyMod (2 ^ r - c)) (polyMod (2 ^ r - c + 1)) =
        goodCosetCard (ballOdd r k) (polyMod (2 ^ r - c)) (polyMod (2 ^ r - c + 1)) := by
    rw [← image_dyadicPhi_ballOdd hr, ← goodCosetCard_image_factor]
    refine goodCosetCard_congr (ballOdd n k) _ _ _ _ ?_ ?_
    · intro a _ b _
      rw [polyMod_eq_polyMod_dyadicPhi hr hd1 a, polyMod_eq_polyMod_dyadicPhi hr hd1 b]
    · intro a _ b _ _
      rw [polyMod_eq_polyMod_dyadicPhi hr hd2 a, polyMod_eq_polyMod_dyadicPhi hr hd2 b]
  rw [hgc, ← mul_assoc, ← pow_add]
  congr 2
  rw [LParam_eq]
  omega

/-! ### 4. Half-Length Fiber Splitting for $1 \le c < 2^n$ at Length $2^{n+1}$ -/

/-- The fiber of right halves `B : Fin (2^n) → ZMod 2` such that `joinHalves (w + B) B` has
Hamming weight at most `k`. -/
def halfFiber (n k : ℕ) (w : Fin (2 ^ n) → ZMod 2) : Finset (Fin (2 ^ n) → ZMod 2) :=
  Finset.univ.filter fun B ↦ hammingNorm (w + B) + hammingNorm B ≤ k

@[simp]
theorem mem_halfFiber {n k : ℕ} {w B : Fin (2 ^ n) → ZMod 2} :
    B ∈ halfFiber n k w ↔ hammingNorm (w + B) + hammingNorm B ≤ k := by
  simp [halfFiber]

/-- Exact weight formula for `joinHalves (w + B) B`:
$W(w + B) + W(B) = W(w) + 2 \cdot |\mathrm{supp}(B) \setminus \mathrm{supp}(w)|$. -/
theorem hammingNorm_add_add_hammingNorm {n : ℕ} (w B : Fin (2 ^ n) → ZMod 2) :
    hammingNorm (w + B) + hammingNorm B =
      hammingNorm w + 2 * (seqSupport B \ seqSupport w).card := by
  have h := hammingNorm_phiMap_add_two_mul (joinHalves (w + B) B)
  rw [phiMap_joinHalves, add_assoc, add_self_zmod2, add_zero, hammingNorm_joinHalves,
    leftHalf_joinHalves, rightHalf_joinHalves] at h
  have hinter : seqSupport (w + B) ∩ seqSupport B = seqSupport B \ seqSupport w := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff, mem_seqSupport, Pi.add_apply]
    by_cases hw : w i = 0 <;> by_cases hB : B i = 0
    · simp [hw, hB]
    · simp [hw, hB]
    · simp [hw, hB]
    · have hw1 := (zmod2_ne_zero_iff_eq_one (w i)).mp hw
      have hB1 := (zmod2_ne_zero_iff_eq_one (B i)).mp hB
      simp [hw1, hB1, CharTwo.add_self_eq_zero]
  rw [hinter] at h
  exact h.symm

/-- When $W(w) = k$, `B ∈ halfFiber n k w` iff $\mathrm{supp}(B) \subseteq \mathrm{supp}(w)$. -/
theorem mem_halfFiber_iff_subset_of_weight_eq {n k : ℕ} {w B : Fin (2 ^ n) → ZMod 2}
    (hw : hammingNorm w = k) :
    B ∈ halfFiber n k w ↔ seqSupport B ⊆ seqSupport w := by
  rw [mem_halfFiber, hammingNorm_add_add_hammingNorm, hw]
  constructor
  · intro hle
    have h0 : (seqSupport B \ seqSupport w).card = 0 := by omega
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
  · intro hsub
    have h0 : seqSupport B \ seqSupport w = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
    simp [h0]

/-- When $W(w) = 0$, `B ∈ halfFiber n k 0` iff $2 W(B) \le k$. -/
theorem mem_halfFiber_zero {n k : ℕ} {B : Fin (2 ^ n) → ZMod 2} :
    B ∈ halfFiber n k 0 ↔ 2 * hammingNorm B ≤ k := by
  rw [mem_halfFiber, zero_add]
  omega

/-- Half-length fiber splitting for `countKErrorLinearComplexityLt (n + 1) k c`
($1 \le c < 2^n$). -/
theorem countKErrorLinearComplexityLt_fiber_split {n k c : ℕ} (hc1 : 1 ≤ c) (hc2 : c < 2 ^ n) :
    countKErrorLinearComplexityLt (n + 1) k c =
      2 ^ (c - 1) *
        ∑ w ∈ ballEven n k,
          goodCosetCard (halfFiber n k w) (polyMod (2 ^ n - c)) (polyMod (2 ^ n - c + 1)) := by
  have hc2' : c < 2 ^ (n + 1) := lt_of_lt_of_le hc2 (by rw [pow_succ']; omega)
  rw [countKErrorLinearComplexityLt_eq_goodCosetCard hc1 hc2']
  congr 1
  set d : ℕ := 2 ^ n - c
  have hd_eq : 2 ^ (n + 1) - c = 2 ^ n + d := by dsimp [d]; rw [pow_succ']; omega
  rw [hd_eq]
  have hcongr :
      goodCosetCard (ballEven (n + 1) k) (polyMod (2 ^ n + d)) (polyMod (2 ^ n + d + 1)) =
        goodCosetCard (ballEven (n + 1) k)
          (fun u ↦ (phiMap u, polyMod d (rightHalf u)))
          (fun u ↦ polyMod (d + 1) (rightHalf u)) := by
    refine goodCosetCard_congr (ballEven (n + 1) k) _ _ _ _ ?_ ?_
    · intro u₁ _ u₂ _
      rw [polyMod_eq_iff_dvd, Prod.mk.injEq, polyMod_eq_iff_dvd]
      have hsplit := seqPoly_split_phiMap (u₁ + u₂)
      rw [phiMap_add, rightHalf_add] at hsplit
      rw [hsplit]
      constructor
      · intro hdvd
        have hphi0 : phiMap u₁ + phiMap u₂ = 0 := by
          have hd0 : (1 + Polynomial.X) ^ (2 ^ n) ∣ seqPoly (phiMap u₁ + phiMap u₂) :=
            (dvd_add_left (dvd_mul_right _ _)).mp
              ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans hdvd)
          by_contra hne
          have hlt := natDegree_seqPoly_lt hne
          have hle := Polynomial.natDegree_le_of_dvd hd0 (mt (seqPoly_eq_zero_iff _).mp hne)
          rw [natDegree_one_add_X_pow] at hle
          omega
        have hphieq : phiMap u₁ = phiMap u₂ := by
          have := congr_arg (fun x ↦ x + phiMap u₂) hphi0
          simpa [add_assoc] using this
        refine ⟨hphieq, ?_⟩
        rw [hphi0, seqPoly_zero, zero_add, pow_add,
          mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ n))] at hdvd
        exact hdvd
      · rintro ⟨hphieq, hR⟩
        rw [hphieq, add_self_zmod2, seqPoly_zero, zero_add, pow_add]
        exact mul_dvd_mul_left _ hR
    · intro u₁ _ u₂ _ hsame
      have hsame_d : (1 + Polynomial.X) ^ (2 ^ n + d) ∣ seqPoly (u₁ + u₂) :=
        (polyMod_eq_iff_dvd _ _ _).mp hsame
      have hsplit := seqPoly_split_phiMap (u₁ + u₂)
      rw [phiMap_add, rightHalf_add] at hsplit
      have hphi0 : phiMap u₁ + phiMap u₂ = 0 := by
        have hd0 : (1 + Polynomial.X) ^ (2 ^ n) ∣ seqPoly (phiMap u₁ + phiMap u₂) := by
          rw [hsplit] at hsame_d
          exact (dvd_add_left (dvd_mul_right _ _)).mp
            ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans hsame_d)
        by_contra hne
        have hlt := natDegree_seqPoly_lt hne
        have hle := Polynomial.natDegree_le_of_dvd hd0 (mt (seqPoly_eq_zero_iff _).mp hne)
        rw [natDegree_one_add_X_pow] at hle
        omega
      rw [polyMod_eq_iff_dvd, polyMod_eq_iff_dvd, hsplit, hphi0, seqPoly_zero, zero_add,
        add_assoc, pow_add, mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ n))]
  rw [hcongr, goodCosetCard_pair]
  have him : (ballEven (n + 1) k).image phiMap = ballEven n k := by
    ext w
    simp only [Finset.mem_image, mem_ballEven]
    constructor
    · rintro ⟨u, ⟨hu_le, hu_ev⟩, rfl⟩
      exact ⟨(lemma_3_1_weight_le u).trans hu_le, (lemma_3_1_weight_parity u).2.mpr hu_ev⟩
    · rintro ⟨hw_le, hw_ev⟩
      refine ⟨joinHalves w 0, ⟨?_, ?_⟩, by simp⟩
      · simpa [hammingNorm_joinHalves] using hw_le
      · simpa [hammingNorm_joinHalves] using hw_ev
  rw [him]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [goodCosetCard_image_factor]
  congr 1
  ext B
  simp only [Finset.mem_image, Finset.mem_filter, mem_ballEven, mem_halfFiber]
  have hw_ev : Even (hammingNorm w) := (mem_ballEven.mp hw).2
  constructor
  · rintro ⟨u, ⟨⟨hu_le, _⟩, hphiu⟩, rfl⟩
    have hL : leftHalf u = w + rightHalf u := by
      rw [← hphiu, phiMap_eq_add, add_assoc, add_self_zmod2, add_zero]
    rw [hammingNorm_eq_leftHalf_add_rightHalf, hL] at hu_le
    exact hu_le
  · intro hB
    refine ⟨joinHalves (w + B) B, ⟨⟨?_, ?_⟩, ?_⟩, rightHalf_joinHalves _ _⟩
    · rwa [hammingNorm_joinHalves]
    · rw [hammingNorm_joinHalves, hammingNorm_add_add_hammingNorm]
      exact hw_ev.add (even_two_mul _)
    · rw [phiMap_joinHalves, add_assoc, add_self_zmod2, add_zero]

/-- Half-length fiber splitting for `countKErrorLinearComplexityEq (n + 1) k c`
($1 \le c < 2^n$). -/
theorem countKErrorLinearComplexityEq_fiber_split {n k c : ℕ} (hc1 : 1 ≤ c) (hc2 : c < 2 ^ n) :
    countKErrorLinearComplexityEq (n + 1) k c =
      2 ^ (c - 1) *
        ∑ w ∈ ballOdd n k,
          goodCosetCard (halfFiber n k w) (polyMod (2 ^ n - c)) (polyMod (2 ^ n - c + 1)) := by
  have hc2' : c < 2 ^ (n + 1) := lt_of_lt_of_le hc2 (by rw [pow_succ']; omega)
  rw [countKErrorLinearComplexityEq_eq_goodCosetCard hc1 hc2']
  congr 1
  set d : ℕ := 2 ^ n - c
  have hd_eq : 2 ^ (n + 1) - c = 2 ^ n + d := by dsimp [d]; rw [pow_succ']; omega
  rw [hd_eq]
  have hcongr :
      goodCosetCard (ballOdd (n + 1) k) (polyMod (2 ^ n + d)) (polyMod (2 ^ n + d + 1)) =
        goodCosetCard (ballOdd (n + 1) k)
          (fun u ↦ (phiMap u, polyMod d (rightHalf u)))
          (fun u ↦ polyMod (d + 1) (rightHalf u)) := by
    refine goodCosetCard_congr (ballOdd (n + 1) k) _ _ _ _ ?_ ?_
    · intro u₁ _ u₂ _
      rw [polyMod_eq_iff_dvd, Prod.mk.injEq, polyMod_eq_iff_dvd]
      have hsplit := seqPoly_split_phiMap (u₁ + u₂)
      rw [phiMap_add, rightHalf_add] at hsplit
      rw [hsplit]
      constructor
      · intro hdvd
        have hphi0 : phiMap u₁ + phiMap u₂ = 0 := by
          have hd0 : (1 + Polynomial.X) ^ (2 ^ n) ∣ seqPoly (phiMap u₁ + phiMap u₂) :=
            (dvd_add_left (dvd_mul_right _ _)).mp
              ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans hdvd)
          by_contra hne
          have hlt := natDegree_seqPoly_lt hne
          have hle := Polynomial.natDegree_le_of_dvd hd0 (mt (seqPoly_eq_zero_iff _).mp hne)
          rw [natDegree_one_add_X_pow] at hle
          omega
        have hphieq : phiMap u₁ = phiMap u₂ := by
          have := congr_arg (fun x ↦ x + phiMap u₂) hphi0
          simpa [add_assoc] using this
        refine ⟨hphieq, ?_⟩
        rw [hphi0, seqPoly_zero, zero_add, pow_add,
          mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ n))] at hdvd
        exact hdvd
      · rintro ⟨hphieq, hR⟩
        rw [hphieq, add_self_zmod2, seqPoly_zero, zero_add, pow_add]
        exact mul_dvd_mul_left _ hR
    · intro u₁ _ u₂ _ hsame
      have hsame_d : (1 + Polynomial.X) ^ (2 ^ n + d) ∣ seqPoly (u₁ + u₂) :=
        (polyMod_eq_iff_dvd _ _ _).mp hsame
      have hsplit := seqPoly_split_phiMap (u₁ + u₂)
      rw [phiMap_add, rightHalf_add] at hsplit
      have hphi0 : phiMap u₁ + phiMap u₂ = 0 := by
        have hd0 : (1 + Polynomial.X) ^ (2 ^ n) ∣ seqPoly (phiMap u₁ + phiMap u₂) := by
          rw [hsplit] at hsame_d
          exact (dvd_add_left (dvd_mul_right _ _)).mp
            ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans hsame_d)
        by_contra hne
        have hlt := natDegree_seqPoly_lt hne
        have hle := Polynomial.natDegree_le_of_dvd hd0 (mt (seqPoly_eq_zero_iff _).mp hne)
        rw [natDegree_one_add_X_pow] at hle
        omega
      rw [polyMod_eq_iff_dvd, polyMod_eq_iff_dvd, hsplit, hphi0, seqPoly_zero, zero_add,
        add_assoc, pow_add, mul_dvd_mul_iff_left (one_add_X_pow_ne_zero (2 ^ n))]
  rw [hcongr, goodCosetCard_pair]
  have him : (ballOdd (n + 1) k).image phiMap = ballOdd n k := by
    ext w
    simp only [Finset.mem_image, mem_ballOdd]
    constructor
    · rintro ⟨u, ⟨hu_le, hu_odd⟩, rfl⟩
      exact ⟨(lemma_3_1_weight_le u).trans hu_le, (lemma_3_1_weight_parity u).1.mpr hu_odd⟩
    · rintro ⟨hw_le, hw_odd⟩
      refine ⟨joinHalves w 0, ⟨?_, ?_⟩, by simp⟩
      · simpa [hammingNorm_joinHalves] using hw_le
      · simpa [hammingNorm_joinHalves] using hw_odd
  rw [him]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [goodCosetCard_image_factor]
  congr 1
  ext B
  simp only [Finset.mem_image, Finset.mem_filter, mem_ballOdd, mem_halfFiber]
  have hw_odd : Odd (hammingNorm w) := (mem_ballOdd.mp hw).2
  constructor
  · rintro ⟨u, ⟨⟨hu_le, _⟩, hphiu⟩, rfl⟩
    have hL : leftHalf u = w + rightHalf u := by
      rw [← hphiu, phiMap_eq_add, add_assoc, add_self_zmod2, add_zero]
    rw [hammingNorm_eq_leftHalf_add_rightHalf, hL] at hu_le
    exact hu_le
  · intro hB
    refine ⟨joinHalves (w + B) B, ⟨⟨?_, ?_⟩, ?_⟩, rightHalf_joinHalves _ _⟩
    · rwa [hammingNorm_joinHalves]
    · rw [hammingNorm_joinHalves, hammingNorm_add_add_hammingNorm]
      exact hw_odd.add_even (even_two_mul _)
    · rw [phiMap_joinHalves, add_assoc, add_self_zmod2, add_zero]

/-! ### 5. Pair Divisibility for Non-Power-of-Two Exponents -/

/-- Exact divisibility criterion for `unitSeq i + unitSeq j` by $(1 + X)^d$ when
$2^{t-1} < d \le 2^t$: $(1 + X)^d \mid (X^i + X^j) \iff i \equiv j \pmod{2^t}$. -/
theorem dvd_seqPoly_unitSeq_add_iff_mod_eq {n t d : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ n)
    (hd1 : 2 ^ (t - 1) < d) (hd2 : d ≤ 2 ^ t) (i j : Fin (2 ^ n)) :
    (1 + Polynomial.X) ^ d ∣ seqPoly (unitSeq i + unitSeq j) ↔ i.1 % 2 ^ t = j.1 % 2 ^ t := by
  have hmod_iff : (1 + Polynomial.X) ^ (2 ^ t) ∣ seqPoly (unitSeq i + unitSeq j) ↔
      i.1 % 2 ^ t = j.1 % 2 ^ t := by
    rw [dvd_one_add_X_pow_two_pow_iff ht2, dyadicPhi_add, dyadicPhi_unitSeq, dyadicPhi_unitSeq]
    constructor
    · intro h0
      have heq :
          unitSeq (⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ t)) =
            unitSeq ⟨j.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ := by
        have := congr_arg (fun x ↦ x + unitSeq ⟨j.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩) h0
        simpa [add_assoc] using this
      have happ := congr_fun heq ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩
      simp only [unitSeq_apply, ite_true] at happ
      by_contra hne
      have hfin : (⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ t)) ≠
          ⟨j.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ := fun h ↦ hne (congr_arg Fin.val h)
      rw [ite_eq_right hfin] at happ
      exact one_ne_zero happ
    · intro hmod
      have hfin : (⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ t)) =
          ⟨j.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ := Fin.ext hmod
      rw [hfin, add_self_zmod2]
  rw [← hmod_iff]
  clear hmod_iff
  constructor
  · intro hdvd
    by_cases hij : i = j
    · simp [hij]
    · wlog hlt : i.1 < j.1 generalizing i j
      · have hgt : j.1 < i.1 := by
          have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          omega
        rw [add_comm (unitSeq i) (unitSeq j)] at hdvd ⊢
        exact this j i hdvd (Ne.symm hij) hgt
      set diff : ℕ := j.1 - i.1
      have hdiff_pos : 0 < diff := by omega
      set r : ℕ := diff.factorization 2
      have hdvd2r : 2 ^ r ∣ diff := Nat.ordProj_dvd diff 2
      have hndvd2r1 : ¬ (2 ^ (r + 1) ∣ diff) := by
        intro h
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hdiff_pos.ne').mp h
        omega
      rcases hdvd2r with ⟨m, hm⟩
      have hm_odd : Odd m := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        rintro ⟨a, rfl⟩
        apply hndvd2r1
        exact ⟨a, by rw [hm, pow_succ]; ring⟩
      rcases hm_odd with ⟨a, rfl⟩
      have hdiff_eq : j.1 - i.1 = 2 ^ r * (1 + 2 * a) := by
        change diff = 2 ^ r * (1 + 2 * a)
        rw [hm]
        ring
      have hL := lemma_2_3 hlt hdiff_eq
      have hd_le_N : d ≤ 2 ^ n := hd2.trans (Nat.pow_le_pow_right (by decide) ht2)
      have hle_c : linearComplexity (unitSeq i + unitSeq j) ≤ 2 ^ n - d := by
        have hsub : 2 ^ n - (2 ^ n - d) = d := by omega
        exact (linearComplexity_le_iff_dvd (Nat.sub_le _ _) _).mpr (by rwa [hsub])
      have h2r_le : 2 ^ r ≤ 2 ^ n := by
        have h1 : 2 ^ r ≤ diff := by
          have : 1 ≤ 2 * a + 1 := by omega
          nlinarith
        have h2 : diff < 2 ^ n := by omega
        omega
      rw [hL] at hle_c
      have hr_ge : d ≤ 2 ^ r := by omega
      have ht_le_r : t ≤ r := by
        by_contra hlt'
        have hr_le : r ≤ t - 1 := by omega
        have hpow_le : 2 ^ r ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) hr_le
        omega
      have hdvd_r : (1 + Polynomial.X) ^ (2 ^ r) ∣ seqPoly (unitSeq i + unitSeq j) := by
        have hsub : 2 ^ n - (2 ^ n - 2 ^ r) = 2 ^ r := by omega
        have := (linearComplexity_le_iff_dvd (Nat.sub_le _ _) (unitSeq i + unitSeq j)).mp hL.le
        rwa [hsub] at this
      exact (pow_dvd_pow _ (Nat.pow_le_pow_right (by decide) ht_le_r)).trans hdvd_r
  · intro hdvd
    exact (pow_dvd_pow _ hd2).trans hdvd

end Papers.arxiv_1112_6047
