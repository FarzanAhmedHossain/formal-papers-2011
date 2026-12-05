module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł J. Szabłowski, "Askey--Wilson
   Integral and its Generalizations", arXiv:1112.4830 (v3), https://arxiv.org/abs/1112.4830.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_4830.QHermite.SymmetricQPoly

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Carlitz Polynomials and Generating Series

Carlitz polynomials `carlitzMu` and reciprocal inversion formulas, homogeneous division-free
single and double bivariate Carlitz summation formulas, and generating functions for
$w_k(1 \mid q)$ and $w_k(1 \mid q)^2$ for `arXiv:1112.4830v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.carlitzMu`, `Papers.arxiv_1112_4830.mul_carlitzMu_inv_eq`,
  `Papers.arxiv_1112_4830.rogersSzego_eq_sum_carlitzMu_inv`,
  `Papers.arxiv_1112_4830.hasSum_symQPoly_two_shift`,
  `Papers.arxiv_1112_4830.hasSum_symQPoly_two_mul`,
  `Papers.arxiv_1112_4830.hasSum_symQPoly_two_shift_mul`,
  `Papers.arxiv_1112_4830.hasSum_rogersSzego_one`,
  `Papers.arxiv_1112_4830.hasSum_rogersSzego_one_sq`.

## Source correspondence

Corresponds to Section 1.2 (lines 276--348) of `main.tex` (`arXiv:1112.4830v3`):

* Eq. (1.5) (lines 276--286): `hasSum_rogersSzego_one`, `tsum_rogersSzego_one`,
  `hasSum_rogersSzego_one_sq`, `tsum_rogersSzego_one_sq`.
* Eqs. (1.7)--(1.11) (lines 299--336): `carlitzMu`,
  `hasSum_symQPoly_two_shift`, `hasSum_symQPoly_two_mul`, `hasSum_symQPoly_two_shift_mul`,
  `hasSum_rogersSzego_shift_mul`.
* Proposition 1, Eqs. (1.12)--(1.13) (lines 341--348):
  `carlitzMu_rev_eq_sum_rogersSzego`, `mul_carlitzMu_inv_eq`, `rogersSzego_eq_sum_carlitzMu_rev`,
  `rogersSzego_eq_sum_carlitzMu_inv`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 5: Carlitz polynomials $\mu_n$ and Carlitz generating series -/

section CarlitzSeries

/-- The Carlitz polynomial $\mu_n(x \mid a, q) = \sum_{j = 0}^n \binom{n}{j}_q (a; q)_j x^j$ over a
commutative ring `R`. -/
def carlitzMu {R : Type*} [CommRing R] (q a x : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom q n j * TauCeti.qPochhammer a q j * x ^ j

/-- Explicit finite-sum unfolding of `carlitzMu`. -/
theorem carlitzMu_def {R : Type*} [CommRing R] (q a x : R) (n : ℕ) :
    carlitzMu q a x n =
      ∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom q n j * TauCeti.qPochhammer a q j * x ^ j :=
  rfl

/-- Base evaluation $\mu_0(x \mid a, q) = 1$. -/
@[simp, grind =]
theorem carlitzMu_zero {R : Type*} [CommRing R] (q a x : R) : carlitzMu q a x 0 = 1 := by
  simp [carlitzMu_def]

/-- Division-free reversal identity for Carlitz polynomials in any commutative ring `R`:
$\sum_{k = 0}^n \binom{n}{k}_q (a; q)_k x^{n - k} = \sum_{j = 0}^n \binom{n}{j}_q (-a)^j
q^{\binom{j}{2}} w_{n - j}(x \mid q)$. -/
theorem carlitzMu_rev_eq_sum_rogersSzego {R : Type*} [CommRing R] (q a x : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * TauCeti.qPochhammer a q k * x ^ (n - k)) =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n j * (-a) ^ j * q ^ (j.choose 2) * rogersSzego q x (n - j) := by
  have hexp :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * TauCeti.qPochhammer a q k * x ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          QAnalogue.qBinom q n k * QAnalogue.qBinom q k j * (-1 : R) ^ j * q ^ (j.choose 2) *
            a ^ j * x ^ (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QCalculus.qPochhammer_eq_sum_qBinom a q k, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, sum_range_triangular_swap]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hstep :
      (∑ s ∈ Finset.range (n - j + 1),
          QAnalogue.qBinom q n (j + s) * QAnalogue.qBinom q (j + s) j * (-1 : R) ^ j *
            q ^ (j.choose 2) * a ^ j * x ^ (n - (j + s))) =
        ∑ s ∈ Finset.range (n - j + 1),
          QAnalogue.qBinom q n j * (-a) ^ j * q ^ (j.choose 2) *
            (QAnalogue.qBinom q (n - j) (n - j - s) * x ^ (n - j - s)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ n - j := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hjs : j + s ≤ n := by omega
    have hna : (-a : R) ^ j = (-1 : R) ^ j * a ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
    rw [qBinom_mul_qBinom q (Nat.le_add_right j s) hjs, Nat.add_sub_cancel_left,
      QAnalogue.qBinom_sub_self q hs_le, show n - (j + s) = n - j - s by omega, hna]
    ring
  rw [hstep, ← Finset.mul_sum, rogersSzego_def,
    ← Finset.sum_range_reflect (fun k ↦ QAnalogue.qBinom q (n - j) k * x ^ k) (n - j + 1)]
  simp only [Nat.add_sub_cancel]

/-- Reciprocal representation $x^n \mu_n(x^{-1} \mid a, q) = \sum_{j = 0}^n \binom{n}{j}_q (-a)^j
q^{\binom{j}{2}} w_{n - j}(x \mid q)$ over a field `K` for $x \ne 0$. -/
theorem mul_carlitzMu_inv_eq {K : Type*} [Field K] (q a : K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    x ^ n * carlitzMu q a x⁻¹ n =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n j * (-a) ^ j * q ^ (j.choose 2) * rogersSzego q x (n - j) := by
  rw [← carlitzMu_rev_eq_sum_rogersSzego q a x n, carlitzMu_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hxpow : x ^ n * (x⁻¹) ^ k = x ^ (n - k) := by
    have hsplit : x ^ n = x ^ (n - k) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hx), mul_one]
  calc
    x ^ n * (QAnalogue.qBinom q n k * TauCeti.qPochhammer a q k * x⁻¹ ^ k)
        = QAnalogue.qBinom q n k * TauCeti.qPochhammer a q k * (x ^ n * x⁻¹ ^ k) := by ring
    _ = QAnalogue.qBinom q n k * TauCeti.qPochhammer a q k * x ^ (n - k) := by rw [hxpow]

/-- Division-free inverse expansion of `rogersSzego` in terms of reversed `carlitzMu` sums over any
commutative ring `R`. -/
theorem rogersSzego_eq_sum_carlitzMu_rev {R : Type*} [CommRing R] (q a x : R) (n : ℕ) :
    rogersSzego q x n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * a ^ k *
          (∑ j ∈ Finset.range (n - k + 1),
            QAnalogue.qBinom q (n - k) j * TauCeti.qPochhammer a q j * x ^ (n - k - j)) := by
  have hrhs :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * a ^ k *
            (∑ j ∈ Finset.range (n - k + 1),
              QAnalogue.qBinom q (n - k) j * TauCeti.qPochhammer a q j * x ^ (n - k - j))) =
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          QAnalogue.qBinom q n k * QAnalogue.qBinom q (n - k) (m - k) * (-1 : R) ^ (m - k) *
            q ^ ((m - k).choose 2) * a ^ m * rogersSzego q x (n - m) := by
    rw [sum_range_triangular_swap n (fun m k ↦
      QAnalogue.qBinom q n k * QAnalogue.qBinom q (n - k) (m - k) * (-1 : R) ^ (m - k) *
        q ^ ((m - k).choose 2) * a ^ m * rogersSzego q x (n - m))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [carlitzMu_rev_eq_sum_rogersSzego q a x (n - k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hna : (-a : R) ^ s = (-1 : R) ^ s * a ^ s := by rw [neg_eq_neg_one_mul, mul_pow]
    rw [Nat.add_sub_cancel_left, show n - (k + s) = n - k - s by omega, hna, pow_add a k s]
    ring
  rw [hrhs, Finset.sum_eq_single 0]
  · simp
  · intro m hm hm0
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hstep :
        (∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q n k * QAnalogue.qBinom q (n - k) (m - k) * (-1 : R) ^ (m - k) *
              q ^ ((m - k).choose 2) * a ^ m * rogersSzego q x (n - m)) =
          ∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q n m * a ^ m * rogersSzego q x (n - m) *
              ((-1 : R) ^ (m - k) * q ^ ((m - k).choose 2) * QAnalogue.qBinom q m (m - k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [← qBinom_mul_qBinom q hkm hmn, ← QAnalogue.qBinom_sub_self q hkm]
      ring
    have hinner :
        (∑ k ∈ Finset.range (m + 1),
            (-1 : R) ^ (m - k) * q ^ ((m - k).choose 2) * QAnalogue.qBinom q m (m - k)) =
          TauCeti.qPochhammer 1 q m := by
      rw [QCalculus.qPochhammer_eq_sum_qBinom 1 q m,
        ← Finset.sum_range_reflect
          (fun k ↦ (-1 : R) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q m k * 1 ^ k) (m + 1)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show m + 1 - 1 - k = m - k by omega, one_pow, mul_one]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [hstep, ← Finset.mul_sum, hinner, TauCeti.qPochhammer_one_left_succ, mul_zero]
  · simp

/-- Reciprocal inverse formula $w_n(x \mid q) = \sum_{k = 0}^n \binom{n}{k}_q a^k x^{n - k}
\mu_{n - k}(x^{-1} \mid a, q)$ over a field `K` for $x \ne 0$. -/
theorem rogersSzego_eq_sum_carlitzMu_inv {K : Type*} [Field K] (q a : K) {x : K} (hx : x ≠ 0)
    (n : ℕ) :
    rogersSzego q x n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * a ^ k * x ^ (n - k) * carlitzMu q a x⁻¹ (n - k) := by
  rw [rogersSzego_eq_sum_carlitzMu_rev q a x n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc (QAnalogue.qBinom q n k * a ^ k)]
  congr 1
  rw [carlitzMu_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjnk : j ≤ n - k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hxpow : x ^ (n - k) * (x⁻¹) ^ j = x ^ (n - k - j) := by
    have hsplit : x ^ (n - k) = x ^ (n - k - j) * x ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjnk]
    rw [hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hx), mul_one]
  calc
    QAnalogue.qBinom q (n - k) j * TauCeti.qPochhammer a q j * x ^ (n - k - j)
        = QAnalogue.qBinom q (n - k) j * TauCeti.qPochhammer a q j * (x ^ (n - k) * x⁻¹ ^ j) := by
          rw [hxpow]
    _ = x ^ (n - k) * (QAnalogue.qBinom q (n - k) j * TauCeti.qPochhammer a q j * x⁻¹ ^ j) := by
          ring

/-- Absolute summability of the single bivariate Carlitz series
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} S_{n + k}^{(2)}(a, b \mid q)$ in a complete normed field
`𝕜` when $\lVert q \rVert < 1$, $\lVert a t \rVert < 1$, and $\lVert b t \rVert < 1$. -/
theorem summable_norm_symQPoly_two_shift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t a b : 𝕜}
    (hq : ‖q‖ < 1) (hat : ‖a * t‖ < 1) (hbt : ‖b * t‖ < 1) (n : ℕ) :
    Summable fun k : ℕ ↦ ‖t ^ k / TauCeti.qPochhammer q q k * symQPoly q ![a, b] (n + k)‖ := by
  have hsum :
      Summable fun k : ℕ ↦
        ∑ r ∈ Finset.range (n + 1),
          ‖QAnalogue.qBinom q n r * a ^ r * b ^ (n - r)‖ *
            ‖t ^ k / TauCeti.qPochhammer q q k * symQPoly q ![a, q ^ r * b] k‖ := by
    refine summable_sum fun r _ ↦ Summable.mul_left _ ?_
    refine summable_norm_symQPoly hq fun i ↦ ?_
    fin_cases i
    · simpa using hat
    · change ‖q ^ r * b * t‖ < 1
      rw [mul_assoc, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbt
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [symQPoly_two_shift q a b n k, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [← norm_mul]
  exact le_of_eq (congrArg norm (by ring))

/-- Homogeneous division-free single bivariate Carlitz generating series (`HasSum` form) in a
complete normed field `𝕜`: when $\lVert q \rVert < 1$, $\lVert a t \rVert < 1$, and
$\lVert b t \rVert < 1$,
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} S_{n + k}^{(2)}(a, b \mid q) =
\frac{1}{(a t; q)_\infty (b t; q)_\infty} \sum_{r = 0}^n \binom{n}{r}_q (b t; q)_r a^r
b^{n - r}$. -/
theorem hasSum_symQPoly_two_shift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t a b : 𝕜}
    (hq : ‖q‖ < 1) (hat : ‖a * t‖ < 1) (hbt : ‖b * t‖ < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ t ^ k / TauCeti.qPochhammer q q k * symQPoly q ![a, b] (n + k))
      ((∑ r ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n r * TauCeti.qPochhammer (b * t) q r * a ^ r * b ^ (n - r)) /
        (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) := by
  have hterm : ∀ r ∈ Finset.range (n + 1),
      HasSum
        (fun k : ℕ ↦
          QAnalogue.qBinom q n r * a ^ r * b ^ (n - r) *
            (t ^ k / TauCeti.qPochhammer q q k * symQPoly q ![a, q ^ r * b] k))
        ((QAnalogue.qBinom q n r * TauCeti.qPochhammer (b * t) q r * a ^ r * b ^ (n - r)) /
          (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)) := by
    intro r _
    have hqrbt : ‖(q ^ r * b) * t‖ < 1 := by
      rw [mul_assoc, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbt
    have hs := (hasSum_symQPoly hq (t := t) (a := ![a, q ^ r * b]) fun i ↦ by
      fin_cases i
      · simpa using hat
      · simpa using hqrbt).mul_left (QAnalogue.qBinom q n r * a ^ r * b ^ (n - r))
    have hprod : (∏ i : Fin 2, TauCeti.qPochhammerInf (![a, q ^ r * b] i * t) q) =
        TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t * q ^ r) q := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show q ^ r * b * t = b * t * q ^ r by ring]
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b * t) r
    have hinf_a := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hat
    have hinf_b := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbt
    have hinf_br : TauCeti.qPochhammerInf (b * t * q ^ r) q ≠ 0 :=
      right_ne_zero_of_mul (hfac ▸ hinf_b)
    have hrhs :
        QAnalogue.qBinom q n r * a ^ r * b ^ (n - r) *
            (1 / ∏ i : Fin 2, TauCeti.qPochhammerInf (![a, q ^ r * b] i * t) q) =
          (QAnalogue.qBinom q n r * TauCeti.qPochhammer (b * t) q r * a ^ r * b ^ (n - r)) /
            (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) := by
      rw [hprod, mul_one_div, hfac]
      have hfac_ne : TauCeti.qPochhammer (b * t) q r ≠ 0 :=
        left_ne_zero_of_mul (hfac ▸ hinf_b)
      rw [← mul_div_mul_right (QAnalogue.qBinom q n r * a ^ r * b ^ (n - r))
        (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t * q ^ r) q) hfac_ne]
      ring
    exact (congrArg (HasSum _) hrhs).mp hs
  have htot := hasSum_sum hterm
  rw [← Finset.sum_div] at htot
  refine htot.congr_fun fun k ↦ ?_
  rw [symQPoly_two_shift q a b n k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Single bivariate Carlitz generating series (`tsum` form) in a complete normed field `𝕜`. -/
theorem tsum_symQPoly_two_shift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t a b : 𝕜}
    (hq : ‖q‖ < 1) (hat : ‖a * t‖ < 1) (hbt : ‖b * t‖ < 1) (n : ℕ) :
    (∑' k : ℕ, t ^ k / TauCeti.qPochhammer q q k * symQPoly q ![a, b] (n + k)) =
      (∑ r ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n r * TauCeti.qPochhammer (b * t) q r * a ^ r * b ^ (n - r)) /
        (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) :=
  (hasSum_symQPoly_two_shift hq hat hbt n).tsum_eq

/-- Single Carlitz generating series (`HasSum` form) for Rogers--Szegő polynomials: when
$\lVert q \rVert < 1$, $\lVert t \rVert < 1$, and $\lVert x t \rVert < 1$,
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} w_{n + k}(x \mid q) =
\frac{1}{(t; q)_\infty (x t; q)_\infty} \sum_{r = 0}^n \binom{n}{r}_q (x t; q)_r x^{n - r}$. -/
theorem hasSum_rogersSzego_shift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t x : 𝕜}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (hxt : ‖x * t‖ < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ t ^ k / TauCeti.qPochhammer q q k * rogersSzego q x (n + k))
      ((∑ r ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n r * TauCeti.qPochhammer (x * t) q r * x ^ (n - r)) /
        (TauCeti.qPochhammerInf t q * TauCeti.qPochhammerInf (x * t) q)) := by
  have h1t : ‖(1 : 𝕜) * t‖ < 1 := by simpa using ht
  have hs := hasSum_symQPoly_two_shift hq h1t hxt n
  simp only [one_mul, one_pow, mul_one, symQPoly_two_one_left] at hs
  exact hs

/-- Generating series (`HasSum` form) for $w_k(1 \mid q)$ when $\lVert q \rVert < 1$ and
$\lVert t \rVert < 1$:
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} w_k(1 \mid q) = \frac{1}{(t; q)_\infty^2}$. -/
theorem hasSum_rogersSzego_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t : 𝕜}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    HasSum (fun k : ℕ ↦ t ^ k / TauCeti.qPochhammer q q k * rogersSzego q 1 k)
      (1 / TauCeti.qPochhammerInf t q ^ 2) := by
  have hs := hasSum_rogersSzego_shift hq ht (by simpa using ht : ‖(1 : 𝕜) * t‖ < 1) 0
  simpa [sq] using hs

/-- Generating series (`tsum` form) for $w_k(1 \mid q)$ when $\lVert q \rVert < 1$ and
$\lVert t \rVert < 1$. -/
theorem tsum_rogersSzego_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t : 𝕜}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    (∑' k : ℕ, t ^ k / TauCeti.qPochhammer q q k * rogersSzego q 1 k) =
      1 / TauCeti.qPochhammerInf t q ^ 2 :=
  (hasSum_rogersSzego_one hq ht).tsum_eq

private lemma symQPoly_two_cauchy_antidiag {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (a b c d t : 𝕜) (k : ℕ) :
    t ^ k / TauCeti.qPochhammer q q k * symQPoly q ![a, b] k * symQPoly q ![c, d] k =
      ∑ rs ∈ Finset.antidiagonal k,
        (a * t) ^ rs.1 / TauCeti.qPochhammer q q rs.1 *
          ((b * t) ^ rs.2 / TauCeti.qPochhammer q q rs.2) *
          symQPoly q ![c, d] (rs.1 + rs.2) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s ↦
    (a * t) ^ r / TauCeti.qPochhammer q q r * ((b * t) ^ s / TauCeti.qPochhammer q q s) *
      symQPoly q ![c, d] (r + s)),
    symQPoly_two_eq q a b k, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have hqr := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq r
  have hqkr := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - r)
  have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hrk, Nat.add_sub_of_le hrk,
    mul_pow a t r, mul_pow b t (k - r)]
  calc
    t ^ k / TauCeti.qPochhammer q q k *
        (TauCeti.qPochhammer q q k /
          (TauCeti.qPochhammer q q r * TauCeti.qPochhammer q q (k - r)) *
          a ^ r * b ^ (k - r)) *
        symQPoly q ![c, d] k
        = a ^ r * (t ^ r * t ^ (k - r)) * b ^ (k - r) /
            (TauCeti.qPochhammer q q r * TauCeti.qPochhammer q q (k - r)) *
            symQPoly q ![c, d] k := by
          rw [← pow_add t r (k - r), Nat.add_sub_of_le hrk]
          field_simp [hqr, hqkr, hqk]
    _ = a ^ r * t ^ r / TauCeti.qPochhammer q q r *
          (b ^ (k - r) * t ^ (k - r) / TauCeti.qPochhammer q q (k - r)) *
          symQPoly q ![c, d] k := by
          field_simp [hqr, hqkr]

private lemma exists_norm_inv_qPochhammer_self_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ, ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤ B :=
  ⟨max 1 (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖), le_max_left _ _,
    fun k ↦ (norm_inv_qPochhammer_self_le hq k).trans (le_max_right _ _)⟩

private lemma double_carlitz_grid_row_le {𝕜 : Type*} [NormedField 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) {B C : ℝ}
    (hB : ∀ k : ℕ, ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤ B)
    (hC : ∀ n k : ℕ, ‖QAnalogue.qBinom q n k‖ ≤ C)
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (r s : ℕ) :
    ‖(a * t) ^ r / TauCeti.qPochhammer q q r *
        ((b * t) ^ s / TauCeti.qPochhammer q q s) * symQPoly q ![c, d] (r + s)‖ ≤
      C * B * ((‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) * (r + 1 : ℝ)) *
        ∑ j ∈ Finset.range (s + 1),
          ‖(b * c * t) ^ j / TauCeti.qPochhammer q q j‖ *
            ‖(b * d * t) ^ (s - j) / TauCeti.qPochhammer q q (s - j)‖ := by
  have hshift :
      (a * t) ^ r / TauCeti.qPochhammer q q r *
          ((b * t) ^ s / TauCeti.qPochhammer q q s) * symQPoly q ![c, d] (r + s) =
        ∑ j ∈ Finset.range (s + 1),
          ((b * c * t) ^ j / TauCeti.qPochhammer q q j) *
            ((b * d * t) ^ (s - j) / TauCeti.qPochhammer q q (s - j)) *
            ((a * t) ^ r / TauCeti.qPochhammer q q r * symQPoly q ![c, q ^ j * d] r) := by
    rw [Nat.add_comm r s, symQPoly_two_shift q c d s r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hqs := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq s
    have hqb_s := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hjs
    have hbj : b ^ s = b ^ j * b ^ (s - j) := by rw [← pow_add, Nat.add_sub_of_le hjs]
    have htj : t ^ s = t ^ j * t ^ (s - j) := by rw [← pow_add, Nat.add_sub_of_le hjs]
    rw [mul_pow (b * c) t j, mul_pow b c j, mul_pow (b * d) t (s - j), mul_pow b d (s - j),
      mul_pow b t s, hbj, htj, hqb_s]
    let pJ := TauCeti.qPochhammer q q j
    let pSJ := TauCeti.qPochhammer q q (s - j)
    let pS := TauCeti.qPochhammer q q s
    let pR := TauCeti.qPochhammer q q r
    let S := symQPoly q ![c, q ^ j * d] r
    change (a * t) ^ r / pR * (b ^ j * b ^ (s - j) * (t ^ j * t ^ (s - j)) / pS) *
        (pS / (pJ * pSJ) * c ^ j * d ^ (s - j) * S) =
      b ^ j * c ^ j * t ^ j / pJ * (b ^ (s - j) * d ^ (s - j) * t ^ (s - j) / pSJ) *
        ((a * t) ^ r / pR * S)
    have hdiv : (a * t) ^ r / pR * (b ^ j * b ^ (s - j) * (t ^ j * t ^ (s - j)) / pS) *
        (pS / (pJ * pSJ) * c ^ j * d ^ (s - j) * S) =
      (pS / pS) * (b ^ j * c ^ j * t ^ j / pJ * (b ^ (s - j) * d ^ (s - j) * t ^ (s - j) / pSJ) *
        ((a * t) ^ r / pR * S)) := by ring
    rw [hdiv, div_self hqs, one_mul]
  have hinner_bd : ∀ j : ℕ,
      ‖(a * t) ^ r / TauCeti.qPochhammer q q r * symQPoly q ![c, q ^ j * d] r‖ ≤
        C * B * ((‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) * (r + 1 : ℝ)) := fun j ↦ by
    rw [symQPoly_two_eq q c (q ^ j * d) r, Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ m ∈ Finset.range (r + 1),
          ‖(a * t) ^ r / TauCeti.qPochhammer q q r *
            (QAnalogue.qBinom q r m * c ^ m * (q ^ j * d) ^ (r - m))‖)
          ≤ ∑ _ ∈ Finset.range (r + 1),
              C * B * (‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmr : m ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
            have hqj_le : ‖q ^ j‖ ≤ 1 := by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
            have hpow_le : ‖a * t‖ ^ r * ‖c‖ ^ m * (‖q ^ j‖ * ‖d‖) ^ (r - m) ≤
                ‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r := by
              have hqd : (‖q ^ j‖ * ‖d‖) ^ (r - m) ≤ ‖d‖ ^ (r - m) :=
                pow_le_pow_left₀ (by positivity)
                  (mul_le_of_le_one_left (norm_nonneg d) hqj_le) (r - m)
              have hsplit : ‖a * t‖ ^ r * ‖c‖ ^ m * ‖d‖ ^ (r - m) =
                  ‖a * c * t‖ ^ m * ‖a * d * t‖ ^ (r - m) := by
                have hat : ‖a * t‖ ^ r = ‖a * t‖ ^ m * ‖a * t‖ ^ (r - m) := by
                  rw [← pow_add, Nat.add_sub_of_le hmr]
                have hac_eq : ‖a * c * t‖ = ‖a * t‖ * ‖c‖ := by
                  rw [show a * c * t = (a * t) * c by ring, norm_mul]
                have had_eq : ‖a * d * t‖ = ‖a * t‖ * ‖d‖ := by
                  rw [show a * d * t = (a * t) * d by ring, norm_mul]
                rw [hat, hac_eq, had_eq, mul_pow, mul_pow]; ring
              have hmax : ‖a * c * t‖ ^ m * ‖a * d * t‖ ^ (r - m) ≤
                  max ‖a * c * t‖ ‖a * d * t‖ ^ r := by
                calc
                  ‖a * c * t‖ ^ m * ‖a * d * t‖ ^ (r - m)
                      ≤ max ‖a * c * t‖ ‖a * d * t‖ ^ m *
                          max ‖a * c * t‖ ‖a * d * t‖ ^ (r - m) :=
                        mul_le_mul
                          (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) m)
                          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) (r - m))
                          (pow_nonneg (norm_nonneg _) _) (by positivity)
                  _ = max ‖a * c * t‖ ‖a * d * t‖ ^ r := by
                        rw [← pow_add, Nat.add_sub_of_le hmr]
              have hmax_sum : max ‖a * c * t‖ ‖a * d * t‖ ^ r ≤
                  ‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r := by
                rcases max_cases ‖a * c * t‖ ‖a * d * t‖ with ⟨h1, _⟩ | ⟨h2, _⟩
                · rw [h1]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) r)
                · rw [h2]; exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) r)
              exact (mul_le_mul_of_nonneg_left hqd (by positivity)).trans
                (hsplit.le.trans (hmax.trans hmax_sum))
            rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
              norm_pow]
            calc
              ‖a * t‖ ^ r * ‖(TauCeti.qPochhammer q q r)⁻¹‖ *
                  (‖QAnalogue.qBinom q r m‖ * ‖c‖ ^ m * ‖q ^ j * d‖ ^ (r - m))
                  = ‖QAnalogue.qBinom q r m‖ * ‖(TauCeti.qPochhammer q q r)⁻¹‖ *
                      (‖a * t‖ ^ r * ‖c‖ ^ m * (‖q ^ j‖ * ‖d‖) ^ (r - m)) := by
                    rw [norm_mul (q ^ j) d]; ring
              _ ≤ (C * B) * (‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) := by
                    refine mul_le_mul
                      (mul_le_mul (hC r m) (hB r) (norm_nonneg _) hC0)
                      hpow_le (by positivity) (mul_nonneg hC0 hB0)
              _ = C * B * (‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) := by ring
      _ = C * B * ((‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) * (r + 1 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hshift, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul]
  calc
    ‖(b * c * t) ^ j / TauCeti.qPochhammer q q j‖ *
        ‖(b * d * t) ^ (s - j) / TauCeti.qPochhammer q q (s - j)‖ *
        ‖(a * t) ^ r / TauCeti.qPochhammer q q r * symQPoly q ![c, q ^ j * d] r‖
        ≤ ‖(b * c * t) ^ j / TauCeti.qPochhammer q q j‖ *
            ‖(b * d * t) ^ (s - j) / TauCeti.qPochhammer q q (s - j)‖ *
            (C * B * ((‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) * (r + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hinner_bd j) (by positivity)
    _ = C * B * ((‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) * (r + 1 : ℝ)) *
          (‖(b * c * t) ^ j / TauCeti.qPochhammer q q j‖ *
            ‖(b * d * t) ^ (s - j) / TauCeti.qPochhammer q q (s - j)‖) := by ring

private lemma summable_norm_double_carlitz_row {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1)
    (r : ℕ) :
    Summable fun s : ℕ ↦
      ‖(a * t) ^ r / TauCeti.qPochhammer q q r *
        ((b * t) ^ s / TauCeti.qPochhammer q q s) * symQPoly q ![c, d] (r + s)‖ := by
  have hct : ‖c * (b * t)‖ < 1 := by rwa [show c * (b * t) = b * c * t by ring]
  have hdt : ‖d * (b * t)‖ < 1 := by rwa [show d * (b * t) = b * d * t by ring]
  refine ((summable_norm_symQPoly_two_shift hq hct hdt r).mul_left
    ‖(a * t) ^ r / TauCeti.qPochhammer q q r‖).congr fun s ↦ ?_
  rw [← norm_mul, mul_assoc]

private lemma summable_double_carlitz_row_bound {𝕜 : Type*} [NormedField 𝕜] {t a c d : 𝕜}
    (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1) :
    Summable fun r : ℕ ↦ (‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) * (r + 1 : ℝ) := by
  have hpow : ∀ {u : ℝ}, 0 ≤ u → u < 1 → Summable fun r : ℕ ↦ u ^ r * (r + 1 : ℝ) :=
    fun {u} hu0 hu1 ↦ by
      have hgeom := summable_geometric_of_lt_one hu0 hu1
      refine ((summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hu0])).add
        hgeom).congr fun r ↦ ?_
      ring
  exact ((hpow (norm_nonneg _) hac).add (hpow (norm_nonneg _) had)).congr fun r ↦ by ring

private lemma summable_double_carlitz_col_bound {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t b c d : 𝕜} (hq : ‖q‖ < 1) (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) :
    Summable fun s : ℕ ↦
      ∑ j ∈ Finset.range (s + 1),
        ‖(b * c * t) ^ j / TauCeti.qPochhammer q q j‖ *
          ‖(b * d * t) ^ (s - j) / TauCeti.qPochhammer q q (s - j)‖ := by
  let f : ℕ → ℝ := fun i ↦ ‖(b * c * t) ^ i / TauCeti.qPochhammer q q i‖
  let g : ℕ → ℝ := fun i ↦ ‖(b * d * t) ^ i / TauCeti.qPochhammer q q i‖
  change Summable fun s : ℕ ↦ ∑ j ∈ Finset.range (s + 1), f j * g (s - j)
  have hf : Summable f :=
    (QCalculus.summable_norm_qBinomial_term 0 hq hbc).congr fun i ↦ by
      simp [f, TauCeti.qPochhammer_zero_left, div_eq_inv_mul]
  have hg : Summable g :=
    (QCalculus.summable_norm_qBinomial_term 0 hq hbd).congr fun i ↦ by
      simp [g, TauCeti.qPochhammer_zero_left, div_eq_inv_mul]
  exact summable_sum_mul_range_of_summable_mul
    (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))

private lemma summable_norm_double_carlitz_grid {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1)
    (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) :
    Summable fun rs : ℕ × ℕ ↦
      ‖(a * t) ^ rs.1 / TauCeti.qPochhammer q q rs.1 *
        ((b * t) ^ rs.2 / TauCeti.qPochhammer q q rs.2) *
        symQPoly q ![c, d] (rs.1 + rs.2)‖ := by
  obtain ⟨B, hB1, hB⟩ := exists_norm_inv_qPochhammer_self_le hq
  obtain ⟨C, hC1, hC⟩ := exists_norm_qBinom_le hq
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hrow1 := summable_double_carlitz_row_bound hac had
  have hrow2 := summable_double_carlitz_col_bound hq hbc hbd
  let g : ℕ → ℝ := fun r ↦ C * B * ((‖a * c * t‖ ^ r + ‖a * d * t‖ ^ r) * (r + 1 : ℝ))
  let D : ℝ := ∑' s : ℕ, ∑ j ∈ Finset.range (s + 1),
    ‖(b * c * t) ^ j / TauCeti.qPochhammer q q j‖ *
      ‖(b * d * t) ^ (s - j) / TauCeti.qPochhammer q q (s - j)‖
  have hmaj : Summable fun r : ℕ ↦ g r * D := (hrow1.mul_left (C * B)).mul_right D
  have hcol : ∀ r : ℕ,
      (∑' s : ℕ,
        ‖(a * t) ^ r / TauCeti.qPochhammer q q r *
          ((b * t) ^ s / TauCeti.qPochhammer q q s) * symQPoly q ![c, d] (r + s)‖) ≤
        g r * D := fun r ↦ by
    rw [← hrow2.tsum_mul_left]
    exact (summable_norm_double_carlitz_row hq hbc hbd r).tsum_le_tsum
      (fun s ↦ double_carlitz_grid_row_le hq hB hC hB0 hC0 r s) (hrow2.mul_left _)
  exact (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨summable_norm_double_carlitz_row hq hbc hbd,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hcol hmaj⟩

/-- Summability of the unshifted bivariate double Carlitz series
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} S_k^{(2)}(a, b \mid q) S_k^{(2)}(c, d \mid q)$ in a
complete normed field `𝕜` when $\lVert q \rVert < 1$ and $\lVert a c t \rVert, \lVert a d t \rVert,
\lVert b c t \rVert, \lVert b d t \rVert < 1$. -/
theorem summable_norm_symQPoly_two_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1)
    (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) :
    Summable fun k : ℕ ↦
      ‖t ^ k / TauCeti.qPochhammer q q k * symQPoly q ![a, b] k * symQPoly q ![c, d] k‖ := by
  have hF_norm := summable_norm_double_carlitz_grid hq hac had hbc hbd
  have hsigma :
      Summable fun x : Σ k : ℕ, Finset.antidiagonal k ↦
        ‖(a * t) ^ (x.2 : ℕ × ℕ).1 / TauCeti.qPochhammer q q (x.2 : ℕ × ℕ).1 *
          ((b * t) ^ (x.2 : ℕ × ℕ).2 / TauCeti.qPochhammer q q (x.2 : ℕ × ℕ).2) *
          symQPoly q ![c, d] ((x.2 : ℕ × ℕ).1 + (x.2 : ℕ × ℕ).2)‖ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF_norm
  have hanti_maj : Summable fun k : ℕ ↦
      ∑ rs ∈ Finset.antidiagonal k,
        ‖(a * t) ^ rs.1 / TauCeti.qPochhammer q q rs.1 *
          ((b * t) ^ rs.2 / TauCeti.qPochhammer q q rs.2) *
          symQPoly q ![c, d] (rs.1 + rs.2)‖ := by
    refine (hsigma.sigma' fun k ↦ (hasSum_fintype _).summable).congr fun k ↦ ?_
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal k) (fun rs ↦
      ‖(a * t) ^ rs.1 / TauCeti.qPochhammer q q rs.1 *
        ((b * t) ^ rs.2 / TauCeti.qPochhammer q q rs.2) *
        symQPoly q ![c, d] (rs.1 + rs.2)‖)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hanti_maj
  rw [symQPoly_two_cauchy_antidiag hq a b c d t k]
  exact norm_sum_le _ _

private lemma hasSum_symQPoly_two_mul_aux {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        ((a * t) ^ r / TauCeti.qPochhammer q q r *
          ∑ j ∈ Finset.range (r + 1),
            QAnalogue.qBinom q r j * TauCeti.qPochhammer (b * d * t) q j * c ^ j * d ^ (r - j)) /
          (TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q))
      (TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
        (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
          TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) := by
  have hf_norm : Summable fun j : ℕ ↦
      ‖TauCeti.qPochhammer (b * d * t) q j / TauCeti.qPochhammer q q j * (a * c * t) ^ j‖ :=
    QCalculus.summable_norm_qBinomial_term (b * d * t) hq hac
  have hg_norm : Summable fun m : ℕ ↦ ‖(a * d * t) ^ m / TauCeti.qPochhammer q q m‖ :=
    (QCalculus.summable_norm_qBinomial_term 0 hq had).congr fun m ↦ by
      rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm).div_const
    (TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)
  rw [QCalculus.tsum_qBinomial (b * d * t) hq hac,
    QCalculus.tsum_inv_qPochhammer_mul_pow hq had] at hcauchy
  have hval :
      TauCeti.qPochhammerInf ((b * d * t) * (a * c * t)) q /
          TauCeti.qPochhammerInf (a * c * t) q *
        (1 / TauCeti.qPochhammerInf (a * d * t) q) /
        (TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q) =
      TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
        (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
          TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q) := by
    rw [show (b * d * t) * (a * c * t) = a * b * c * d * t ^ 2 by ring]
    let p := TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q
    let iac := TauCeti.qPochhammerInf (a * c * t) q
    let iad := TauCeti.qPochhammerInf (a * d * t) q
    let ibc := TauCeti.qPochhammerInf (b * c * t) q
    let ibd := TauCeti.qPochhammerInf (b * d * t) q
    change p / iac * (1 / iad) / (ibc * ibd) = p / (iac * iad * ibc * ibd)
    rw [div_mul_div_comm, mul_one, div_div, mul_assoc iac iad (ibc * ibd),
      ← mul_assoc iad ibc ibd, ← mul_assoc iac (iad * ibc) ibd, ← mul_assoc iac iad ibc]
  rw [hval] at hcauchy
  refine hcauchy.congr_fun fun r ↦ ?_
  congr 1
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hqr := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq r
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hjr,
    mul_pow (a * c) t j, mul_pow a c j, mul_pow (a * d) t (r - j), mul_pow a d (r - j),
    mul_pow a t r,
    show a ^ r = a ^ j * a ^ (r - j) by rw [← pow_add, Nat.add_sub_of_le hjr],
    show t ^ r = t ^ j * t ^ (r - j) by rw [← pow_add, Nat.add_sub_of_le hjr]]
  let pJ := TauCeti.qPochhammer q q j
  let pRJ := TauCeti.qPochhammer q q (r - j)
  let pR := TauCeti.qPochhammer q q r
  let pB := TauCeti.qPochhammer (b * d * t) q j
  change pB / pJ * (a ^ j * c ^ j * t ^ j) *
      (a ^ (r - j) * d ^ (r - j) * t ^ (r - j) / pRJ) =
    a ^ j * a ^ (r - j) * (t ^ j * t ^ (r - j)) / pR *
      (pR / (pJ * pRJ) * pB * c ^ j * d ^ (r - j))
  have hdiv : a ^ j * a ^ (r - j) * (t ^ j * t ^ (r - j)) / pR *
      (pR / (pJ * pRJ) * pB * c ^ j * d ^ (r - j)) =
    (pR / pR) * (pB / pJ * (a ^ j * c ^ j * t ^ j) *
      (a ^ (r - j) * d ^ (r - j) * t ^ (r - j) / pRJ)) := by ring
  rw [hdiv, div_self hqr, one_mul]

private lemma hasSum_double_carlitz_row {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1)
    (r : ℕ) :
    HasSum
      (fun s : ℕ ↦
        (a * t) ^ r / TauCeti.qPochhammer q q r *
          ((b * t) ^ s / TauCeti.qPochhammer q q s) * symQPoly q ![c, d] (r + s))
      (((a * t) ^ r / TauCeti.qPochhammer q q r *
        ∑ j ∈ Finset.range (r + 1),
          QAnalogue.qBinom q r j * TauCeti.qPochhammer (b * d * t) q j * c ^ j * d ^ (r - j)) /
        (TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) := by
  have hct : ‖c * (b * t)‖ < 1 := by rwa [show c * (b * t) = b * c * t by ring]
  have hdt : ‖d * (b * t)‖ < 1 := by rwa [show d * (b * t) = b * d * t by ring]
  have hs := (hasSum_symQPoly_two_shift hq hct hdt r).mul_left
    ((a * t) ^ r / TauCeti.qPochhammer q q r)
  simp only [show c * (b * t) = b * c * t by ring, show d * (b * t) = b * d * t by ring] at hs
  rw [mul_div_assoc'] at hs
  exact hs.congr_fun fun s ↦ by ring

private lemma hasSum_double_carlitz_grid {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1)
    (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) :
    HasSum
      (fun rs : ℕ × ℕ ↦
        (a * t) ^ rs.1 / TauCeti.qPochhammer q q rs.1 *
          ((b * t) ^ rs.2 / TauCeti.qPochhammer q q rs.2) *
          symQPoly q ![c, d] (rs.1 + rs.2))
      (TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
        (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
          TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) := by
  have hF : Summable fun rs : ℕ × ℕ ↦
      (a * t) ^ rs.1 / TauCeti.qPochhammer q q rs.1 *
        ((b * t) ^ rs.2 / TauCeti.qPochhammer q q rs.2) * symQPoly q ![c, d] (rs.1 + rs.2) :=
    (summable_norm_double_carlitz_grid hq hac had hbc hbd).of_norm
  have hprod := hF.hasSum.prod_fiberwise (hasSum_double_carlitz_row hq hbc hbd)
  have hr_sum := hasSum_symQPoly_two_mul_aux (b := b) (c := c) (d := d) hq hac had
  rw [← hprod.unique hr_sum]
  exact hF.hasSum

/-- Unshifted bivariate double Carlitz generating series (`HasSum` form) in a complete normed field
`𝕜`: when $\lVert q \rVert < 1$ and $\lVert a c t \rVert, \lVert a d t \rVert, \lVert b c t \rVert,
\lVert b d t \rVert < 1$,
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} S_k^{(2)}(a, b \mid q) S_k^{(2)}(c, d \mid q) =
\frac{(a b c d t^2; q)_\infty}{(a c t; q)_\infty (a d t; q)_\infty (b c t; q)_\infty
(b d t; q)_\infty}$. -/
theorem hasSum_symQPoly_two_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1)
    (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        t ^ k / TauCeti.qPochhammer q q k * symQPoly q ![a, b] k * symQPoly q ![c, d] k)
      (TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
        (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
          TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) := by
  have hsigma := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr
    (hasSum_double_carlitz_grid hq hac had hbc hbd)
  have hanti := hsigma.sigma fun k ↦ by
    change HasSum
      (fun x : Finset.antidiagonal k ↦
        (a * t) ^ (x : ℕ × ℕ).1 / TauCeti.qPochhammer q q (x : ℕ × ℕ).1 *
          ((b * t) ^ (x : ℕ × ℕ).2 / TauCeti.qPochhammer q q (x : ℕ × ℕ).2) *
          symQPoly q ![c, d] ((x : ℕ × ℕ).1 + (x : ℕ × ℕ).2))
      (∑ x ∈ Finset.antidiagonal k,
        (a * t) ^ x.1 / TauCeti.qPochhammer q q x.1 *
          ((b * t) ^ x.2 / TauCeti.qPochhammer q q x.2) *
          symQPoly q ![c, d] (x.1 + x.2))
    rw [← Finset.sum_coe_sort (Finset.antidiagonal k)]
    exact hasSum_fintype _
  exact hanti.congr_fun fun k ↦ symQPoly_two_cauchy_antidiag hq a b c d t k

private lemma double_carlitz_shift_term_expand {R : Type*} [CommRing R] (c₀ a b c d q : R)
    (n m k : ℕ) :
    c₀ * symQPoly q ![a, b] (n + k) * symQPoly q ![c, d] (m + k) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
        (QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
            a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) *
          (c₀ * symQPoly q ![a, q ^ r * b] k * symQPoly q ![c, q ^ s * d] k) := by
  rw [symQPoly_two_shift q a b n k, symQPoly_two_shift q c d m k]
  calc
    c₀ * (∑ r ∈ Finset.range (n + 1), QAnalogue.qBinom q n r * a ^ r * b ^ (n - r) *
          symQPoly q ![a, q ^ r * b] k) *
        (∑ s ∈ Finset.range (m + 1), QAnalogue.qBinom q m s * c ^ s * d ^ (m - s) *
          symQPoly q ![c, q ^ s * d] k)
        = (∑ r ∈ Finset.range (n + 1), QAnalogue.qBinom q n r * a ^ r * b ^ (n - r) *
            symQPoly q ![a, q ^ r * b] k) *
          (c₀ * ∑ s ∈ Finset.range (m + 1), QAnalogue.qBinom q m s * c ^ s * d ^ (m - s) *
            symQPoly q ![c, q ^ s * d] k) := by ring
    _ = ∑ r ∈ Finset.range (n + 1),
          (QAnalogue.qBinom q n r * a ^ r * b ^ (n - r) * symQPoly q ![a, q ^ r * b] k) *
            (c₀ * ∑ s ∈ Finset.range (m + 1), QAnalogue.qBinom q m s * c ^ s * d ^ (m - s) *
              symQPoly q ![c, q ^ s * d] k) := Finset.sum_mul _ _ _
    _ = ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
          (QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
              a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) *
            (c₀ * symQPoly q ![a, q ^ r * b] k * symQPoly q ![c, q ^ s * d] k) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Summability of the shifted bivariate double Carlitz series
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} S_{n + k}^{(2)}(a, b \mid q) S_{m + k}^{(2)}(c, d \mid q)$
in a complete normed field `𝕜` when $\lVert q \rVert < 1$ and
$\lVert a c t \rVert, \lVert a d t \rVert, \lVert b c t \rVert, \lVert b d t \rVert < 1$. -/
theorem summable_norm_symQPoly_two_shift_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1)
    (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) (n m : ℕ) :
    Summable fun k : ℕ ↦
      ‖t ^ k / TauCeti.qPochhammer q q k *
        symQPoly q ![a, b] (n + k) * symQPoly q ![c, d] (m + k)‖ := by
  have hsum :
      Summable fun k : ℕ ↦
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
          ‖QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
              a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)‖ *
            ‖t ^ k / TauCeti.qPochhammer q q k *
              symQPoly q ![a, q ^ r * b] k * symQPoly q ![c, q ^ s * d] k‖ := by
    refine summable_sum fun r _ ↦ summable_sum fun s _ ↦ Summable.mul_left _ ?_
    have had' : ‖a * (q ^ s * d) * t‖ < 1 := by
      rw [show a * (q ^ s * d) * t = q ^ s * (a * d * t) by ring, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt had
    have hbc' : ‖(q ^ r * b) * c * t‖ < 1 := by
      rw [show (q ^ r * b) * c * t = q ^ r * (b * c * t) by ring, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbc
    have hbd' : ‖(q ^ r * b) * (q ^ s * d) * t‖ < 1 := by
      rw [show (q ^ r * b) * (q ^ s * d) * t = q ^ (r + s) * (b * d * t) by rw [pow_add]; ring,
        norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbd
    exact summable_norm_symQPoly_two_mul hq hac had' hbc' hbd'
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [double_carlitz_shift_term_expand (t ^ k / TauCeti.qPochhammer q q k) a b c d q n m k]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [norm_mul]

/-- Homogeneous division-free bivariate double Carlitz generating series (`HasSum` form) in a
complete normed field `𝕜` when $\lVert q \rVert < 1$ and
$\lVert a c t \rVert, \lVert a d t \rVert, \lVert b c t \rVert, \lVert b d t \rVert < 1$. -/
theorem hasSum_symQPoly_two_shift_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1)
    (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) (n m : ℕ) :
    HasSum
      (fun k : ℕ ↦
        t ^ k / TauCeti.qPochhammer q q k *
          symQPoly q ![a, b] (n + k) * symQPoly q ![c, d] (m + k))
      ((TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
          (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
            TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) *
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
          QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
            (TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
              TauCeti.qPochhammer (b * d * t) q (r + s) /
              TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s)) *
            a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) := by
  have habcd : ‖a * b * c * d * t ^ 2‖ < 1 := by
    rw [show a * b * c * d * t ^ 2 = (a * c * t) * (b * d * t) by ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hac.le).trans_lt hbd
  have hterm : ∀ r ∈ Finset.range (n + 1), ∀ s ∈ Finset.range (m + 1),
      HasSum
        (fun k : ℕ ↦
          (QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
              a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) *
            (t ^ k / TauCeti.qPochhammer q q k *
              symQPoly q ![a, q ^ r * b] k * symQPoly q ![c, q ^ s * d] k))
        ((TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
            (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
              TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) *
          (QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
            (TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
              TauCeti.qPochhammer (b * d * t) q (r + s) /
              TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s)) *
            a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s))) := by
    intro r _ s _
    have had' : ‖a * (q ^ s * d) * t‖ < 1 := by
      rw [show a * (q ^ s * d) * t = q ^ s * (a * d * t) by ring, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt had
    have hbc' : ‖(q ^ r * b) * c * t‖ < 1 := by
      rw [show (q ^ r * b) * c * t = q ^ r * (b * c * t) by ring, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbc
    have hbd' : ‖(q ^ r * b) * (q ^ s * d) * t‖ < 1 := by
      rw [show (q ^ r * b) * (q ^ s * d) * t = q ^ (r + s) * (b * d * t) by rw [pow_add]; ring,
        norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbd
    have hs_core := (hasSum_symQPoly_two_mul hq hac had' hbc' hbd').mul_left
      (QAnalogue.qBinom q n r * QAnalogue.qBinom q m s * a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s))
    have hf_ad := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * d * t) s
    have hf_bc := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b * c * t) r
    have hf_bd := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b * d * t) (r + s)
    have hf_abcd := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * b * c * d * t ^ 2) (r + s)
    have hac0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hac
    have had0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq had
    have hbc0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbc
    have hbd0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbd
    have habcd0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq habcd
    have heq_ad : a * (q ^ s * d) * t = a * d * t * q ^ s := by ring
    have heq_bc : q ^ r * b * c * t = b * c * t * q ^ r := by ring
    have heq_bd : q ^ r * b * (q ^ s * d) * t = b * d * t * q ^ (r + s) := by rw [pow_add]; ring
    have heq_abcd : a * (q ^ r * b) * c * (q ^ s * d) * t ^ 2 =
        a * b * c * d * t ^ 2 * q ^ (r + s) := by rw [pow_add]; ring
    have hrhs :
        QAnalogue.qBinom q n r * QAnalogue.qBinom q m s * a ^ r * b ^ (n - r) * c ^ s *
            d ^ (m - s) *
            (TauCeti.qPochhammerInf (a * (q ^ r * b) * c * (q ^ s * d) * t ^ 2) q /
              (TauCeti.qPochhammerInf (a * c * t) q *
                TauCeti.qPochhammerInf (a * (q ^ s * d) * t) q *
                TauCeti.qPochhammerInf (q ^ r * b * c * t) q *
                TauCeti.qPochhammerInf (q ^ r * b * (q ^ s * d) * t) q)) =
          (TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
            (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
              TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) *
            (QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
              (TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
                TauCeti.qPochhammer (b * d * t) q (r + s) /
                TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s)) *
              a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) := by
      rw [heq_ad, heq_bc, heq_bd, heq_abcd, hf_ad, hf_bc, hf_bd, hf_abcd]
      field_simp [hac0, left_ne_zero_of_mul (hf_ad ▸ had0), right_ne_zero_of_mul (hf_ad ▸ had0),
        left_ne_zero_of_mul (hf_bc ▸ hbc0), right_ne_zero_of_mul (hf_bc ▸ hbc0),
        left_ne_zero_of_mul (hf_bd ▸ hbd0), right_ne_zero_of_mul (hf_bd ▸ hbd0),
        left_ne_zero_of_mul (hf_abcd ▸ habcd0), right_ne_zero_of_mul (hf_abcd ▸ habcd0)]
    exact (congrArg (HasSum _) hrhs).mp hs_core
  have htot :
      HasSum
        (fun k : ℕ ↦
          ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
            (QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
                a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) *
              (t ^ k / TauCeti.qPochhammer q q k *
                symQPoly q ![a, q ^ r * b] k * symQPoly q ![c, q ^ s * d] k))
        ((TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
            (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
              TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) *
          ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
            QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
              (TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
                TauCeti.qPochhammer (b * d * t) q (r + s) /
                TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s)) *
              a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) := by
    have h := hasSum_sum fun r hr ↦ hasSum_sum fun s hs ↦ hterm r hr s hs
    simpa only [Finset.mul_sum] using h
  exact htot.congr_fun fun k ↦
    double_carlitz_shift_term_expand (t ^ k / TauCeti.qPochhammer q q k) a b c d q n m k

/-- Homogeneous division-free bivariate double Carlitz generating series (`tsum` form) in a
complete normed field `𝕜`. -/
theorem tsum_symQPoly_two_shift_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1)
    (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) (n m : ℕ) :
    (∑' k : ℕ,
        t ^ k / TauCeti.qPochhammer q q k *
          symQPoly q ![a, b] (n + k) * symQPoly q ![c, d] (m + k)) =
      (TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
          (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
            TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) *
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
          QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
            (TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
              TauCeti.qPochhammer (b * d * t) q (r + s) /
              TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s)) *
            a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s) :=
  (hasSum_symQPoly_two_shift_mul hq hac had hbc hbd n m).tsum_eq

/-- Double Carlitz generating series (`HasSum` form) for Rogers--Szegő polynomials: when
$\lVert q \rVert < 1$ and $\lVert t \rVert, \lVert x t \rVert, \lVert y t \rVert,
\lVert x y t \rVert < 1$,
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} w_{n + k}(x \mid q) w_{m + k}(y \mid q) =
\frac{(x y t^2; q)_\infty}{(t; q)_\infty (x t; q)_\infty (y t; q)_\infty (x y t; q)_\infty}
\sum_{r = 0}^n \sum_{s = 0}^m \binom{n}{r}_q \binom{m}{s}_q \frac{(x t; q)_r (y t; q)_s
(x y t; q)_{r + s}}{(x y t^2; q)_{r + s}} x^{n - r} y^{m - s}$. -/
theorem hasSum_rogersSzego_shift_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t x y : 𝕜}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (hxt : ‖x * t‖ < 1) (hyt : ‖y * t‖ < 1)
    (hxyt : ‖x * y * t‖ < 1) (n m : ℕ) :
    HasSum
      (fun k : ℕ ↦
        t ^ k / TauCeti.qPochhammer q q k * rogersSzego q x (n + k) * rogersSzego q y (m + k))
      ((TauCeti.qPochhammerInf (x * y * t ^ 2) q /
          (TauCeti.qPochhammerInf t q * TauCeti.qPochhammerInf (y * t) q *
            TauCeti.qPochhammerInf (x * t) q * TauCeti.qPochhammerInf (x * y * t) q)) *
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
          QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
            (TauCeti.qPochhammer (x * t) q r * TauCeti.qPochhammer (y * t) q s *
              TauCeti.qPochhammer (x * y * t) q (r + s) /
              TauCeti.qPochhammer (x * y * t ^ 2) q (r + s)) *
            x ^ (n - r) * y ^ (m - s)) := by
  have h := hasSum_symQPoly_two_shift_mul hq
    (a := 1) (b := x) (c := 1) (d := y) (t := t)
    (by simpa using ht) (by simpa using hyt) (by simpa using hxt) (by simpa using hxyt) n m
  simpa only [one_mul, mul_one, one_pow, symQPoly_two_one_left] using h

/-- Generating series (`HasSum` form) for $w_k(1 \mid q)^2$ when $\lVert q \rVert < 1$ and
$\lVert t \rVert < 1$:
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} w_k(1 \mid q)^2 =
\frac{(t^2; q)_\infty}{(t; q)_\infty^4}$. -/
theorem hasSum_rogersSzego_one_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t : 𝕜}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    HasSum (fun k : ℕ ↦ t ^ k / TauCeti.qPochhammer q q k * rogersSzego q 1 k ^ 2)
      (TauCeti.qPochhammerInf (t ^ 2) q / TauCeti.qPochhammerInf t q ^ 4) := by
  have h1t : ‖(1 : 𝕜) * t‖ < 1 := by simpa using ht
  have h11t : ‖(1 : 𝕜) * 1 * t‖ < 1 := by simpa using ht
  have h := hasSum_rogersSzego_shift_mul hq ht h1t h1t h11t 0 0
  have heq :
      (fun k : ℕ ↦ t ^ k / TauCeti.qPochhammer q q k * rogersSzego q 1 (0 + k) *
        rogersSzego q 1 (0 + k)) =
      (fun k : ℕ ↦ t ^ k / TauCeti.qPochhammer q q k * rogersSzego q 1 k ^ 2) := by
    ext k; simp [sq, mul_assoc]
  rw [heq] at h
  simpa [pow_succ] using h

/-- Generating series (`tsum` form) for $w_k(1 \mid q)^2$ when $\lVert q \rVert < 1$ and
$\lVert t \rVert < 1$. -/
theorem tsum_rogersSzego_one_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t : 𝕜}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    (∑' k : ℕ, t ^ k / TauCeti.qPochhammer q q k * rogersSzego q 1 k ^ 2) =
      TauCeti.qPochhammerInf (t ^ 2) q / TauCeti.qPochhammerInf t q ^ 4 :=
  (hasSum_rogersSzego_one_sq hq ht).tsum_eq



end CarlitzSeries

end Papers.arxiv_1112_4830
