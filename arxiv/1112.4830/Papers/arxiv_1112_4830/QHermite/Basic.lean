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

public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# $q$-Binomials, Positivity, and Rogers--Szegő Polynomials

$q$-binomial quotient formula, $q = 0$ specializations, strict positivity on $(-1, 1)$ over
$\mathbb{R}$, characteristic-free $q$-trinomial and absorption identities, uniform norm bounds for
$\lVert q \rVert < 1$, and Rogers--Szegő polynomials $w_n(x \mid q)$ for `arXiv:1112.4830v3`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.qBinom_eq_ite_qPochhammer_div`,
  `Papers.arxiv_1112_4830.qPochhammer_pos_of_abs_lt_one`,
  `Papers.arxiv_1112_4830.qPochhammerInf_pos_of_abs_lt_one`,
  `Papers.arxiv_1112_4830.qBinom_mul_qBinom`,
  `Papers.arxiv_1112_4830.exists_norm_qBinom_le`.
* `Papers.arxiv_1112_4830.extendZero`, `Papers.arxiv_1112_4830.rogersSzegoPoly`,
  `Papers.arxiv_1112_4830.rogersSzego`, `Papers.arxiv_1112_4830.norm_rogersSzego_le_one`,
  `Papers.arxiv_1112_4830.rogersSzego_one_le_mul_succ`,
  `Papers.arxiv_1112_4830.sum_range_triangular_swap`.

## Source correspondence

Corresponds to Section 1.2 (lines 156--229) of `main.tex` (`arXiv:1112.4830v3`):

* Eq. (1.1) (lines 188--196) and Remark 1 (lines 201--219):
  `qBinom_eq_ite_qPochhammer_div`, `qInt_zero_left`, `qFactorial_zero_left`,
  `qBinom_zero_left_of_le`, `qBinom_zero_left`.
* Eq. (1.2) (lines 224--229): `rogersSzegoPoly`, `rogersSzego`, `eval_rogersSzegoPoly`,
  `extendZero_rogersSzego_neg_one`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 1: $q$-binomials, $q$-Pochhammer positivity on $(-1, 1)$, and uniform bounds -/

section QBinomialsAndPositivity

/-- Piecewise $q$-Pochhammer quotient formula for Gaussian $q$-binomial coefficients in a normed
field `𝕜` when $\lVert q \rVert < 1$: $\binom{n}{k}_q = \frac{(q; q)_n}{(q; q)_{n - k} (q; q)_k}$
for $k \le n$ and $0$ otherwise. -/
theorem qBinom_eq_ite_qPochhammer_div {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (n k : ℕ) :
    QAnalogue.qBinom q n k =
      if k ≤ n then
        TauCeti.qPochhammer q q n /
          (TauCeti.qPochhammer q q (n - k) * TauCeti.qPochhammer q q k)
      else 0 := by
  split_ifs with hk
  · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hk, mul_comm]
  · exact QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge hk)

/-- Specialization of $[n]_q$ at $q = 0$ in any semiring `R`: $[0]_0 = 0$ and $[n]_0 = 1$ for
$n \ge 1$. -/
theorem qInt_zero_left {R : Type*} [Semiring R] (n : ℕ) :
    QAnalogue.qInt (0 : R) n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp
  | succ n => simp [QAnalogue.qInt_succ']

/-- Specialization of $[n]_q!$ at $q = 0$ in any semiring `R`: $[n]_0! = 1$ for all $n \in
\mathbb{N}$. -/
@[scoped simp, scoped grind =]
theorem qFactorial_zero_left {R : Type*} [Semiring R] (n : ℕ) :
    QAnalogue.qFactorial (0 : R) n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [QAnalogue.qFactorial_succ, ih, qInt_zero_left]

/-- Specialization of $\binom{n}{k}_q$ at $q = 0$ for $k \le n$ in any semiring `R`:
$\binom{n}{k}_0 = 1$. -/
theorem qBinom_zero_left_of_le {R : Type*} [Semiring R] {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom (0 : R) n k = 1 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add,
        ih (Nat.le_of_succ_le_succ hk)]

/-- Piecewise specialization of $\binom{n}{k}_q$ at $q = 0$ in any semiring `R`:
$\binom{n}{k}_0 = 1$ if $k \le n$ and $0$ otherwise. -/
theorem qBinom_zero_left {R : Type*} [Semiring R] (n k : ℕ) :
    QAnalogue.qBinom (0 : R) n k = if k ≤ n then 1 else 0 := by
  split_ifs with hk
  · exact qBinom_zero_left_of_le hk
  · exact QAnalogue.qBinom_eq_zero_of_lt 0 (Nat.lt_of_not_ge hk)

/-- Strict positivity $0 < (a; q)_m$ over $\mathbb{R}$ whenever $|q| < 1$ and $|a| < 1$ (covering
both $0 \le q < 1$ and $-1 < q < 0$). -/
theorem qPochhammer_pos_of_abs_lt_one {a q : ℝ} (hq : |q| < 1) (ha : |a| < 1) (m : ℕ) :
    0 < TauCeti.qPochhammer a q m := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_pos fun k _ ↦ ?_
  have hlt : |a * q ^ k| < 1 := by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ (abs_nonneg q) hq.le)).trans_lt ha
  linarith [(abs_lt.mp hlt).2]

/-- Strict positivity $0 < (q; q)_n$ over $\mathbb{R}$ whenever $|q| < 1$. -/
theorem qPochhammer_self_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    0 < TauCeti.qPochhammer q q n :=
  qPochhammer_pos_of_abs_lt_one hq hq n

/-- Strict positivity $0 < (a; q)_\infty$ over $\mathbb{R}$ whenever $|q| < 1$ and $|a| < 1$. -/
theorem qPochhammerInf_pos_of_abs_lt_one {a q : ℝ} (hq : |q| < 1) (ha : |a| < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have ha' : ‖a‖ < 1 := by rwa [Real.norm_eq_abs]
  have hnn : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq' a) fun m ↦
      (qPochhammer_pos_of_abs_lt_one hq ha m).le
  exact lt_of_le_of_ne hnn (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq' ha').symm

/-- Strict positivity $0 < [n]_q$ over $\mathbb{R}$ whenever $|q| < 1$ and $0 < n$. -/
theorem qInt_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) {n : ℕ} (hn : 0 < n) :
    0 < QAnalogue.qInt q n := by
  have h1 : 0 < 1 - q := by linarith [(abs_lt.mp hq).2]
  have hqn : |q ^ n| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq hn.ne'
  have h2 : 0 < 1 - q ^ n := by linarith [(abs_lt.mp hqn).2]
  have hmul := QAnalogue.one_sub_mul_qInt q n
  by_contra! hle
  have hnp : (1 - q) * QAnalogue.qInt q n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le hle
  linarith

/-- Strict positivity $0 < [n]_q!$ over $\mathbb{R}$ whenever $|q| < 1$. -/
theorem qFactorial_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    0 < QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ]
    exact mul_pos ih (qInt_pos_of_abs_lt_one hq (Nat.succ_pos n))

/-- Strict positivity $0 < \binom{n}{k}_q$ over $\mathbb{R}$ whenever $|q| < 1$ and $k \le n$. -/
theorem qBinom_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) {n k : ℕ} (hk : k ≤ n) :
    0 < QAnalogue.qBinom q n k := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq' hk]
  exact div_pos (qPochhammer_self_pos_of_abs_lt_one hq n)
    (mul_pos (qPochhammer_self_pos_of_abs_lt_one hq k)
      (qPochhammer_self_pos_of_abs_lt_one hq (n - k)))

/-- Nonnegativity $0 \le \binom{n}{k}_q$ over $\mathbb{R}$ whenever $|q| < 1$. -/
theorem qBinom_nonneg_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (n k : ℕ) :
    0 ≤ QAnalogue.qBinom q n k := by
  rcases le_or_gt k n with hk | hk
  · exact (qBinom_pos_of_abs_lt_one hq hk).le
  · rw [QAnalogue.qBinom_eq_zero_of_lt q hk]

/-- Characteristic-free $q$-trinomial identity
$\binom{n}{r}_q \binom{r}{m}_q = \binom{n}{m}_q \binom{n - m}{r - m}_q$ for $m \le r \le n$ in any
commutative ring `R`. -/
theorem qBinom_mul_qBinom {R : Type*} [CommRing R] (q : R) {n r m : ℕ} (hrm : m ≤ r)
    (hrn : r ≤ n) :
    QAnalogue.qBinom q n r * QAnalogue.qBinom q r m =
      QAnalogue.qBinom q n m * QAnalogue.qBinom q (n - m) (r - m) := by
  have hmn : m ≤ n := hrm.trans hrn
  have hsub : r - m ≤ n - m := Nat.sub_le_sub_right hrn m
  have hsub2 : n - m - (r - m) = n - r := by omega
  have hreg : IsRegular (QAnalogue.polyQFactorial R m * QAnalogue.polyQFactorial R (r - m) *
      QAnalogue.polyQFactorial R (n - r)) :=
    ((QAnalogue.isRegular_polyQFactorial R m).mul
      (QAnalogue.isRegular_polyQFactorial R (r - m))).mul
      (QAnalogue.isRegular_polyQFactorial R (n - r))
  have hpoly : QAnalogue.polyQBinom R n r * QAnalogue.polyQBinom R r m =
      QAnalogue.polyQBinom R n m * QAnalogue.polyQBinom R (n - m) (r - m) := by
    apply hreg.right
    simp only [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def]
    calc
      QAnalogue.qBinom (Polynomial.X : Polynomial R) n r *
            QAnalogue.qBinom Polynomial.X r m *
            (QAnalogue.qFactorial Polynomial.X m * QAnalogue.qFactorial Polynomial.X (r - m) *
              QAnalogue.qFactorial Polynomial.X (n - r))
          = QAnalogue.qBinom (Polynomial.X : Polynomial R) n r *
              (QAnalogue.qBinom Polynomial.X r m * QAnalogue.qFactorial Polynomial.X m *
                QAnalogue.qFactorial Polynomial.X (r - m)) *
              QAnalogue.qFactorial Polynomial.X (n - r) := by ring
      _ = QAnalogue.qFactorial (Polynomial.X : Polynomial R) n := by
            rw [QAnalogue.qBinom_mul_qFactorial_mul_qFactorial _ hrm,
              QAnalogue.qBinom_mul_qFactorial_mul_qFactorial _ hrn]
      _ = QAnalogue.qBinom (Polynomial.X : Polynomial R) n m *
            QAnalogue.qFactorial Polynomial.X m *
            (QAnalogue.qBinom Polynomial.X (n - m) (r - m) *
              QAnalogue.qFactorial Polynomial.X (r - m) *
              QAnalogue.qFactorial Polynomial.X (n - m - (r - m))) := by
            rw [QAnalogue.qBinom_mul_qFactorial_mul_qFactorial _ hsub,
              QAnalogue.qBinom_mul_qFactorial_mul_qFactorial _ hmn]
      _ = QAnalogue.qBinom (Polynomial.X : Polynomial R) n m *
            QAnalogue.qBinom Polynomial.X (n - m) (r - m) *
            (QAnalogue.qFactorial Polynomial.X m * QAnalogue.qFactorial Polynomial.X (r - m) *
              QAnalogue.qFactorial Polynomial.X (n - r)) := by rw [hsub2]; ring
  simpa only [Polynomial.eval_mul, QAnalogue.eval_polyQBinom] using
    congrArg (Polynomial.eval q) hpoly

/-- Characteristic-free $q$-binomial absorption identity
$(1 - q^{r + 1}) \binom{r}{i}_q = (1 - q^{i + 1}) \binom{r + 1}{i + 1}_q$ in any commutative ring
`R`. -/
theorem one_sub_pow_mul_qBinom {R : Type*} [CommRing R] (q : R) (r i : ℕ) :
    (1 - q ^ (r + 1)) * QAnalogue.qBinom q r i =
      (1 - q ^ (i + 1)) * QAnalogue.qBinom q (r + 1) (i + 1) := by
  calc
    (1 - q ^ (r + 1)) * QAnalogue.qBinom q r i
        = (1 - q) * (QAnalogue.qInt q (r + 1) * QAnalogue.qBinom q r i) := by
          rw [← mul_assoc, QAnalogue.one_sub_mul_qInt]
    _ = (1 - q) * (QAnalogue.qBinom q (r + 1) (i + 1) * QAnalogue.qInt q (i + 1)) := by
          rw [QAnalogue.qBinom_succ_mul_qInt]
    _ = ((1 - q) * QAnalogue.qInt q (i + 1)) * QAnalogue.qBinom q (r + 1) (i + 1) := by ring
    _ = (1 - q ^ (i + 1)) * QAnalogue.qBinom q (r + 1) (i + 1) := by
          rw [QAnalogue.one_sub_mul_qInt]

/-- Norm bound on the inverse finite $q$-Pochhammer symbol $(q; q)_k^{-1}$ in a complete normed
field `𝕜` when $\lVert q \rVert < 1$. -/
theorem norm_inv_qPochhammer_self_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
  have hinv : (TauCeti.qPochhammer q q k)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ k) q / TauCeti.qPochhammerInf q q := by
    rw [hfac]
    field_simp [left_ne_zero_of_mul (hfac ▸ hinf), right_ne_zero_of_mul (hfac ▸ hinf)]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hqk : ‖q * q ^ k‖ ≤ ‖q‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
  have h1 : ‖1 - q * q ^ k‖ ≤ 2 :=
    (norm_sub_le (1 : 𝕜) (q * q ^ k)).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖q * q ^ k‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg q) (hqk.trans hq.le)) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q * q ^ k)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))

/-- Uniform norm bound on Gaussian $q$-binomial coefficients in a complete normed field `𝕜` when
$\lVert q \rVert < 1$: there exists $C \ge 1$ such that $\lVert \binom{n}{k}_q \rVert \le C$ for
all $n, k \in \mathbb{N}$. -/
theorem exists_norm_qBinom_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n k : ℕ, ‖QAnalogue.qBinom q n k‖ ≤ C := by
  let M : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  let B : ℝ := 2 * M / ‖TauCeti.qPochhammerInf q q‖
  refine ⟨max 1 (M * B ^ 2), le_max_left _ _, fun n k ↦ ?_⟩
  rcases le_or_gt k n with hk | hk
  · refine (le_max_right 1 (M * B ^ 2)).trans' ?_
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hk, div_eq_mul_inv, mul_inv,
      norm_mul, norm_mul, sq]
    have hB0 : 0 ≤ B := by dsimp only [B, M]; positivity
    exact mul_le_mul (QCalculus.norm_qPochhammer_le_exp q hq n)
      (mul_le_mul (norm_inv_qPochhammer_self_le hq k) (norm_inv_qPochhammer_self_le hq (n - k))
        (norm_nonneg _) hB0)
      (by positivity) (Real.exp_nonneg _)
  · rw [QAnalogue.qBinom_eq_zero_of_lt q hk, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

end QBinomialsAndPositivity

/-! ### Part 2: Rogers--Szegő polynomials -/

section RogersSzego

/-- The Rogers--Szegő polynomial $w_n(X \mid q) = \sum_{k = 0}^n \binom{n}{k}_q X^k \in R[X]$ over
a commutative ring `R`. -/
noncomputable def rogersSzegoPoly {R : Type*} [CommRing R] (q : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (QAnalogue.qBinom q n k) * Polynomial.X ^ k

/-- Explicit finite-sum unfolding of `rogersSzegoPoly`. -/
theorem rogersSzegoPoly_def {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    rogersSzegoPoly q n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (QAnalogue.qBinom q n k) * Polynomial.X ^ k :=
  rfl

/-- Evaluated Rogers--Szegő polynomial $w_n(x \mid q) = \sum_{k = 0}^n \binom{n}{k}_q x^k$ over a
commutative ring `R`. -/
def rogersSzego {R : Type*} [CommRing R] (q x : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k

/-- Explicit finite-sum unfolding of `rogersSzego`. -/
theorem rogersSzego_def {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    rogersSzego q x n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k :=
  rfl

/-- Evaluating `rogersSzegoPoly q n` at $x \in R$ yields `rogersSzego q x n`. -/
@[simp, grind =]
theorem eval_rogersSzegoPoly {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    (rogersSzegoPoly q n).eval x = rogersSzego q x n := by
  change Polynomial.evalRingHom x (rogersSzegoPoly q n) = rogersSzego q x n
  rw [rogersSzegoPoly_def, rogersSzego_def, map_sum]
  simp

/-- Ring homomorphisms commute with `rogersSzego`. -/
theorem map_rogersSzego {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q x : R) (n : ℕ) :
    f (rogersSzego q x n) = rogersSzego (f q) (f x) n := by
  simp [rogersSzego_def, QAnalogue.map_qBinom]

/-- Base value $w_0(x \mid q) = 1$ of the Rogers--Szegő polynomial. -/
@[simp, grind =]
theorem rogersSzego_zero {R : Type*} [CommRing R] (q x : R) : rogersSzego q x 0 = 1 := by
  simp [rogersSzego_def]

/-- Specialization $w_n(1 \mid q) = \sum_{k = 0}^n \binom{n}{k}_q$ at $x = 1$. -/
theorem rogersSzego_one_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    rogersSzego q 1 n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k := by
  simp [rogersSzego_def]

/-- Zero-extension of a natural-number-indexed sequence to `ℤ`: equals `f n.toNat` for `0 ≤ n`
and `0` for `n < 0`. -/
def extendZero {R : Type*} [Zero R] (f : ℕ → R) (n : ℤ) : R :=
  if 0 ≤ n then f n.toNat else 0

/-- Evaluation of `extendZero` at a nonnegative integer `n : ℕ`. -/
@[simp, grind =]
theorem extendZero_natCast {R : Type*} [Zero R] (f : ℕ → R) (n : ℕ) :
    extendZero f (n : ℤ) = f n := by
  simp [extendZero]

/-- Evaluation of `extendZero` at `0 : ℤ`. -/
@[simp, grind =]
theorem extendZero_zero {R : Type*} [Zero R] (f : ℕ → R) :
    extendZero f 0 = f 0 := by
  simp [extendZero]

/-- Vanishing of `extendZero` at negative integer indices. -/
@[simp, grind =]
theorem extendZero_of_neg {R : Type*} [Zero R] (f : ℕ → R) {n : ℤ} (hn : n < 0) :
    extendZero f n = 0 := by
  simp [extendZero, not_le.mpr hn]

/-- Boundary convention $w_{-1}(x \mid q) = 0$ via `extendZero`. -/
theorem extendZero_rogersSzego_neg_one {R : Type*} [CommRing R] (q x : R) :
    extendZero (rogersSzego q x) (-1) = 0 :=
  extendZero_of_neg _ (by omega)

/-- Strict positivity $0 < w_n(1 \mid q)$ over $\mathbb{R}$ whenever $|q| < 1$. -/
theorem rogersSzego_one_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    0 < rogersSzego q 1 n := by
  rw [rogersSzego_one_right]
  exact Finset.sum_pos
    (fun k hk ↦ qBinom_pos_of_abs_lt_one hq (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))

/-- Unit-disk norm bound $\lVert w_n(z \mid q) \rVert \le w_n(1 \mid q)$ for real $|q| < 1$ and
complex $\lVert z \rVert \le 1$. -/
theorem norm_rogersSzego_le_one {q : ℝ} (hq : |q| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖rogersSzego (q : ℂ) z n‖ ≤ rogersSzego q 1 n := by
  rw [rogersSzego_def, rogersSzego_one_right]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hmap : QAnalogue.qBinom (q : ℂ) n k = ((QAnalogue.qBinom q n k : ℝ) : ℂ) :=
    (QAnalogue.map_qBinom Complex.ofRealHom q n k).symm
  have hnn : 0 ≤ QAnalogue.qBinom q n k := qBinom_nonneg_of_abs_lt_one hq n k
  rw [norm_mul, hmap, Complex.norm_real, Real.norm_of_nonneg hnn, norm_pow]
  exact mul_le_of_le_one_right hnn (pow_le_one₀ (norm_nonneg z) hz)

/-- Unit-interval absolute-value bound $|w_n(x \mid q)| \le w_n(1 \mid q)$ for real $|q| < 1$ and
$|x| \le 1$. -/
theorem abs_rogersSzego_le_one {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) (n : ℕ) :
    |rogersSzego q x n| ≤ rogersSzego q 1 n := by
  have hz : ‖(x : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := norm_rogersSzego_le_one hq hz n
  have hmap : rogersSzego (q : ℂ) (x : ℂ) n = ((rogersSzego q x n : ℝ) : ℂ) :=
    (map_rogersSzego Complex.ofRealHom q x n).symm
  rwa [hmap, Complex.norm_real, Real.norm_eq_abs] at h

/-- Linear growth bound on $w_n(1 \mid q)$ for $|q| < 1$: there exists $C \ge 1$ such that
$w_n(1 \mid q) \le C (n + 1)$ for all $n \in \mathbb{N}$. -/
theorem rogersSzego_one_le_mul_succ {q : ℝ} (hq : |q| < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, rogersSzego q 1 n ≤ C * (n + 1 : ℝ) := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  obtain ⟨C, hC1, hC⟩ := exists_norm_qBinom_le hq'
  refine ⟨C, hC1, fun n ↦ ?_⟩
  rw [rogersSzego_one_right]
  calc
    (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k)
        ≤ ∑ _ ∈ Finset.range (n + 1), C := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC n k)
    _ = C * (n + 1 : ℝ) := by simp [mul_comm]

end RogersSzego

/-- Triangular summation exchange $\sum_{k = 0}^n \sum_{j = 0}^k F(k, j) =
\sum_{j = 0}^n \sum_{s = 0}^{n - j} F(j + s, j)$ in any additive commutative monoid `M`. -/
theorem sum_range_triangular_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), F k j) =
      ∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - j + 1), F (j + s) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), ih, Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ _ (n + 1), Nat.sub_self, Finset.sum_range_one, add_zero, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 : n + 1 - j + 1 = (n - j + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ _ (n - j + 1), show j + (n - j + 1) = n + 1 by omega]


end Papers.arxiv_1112_4830
