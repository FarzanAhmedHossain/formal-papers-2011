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
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Continuous $q$-Hermite Polynomials

Continuous $q$-Hermite polynomials `contQHermitePoly` and `contQHermite`, three-term recurrence,
trigonometric representation via `rogersSzego`, $[-1, 1]$ supremum bound, Chebyshev $U_n$
specialization at $q = 0$, rescaled limit $q \to 1^-$ to the probabilists' Hermite polynomials
`Polynomial.hermite`, and the Rogers--Carlitz linearization formula for `arXiv:1112.4830v3`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.contQHermitePoly`, `Papers.arxiv_1112_4830.contQHermite`,
  `Papers.arxiv_1112_4830.contQHermite_cos_eq`,
  `Papers.arxiv_1112_4830.abs_contQHermite_le_rogersSzego_one`,
  `Papers.arxiv_1112_4830.contQHermitePoly_zero_eq_chebyshevU`,
  `Papers.arxiv_1112_4830.rescaledContQHermite`,
  `Papers.arxiv_1112_4830.tendsto_rescaledContQHermite_nhdsLT_one`,
  `Papers.arxiv_1112_4830.contQHermitePoly_mul`, `Papers.arxiv_1112_4830.contQHermite_mul`.

## Source correspondence

Corresponds to Section 1.2 (lines 231--297) of `main.tex` (`arXiv:1112.4830v3`):

* Eqs. (1.3)--(1.4) and uniform $[-1, 1]$ bound (lines 231--252):
  `contQHermitePoly`, `contQHermite`, `contQHermite_succ_succ`, `contQHermite_succ_eq_extendZero`,
  `extendZero_contQHermite_neg_one`, `symQPoly_two_exp_I_eq_contQHermite`, `contQHermite_cos_eq`,
  `abs_contQHermite_le_rogersSzego_one`.
* Remark 2 (lines 254--274): `contQHermitePoly_zero_eq_chebyshevU`,
  `contQHermite_zero_left_eq_chebyshevU`, `rescaledContQHermite`, `rescaledContQHermite_succ_succ`,
  `tendsto_rescaledContQHermite_nhdsLT_one`.
* Eq. (1.6) (lines 288--297): `contQHermitePoly_mul`, `contQHermite_mul`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 4: Continuous $q$-Hermite polynomials -/

section ContinuousQHermite

/-- The continuous $q$-Hermite polynomial $h_n(X \mid q) \in R[X]$ over a commutative ring `R`,
defined by $h_0 = 1$, $h_1 = 2 X$, and $h_{n + 2} = 2 X h_{n + 1} - (1 - q^{n + 1}) h_n$. -/
noncomputable def contQHermitePoly {R : Type*} [CommRing R] (q : R) : ℕ → Polynomial R
  | 0 => 1
  | 1 => 2 * Polynomial.X
  | n + 2 =>
    2 * Polynomial.X * contQHermitePoly q (n + 1) -
      Polynomial.C (1 - q ^ (n + 1)) * contQHermitePoly q n

/-- Base polynomial $h_0(X \mid q) = 1$. -/
@[simp, grind =]
theorem contQHermitePoly_zero {R : Type*} [CommRing R] (q : R) :
    contQHermitePoly q 0 = 1 :=
  rfl

/-- Degree-one polynomial $h_1(X \mid q) = 2 X$. -/
@[simp, grind =]
theorem contQHermitePoly_one {R : Type*} [CommRing R] (q : R) :
    contQHermitePoly q 1 = 2 * Polynomial.X :=
  rfl

/-- Three-term polynomial recurrence for `contQHermitePoly`. -/
theorem contQHermitePoly_succ_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    contQHermitePoly q (n + 2) =
      2 * Polynomial.X * contQHermitePoly q (n + 1) -
        Polynomial.C (1 - q ^ (n + 1)) * contQHermitePoly q n :=
  rfl

/-- Evaluated continuous $q$-Hermite polynomial $h_n(x \mid q)$ over a commutative ring `R`. -/
noncomputable def contQHermite {R : Type*} [CommRing R] (q x : R) (n : ℕ) : R :=
  (contQHermitePoly q n).eval x

/-- Defining evaluation formula for `contQHermite`. -/
theorem contQHermite_def {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    contQHermite q x n = (contQHermitePoly q n).eval x :=
  rfl

/-- Evaluating `contQHermitePoly q n` at $x \in R$ yields `contQHermite q x n`. -/
@[simp, grind =]
theorem eval_contQHermitePoly {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    (contQHermitePoly q n).eval x = contQHermite q x n :=
  rfl

/-- Base value $h_0(x \mid q) = 1$. -/
@[simp, grind =]
theorem contQHermite_zero {R : Type*} [CommRing R] (q x : R) :
    contQHermite q x 0 = 1 := by
  simp [contQHermite_def]

/-- Degree-one evaluation $h_1(x \mid q) = 2 x$. -/
@[simp, grind =]
theorem contQHermite_one {R : Type*} [CommRing R] (q x : R) :
    contQHermite q x 1 = 2 * x := by
  simp [contQHermite_def]

/-- Three-term recurrence $h_{n + 2}(x \mid q) = 2 x h_{n + 1}(x \mid q) - (1 - q^{n + 1})
h_n(x \mid q)$ for evaluated continuous $q$-Hermite polynomials. -/
theorem contQHermite_succ_succ {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    contQHermite q x (n + 2) =
      2 * x * contQHermite q x (n + 1) - (1 - q ^ (n + 1)) * contQHermite q x n := by
  simp only [← eval_contQHermitePoly, contQHermitePoly_succ_succ]
  simp

/-- Ring homomorphisms commute with `contQHermitePoly`. -/
theorem map_contQHermitePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R)
    (n : ℕ) :
    (contQHermitePoly q n).map f = contQHermitePoly (f q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 => simp [contQHermitePoly_succ_succ, ih1, ih2]

/-- Ring homomorphisms commute with `contQHermite`. -/
theorem map_contQHermite {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q x : R) (n : ℕ) :
    f (contQHermite q x n) = contQHermite (f q) (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [map_ofNat]
  | more n ih1 ih2 => simp [contQHermite_succ_succ, ih1, ih2, map_ofNat]

/-- Boundary convention $h_{-1}(x \mid q) = 0$ via `extendZero`. -/
theorem extendZero_contQHermite_neg_one {R : Type*} [CommRing R] (q x : R) :
    extendZero (contQHermite q x) (-1) = 0 :=
  extendZero_of_neg _ (by omega)

/-- Uniform three-term recurrence $h_{n + 1}(x \mid q) = 2 x h_n(x \mid q) - (1 - q^n)
h_{n - 1}(x \mid q)$ valid for all $n \in \mathbb{N}$ via `extendZero`. -/
theorem contQHermite_succ_eq_extendZero {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    contQHermite q x (n + 1) =
      2 * x * contQHermite q x n -
        (1 - q ^ n) * extendZero (contQHermite q x) ((n : ℤ) - 1) := by
  cases n with
  | zero => simp
  | succ n => simp [contQHermite_succ_succ]

/-- Bivariate symmetric $q$-polynomial representation of continuous $q$-Hermite polynomials on the
unit circle: $S_n^{(2)}(e^{i \theta}, e^{-i \theta} \mid q) = h_n(\cos \theta \mid q)$. -/
theorem symQPoly_two_exp_I_eq_contQHermite (q θ : ℝ) (n : ℕ) :
    symQPoly (q : ℂ) ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] n =
      ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) := by
  let u : ℂ := Complex.exp (θ * Complex.I)
  let v : ℂ := Complex.exp (-(θ * Complex.I))
  have huv_add : u + v = 2 * (Real.cos θ : ℂ) := by
    dsimp only [u, v]
    have hneg : -(θ * Complex.I) = -(θ : ℂ) * Complex.I := by ring
    rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  have huv_mul : u * v = 1 := by
    dsimp only [u, v]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [symQPoly_two_eq, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [QAnalogue.qBinom_zero_right, pow_zero, one_mul, Nat.sub_zero, pow_one,
      QAnalogue.qBinom_self, Nat.sub_self, mul_one, contQHermite_one]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination huv_add
  | more n ih1 ih2 =>
    rw [symQPoly_two_recurrence, huv_add, huv_mul, mul_one, ih1, ih2, contQHermite_succ_succ,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

/-- Trigonometric Rogers--Szegő representation of continuous $q$-Hermite polynomials:
$h_n(\cos \theta \mid q) = e^{i n \theta} w_n(e^{-2 i \theta} \mid q)$. -/
theorem contQHermite_cos_eq (q θ : ℝ) (n : ℕ) :
    ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) =
      Complex.exp (n * θ * Complex.I) *
        rogersSzego (q : ℂ) (Complex.exp (-2 * θ * Complex.I)) n := by
  rw [← symQPoly_two_exp_I_eq_contQHermite, symQPoly_two_comm, symQPoly_two_eq, rogersSzego_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    show QAnalogue.qBinom (q : ℂ) n k * Complex.exp ((k : ℂ) * -(θ * Complex.I)) *
        Complex.exp (((n - k : ℕ) : ℂ) * (θ * Complex.I)) =
      QAnalogue.qBinom (q : ℂ) n k *
        (Complex.exp ((k : ℂ) * -(θ * Complex.I)) *
          Complex.exp (((n - k : ℕ) : ℂ) * (θ * Complex.I))) by ring,
    ← Complex.exp_add,
    show Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
        (QAnalogue.qBinom (q : ℂ) n k * Complex.exp ((k : ℂ) * (-2 * (θ : ℂ) * Complex.I))) =
      QAnalogue.qBinom (q : ℂ) n k *
        (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((k : ℂ) * (-2 * (θ : ℂ) * Complex.I))) by ring,
    ← Complex.exp_add, Nat.cast_sub hkn]
  congr 2; ring

/-- Uniform bound $|h_n(x \mid q)| \le w_n(1 \mid q)$ on $[-1, 1]$ for real $|q| < 1$. -/
theorem abs_contQHermite_le_rogersSzego_one {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) (n : ℕ) :
    |contQHermite q x n| ≤ rogersSzego q 1 n := by
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  let θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx1 hx2
  have hnorm1 : ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I ((n : ℝ) * θ)
  have hnorm2 : ‖Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ ≤ 1 := by
    have heq : ‖Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ = 1 := by
      simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (-2 * θ)
    exact heq.le
  calc
    |contQHermite q x n|
        = ‖((contQHermite q (Real.cos θ) n : ℝ) : ℂ)‖ := by
          rw [hcos, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ *
          ‖rogersSzego (q : ℂ) (Complex.exp (-2 * (θ : ℂ) * Complex.I)) n‖ := by
          rw [contQHermite_cos_eq, norm_mul]
    _ ≤ rogersSzego q 1 n := by
          rw [hnorm1, one_mul]
          exact norm_rogersSzego_le_one hq hnorm2 n

/-- At $q = 0$, the continuous $q$-Hermite polynomial $h_n(X \mid 0)$ equals the $n$-th Chebyshev
polynomial of the second kind $U_n(X)$ in any commutative ring `R`. -/
theorem contQHermitePoly_zero_eq_chebyshevU {R : Type*} [CommRing R] (n : ℕ) :
    contQHermitePoly (0 : R) n = Polynomial.Chebyshev.U R (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [contQHermitePoly_succ_succ, zero_pow (Nat.succ_ne_zero n), sub_zero, map_one, one_mul, ih1,
      ih2]
    push_cast; rw [Polynomial.Chebyshev.U_add_two]

/-- Evaluated $q = 0$ specialization $h_n(x \mid 0) = U_n(x)$ in any commutative ring `R`. -/
theorem contQHermite_zero_left_eq_chebyshevU {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    contQHermite (0 : R) x n = (Polynomial.Chebyshev.U R (n : ℤ)).eval x := by
  rw [contQHermite_def, contQHermitePoly_zero_eq_chebyshevU]

/-- Rescaled continuous $q$-Hermite polynomial
$H_n(x \mid q) = h_n(x \sqrt{1 - q} / 2 \mid q) / (1 - q)^{n / 2}$ over $\mathbb{R}$. -/
noncomputable def rescaledContQHermite (q x : ℝ) (n : ℕ) : ℝ :=
  contQHermite q (x * Real.sqrt (1 - q) / 2) n / Real.sqrt (1 - q) ^ n

/-- Defining quotient formula for `rescaledContQHermite`. -/
theorem rescaledContQHermite_def (q x : ℝ) (n : ℕ) :
    rescaledContQHermite q x n =
      contQHermite q (x * Real.sqrt (1 - q) / 2) n / Real.sqrt (1 - q) ^ n :=
  rfl

/-- Base value $H_0(x \mid q) = 1$ for `rescaledContQHermite`. -/
@[simp, grind =]
theorem rescaledContQHermite_zero (q x : ℝ) : rescaledContQHermite q x 0 = 1 := by
  simp [rescaledContQHermite_def]

/-- Degree-one evaluation $H_1(x \mid q) = x$ for $q < 1$. -/
theorem rescaledContQHermite_one {q : ℝ} (hq : q < 1) (x : ℝ) :
    rescaledContQHermite q x 1 = x := by
  have hs : Real.sqrt (1 - q) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr hq)
  rw [rescaledContQHermite_def, contQHermite_one, pow_one]
  field_simp [hs]

/-- Three-term recurrence $H_{n + 2}(x \mid q) = x H_{n + 1}(x \mid q) - [n + 1]_q H_n(x \mid q)$
for $q < 1$. -/
theorem rescaledContQHermite_succ_succ {q : ℝ} (hq : q < 1) (x : ℝ) (n : ℕ) :
    rescaledContQHermite q x (n + 2) =
      x * rescaledContQHermite q x (n + 1) -
        QAnalogue.qInt q (n + 1) * rescaledContQHermite q x n := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hs : Real.sqrt (1 - q) ≠ 0 := Real.sqrt_ne_zero'.mpr h1q
  have hsq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1q.le
  have hqn : 1 - q ^ (n + 1) = Real.sqrt (1 - q) ^ 2 * QAnalogue.qInt q (n + 1) := by
    rw [hsq, QAnalogue.one_sub_mul_qInt]
  rw [rescaledContQHermite_def, rescaledContQHermite_def, rescaledContQHermite_def,
    contQHermite_succ_succ, hqn, pow_succ _ (n + 1), pow_succ _ n]
  field_simp [hs, pow_ne_zero n hs]

/-- Left-hand limit $\lim_{q \to 1^-} H_n(x \mid q) = H_n(x)$ to the probabilists' Hermite
polynomial `Polynomial.hermite n` for every $x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem tendsto_rescaledContQHermite_nhdsLT_one (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ rescaledContQHermite q x n)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Polynomial.aeval x (Polynomial.hermite n))) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Polynomial.hermite_one, Polynomial.aeval_X]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (rescaledContQHermite_one hq x).symm
  | more n ih1 ih2 =>
    have hqInt : Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qInt q (n + 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((n + 1 : ℕ) : ℝ)) := by
      have hcont : Continuous (fun q : ℝ ↦ QAnalogue.qInt q (n + 1)) := by
        have haux : ∀ m : ℕ, Continuous (fun q : ℝ ↦ QAnalogue.qInt q m) := fun m ↦ by
          induction m with
          | zero =>
            simp_rw [QAnalogue.qInt_zero]
            exact continuous_const
          | succ m ihm =>
            simp_rw [QAnalogue.qInt_succ]
            exact ihm.add (continuous_pow m)
        exact haux (n + 1)
      simpa only [QAnalogue.qInt_one_left] using
        (hcont.continuousWithinAt (x := (1 : ℝ)) (s := Set.Iio 1)).tendsto
    have hval : Polynomial.aeval x (Polynomial.hermite (n + 2)) =
        x * Polynomial.aeval x (Polynomial.hermite (n + 1)) -
          ((n + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite n) := by
      rw [Polynomial.hermite_add_two, map_sub, map_mul, Polynomial.aeval_X, map_nsmul,
        nsmul_eq_mul]
    rw [hval]
    refine ((tendsto_const_nhds.mul ih2).sub (hqInt.mul ih1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (rescaledContQHermite_succ_succ hq x n).symm

private lemma contQHermitePoly_mul_range {R : Type*} [CommRing R] (q : R) (m n : ℕ) :
    contQHermitePoly q n * contQHermitePoly q m =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C
          (QAnalogue.qBinom q m j * QAnalogue.qBinom q n j * TauCeti.qPochhammer q q j) *
          contQHermitePoly q (n + m - 2 * j) := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero => simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    cases n with
    | zero => simp
    | succ k =>
      simp only [contQHermitePoly_one, QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero,
        mul_one, map_one, one_mul, Nat.mul_zero, Nat.sub_zero, QAnalogue.qBinom_self,
        QAnalogue.qBinom_one_right, TauCeti.qPochhammer_one, show k + 1 + 1 - 2 * 1 = k by omega]
      have hrec := contQHermitePoly_succ_succ q k
      have hqint : QAnalogue.qInt q (k + 1) * (1 - q) = 1 - q ^ (k + 1) := by
        rw [mul_comm, QAnalogue.one_sub_mul_qInt]
      rw [hqint]
      linear_combination -hrec
  | more m ih1 ih2 =>
    cases n with
    | zero =>
      rw [contQHermitePoly_zero, one_mul, Finset.sum_range_succ' _ (m + 2)]
      simp
    | succ k =>
      have hprod :
          contQHermitePoly q (k + 1) * contQHermitePoly q (m + 2) =
            contQHermitePoly q (k + 2) * contQHermitePoly q (m + 1) +
              Polynomial.C (1 - q ^ (k + 1)) *
                (contQHermitePoly q k * contQHermitePoly q (m + 1)) -
              Polynomial.C (1 - q ^ (m + 1)) *
                (contQHermitePoly q (k + 1) * contQHermitePoly q m) := by
        rw [contQHermitePoly_succ_succ q m, contQHermitePoly_succ_succ q k]; ring
      rw [hprod, ih2 (k + 2), ih2 k, ih1 (k + 1)]
      have h1 :
          (∑ j ∈ Finset.range (m + 2),
              Polynomial.C
                (QAnalogue.qBinom q (m + 1) j * QAnalogue.qBinom q (k + 2) j *
                  TauCeti.qPochhammer q q j) *
                contQHermitePoly q (k + 2 + (m + 1) - 2 * j)) =
            contQHermitePoly q (k + 1 + (m + 2)) +
              ∑ i ∈ Finset.range (m + 2),
                Polynomial.C
                  (QAnalogue.qBinom q (m + 1) (i + 1) * QAnalogue.qBinom q (k + 2) (i + 1) *
                    TauCeti.qPochhammer q q (i + 1)) *
                  contQHermitePoly q (k + m + 1 - 2 * i) := by
        rw [Finset.sum_range_succ' _ (m + 1), add_comm, Finset.sum_range_succ _ (m + 1),
          QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self (m + 1))]
        simp only [zero_mul, map_zero, add_zero, QAnalogue.qBinom_zero_right,
          TauCeti.qPochhammer_zero, mul_one, map_one, one_mul, Nat.mul_zero, Nat.sub_zero,
          show k + 2 + (m + 1) = k + 1 + (m + 2) by omega]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show k + 1 + (m + 2) - 2 * (i + 1) = k + m + 1 - 2 * i by omega]
      have h2 :
          Polynomial.C (1 - q ^ (k + 1)) *
              (∑ i ∈ Finset.range (m + 2),
                Polynomial.C
                  (QAnalogue.qBinom q (m + 1) i * QAnalogue.qBinom q k i *
                    TauCeti.qPochhammer q q i) *
                  contQHermitePoly q (k + (m + 1) - 2 * i)) =
            ∑ i ∈ Finset.range (m + 2),
              Polynomial.C
                ((1 - q ^ (k + 1)) *
                  (QAnalogue.qBinom q (m + 1) i * QAnalogue.qBinom q k i *
                    TauCeti.qPochhammer q q i)) *
                contQHermitePoly q (k + m + 1 - 2 * i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_assoc, ← map_mul, show k + (m + 1) = k + m + 1 by omega]
      have h3 :
          Polynomial.C (1 - q ^ (m + 1)) *
              (∑ i ∈ Finset.range (m + 1),
                Polynomial.C
                  (QAnalogue.qBinom q m i * QAnalogue.qBinom q (k + 1) i *
                    TauCeti.qPochhammer q q i) *
                  contQHermitePoly q (k + 1 + m - 2 * i)) =
            ∑ i ∈ Finset.range (m + 2),
              Polynomial.C
                ((1 - q ^ (m + 1)) *
                  (QAnalogue.qBinom q m i * QAnalogue.qBinom q (k + 1) i *
                    TauCeti.qPochhammer q q i)) *
                contQHermitePoly q (k + m + 1 - 2 * i) := by
        rw [Finset.sum_range_succ _ (m + 1),
          QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), zero_mul, zero_mul, mul_zero,
          map_zero, zero_mul, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_assoc, ← map_mul, show k + 1 + m = k + m + 1 by omega]
      rw [h1, h2, h3, Finset.sum_range_succ' _ (m + 2)]
      simp only [QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, mul_one, map_one, one_mul,
        Nat.mul_zero, Nat.sub_zero]
      rw [add_comm (∑ i ∈ Finset.range (m + 2), _) (contQHermitePoly q (k + 1 + (m + 2))),
        add_assoc, add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k + 1 + (m + 2) - 2 * (i + 1) = k + m + 1 - 2 * i by omega, ← add_mul, ← sub_mul,
        ← map_add, ← map_sub]
      congr 2
      have hk_abs := one_sub_pow_mul_qBinom q k i
      have hm_abs := one_sub_pow_mul_qBinom q m i
      have hpoch : TauCeti.qPochhammer q q (i + 1) =
          TauCeti.qPochhammer q q i * (1 - q ^ (i + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      rw [QAnalogue.qBinom_succ_succ q (k + 1) i, QAnalogue.qBinom_succ_succ q (m + 1) i, hpoch]
      linear_combination
        QAnalogue.qBinom q (m + 1) i * TauCeti.qPochhammer q q i * hk_abs -
          QAnalogue.qBinom q (k + 1) i * TauCeti.qPochhammer q q i * hm_abs

/-- Rogers--Carlitz linearization formula for continuous $q$-Hermite polynomials in $R[X]$ over any
commutative ring `R`:
$h_n(X \mid q) h_m(X \mid q) = \sum_{j = 0}^{\min(n, m)} \binom{m}{j}_q \binom{n}{j}_q (q; q)_j
h_{n + m - 2 j}(X \mid q)$. -/
theorem contQHermitePoly_mul {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    contQHermitePoly q n * contQHermitePoly q m =
      ∑ j ∈ Finset.range (min n m + 1),
        Polynomial.C
          (QAnalogue.qBinom q m j * QAnalogue.qBinom q n j * TauCeti.qPochhammer q q j) *
          contQHermitePoly q (n + m - 2 * j) := by
  rw [contQHermitePoly_mul_range q m n]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right n m)))
    fun j _ hj ↦ ?_).symm
  have hgt : min n m < j := by rw [Finset.mem_range] at hj; omega
  rcases le_total n m with hnm | hmn
  · have hnj : n < j := by rw [min_eq_left hnm] at hgt; exact hgt
    rw [QAnalogue.qBinom_eq_zero_of_lt q hnj, mul_zero, zero_mul, map_zero, zero_mul]
  · have hmj : m < j := by rw [min_eq_right hmn] at hgt; exact hgt
    rw [QAnalogue.qBinom_eq_zero_of_lt q hmj, zero_mul, zero_mul, map_zero, zero_mul]

/-- Evaluated Rogers--Carlitz linearization formula in any commutative ring `R`:
$h_n(x \mid q) h_m(x \mid q) = \sum_{j = 0}^{\min(n, m)} \binom{m}{j}_q \binom{n}{j}_q (q; q)_j
h_{n + m - 2 j}(x \mid q)$. -/
theorem contQHermite_mul {R : Type*} [CommRing R] (q x : R) (n m : ℕ) :
    contQHermite q x n * contQHermite q x m =
      ∑ j ∈ Finset.range (min n m + 1),
        QAnalogue.qBinom q m j * QAnalogue.qBinom q n j * TauCeti.qPochhammer q q j *
          contQHermite q x (n + m - 2 * j) := by
  have h := congrArg (Polynomial.evalRingHom x) (contQHermitePoly_mul q n m)
  rw [map_mul, map_sum] at h
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    eval_contQHermitePoly, ← mul_assoc] using h

end ContinuousQHermite


end Papers.arxiv_1112_4830
