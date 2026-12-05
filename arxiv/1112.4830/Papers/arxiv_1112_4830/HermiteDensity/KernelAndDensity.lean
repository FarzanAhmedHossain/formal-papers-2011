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

public import Papers.arxiv_1112_4830.QHermite
public import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction
public import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Continuous $q$-Hermite Factors, Generating Kernel, and Density $f_h(x \mid q)$

Formalization of the quadratic factors $v(x \mid t)$ and $l(x \mid a)$, conjugate-exponential
identities (Remark 5), the continuous $q$-Hermite generating kernel $\varphi_h(x \mid t, q)$
and supremum bound Eq. (1.15), the continuous $q$-Hermite orthogonalizing density
$f_h(x \mid q)$ Eq. (1.16), the density upper bound Eq. (1.17) on $0 \le q < 1$ together with its
negative-$q$ witness, and the $q = 0$ / $q = 1$ specializations (Remark 3) for Paweł J.
Szabłowski, *"Askey--Wilson Integral and its Generalizations"* (`arXiv:1112.4830v3`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.vFactor`, `Papers.arxiv_1112_4830.lFactor`,
  `Papers.arxiv_1112_4830.vFactor_pos`, `Papers.arxiv_1112_4830.lFactor_pos`,
  `Papers.arxiv_1112_4830.symQPoly_two_conj_exp_eq`,
  `Papers.arxiv_1112_4830.vFactor_mul_conj_exp_eq`,
  `Papers.arxiv_1112_4830.contQHermitePoissonFactor_eq_szablowski`.
* `Papers.arxiv_1112_4830.qHermiteKernel`, `Papers.arxiv_1112_4830.qHermiteKernelC`,
  `Papers.arxiv_1112_4830.hasSum_qHermiteKernel_inv_tprod`,
  `Papers.arxiv_1112_4830.qHermiteKernel_eq_inv_tprod`,
  `Papers.arxiv_1112_4830.qHermiteKernel_pos`,
  `Papers.arxiv_1112_4830.continuousOn_qHermiteKernel`,
  `Papers.arxiv_1112_4830.sSup_qHermiteKernel_Icc`.
* `Papers.arxiv_1112_4830.qHermiteDensity`, `Papers.arxiv_1112_4830.hasProd_lFactor_succ`,
  `Papers.arxiv_1112_4830.qHermiteDensity_nonneg`,
  `Papers.arxiv_1112_4830.qHermiteDensity_pos`,
  `Papers.arxiv_1112_4830.continuousOn_qHermiteDensity`,
  `Papers.arxiv_1112_4830.qHermiteDensity_eq_div_sqrt_mul_tprod`,
  `Papers.arxiv_1112_4830.qHermiteDensity_le_of_nonneg`,
  `Papers.arxiv_1112_4830.qHermiteDensity_gt_bound_neg_half`,
  `Papers.arxiv_1112_4830.qHermiteDensity_zero_left`,
  `Papers.arxiv_1112_4830.qHermiteKernel_zero_left`,
  `Papers.arxiv_1112_4830.gaussianHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_hermite_mul_gaussianHermiteDensity`,
  `Papers.arxiv_1112_4830.hasSum_hermite_charFun`.

## Source correspondence

Corresponds to Section 1.2 (lines 350--407) and Section 2 (Remark 5, lines 574--591) of
`main.tex` (`arXiv:1112.4830v3`):

* Eqs. (1.14)--(1.15) (lines 352--368): `vFactor`, `qHermiteKernel`,
  `qHermiteKernelC`, `hasProd_vFactor`, `hasSum_qHermiteKernel_inv_tprod`,
  `qHermiteKernel_eq_inv_tprod`, `qHermiteKernelC_eq_inv_tprod`, `qHermiteKernel_le`,
  `sSup_qHermiteKernel_Icc`.
* Eqs. (1.16)--(1.17) (lines 370--389): `lFactor`, `qHermiteDensity`, `hasProd_lFactor_succ`,
  `qHermiteDensity_nonneg`, `qHermiteDensity_pos`, `continuousOn_qHermiteDensity`,
  `qHermiteDensity_eq_div_sqrt_mul_tprod`, `qHermiteDensity_le_of_nonneg`,
  `qHermiteDensity_gt_bound_neg_half`.
* Remark 3 (lines 391--407): `qHermiteDensity_zero_left`,
  `qHermiteKernel_zero_left`, `gaussianHermiteDensity`, `gaussianHermiteDensity_eq_gaussianPDFReal`,
  `integral_hermite_mul_gaussianHermiteDensity`, `hasSum_hermite_charFun`.
* Remark 5 (lines 574--591): `symQPoly_two_conj_exp_eq`,
  `vFactor_mul_conj_exp_eq`, `contQHermitePoissonFactor_eq_szablowski`.

## Formalization notes

* The inline upper bound Eq. (1.17) (`main.tex`, lines 384--389) uses $l(x \mid q) \le (1 + q)^2$,
  which holds for $0 \le q < 1$ (`qHermiteDensity_le_of_nonneg`) but reverses sign for negative
  parameters; `qHermiteDensity_gt_bound_neg_half` witnesses that Eq. (1.17) fails at $q = -1/2$,
  $x = 1/2$. No theorem in the paper depends on Eq. (1.17).
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 1: Quadratic factors $v(x \mid t)$ and $l(x \mid a)$, and conjugate-pair formulas -/

section Factors

/-- Quadratic kernel denominator factor $v(x \mid t) = 1 - 2 t x + t^2$ over a commutative ring
`R`. -/
def vFactor {R : Type*} [CommRing R] (x t : R) : R :=
  1 - 2 * t * x + t ^ 2

/-- Defining polynomial expression for `vFactor`. -/
theorem vFactor_def {R : Type*} [CommRing R] (x t : R) :
    vFactor x t = 1 - 2 * t * x + t ^ 2 :=
  rfl

/-- Evaluation $v(x \mid 0) = 1$ at $t = 0$. -/
@[simp, grind =]
theorem vFactor_zero_right {R : Type*} [CommRing R] (x : R) :
    vFactor x 0 = 1 := by
  simp [vFactor_def]

/-- Ring homomorphisms commute with `vFactor`. -/
theorem map_vFactor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x t : R) :
    f (vFactor x t) = vFactor (f x) (f t) := by
  simp [vFactor_def, map_ofNat]

/-- Quadratic numerator factor $l(x \mid a) = (1 + a)^2 - 4 a x^2$ of the continuous $q$-Hermite
density over a commutative ring `R`. -/
def lFactor {R : Type*} [CommRing R] (x a : R) : R :=
  (1 + a) ^ 2 - 4 * a * x ^ 2

/-- Defining polynomial expression for `lFactor`. -/
theorem lFactor_def {R : Type*} [CommRing R] (x a : R) :
    lFactor x a = (1 + a) ^ 2 - 4 * a * x ^ 2 :=
  rfl

/-- Evaluation $l(x \mid 0) = 1$ at $a = 0$. -/
@[simp, grind =]
theorem lFactor_zero_right {R : Type*} [CommRing R] (x : R) :
    lFactor x 0 = 1 := by
  simp [lFactor_def]

/-- Ring homomorphisms commute with `lFactor`. -/
theorem map_lFactor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x a : R) :
    f (lFactor x a) = lFactor (f x) (f a) := by
  simp [lFactor_def, map_ofNat]

/-- Nonnegativity $0 \le v(x \mid t)$ over $\mathbb{R}$ whenever $|x| \le 1$. -/
theorem vFactor_nonneg {x t : ℝ} (hx : |x| ≤ 1) : 0 ≤ vFactor x t := by
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  have hsq : vFactor x t = (t - x) ^ 2 + (1 - x ^ 2) := by rw [vFactor_def]; ring
  rw [hsq]
  linarith [sq_nonneg (t - x)]

/-- Strict positivity $0 < v(x \mid t)$ over $\mathbb{R}$ whenever $|x| \le 1$ and $|t| < 1$. -/
theorem vFactor_pos {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1) : 0 < vFactor x t := by
  have htx : t * x ≤ |t| :=
    (le_abs_self (t * x)).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) hx)
  have hlow : (1 - |t|) ^ 2 ≤ vFactor x t := by
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    rw [vFactor_def]
    nlinarith
  have hpos : 0 < (1 - |t|) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht)
  exact hpos.trans_le hlow

/-- Trigonometric factorization $v(\cos \theta \mid z) = (1 - z e^{i \theta})(1 - z e^{-i \theta})$
over $\mathbb{C}$. -/
theorem vFactor_cos_eq (θ : ℝ) (z : ℂ) :
    vFactor (Real.cos θ : ℂ) z =
      (1 - z * Complex.exp (θ * Complex.I)) * (1 - z * Complex.exp (-(θ * Complex.I))) := by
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
  change vFactor (Real.cos θ : ℂ) z = (1 - z * u) * (1 - z * v)
  calc
    vFactor (Real.cos θ : ℂ) z
        = 1 - z * (2 * (Real.cos θ : ℂ)) + z ^ 2 * 1 := by rw [vFactor_def]; ring
    _ = 1 - z * (u + v) + z ^ 2 * (u * v) := by rw [huv_add, huv_mul]
    _ = (1 - z * u) * (1 - z * v) := by ring

/-- Evaluation $l(x \mid 1) = 4 (1 - x^2)$ at $a = 1$ in any commutative ring `R`. -/
theorem lFactor_one_right {R : Type*} [CommRing R] (x : R) :
    lFactor x 1 = 4 * (1 - x ^ 2) := by
  rw [lFactor_def]; ring

/-- Trigonometric factorization
$l(\cos \theta \mid z) = (1 - z e^{2 i \theta})(1 - z e^{-2 i \theta})$ over $\mathbb{C}$. -/
theorem lFactor_cos_eq (θ : ℝ) (z : ℂ) :
    lFactor (Real.cos θ : ℂ) z =
      (1 - z * Complex.exp (2 * θ * Complex.I)) *
        (1 - z * Complex.exp (-(2 * θ * Complex.I))) := by
  let u : ℂ := Complex.exp (2 * θ * Complex.I)
  let v : ℂ := Complex.exp (-(2 * θ * Complex.I))
  have huv_add : u + v = 2 * (Real.cos (2 * θ) : ℂ) := by
    have h1 : Complex.exp (2 * (θ : ℂ) * Complex.I) =
        (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have h2 : Complex.exp (-(2 * (θ : ℂ) * Complex.I)) =
        (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [show -(2 * (θ : ℂ) * Complex.I) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    dsimp only [u, v]
    rw [h1, h2]
    ring
  have huv_mul : u * v = 1 := by
    dsimp only [u, v]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos2 : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
    rw [Real.cos_two_mul]; push_cast; ring
  change lFactor (Real.cos θ : ℂ) z = (1 - z * u) * (1 - z * v)
  calc
    lFactor (Real.cos θ : ℂ) z
        = 1 - z * (2 * (2 * (Real.cos θ : ℂ) ^ 2 - 1)) + z ^ 2 * 1 := by rw [lFactor_def]; ring
    _ = 1 - z * (u + v) + z ^ 2 * (u * v) := by rw [← hcos2, ← huv_add, huv_mul]
    _ = (1 - z * u) * (1 - z * v) := by ring

/-- Nonnegativity $0 \le l(x \mid a)$ over $\mathbb{R}$ whenever $|x| \le 1$. -/
theorem lFactor_nonneg {x a : ℝ} (hx : |x| ≤ 1) : 0 ≤ lFactor x a := by
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  rw [lFactor_def]
  rcases le_or_gt 0 a with ha0 | ha0
  · have h : (1 + a) ^ 2 - 4 * a * x ^ 2 = (1 - a) ^ 2 + 4 * a * (1 - x ^ 2) := by ring
    rw [h]
    nlinarith [sq_nonneg (1 - a)]
  · nlinarith [sq_nonneg (1 + a), sq_nonneg x]

/-- Strict positivity $0 < l(x \mid a)$ over $\mathbb{R}$ whenever $|x| \le 1$ and $|a| < 1$. -/
theorem lFactor_pos {x a : ℝ} (hx : |x| ≤ 1) (ha : |a| < 1) : 0 < lFactor x a := by
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  have hlow : (1 - |a|) ^ 2 ≤ lFactor x a := by
    rw [lFactor_def]
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0]
      nlinarith
    · rw [abs_of_neg ha0]
      nlinarith [sq_nonneg x]
  exact (sq_pos_of_pos (sub_pos.mpr ha)).trans_le hlow

/-- Homogeneous conjugate-exponential specialization
$S_n^{(2)}(\rho e^{i \eta}, \rho e^{-i \eta} \mid q) = \rho^n h_n(\cos \eta \mid q)$. -/
theorem symQPoly_two_conj_exp_eq (q ρ η : ℝ) (n : ℕ) :
    symQPoly (q : ℂ)
        ![(ρ : ℂ) * Complex.exp (η * Complex.I), (ρ : ℂ) * Complex.exp (-(η * Complex.I))] n =
      ((ρ ^ n * contQHermite q (Real.cos η) n : ℝ) : ℂ) := by
  let u : ℂ := Complex.exp (η * Complex.I)
  let v : ℂ := Complex.exp (-(η * Complex.I))
  have hscale :
      symQPoly (q : ℂ) ![(ρ : ℂ) * u, (ρ : ℂ) * v] n =
        (ρ : ℂ) ^ n * symQPoly (q : ℂ) ![u, v] n := by
    rw [symQPoly_two_eq, symQPoly_two_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [mul_pow, mul_pow]
    calc
      QAnalogue.qBinom (q : ℂ) n m * ((ρ : ℂ) ^ m * u ^ m) * ((ρ : ℂ) ^ (n - m) * v ^ (n - m))
          = ((ρ : ℂ) ^ m * (ρ : ℂ) ^ (n - m)) *
              (QAnalogue.qBinom (q : ℂ) n m * u ^ m * v ^ (n - m)) := by ring
      _ = (ρ : ℂ) ^ n * (QAnalogue.qBinom (q : ℂ) n m * u ^ m * v ^ (n - m)) := by
            rw [← pow_add, Nat.add_sub_of_le hmn]
  change symQPoly (q : ℂ) ![(ρ : ℂ) * u, (ρ : ℂ) * v] n = _
  rw [hscale, symQPoly_two_exp_I_eq_contQHermite]
  push_cast
  rfl

/-- Product of conjugate-exponential `vFactor` evaluations:
$v(x \mid \rho e^{i \eta}) v(x \mid \rho e^{-i \eta}) =
(1 - \rho^2)^2 - 4 x (\cos \eta) \rho (1 + \rho^2) + 4 \rho^2 (x^2 + \cos^2 \eta)$. -/
theorem vFactor_mul_conj_exp_eq (x ρ η : ℝ) :
    vFactor (x : ℂ) ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
        vFactor (x : ℂ) ((ρ : ℂ) * Complex.exp (-(η * Complex.I))) =
      (((1 - ρ ^ 2) ^ 2 - 4 * x * Real.cos η * ρ * (1 + ρ ^ 2) +
          4 * ρ ^ 2 * (x ^ 2 + Real.cos η ^ 2) : ℝ) : ℂ) := by
  let u : ℂ := Complex.exp (η * Complex.I)
  let v : ℂ := Complex.exp (-(η * Complex.I))
  have huv_add : u + v = 2 * (Real.cos η : ℂ) := by
    dsimp only [u, v]
    have hneg : -(η * Complex.I) = -(η : ℂ) * Complex.I := by ring
    rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  have huv_mul : u * v = 1 := by
    dsimp only [u, v]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have huv_sq : u ^ 2 + v ^ 2 = 4 * (Real.cos η : ℂ) ^ 2 - 2 := by
    calc
      u ^ 2 + v ^ 2 = (u + v) ^ 2 - 2 * (u * v) := by ring
      _ = 4 * (Real.cos η : ℂ) ^ 2 - 2 := by rw [huv_add, huv_mul]; ring
  change vFactor (x : ℂ) ((ρ : ℂ) * u) * vFactor (x : ℂ) ((ρ : ℂ) * v) = _
  calc
    vFactor (x : ℂ) ((ρ : ℂ) * u) * vFactor (x : ℂ) ((ρ : ℂ) * v)
        = 1 - 2 * (x : ℂ) * (ρ : ℂ) * (u + v) +
            (ρ : ℂ) ^ 2 * (4 * (x : ℂ) ^ 2 * (u * v) + (u ^ 2 + v ^ 2)) -
            2 * (x : ℂ) * (ρ : ℂ) ^ 3 * (u * v) * (u + v) +
            (ρ : ℂ) ^ 4 * (u * v) ^ 2 := by
          rw [vFactor_def, vFactor_def]; ring
    _ = (((1 - ρ ^ 2) ^ 2 - 4 * x * Real.cos η * ρ * (1 + ρ ^ 2) +
          4 * ρ ^ 2 * (x ^ 2 + Real.cos η ^ 2) : ℝ) : ℂ) := by
          rw [huv_add, huv_mul, huv_sq]; push_cast; ring

/-- Algebraic equivalence between `contQHermitePoissonFactor` and the $(1 - \rho^2 q^{2k})^2$
form of the Poisson--Mehler denominator factor. -/
theorem contQHermitePoissonFactor_eq_szablowski (q ρ x y : ℝ) (k : ℕ) :
    contQHermitePoissonFactor q ρ x y k =
      (1 - ρ ^ 2 * q ^ (2 * k)) ^ 2 -
        4 * x * y * ρ * q ^ k * (1 + ρ ^ 2 * q ^ (2 * k)) +
        4 * ρ ^ 2 * q ^ (2 * k) * (x ^ 2 + y ^ 2) := by
  change (1 + ρ ^ 2 * q ^ (2 * k)) ^ 2 -
      4 * ρ * x * y * q ^ k * (1 + ρ ^ 2 * q ^ (2 * k)) +
      4 * ρ ^ 2 * (x ^ 2 + y ^ 2 - 1) * q ^ (2 * k) = _
  ring

end Factors

/-! ### Part 2: Continuous $q$-Hermite generating kernel $\varphi_h(x \mid t, q)$ -/

section GeneratingKernel

/-- Real continuous $q$-Hermite generating kernel
$\varphi_h(x \mid t, q) = \sum_{j = 0}^\infty \frac{t^j}{(q; q)_j} h_j(x \mid q)$. -/
noncomputable def qHermiteKernel (q t x : ℝ) : ℝ :=
  ∑' j : ℕ, t ^ j / TauCeti.qPochhammer q q j * contQHermite q x j

/-- Defining series formula for `qHermiteKernel`. -/
theorem qHermiteKernel_def (q t x : ℝ) :
    qHermiteKernel q t x =
      ∑' j : ℕ, t ^ j / TauCeti.qPochhammer q q j * contQHermite q x j :=
  rfl

/-- Complex-parameter continuous $q$-Hermite generating kernel
$\varphi_h(x \mid t, q) = \sum_{j = 0}^\infty \frac{t^j}{(q; q)_j} h_j(x \mid q)$ for real
$q, x \in \mathbb{R}$ and $t \in \mathbb{C}$. -/
noncomputable def qHermiteKernelC (q x : ℝ) (t : ℂ) : ℂ :=
  ∑' j : ℕ, t ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)

/-- Defining series formula for `qHermiteKernelC`. -/
theorem qHermiteKernelC_def (q x : ℝ) (t : ℂ) :
    qHermiteKernelC q x t =
      ∑' j : ℕ, t ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ) :=
  rfl

/-- Compatibility of `qHermiteKernelC` with real parameters $t \in \mathbb{R}$. -/
theorem qHermiteKernelC_ofReal (q t x : ℝ) :
    qHermiteKernelC q x (t : ℂ) = (qHermiteKernel q t x : ℂ) := by
  rw [qHermiteKernelC_def, qHermiteKernel_def, Complex.ofReal_tsum]
  refine tsum_congr fun j ↦ ?_
  have hpoch : ((TauCeti.qPochhammer q q j : ℝ) : ℂ) =
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) j :=
    TauCeti.map_qPochhammer Complex.ofRealHom q q j
  have hq : ((contQHermite q x j : ℝ) : ℂ) = contQHermite (q : ℂ) (x : ℂ) j :=
    map_contQHermite Complex.ofRealHom q x j
  rw [← hpoch, ← hq]
  push_cast
  rfl

/-- Evaluation $\varphi_h(x \mid 0, q) = 1$ at $t = 0$. -/
@[simp, grind =]
theorem qHermiteKernel_zero_mid (q x : ℝ) : qHermiteKernel q 0 x = 1 := by
  rw [qHermiteKernel_def, tsum_eq_single 0]
  · simp
  · intro j hj
    rw [zero_pow hj, zero_div, zero_mul]

/-- Evaluation $\varphi_h(x \mid 0, q) = 1$ of the complex-parameter kernel at $t = 0$. -/
@[simp, grind =]
theorem qHermiteKernelC_zero_right (q x : ℝ) : qHermiteKernelC q x 0 = 1 := by
  simpa using qHermiteKernelC_ofReal q 0 x

private lemma summable_rogersSzego_majorant {q r : ℝ} (hq : |q| < 1) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun j : ℕ ↦ r ^ j / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hr' : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr
  exact (hasSum_rogersSzego_one hq' hr').summable

private lemma norm_qHermiteKernelC_term_le {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) (t : ℂ)
    (j : ℕ) :
    ‖t ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)‖ ≤
      ‖t‖ ^ j / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
  have hpoch_pos : 0 < TauCeti.qPochhammer q q j := qPochhammer_self_pos_of_abs_lt_one hq j
  have hpoch_map : TauCeti.qPochhammer (q : ℂ) (q : ℂ) j =
      ((TauCeti.qPochhammer q q j : ℝ) : ℂ) :=
    (TauCeti.map_qPochhammer Complex.ofRealHom q q j).symm
  have hq_map : contQHermite (q : ℂ) (x : ℂ) j = ((contQHermite q x j : ℝ) : ℂ) :=
    (map_contQHermite Complex.ofRealHom q x j).symm
  rw [norm_mul, norm_div, norm_pow, hpoch_map, hq_map, Complex.norm_real,
    Real.norm_of_nonneg hpoch_pos.le, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_contQHermite_le_rogersSzego_one hq hx j) (by positivity)

/-- Absolute summability of the complex-parameter $q$-Hermite kernel series for $|q| < 1$,
$\lVert t \rVert < 1$, and $|x| \le 1$. -/
theorem summable_norm_qHermiteKernelC {q x : ℝ} {t : ℂ} (hq : |q| < 1) (ht : ‖t‖ < 1)
    (hx : |x| ≤ 1) :
    Summable fun j : ℕ ↦
      ‖t ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_qHermiteKernelC_term_le hq hx t)
    (summable_rogersSzego_majorant hq (norm_nonneg t) ht)

/-- Absolute summability of the real $q$-Hermite kernel series for $|q| < 1$, $|t| < 1$, and
$|x| \le 1$. -/
theorem summable_norm_qHermiteKernel {q t x : ℝ} (hq : |q| < 1) (ht : |t| < 1) (hx : |x| ≤ 1) :
    Summable fun j : ℕ ↦ ‖t ^ j / TauCeti.qPochhammer q q j * contQHermite q x j‖ := by
  have htc : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  refine (summable_norm_qHermiteKernelC hq htc hx).congr fun j ↦ ?_
  have hpoch : TauCeti.qPochhammer (q : ℂ) (q : ℂ) j =
      ((TauCeti.qPochhammer q q j : ℝ) : ℂ) :=
    (TauCeti.map_qPochhammer Complex.ofRealHom q q j).symm
  have hq_map : contQHermite (q : ℂ) (x : ℂ) j = ((contQHermite q x j : ℝ) : ℂ) :=
    (map_contQHermite Complex.ofRealHom q x j).symm
  rw [hpoch, hq_map, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.norm_real]

private lemma hasProd_one_sub_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - a * q ^ k) (TauCeti.qPochhammerInf a q) := by
  have hm := TauCeti.multipliable_one_sub_pow_mul hq a
  have h2 : HasProd (fun n : ℕ ↦ 1 - a * q ^ (n + 1)) (∏' n : ℕ, (1 - q ^ (n + 1) * a)) :=
    hm.hasProd.congr_fun fun n ↦ by rw [mul_comm]
  have hzero := h2.zero_mul (f := fun k : ℕ ↦ 1 - a * q ^ k)
  rw [pow_zero, mul_one, ← TauCeti.qPochhammerInf_def] at hzero
  exact hzero

private lemma star_exp_ofReal_mul_I (θ : ℝ) :
    star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
  change (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I))
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- Infinite product evaluation (`HasProd` form) of $\prod_{k = 0}^\infty v(x \mid t q^k)$ over
$\mathbb{C}$ for real $|q| < 1$, $|x| \le 1$, and $t \in \mathbb{C}$. -/
theorem hasProd_vFactorC {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) (t : ℂ) :
    HasProd (fun k : ℕ ↦ vFactor (x : ℂ) (t * (q : ℂ) ^ k))
      (TauCeti.qPochhammerInf (t * Complex.exp (Real.arccos x * Complex.I)) (q : ℂ) *
        TauCeti.qPochhammerInf (t * Complex.exp (-(Real.arccos x * Complex.I))) (q : ℂ)) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  let θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have hp1 := hasProd_one_sub_mul_pow (a := t * Complex.exp (θ * Complex.I)) hqc
  have hp2 := hasProd_one_sub_mul_pow (a := t * Complex.exp (-(θ * Complex.I))) hqc
  refine (hp1.mul hp2).congr_fun fun k ↦ ?_
  rw [← hcos, vFactor_cos_eq]
  ring

/-- Infinite product evaluation (`HasProd` form) of $\prod_{k = 0}^\infty v(x \mid t q^k)$ over
$\mathbb{R}$ for $|q| < 1$ and $|x| \le 1$, expressed as the squared modulus
$\lVert (t e^{i \arccos x}; q)_\infty \rVert^2$. -/
theorem hasProd_vFactor {q t x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) :
    HasProd (fun k : ℕ ↦ vFactor x (t * q ^ k))
      (‖TauCeti.qPochhammerInf ((t : ℂ) * Complex.exp (Real.arccos x * Complex.I)) (q : ℂ)‖ ^
        2) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  let θ : ℝ := Real.arccos x
  let w : ℂ := TauCeti.qPochhammerInf ((t : ℂ) * Complex.exp (θ * Complex.I)) (q : ℂ)
  have hstar_w :
      TauCeti.qPochhammerInf ((t : ℂ) * Complex.exp (-(θ * Complex.I))) (q : ℂ) = star w := by
    dsimp only [w]
    rw [TauCeti.star_qPochhammerInf hqc, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, star_exp_ofReal_mul_I, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hmul_w : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpc := hasProd_vFactorC hq hx (t : ℂ)
  change HasProd _ (w * _) at hpc
  rw [hstar_w, hmul_w] at hpc
  unfold HasProd at hpc ⊢
  refine (Complex.continuous_re.continuousAt.tendsto.comp hpc).congr fun s ↦ ?_
  simp only [Function.comp_apply]
  have hcast :
      (∏ k ∈ s, vFactor (x : ℂ) ((t : ℂ) * (q : ℂ) ^ k)) =
        ((∏ k ∈ s, vFactor x (t * q ^ k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using
      (map_vFactor Complex.ofRealHom x (t * q ^ k)).symm
  rw [hcast, Complex.ofReal_re]

/-- Generating-series (`HasSum`) identity for the complex-parameter $q$-Hermite kernel:
$\sum_{j = 0}^\infty \frac{t^j}{(q; q)_j} h_j(x \mid q) =
\frac{1}{\prod_{k = 0}^\infty v(x \mid t q^k)}$ for $|q| < 1$, $\lVert t \rVert < 1$, and
$|x| \le 1$. -/
theorem hasSum_qHermiteKernelC_inv_tprod {q x : ℝ} {t : ℂ} (hq : |q| < 1) (ht : ‖t‖ < 1)
    (hx : |x| ≤ 1) :
    HasSum
      (fun j : ℕ ↦ t ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ))
      (1 / ∏' k : ℕ, vFactor (x : ℂ) (t * (q : ℂ) ^ k)) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  let θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  let u : ℂ := Complex.exp (θ * Complex.I)
  let v : ℂ := Complex.exp (-(θ * Complex.I))
  have hu : ‖u * t‖ < 1 := by
    dsimp only [u]; rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hv : ‖v * t‖ < 1 := by
    dsimp only [v]
    have hneg : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rwa [norm_mul, hneg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs := hasSum_symQPoly hqc (t := t) (a := ![u, v]) fun i ↦ by
    fin_cases i
    · simpa using hu
    · simpa using hv
  have hprod :
      (∏ i : Fin 2, TauCeti.qPochhammerInf (![u, v] i * t) (q : ℂ)) =
        ∏' k : ℕ, vFactor (x : ℂ) (t * (q : ℂ) ^ k) := by
    rw [Fin.prod_univ_two]
    change TauCeti.qPochhammerInf (u * t) (q : ℂ) * TauCeti.qPochhammerInf (v * t) (q : ℂ) = _
    rw [mul_comm u t, mul_comm v t]
    exact (hasProd_vFactorC hq hx t).tprod_eq.symm
  rw [hprod] at hs
  refine hs.congr_fun fun j ↦ ?_
  dsimp only [u, v]
  rw [symQPoly_two_exp_I_eq_contQHermite, hcos]
  have hq_map : contQHermite (q : ℂ) (x : ℂ) j = ((contQHermite q x j : ℝ) : ℂ) :=
    (map_contQHermite Complex.ofRealHom q x j).symm
  rw [hq_map]

/-- Infinite-product representation of `qHermiteKernelC` for $|q| < 1$, $\lVert t \rVert < 1$, and
$|x| \le 1$. -/
theorem qHermiteKernelC_eq_inv_tprod {q x : ℝ} {t : ℂ} (hq : |q| < 1) (ht : ‖t‖ < 1)
    (hx : |x| ≤ 1) :
    qHermiteKernelC q x t = 1 / ∏' k : ℕ, vFactor (x : ℂ) (t * (q : ℂ) ^ k) :=
  (hasSum_qHermiteKernelC_inv_tprod hq ht hx).tsum_eq

/-- Generating-series (`HasSum`) identity for the real $q$-Hermite kernel:
$\sum_{j = 0}^\infty \frac{t^j}{(q; q)_j} h_j(x \mid q) =
\frac{1}{\prod_{k = 0}^\infty v(x \mid t q^k)}$ for $|q| < 1$, $|t| < 1$, and $|x| \le 1$. -/
theorem hasSum_qHermiteKernel_inv_tprod {q t x : ℝ} (hq : |q| < 1) (ht : |t| < 1)
    (hx : |x| ≤ 1) :
    HasSum (fun j : ℕ ↦ t ^ j / TauCeti.qPochhammer q q j * contQHermite q x j)
      (1 / ∏' k : ℕ, vFactor x (t * q ^ k)) := by
  have htc : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hs := hasSum_qHermiteKernelC_inv_tprod hq htc hx
  have htprod_eq :
      (∏' k : ℕ, vFactor (x : ℂ) ((t : ℂ) * (q : ℂ) ^ k)) =
        ((∏' k : ℕ, vFactor x (t * q ^ k) : ℝ) : ℂ) := by
    have hpr := hasProd_vFactor (t := t) hq hx
    have hpc := hasProd_vFactorC hq hx (t : ℂ)
    have hpr_c :
        HasProd (fun k : ℕ ↦ vFactor (x : ℂ) ((t : ℂ) * (q : ℂ) ^ k))
          ((∏' k : ℕ, vFactor x (t * q ^ k) : ℝ) : ℂ) := by
      unfold HasProd
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
        hpr.multipliable.hasProd).congr fun s ↦ ?_
      simp only [Function.comp_apply, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simpa [Complex.ofReal_mul, Complex.ofReal_pow] using
        map_vFactor Complex.ofRealHom x (t * q ^ k)
    exact (hpc.unique hpr_c).symm ▸ hpc.tprod_eq
  rw [htprod_eq, ← Complex.ofReal_one, ← Complex.ofReal_div] at hs
  have hre := hs.map (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
    Complex.continuous_re
  have hre_rhs :
      (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
          (((1 / ∏' k : ℕ, vFactor x (t * q ^ k) : ℝ) : ℂ)) =
        1 / ∏' k : ℕ, vFactor x (t * q ^ k) :=
    Complex.ofReal_re _
  rw [hre_rhs] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hpoch : TauCeti.qPochhammer (q : ℂ) (q : ℂ) j =
      ((TauCeti.qPochhammer q q j : ℝ) : ℂ) :=
    (TauCeti.map_qPochhammer Complex.ofRealHom q q j).symm
  have hq_map : contQHermite (q : ℂ) (x : ℂ) j = ((contQHermite q x j : ℝ) : ℂ) :=
    (map_contQHermite Complex.ofRealHom q x j).symm
  change t ^ j / TauCeti.qPochhammer q q j * contQHermite q x j =
    Complex.re ((t : ℂ) ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
      contQHermite (q : ℂ) (x : ℂ) j)
  rw [hpoch, hq_map, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Infinite-product representation $\varphi_h(x \mid t, q) =
1 / \prod_{k = 0}^\infty v(x \mid t q^k)$ for real $|q| < 1$, $|t| < 1$, and $|x| \le 1$. -/
theorem qHermiteKernel_eq_inv_tprod {q t x : ℝ} (hq : |q| < 1) (ht : |t| < 1) (hx : |x| ≤ 1) :
    qHermiteKernel q t x = 1 / ∏' k : ℕ, vFactor x (t * q ^ k) :=
  (hasSum_qHermiteKernel_inv_tprod hq ht hx).tsum_eq

/-- Strict positivity $0 < \varphi_h(x \mid t, q)$ for $|q| < 1$, $|t| < 1$, and $|x| \le 1$. -/
theorem qHermiteKernel_pos {q t x : ℝ} (hq : |q| < 1) (ht : |t| < 1) (hx : |x| ≤ 1) :
    0 < qHermiteKernel q t x := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have harg : ‖(t : ℂ) * Complex.exp (Real.arccos x * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hne :
      TauCeti.qPochhammerInf ((t : ℂ) * Complex.exp (Real.arccos x * Complex.I)) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc harg
  rw [qHermiteKernel_eq_inv_tprod hq ht hx, (hasProd_vFactor (t := t) hq hx).tprod_eq]
  exact one_div_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Continuity of $x \mapsto \varphi_h(x \mid t, q)$ on $[-1, 1]$ for $|q| < 1$ and complex
$\lVert t \rVert < 1$. -/
theorem continuousOn_qHermiteKernelC {q : ℝ} {t : ℂ} (hq : |q| < 1) (ht : ‖t‖ < 1) :
    ContinuousOn (fun x : ℝ ↦ qHermiteKernelC q x t) (Set.Icc (-1) 1) := by
  have hcast :
      (fun x : ℝ ↦ qHermiteKernelC q x t) =
        fun x : ℝ ↦ ∑' j : ℕ, t ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
          ((contQHermite q x j : ℝ) : ℂ) := by
    ext x
    rw [qHermiteKernelC_def]
    refine tsum_congr fun j ↦ ?_
    have hq_map : contQHermite (q : ℂ) (x : ℂ) j = ((contQHermite q x j : ℝ) : ℂ) :=
      (map_contQHermite Complex.ofRealHom q x j).symm
    rw [hq_map]
  rw [hcast]
  refine continuousOn_tsum (fun j ↦ ?_) (summable_rogersSzego_majorant hq (norm_nonneg t) ht)
    fun j x hx ↦ ?_
  · have hpoly : Continuous fun x : ℝ ↦ ((contQHermite q x j : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((contQHermitePoly q j).continuous)
    exact (continuous_const.mul hpoly).continuousOn
  · have hle := norm_qHermiteKernelC_term_le hq (abs_le.mpr hx) t j
    have hq_map : contQHermite (q : ℂ) (x : ℂ) j = ((contQHermite q x j : ℝ) : ℂ) :=
      (map_contQHermite Complex.ofRealHom q x j).symm
    rwa [hq_map] at hle

/-- Continuity of $x \mapsto \varphi_h(x \mid t, q)$ on $[-1, 1]$ for real $|q| < 1$ and
$|t| < 1$. -/
theorem continuousOn_qHermiteKernel {q t : ℝ} (hq : |q| < 1) (ht : |t| < 1) :
    ContinuousOn (qHermiteKernel q t) (Set.Icc (-1) 1) := by
  have htc : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hre := Complex.continuous_re.comp_continuousOn (continuousOn_qHermiteKernelC hq htc)
  refine hre.congr fun x _ ↦ ?_
  simp only [Function.comp_apply, qHermiteKernelC_ofReal, Complex.ofReal_re]

private lemma contQHermite_one_right (q : ℝ) (j : ℕ) :
    contQHermite q 1 j = rogersSzego q 1 j := by
  have hc := contQHermite_cos_eq q 0 j
  simp only [Real.cos_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul] at hc
  have hmap : rogersSzego (q : ℂ) 1 j = ((rogersSzego q 1 j : ℝ) : ℂ) := by
    simpa using (map_rogersSzego Complex.ofRealHom q 1 j).symm
  exact Complex.ofReal_injective (hc.trans hmap)

private lemma contQHermite_neg {R : Type*} [CommRing R] (q x : R) (j : ℕ) :
    contQHermite q (-x) j = (-1 : R) ^ j * contQHermite q x j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more j ih1 ih2 =>
    rw [contQHermite_succ_succ, contQHermite_succ_succ, ih1, ih2, pow_succ (-1 : R) (j + 1),
      pow_succ (-1 : R) j]
    ring

/-- Pointwise upper bound $\varphi_h(x \mid t, q) \le 1 / (|t|; q)_\infty^2$ for $|q| < 1$,
$|t| < 1$, and $|x| \le 1$. -/
theorem qHermiteKernel_le {q t x : ℝ} (hq : |q| < 1) (ht : |t| < 1) (hx : |x| ≤ 1) :
    qHermiteKernel q t x ≤ 1 / TauCeti.qPochhammerInf |t| q ^ 2 := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have ht' : ‖|t|‖ < 1 := by rwa [Real.norm_of_nonneg (abs_nonneg t)]
  have hsum := summable_norm_qHermiteKernel hq ht hx
  have hmaj := summable_rogersSzego_majorant hq (abs_nonneg t) ht
  calc
    qHermiteKernel q t x
        ≤ ‖qHermiteKernel q t x‖ := Real.le_norm_self _
    _ ≤ ∑' j : ℕ, ‖t ^ j / TauCeti.qPochhammer q q j * contQHermite q x j‖ := by
          rw [qHermiteKernel_def]; exact norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j : ℕ, |t| ^ j / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
          refine hsum.tsum_le_tsum (fun j ↦ ?_) hmaj
          have hpoch := qPochhammer_self_pos_of_abs_lt_one hq j
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hpoch]
          exact mul_le_mul_of_nonneg_left (abs_contQHermite_le_rogersSzego_one hq hx j)
            (by positivity)
    _ = 1 / TauCeti.qPochhammerInf |t| q ^ 2 := tsum_rogersSzego_one hq' ht'

/-- Exact supremum $\sup_{x \in [-1, 1]} \varphi_h(x \mid t, q) = 1 / (|t|; q)_\infty^2$ for
$|q| < 1$ and $|t| < 1$. -/
theorem sSup_qHermiteKernel_Icc {q t : ℝ} (hq : |q| < 1) (ht : |t| < 1) :
    sSup (qHermiteKernel q t '' Set.Icc (-1) 1) = 1 / TauCeti.qPochhammerInf |t| q ^ 2 := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have ht' : ‖|t|‖ < 1 := by rwa [Real.norm_of_nonneg (abs_nonneg t)]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_or_gt 0 t with ht0 | ht0
    · refine ⟨1, by norm_num, ?_⟩
      rw [qHermiteKernel_def, abs_of_nonneg ht0]
      simp_rw [contQHermite_one_right]
      have hts := tsum_rogersSzego_one hq' ht'
      simpa [abs_of_nonneg ht0] using hts
    · refine ⟨-1, by norm_num, ?_⟩
      rw [qHermiteKernel_def, ← tsum_rogersSzego_one hq' ht']
      refine tsum_congr fun j ↦ ?_
      rw [contQHermite_neg, contQHermite_one_right, abs_of_neg ht0]
      have hneg : (-t) ^ j = t ^ j * (-1 : ℝ) ^ j := by rw [← mul_pow]; ring
      rw [hneg]
      ring
  · rintro _ ⟨x, hx, rfl⟩
    exact qHermiteKernel_le hq ht (abs_le.mpr hx)

end GeneratingKernel

/-! ### Part 3: Continuous $q$-Hermite density $f_h(x \mid q)$, Remark 3, and orthogonality -/

section ContinuousQHermiteDensity

/-- Continuous $q$-Hermite orthogonalizing density on $[-1, 1]$:
$f_h(x \mid q) = \frac{2 (q; q)_\infty \sqrt{1 - x^2}}{\pi} \prod_{k = 1}^\infty l(x \mid q^k)$.
-/
noncomputable def qHermiteDensity (q x : ℝ) : ℝ :=
  2 * TauCeti.qPochhammerInf q q * Real.sqrt (1 - x ^ 2) / Real.pi *
    ∏' k : ℕ, lFactor x (q ^ (k + 1))

/-- Explicit product formula for `qHermiteDensity`. -/
theorem qHermiteDensity_def (q x : ℝ) :
    qHermiteDensity q x =
      2 * TauCeti.qPochhammerInf q q * Real.sqrt (1 - x ^ 2) / Real.pi *
        ∏' k : ℕ, lFactor x (q ^ (k + 1)) :=
  rfl

private lemma hasProd_lFactor_succC {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) :
    HasProd (fun k : ℕ ↦ lFactor (x : ℂ) ((q : ℂ) ^ (k + 1)))
      (TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (2 * Real.arccos x * Complex.I)) (q : ℂ) *
        TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (-(2 * Real.arccos x * Complex.I)))
          (q : ℂ)) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  let θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have hp1 := hasProd_one_sub_mul_pow
    (a := (q : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) hqc
  have hp2 := hasProd_one_sub_mul_pow
    (a := (q : ℂ) * Complex.exp (-(2 * (θ : ℂ) * Complex.I))) hqc
  refine (hp1.mul hp2).congr_fun fun k ↦ ?_
  rw [← hcos, lFactor_cos_eq]
  ring

/-- Infinite product evaluation (`HasProd` form) of $\prod_{k = 1}^\infty l(x \mid q^k)$ over
$\mathbb{R}$ for $|q| < 1$ and $|x| \le 1$. -/
theorem hasProd_lFactor_succ {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) :
    HasProd (fun k : ℕ ↦ lFactor x (q ^ (k + 1)))
      (‖TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (2 * Real.arccos x * Complex.I))
          (q : ℂ)‖ ^ 2) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  let θ : ℝ := Real.arccos x
  let w : ℂ := TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)
  have hstar_w :
      TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (-(2 * (θ : ℂ) * Complex.I))) (q : ℂ) =
        star w := by
    dsimp only [w]
    have hst : star (Complex.exp (2 * (θ : ℂ) * Complex.I)) =
        Complex.exp (-(2 * (θ : ℂ) * Complex.I)) := by
      rw [show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        star_exp_ofReal_mul_I]
    rw [TauCeti.star_qPochhammerInf hqc, star_mul, hst, Complex.star_def, Complex.conj_ofReal,
      mul_comm]
  have hmul_w : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpc := hasProd_lFactor_succC hq hx
  change HasProd _ (w * _) at hpc
  rw [hstar_w, hmul_w] at hpc
  unfold HasProd at hpc ⊢
  refine (Complex.continuous_re.continuousAt.tendsto.comp hpc).congr fun s ↦ ?_
  simp only [Function.comp_apply]
  have hcast :
      (∏ k ∈ s, lFactor (x : ℂ) ((q : ℂ) ^ (k + 1))) =
        ((∏ k ∈ s, lFactor x (q ^ (k + 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simpa [Complex.ofReal_pow] using (map_lFactor Complex.ofRealHom x (q ^ (k + 1))).symm
  rw [hcast, Complex.ofReal_re]

/-- Nonnegativity $0 \le f_h(x \mid q)$ on $[-1, 1]$ for $|q| < 1$. -/
theorem qHermiteDensity_nonneg {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) :
    0 ≤ qHermiteDensity q x := by
  have hqinf : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_pos_of_abs_lt_one hq hq
  have hprod :
      0 ≤ ∏' k : ℕ, lFactor x (q ^ (k + 1)) := by
    rw [(hasProd_lFactor_succ hq hx).tprod_eq]
    exact sq_nonneg _
  rw [qHermiteDensity_def]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hqinf.le)
    (Real.sqrt_nonneg _)) Real.pi_pos.le) hprod

/-- Strict positivity $0 < f_h(x \mid q)$ on $(-1, 1)$ for $|q| < 1$. -/
theorem qHermiteDensity_pos {q x : ℝ} (hq : |q| < 1) (hx : |x| < 1) :
    0 < qHermiteDensity q x := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hqinf : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_pos_of_abs_lt_one hq hq
  have hx2 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr hx
  have harg : ‖(q : ℂ) * Complex.exp (2 * Real.arccos x * Complex.I)‖ < 1 := by
    rw [norm_mul, show 2 * (Real.arccos x : ℂ) * Complex.I =
        ((2 * Real.arccos x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hq
  have hne :
      TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (2 * Real.arccos x * Complex.I)) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc harg
  rw [qHermiteDensity_def, (hasProd_lFactor_succ hq hx.le).tprod_eq]
  exact mul_pos (div_pos (mul_pos (mul_pos two_pos hqinf) (Real.sqrt_pos.mpr (sub_pos.mpr hx2)))
    Real.pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Continuity of $x \mapsto f_h(x \mid q)$ on $[-1, 1]$ for $|q| < 1$. -/
theorem continuousOn_qHermiteDensity {q : ℝ} (hq : |q| < 1) :
    ContinuousOn (qHermiteDensity q) (Set.Icc (-1) 1) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hcont_prod : Continuous fun x : ℝ ↦
      ‖TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (2 * Real.arccos x * Complex.I))
          (q : ℂ)‖ ^ 2 := by
    have hinf : Continuous fun a : ℂ ↦ TauCeti.qPochhammerInf a (q : ℂ) :=
      TauCeti.continuous_qPochhammerInf_left hqc
    have harg : Continuous fun x : ℝ ↦
        (q : ℂ) * Complex.exp (2 * (Real.arccos x : ℂ) * Complex.I) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_arccos)).mul
          continuous_const))
    exact ((hinf.comp harg).norm).pow 2
  have hcont_pre : Continuous fun x : ℝ ↦
      2 * TauCeti.qPochhammerInf q q * Real.sqrt (1 - x ^ 2) / Real.pi *
        ‖TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (2 * Real.arccos x * Complex.I))
            (q : ℂ)‖ ^ 2 :=
    ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).sqrt)).div_const
      Real.pi).mul hcont_prod
  refine hcont_pre.continuousOn.congr fun x hx ↦ ?_
  rw [qHermiteDensity_def, (hasProd_lFactor_succ hq (abs_le.mpr hx)).tprod_eq]

/-- Full $n \ge 0$ infinite-product representation of the continuous $q$-Hermite density on
$(-1, 1)$: $f_h(x \mid q) = \frac{(q; q)_\infty}{2 \pi \sqrt{1 - x^2}}
\prod_{n = 0}^\infty l(x \mid q^n)$ for $|q| < 1$ and $|x| < 1$. -/
theorem qHermiteDensity_eq_div_sqrt_mul_tprod {q x : ℝ} (hq : |q| < 1) (hx : |x| < 1) :
    qHermiteDensity q x =
      TauCeti.qPochhammerInf q q / (2 * Real.pi * Real.sqrt (1 - x ^ 2)) *
        ∏' n : ℕ, lFactor x (q ^ n) := by
  have hx2 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr hx
  have hspos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hx2)
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt (sub_pos.mpr hx2).le
  have hm : Multipliable fun k : ℕ ↦ lFactor x (q ^ (k + 1)) :=
    (hasProd_lFactor_succ hq hx.le).multipliable
  have hsplit : ∏' n : ℕ, lFactor x (q ^ n) =
      lFactor x (q ^ 0) * ∏' k : ℕ, lFactor x (q ^ (k + 1)) :=
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ lFactor x (q ^ n)) hm
  rw [hsplit, pow_zero, lFactor_one_right, qHermiteDensity_def]
  field_simp [hspos.ne', Real.pi_ne_zero]
  rw [hsq]
  ring

/-- Upper bound $l(x \mid a) \le (1 + a)^2$ for $a \ge 0$ and $x \in \mathbb{R}$. -/
theorem lFactor_le_one_add_sq {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    lFactor x a ≤ (1 + a) ^ 2 := by
  rw [lFactor_def]
  nlinarith [sq_nonneg x]

/-- Pointwise upper bound $f_h(x \mid q) \le 2 (q; q)_\infty (-q; q)_\infty^2 / \pi$ on $[-1, 1]$
for $0 \le q < 1$ (Eq. (1.17), restricted to $q \ge 0$). -/
theorem qHermiteDensity_le_of_nonneg {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx : |x| ≤ 1) :
    qHermiteDensity q x ≤
      2 * TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q ^ 2 / Real.pi := by
  have hq : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hqinf : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_pos_of_abs_lt_one hq hq
  have hstep : ∀ N : ℕ,
      ∏ k ∈ Finset.range N, lFactor x (q ^ (k + 1)) ≤ TauCeti.qPochhammer (-q) q N ^ 2 := by
    intro N
    rw [TauCeti.qPochhammer_def, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun k _ ↦ lFactor_nonneg hx) fun k _ ↦ ?_
    have hfac : 1 - (-q) * q ^ k = 1 + q ^ (k + 1) := by rw [pow_succ']; ring
    rw [hfac]
    exact lFactor_le_one_add_sq (pow_nonneg hq0 _) x
  have hprod := hasProd_lFactor_succ hq hx
  have hL : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, lFactor x (q ^ (k + 1)))
      Filter.atTop (nhds (∏' k : ℕ, lFactor x (q ^ (k + 1)))) := by
    rw [hprod.tprod_eq]
    exact hprod.tendsto_prod_nat
  have hR : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (-q) q N ^ 2)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (-q) q ^ 2)) :=
    (TauCeti.tendsto_qPochhammer hqn (-q)).pow 2
  have hlim : (∏' k : ℕ, lFactor x (q ^ (k + 1))) ≤ TauCeti.qPochhammerInf (-q) q ^ 2 :=
    le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hstep)
  have hsqrt : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      _ = 1 := Real.sqrt_one
  have hprod_nn : 0 ≤ ∏' k : ℕ, lFactor x (q ^ (k + 1)) := by
    rw [hprod.tprod_eq]; exact sq_nonneg _
  have hpref :
      2 * TauCeti.qPochhammerInf q q * Real.sqrt (1 - x ^ 2) / Real.pi ≤
        2 * TauCeti.qPochhammerInf q q / Real.pi := by
    have hnum : 2 * TauCeti.qPochhammerInf q q * Real.sqrt (1 - x ^ 2) ≤
        2 * TauCeti.qPochhammerInf q q :=
      mul_le_of_le_one_right (by positivity) hsqrt
    exact div_le_div_of_nonneg_right hnum Real.pi_pos.le
  rw [qHermiteDensity_def]
  calc
    2 * TauCeti.qPochhammerInf q q * Real.sqrt (1 - x ^ 2) / Real.pi *
        ∏' k : ℕ, lFactor x (q ^ (k + 1))
        ≤ 2 * TauCeti.qPochhammerInf q q / Real.pi *
            TauCeti.qPochhammerInf (-q) q ^ 2 :=
      mul_le_mul hpref hlim hprod_nn (by positivity)
    _ = 2 * TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q ^ 2 / Real.pi := by
      ring

private lemma pair_lFactor_neg_half_ge (m : ℕ) :
    ((1 + (-1 / 2 : ℝ) ^ (2 * m + 1)) * (1 + (-1 / 2 : ℝ) ^ (2 * m + 2))) ^ 2 ≤
      lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (2 * m + 1)) *
        lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (2 * m + 2)) := by
  have ht0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * m + 1) := by positivity
  have ht1 : (1 / 2 : ℝ) ^ (2 * m + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (2 * m + 1) = (1 / 2 : ℝ) ^ (2 * m) * (1 / 2) := by ring
      _ ≤ 1 * (1 / 2) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 1 / 2 := one_mul _
  have hodd : (-1 / 2 : ℝ) ^ (2 * m + 1) = -((1 / 2 : ℝ) ^ (2 * m + 1)) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
  have heven : (-1 / 2 : ℝ) ^ (2 * m + 2) = (1 / 2 : ℝ) ^ (2 * m + 1) / 2 := by
    rw [pow_succ, hodd]; ring
  rw [hodd, heven]
  simp only [lFactor_def]
  set t : ℝ := (1 / 2 : ℝ) ^ (2 * m + 1)
  have hdiff : ((1 + -t) ^ 2 - 4 * -t * (1 / 2 : ℝ) ^ 2) *
      ((1 + t / 2) ^ 2 - 4 * (t / 2) * (1 / 2 : ℝ) ^ 2) - ((1 + -t) * (1 + t / 2)) ^ 2 =
      t * (1 / 2 + t * (3 / 2 - t / 4)) := by ring
  linarith [hdiff, mul_nonneg ht0 (by nlinarith : (0 : ℝ) ≤ 1 / 2 + t * (3 / 2 - t / 4))]

/-- Counterexample witness showing that the inline upper bound Eq. (1.17) fails for negative $q$:
at $q = -1/2 \in (-1, 1)$ and $x = 1/2 \in [-1, 1]$, $f_h(x \mid q)$ strictly exceeds
$2 (q; q)_\infty (-q; q)_\infty^2 / \pi$. -/
theorem qHermiteDensity_gt_bound_neg_half :
    2 * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (-1 / 2) *
      TauCeti.qPochhammerInf (1 / 2 : ℝ) (-1 / 2) ^ 2 / Real.pi <
    qHermiteDensity (-1 / 2) (1 / 2) := by
  have hq : |(-1 / 2 : ℝ)| < 1 := by norm_num
  have hqpos := qPochhammerInf_pos_of_abs_lt_one hq hq
  have hmqpos := qPochhammerInf_pos_of_abs_lt_one hq (by norm_num : |(1 / 2 : ℝ)| < 1)
  have hstep : ∀ N : ℕ,
      (63 / 25 : ℝ) * TauCeti.qPochhammer (1 / 2 : ℝ) (-1 / 2) (2 * (N + 1)) ^ 2 ≤
        ∏ k ∈ Finset.range (2 * (N + 1)), lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (k + 1)) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, mul_one, TauCeti.qPochhammer_def, lFactor_def,
        Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
      norm_num
    | succ N ih =>
      have h2 : 2 * (N + 1 + 1) = 2 * (N + 1) + 1 + 1 := by omega
      have hfac : ∀ k : ℕ, (1 : ℝ) - (1 / 2) * (-1 / 2) ^ k = 1 + (-1 / 2 : ℝ) ^ (k + 1) :=
        fun k ↦ by rw [pow_succ]; ring
      rw [h2, Finset.prod_range_succ, Finset.prod_range_succ,
        TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, hfac, hfac]
      have hmul := mul_le_mul ih (pair_lFactor_neg_half_ge (N + 1)) (sq_nonneg _)
        (Finset.prod_nonneg fun k _ ↦ lFactor_nonneg (by norm_num))
      linarith [hmul,
        show (63 / 25 : ℝ) * ((TauCeti.qPochhammer (1 / 2 : ℝ) (-1 / 2) (2 * (N + 1)) *
          (1 + (-1 / 2 : ℝ) ^ (2 * (N + 1) + 1))) *
          (1 + (-1 / 2 : ℝ) ^ (2 * (N + 1) + 1 + 1))) ^ 2 =
          ((63 / 25 : ℝ) * TauCeti.qPochhammer (1 / 2 : ℝ) (-1 / 2) (2 * (N + 1)) ^ 2) *
            ((1 + (-1 / 2 : ℝ) ^ (2 * (N + 1) + 1)) *
              (1 + (-1 / 2 : ℝ) ^ (2 * (N + 1) + 2))) ^ 2 by ring,
        show (∏ k ∈ Finset.range (2 * (N + 1)), lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (k + 1))) *
          (lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (2 * (N + 1) + 1)) *
            lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (2 * (N + 1) + 2))) =
          (∏ k ∈ Finset.range (2 * (N + 1)), lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (k + 1))) *
            lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (2 * (N + 1) + 1)) *
            lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (2 * (N + 1) + 1 + 1)) by ring]
  have hsub : Filter.Tendsto (fun N : ℕ ↦ 2 * (N + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
  have hL := (((TauCeti.tendsto_qPochhammer (by norm_num : ‖(-1 / 2 : ℝ)‖ < 1) (1 / 2)).comp
    hsub).pow 2).const_mul (63 / 25 : ℝ)
  have hprod := hasProd_lFactor_succ hq (by norm_num : |(1 / 2 : ℝ)| ≤ 1)
  have hR_all : Filter.Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n,
      lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (k + 1))) Filter.atTop
      (nhds (∏' k : ℕ, lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (k + 1)))) := by
    rw [hprod.tprod_eq]; exact hprod.tendsto_prod_nat
  have hlim := le_of_tendsto_of_tendsto hL (hR_all.comp hsub) (Filter.Eventually.of_forall hstep)
  have hsqrt : (1 : ℝ) < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (63 / 25) := by
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (63 / 25)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 - (1 / 2 : ℝ) ^ 2)]
  have hmul1 : TauCeti.qPochhammerInf (1 / 2 : ℝ) (-1 / 2) ^ 2 <
      Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * ∏' k : ℕ, lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (k + 1)) := by
    have h1 := mul_lt_mul_of_pos_right hsqrt (sq_pos_of_pos hmqpos)
    have h2 := mul_le_mul_of_nonneg_left hlim (Real.sqrt_nonneg (1 - (1 / 2 : ℝ) ^ 2))
    linarith [h1, h2]
  rw [qHermiteDensity_def]
  have hmul2 := mul_lt_mul_of_pos_left hmul1 (div_pos (mul_pos two_pos hqpos) Real.pi_pos)
  linarith [hmul2,
    show (2 * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (-1 / 2) / Real.pi) *
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (-1 / 2) ^ 2 =
      2 * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (-1 / 2) *
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (-1 / 2) ^ 2 / Real.pi by ring,
    show (2 * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (-1 / 2) / Real.pi) *
        (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * ∏' k : ℕ, lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (k + 1))) =
      2 * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (-1 / 2) *
        Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) / Real.pi *
        ∏' k : ℕ, lFactor (1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ (k + 1)) by ring]

/-! #### Remark 3: $q = 0$ and $q = 1$ specializations -/

/-- Wigner semicircle density specialization $f_h(x \mid 0) = 2 \sqrt{1 - x^2} / \pi$. -/
theorem qHermiteDensity_zero_left (x : ℝ) :
    qHermiteDensity 0 x = 2 * Real.sqrt (1 - x ^ 2) / Real.pi := by
  rw [qHermiteDensity_def, TauCeti.qPochhammerInf_zero_right, sub_zero, mul_one]
  have h1 : (∏' k : ℕ, lFactor x ((0 : ℝ) ^ (k + 1))) = 1 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [h1, mul_one]

/-- Cauchy-type kernel specialization $\varphi_h(x \mid a, 0) = 1 / (1 - 2 a x + a^2)$ for
$|a| < 1$ and $|x| \le 1$. -/
theorem qHermiteKernel_zero_left {a x : ℝ} (ha : |a| < 1) (hx : |x| ≤ 1) :
    qHermiteKernel 0 a x = 1 / (1 - 2 * a * x + a ^ 2) := by
  rw [qHermiteKernel_eq_inv_tprod (by norm_num) ha hx]
  have hp : (∏' k : ℕ, vFactor x (a * (0 : ℝ) ^ k)) = vFactor x a := by
    have hsupp : ∀ k : ℕ, k ∉ ({0} : Finset ℕ) → vFactor x (a * (0 : ℝ) ^ k) = 1 := by
      intro k hk
      have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
      rw [zero_pow hk0, mul_zero, vFactor_zero_right]
    rw [tprod_eq_prod hsupp, Finset.prod_singleton, pow_zero, mul_one]
  rw [hp, vFactor_def]

/-- Standard Gaussian probability density $e^{-x^2 / 2} / \sqrt{2 \pi}$ corresponding to the
$q = 1$ rescaled limit of the continuous $q$-Hermite density. -/
noncomputable def gaussianHermiteDensity (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- Explicit formula for `gaussianHermiteDensity`. -/
theorem gaussianHermiteDensity_def (x : ℝ) :
    gaussianHermiteDensity x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) :=
  rfl

/-- Compatibility with `ProbabilityTheory.gaussianPDFReal 0 1`. -/
theorem gaussianHermiteDensity_eq_gaussianPDFReal (x : ℝ) :
    gaussianHermiteDensity x = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  rw [gaussianHermiteDensity_def, ProbabilityTheory.gaussianPDFReal_def]
  simp [div_eq_inv_mul]

/-- Orthogonality of the probabilists' Hermite polynomials against `gaussianHermiteDensity`:
$\int_{-\infty}^{\infty} H_n(x) H_m(x) \frac{e^{-x^2 / 2}}{\sqrt{2 \pi}} \, dx = n! \, \delta_{nm}$.
-/
theorem integral_hermite_mul_gaussianHermiteDensity (n m : ℕ) :
    (∫ x : ℝ,
        Polynomial.aeval x (Polynomial.hermite n) *
          Polynomial.aeval x (Polynomial.hermite m) * gaussianHermiteDensity x) =
      if n = m then (n.factorial : ℝ) else 0 := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have heq :
      (fun x : ℝ ↦
          Polynomial.aeval x (Polynomial.hermite n) *
            Polynomial.aeval x (Polynomial.hermite m) * gaussianHermiteDensity x) =
        fun x : ℝ ↦
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Polynomial.aeval x (Polynomial.hermite n) *
              Polynomial.aeval x (Polynomial.hermite m) * Real.exp (-(x ^ 2 / 2))) := by
    ext x
    rw [gaussianHermiteDensity_def, neg_div]
    ring
  rw [heq, MeasureTheory.integral_const_mul, TauCeti.integral_hermite_mul_hermite_mul_gaussian]
  split_ifs with h
  · subst h
    field_simp [hsqrt_pos.ne']
  · simp

/-- Exponential generating function (`HasSum` form) for the probabilists' Hermite polynomials
corresponding to the $q = 1$ characteristic function $e^{a x - a^2 / 2}$. -/
theorem hasSum_hermite_charFun (a x : ℝ) :
    HasSum (fun j : ℕ ↦ a ^ j / (j.factorial : ℝ) * Polynomial.aeval x (Polynomial.hermite j))
      (Real.exp (a * x - a ^ 2 / 2)) := by
  have hc := Polynomial.hasSum_hermite_generating_function (x : ℂ) (a : ℂ)
  have hre := hc.map (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
    Complex.continuous_re
  have hcast_exp :
      Complex.re (Complex.exp ((x : ℂ) * (a : ℂ) - (a : ℂ) ^ 2 / 2)) =
        Real.exp (a * x - a ^ 2 / 2) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_sub, ← Complex.ofReal_exp, Complex.ofReal_re, mul_comm x a]
  change HasSum (fun j : ℕ ↦ Complex.re _) (Complex.re _) at hre
  rw [hcast_exp] at hre
  refine hre.congr_fun fun j ↦ ?_
  have haeval :
      Polynomial.aeval (x : ℂ) (Polynomial.hermite j) =
        ((Polynomial.aeval x (Polynomial.hermite j) : ℝ) : ℂ) := by
    have hmap := Polynomial.aeval_algHom_apply
      (Complex.ofRealHom.toIntAlgHom : ℝ →ₐ[ℤ] ℂ) x (Polynomial.hermite j)
    simpa using hmap
  rw [haeval, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.ofReal_re]
  ring


end ContinuousQHermiteDensity

end Papers.arxiv_1112_4830
