module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany and Hesam Sharifi,
"Some Results for the Apostol-Genocchi Polynomials of Higher Order", arXiv:1104.1501 (v1),
https://arxiv.org/abs/1104.1501. Original paper copyright (c) 2011 Hassan Jolany and Hesam
Sharifi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi

import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Classical Genocchi Generating Series, Higher-Order Kernel PDEs, and Order Integrality

This module formalizes Section 1 ("Preliminaries and motivation") of Hassan Jolany and Hesam
Sharifi, *"Some results for the Apostol-Genocchi polynomials of higher order"*
(`arXiv:1104.1501v1`), building on `PaperLib.NumberTheory.BernoulliPolynomial`:
* unsigned Genocchi numbers `unsignedGenocchiNumber`, convergent complex exponential generating
  series for `genocchiNumber` and `Polynomial.genocchi` on $\|z\| < \pi$, and real hyperbolic and
  circular generating series (`-\tanh(t/2)` and `\tan(x/2)`) on $(-\pi, \pi)$;
* Euler-number expansions of $G_{2n}$ (signed and unsigned), the Euler-polynomial bridge
  $G_{2n} = 2n E_{2n-1}(0)$, explicit values $G_8 = 17$, $G_{10} = -155$, $G_{12} = 2073$, explicit
  polynomials $G_3(X), \dots, G_6(X)$, exact degree $k - 1$ for $k \ge 1$, and leading coefficient
  $k$;
* the higher-order generating kernel $\phi(x, t; \alpha) = \left(\frac{2t}{e^t + 1}\right)^\alpha
  e^{xt}$ (`genocchiKernelPhi`, guarded off its singular locus $t = 0$ and $e^t + 1 = 0$), its
  partial differential equations, and the sharp characterization that $\phi(0, t; \alpha)$ admits a
  convergent Maclaurin series on some $(0, r)$ ($r > 0$) if and only if $\alpha \in \mathbb{N}$.

## Main declarations

- `unsignedGenocchiNumber`, `unsignedGenocchiNumber_def`, `unsignedGenocchiNumber_two_mul`
- `hasSum_genocchiNumber_mul_pow_div_factorial`, `hasSum_aeval_genocchi_mul_pow_div_factorial`,
  `hasSum_genocchiNumber_two_mul_tanh`, `hasSum_neg_pow_unsignedGenocchiNumber_tanh`,
  `hasSum_unsignedGenocchiNumber_two_mul_tan`
- `genocchiNumber_two_mul_eq_sum_eulerNumber`,
  `unsignedGenocchiNumber_two_mul_eq_sum_unsigned_euler`,
  `genocchiNumber_two_mul_eq_euler_eval_zero`, `genocchiNumber_eight`, `genocchiNumber_ten`,
  `genocchiNumber_twelve`
- `Polynomial.genocchi_succ_eq_mul_euler`, `Polynomial.genocchi_three`, `Polynomial.genocchi_four`,
  `Polynomial.genocchi_five`, `Polynomial.genocchi_six`, `Polynomial.degree_genocchi`,
  `Polynomial.natDegree_genocchi`, `Polynomial.leadingCoeff_genocchi`
- `genocchiKernelPhi`, `genocchiKernelPhi_of_ne_zero`, `deriv_genocchiKernelPhi_left`,
  `pde_genocchiKernelPhi_slitPlane`, `pde_genocchiKernelPhi`,
  `not_exists_hasSum_genocchiKernelPhi_neg_one`,
  `exists_hasSum_genocchiKernelPhi_iff_mem_range_natCast`

## Source correspondence

- `arXiv:1104.1501v1`, Section 1 (`main.tex:129-258`, pp. 2–4):
  - Tangent, hyperbolic, and complex generating series (`main.tex:133-161`):
    `unsignedGenocchiNumber`, `hasSum_unsignedGenocchiNumber_two_mul_tan`,
    `hasSum_genocchiNumber_two_mul_tanh`, `hasSum_neg_pow_unsignedGenocchiNumber_tanh`,
    `hasSum_genocchiNumber_mul_pow_div_factorial`, `hasSum_aeval_genocchi_mul_pow_div_factorial`
  - Euler expansions, polynomial bridge, and values $G_8, G_{10}, G_{12}$ (`main.tex:145-157`):
    `genocchiNumber_two_mul_eq_sum_eulerNumber`,
    `unsignedGenocchiNumber_two_mul_eq_sum_unsigned_euler`,
    `genocchiNumber_two_mul_eq_euler_eval_zero`, `genocchiNumber_eight`, `genocchiNumber_ten`,
    `genocchiNumber_twelve`
  - Explicit polynomials $G_3, \dots, G_6$, degree, kernel PDEs, and Maclaurin integrality
    (`main.tex:163-169,242-257`): `Polynomial.genocchi_three`, `Polynomial.genocchi_four`,
    `Polynomial.genocchi_five`, `Polynomial.genocchi_six`, `Polynomial.degree_genocchi`,
    `Polynomial.natDegree_genocchi`, `Polynomial.leadingCoeff_genocchi`, `genocchiKernelPhi`,
    `deriv_genocchiKernelPhi_left`, `pde_genocchiKernelPhi_slitPlane`, `pde_genocchiKernelPhi`,
    `not_exists_hasSum_genocchiKernelPhi_neg_one`,
    `exists_hasSum_genocchiKernelPhi_iff_mem_range_natCast`

## Formalization notes

- Section 1 (`main.tex:153`) writes $G_{2n} = 2(1 - 2^{2n})B_{2n} = 2n E_{2n-1}$ with $E_n$ called
  Euler numbers; classical odd Euler numbers vanish ($E_{2n-1} = 0$), and the identity holds for the
  Euler polynomial value $E_{2n-1}(0)$ (`genocchiNumber_two_mul_eq_euler_eval_zero`).
- Section 1 (`main.tex:166`) states that $G_k(x)$ has degree $k$, whereas $G_0 = 0$ and $G_1 = 1$
  give degree $k - 1$ for $k \ge 1$, matching $G_1(x), \dots, G_6(x)$ (`Polynomial.degree_genocchi`,
  `Polynomial.natDegree_genocchi`).
- Section 1 (`main.tex:242-247`) writes $\left(\frac{2z}{\lambda e^z + 1}\right)^\alpha e^{xz} =
  \sum_{n=0}^\infty G_n^{(\alpha)}(x; \lambda)\frac{z^n}{n!}$ for general $\alpha \in \mathbb{C}$;
  at $\lambda = 1$ and $x = 0$, a convergent Maclaurin series on $(0, r)$ ($r > 0$) exists if and
  only if $\alpha \in \mathbb{N}$ (`exists_hasSum_genocchiKernelPhi_iff_mem_range_natCast`).
- Section 1 (`main.tex:251-257`): `pde_genocchiKernelPhi_slitPlane` establishes the kernel PDE on
  the full complex slit-plane domain $\frac{2t}{e^t + 1} \in \mathbb{C} \setminus (-\infty, 0]$
  (off the principal-branch cut), and `pde_genocchiKernelPhi` specializes it to real $t > 0$.
-/

public section

namespace Papers.arxiv_1104_1501

section ClassicalGenocchiIdentities

open Finset Polynomial
open scoped Topology

/-- The unsigned Genocchi numbers $(-1)^{\lfloor n / 2 \rfloor} G_n \in \mathbb{Q}$, whose even
entries $(-1)^n G_{2n}$ ($n \ge 1$) form the positive sequence $1, 1, 3, 17, 155, 2073, \dots$. -/
@[nolint defsWithUnderscore]
def unsignedGenocchiNumber (n : ℕ) : ℚ := (-1) ^ (n / 2) * genocchiNumber n

/-- Definitional formula for `unsignedGenocchiNumber`. -/
theorem unsignedGenocchiNumber_def (n : ℕ) :
    unsignedGenocchiNumber n = (-1) ^ (n / 2) * genocchiNumber n := by rfl

/-- At even index $2n$, `unsignedGenocchiNumber (2 * n)` equals $(-1)^n G_{2n}$. -/
@[simp, grind =]
theorem unsignedGenocchiNumber_two_mul (n : ℕ) :
    unsignedGenocchiNumber (2 * n) = (-1) ^ n * genocchiNumber (2 * n) := by
  rw [unsignedGenocchiNumber_def, Nat.mul_div_right n two_pos]

/-- Every Genocchi polynomial of positive index factors via the preceding Euler polynomial:
$G_{k+1}(X) = (k + 1) E_k(X)$ in $\mathbb{Q}[X]$. -/
theorem Polynomial.genocchi_succ_eq_mul_euler (k : ℕ) :
    Polynomial.genocchi (k + 1) = ((k : ℚ[X]) + 1) * Polynomial.euler k := by
  apply Polynomial.funext; intro x
  have hu : IsUnit (PowerSeries.exp ℚ + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one]
    norm_num
  have hser : PowerSeries.genocchiPoly x = PowerSeries.X * PowerSeries.eulerPoly x := by
    apply hu.mul_left_injective
    have h1 := PowerSeries.exp_add_one_mul_genocchiPoly (A := ℚ) x
    have h2 := congr_arg (PowerSeries.X * ·) (PowerSeries.exp_add_one_mul_eulerPoly (R := ℚ) x)
    rw [two_smul] at h1
    linear_combination h1 - h2
  have hc := congr_arg (PowerSeries.coeff (k + 1)) hser
  rw [PowerSeries.coeff_genocchiPoly, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_eulerPoly,
    coe_aeval_eq_eval, smul_eq_mul, smul_eq_mul] at hc
  have hfac : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  simp only [eval_mul, eval_add, eval_natCast, eval_one]
  have hmul := congr_arg (((k + 1).factorial : ℚ) * ·) hc
  rwa [← mul_assoc, mul_inv_cancel₀ hk1_ne, one_mul, hfac, mul_assoc,
    ← mul_assoc (k.factorial : ℚ), mul_inv_cancel₀ hk_ne, one_mul] at hmul

/-- Convergent complex exponential generating series of the Genocchi polynomials on the open disk
$\|z\| < \pi$: for every $x \in \mathbb{C}$ and $\|z\| < \pi$,
$\sum_{n=0}^\infty G_n(x) \frac{z^n}{n!} = \frac{2z}{e^z + 1} e^{xz}$. -/
theorem hasSum_aeval_genocchi_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (Polynomial.genocchi n) * z ^ n / (n.factorial : ℂ))
      (2 * z / (Complex.exp z + 1) * Complex.exp (x * z)) := by
  have heul := (hasSum_aeval_euler_mul_pow_div_factorial x hz).mul_left z
  rw [show z * eulerGenKernel x z = 2 * z / (Complex.exp z + 1) * Complex.exp (x * z) by
    rw [eulerGenKernel_def]; ring] at heul
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Polynomial.genocchi_zero, map_zero, zero_mul, zero_div, sub_zero]
  refine heul.congr_fun fun k ↦ ?_
  rw [Polynomial.genocchi_succ_eq_mul_euler, map_mul, map_add, map_natCast, map_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
  have hk1 : (k : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero k
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hfk]

/-- Convergent complex exponential generating series of the Genocchi numbers on the open disk
$\|z\| < \pi$: $\sum_{n=0}^\infty G_n \frac{z^n}{n!} = \frac{2z}{e^z + 1}$. -/
theorem hasSum_genocchiNumber_mul_pow_div_factorial {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ (genocchiNumber n : ℂ) * z ^ n / (n.factorial : ℂ))
      (2 * z / (Complex.exp z + 1)) := by
  have h := hasSum_aeval_genocchi_mul_pow_div_factorial 0 hz
  rw [zero_mul, Complex.exp_zero, mul_one] at h
  exact h.congr_fun fun n ↦ by
    rw [Polynomial.aeval_genocchi_zero, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]

/-- Real hyperbolic generating series of the even Genocchi numbers on $|t| < \pi$:
$\sum_{n=0}^\infty G_{2(n+1)} \frac{t^{2(n+1)}}{(2(n+1))!} = -t \tanh(t / 2)$. -/
theorem hasSum_genocchiNumber_two_mul_tanh {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ (genocchiNumber (2 * (n + 1)) : ℝ) * t ^ (2 * (n + 1)) /
        ((2 * (n + 1)).factorial : ℝ)) (-t * Real.tanh (t / 2)) := by
  have ht2 : |t / 2| < Real.pi / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hbern := (Bernoulli.hasSum_rescaled_bernoulli_div_factorial ht2).mul_left t
  rw [mul_neg, ← neg_mul] at hbern
  refine hbern.congr_fun fun n ↦ ?_
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, genocchiNumber_eq_mul_bernoulli (2 * (n + 1))]
  push_cast
  have h4 : (4 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ (2 * n + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  have h16 : (16 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ (2 * (n + 1)) * (2 : ℝ) ^ (2 * n + 1) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_assoc 2, ← pow_add, ← pow_succ']
    congr 1; omega
  rw [div_pow, h4, h16, show t ^ (2 * (n + 1)) = t * t ^ (2 * n + 1) by
    rw [← pow_succ', show 2 * n + 1 + 1 = 2 * (n + 1) by omega]]
  field_simp [show (2 : ℝ) ^ (2 * n + 1) ≠ 0 by positivity,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (n + 1)))]

/-- Real hyperbolic generating series of the unsigned Genocchi numbers on $|t| < \pi$:
$\sum_{n=0}^\infty (-1)^{n+1} G_{2(n+1)}^{\mathrm{unsigned}} \frac{t^{2(n+1)}}{(2(n+1))!} =
-t \tanh(t / 2)$. -/
theorem hasSum_neg_pow_unsignedGenocchiNumber_tanh {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * (unsignedGenocchiNumber (2 * (n + 1)) : ℝ) *
        t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) (-t * Real.tanh (t / 2)) := by
  refine (hasSum_genocchiNumber_two_mul_tanh ht).congr_fun fun n ↦ ?_
  rw [unsignedGenocchiNumber_two_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Real circular tangent generating series of the unsigned Genocchi numbers on $|x| < \pi$:
$\sum_{n=0}^\infty G_{2(n+1)}^{\mathrm{unsigned}} \frac{x^{2(n+1)}}{(2(n+1))!} = x \tan(x / 2)$. -/
theorem hasSum_unsignedGenocchiNumber_two_mul_tan {x : ℝ} (hx : |x| < Real.pi) :
    HasSum (fun n : ℕ ↦ (unsignedGenocchiNumber (2 * (n + 1)) : ℝ) * x ^ (2 * (n + 1)) /
        ((2 * (n + 1)).factorial : ℝ)) (x * Real.tan (x / 2)) := by
  have hz : ‖(x : ℂ) * Complex.I‖ < Real.pi := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] using hx
  have hre := Complex.reCLM.hasSum (hasSum_genocchiNumber_mul_pow_div_factorial hz)
  have hcos : Real.cos (x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩).ne'
  have hrhs_c : 2 * ((x : ℂ) * Complex.I) / (Complex.exp ((x : ℂ) * Complex.I) + 1) =
      ((x * Real.tan (x / 2) : ℝ) : ℂ) + (x : ℂ) * Complex.I := by
    rw [div_eq_iff (Complex.exp_add_one_ne_zero_of_norm_lt_pi hz), Complex.exp_mul_I]
    have hc2 : Complex.cos (x : ℂ) = 2 * Complex.cos ((x : ℂ) / 2) ^ 2 - 1 := by
      simpa [show 2 * ((x : ℂ) / 2) = (x : ℂ) by ring] using Complex.cos_two_mul ((x : ℂ) / 2)
    have hs2 : Complex.sin (x : ℂ) = 2 * Complex.sin ((x : ℂ) / 2) * Complex.cos ((x : ℂ) / 2) := by
      simpa [show 2 * ((x : ℂ) / 2) = (x : ℂ) by ring] using Complex.sin_two_mul ((x : ℂ) / 2)
    have hcosC : Complex.cos ((x : ℂ) / 2) ≠ 0 := by
      rw [show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos]
      exact Complex.ofReal_ne_zero.mpr hcos
    rw [hc2, hs2, Real.tan_eq_sin_div_cos]; push_cast; field_simp [hcosC]
    linear_combination -2 * (x : ℂ) * Complex.cos ((x : ℂ) / 2) * Complex.I *
        Complex.sin_sq_add_cos_sq ((x : ℂ) / 2) -
      2 * (x : ℂ) * Complex.sin ((x : ℂ) / 2) * Complex.cos ((x : ℂ) / 2) ^ 2 * Complex.I_sq
  have hrhs : Complex.reCLM (2 * ((x : ℂ) * Complex.I) / (Complex.exp ((x : ℂ) * Complex.I) + 1)) =
      x * Real.tan (x / 2) := by
    rw [hrhs_c, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero]
  rw [hrhs] at hre
  have heven : HasSum (fun m : ℕ ↦ Complex.reCLM ((genocchiNumber (2 * m) : ℂ) *
      ((x : ℂ) * Complex.I) ^ (2 * m) / ((2 * m).factorial : ℂ))) (x * Real.tan (x / 2)) := by
    refine ((Nat.divModEquiv 2).symm.hasSum_iff.mpr hre).prod_fiberwise fun m ↦ ?_
    convert hasSum_fintype (_ : Fin 2 → ℝ) using 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Function.comp_def, Nat.divModEquiv_symm_apply, Fin.val_zero, Fin.succ_zero_eq_one,
      Fin.val_one, add_zero, mul_comm m 2]
    have hodd_zero : Complex.reCLM ((genocchiNumber (2 * m + 1) : ℂ) *
        ((x : ℂ) * Complex.I) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) = 0 := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [Complex.reCLM_apply]
      · rw [genocchiNumber_eq_zero_of_odd (Nat.odd_iff.mpr (by omega)) (by omega)]; simp
    rw [hodd_zero, add_zero]
  have hshift := (hasSum_nat_add_iff' 1).mpr heven
  simp only [sum_range_one, mul_zero, genocchiNumber_zero, Rat.cast_zero, zero_mul, zero_div,
    map_zero, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hIpow : ((x : ℂ) * Complex.I) ^ (2 * (n + 1)) =
      ((-1 : ℂ) ^ (n + 1)) * (x : ℂ) ^ (2 * (n + 1)) := by
    rw [mul_pow, mul_comm ((x : ℂ) ^ _), pow_mul Complex.I 2 (n + 1), Complex.I_sq]
  have hterm : (genocchiNumber (2 * (n + 1)) : ℂ) * ((x : ℂ) * Complex.I) ^ (2 * (n + 1)) /
      ((2 * (n + 1)).factorial : ℂ) = (((unsignedGenocchiNumber (2 * (n + 1)) : ℝ) *
        x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) : ℝ) : ℂ) := by
    rw [hIpow, unsignedGenocchiNumber_two_mul]; push_cast; ring
  rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]

/-- Bridge expressing even Genocchi numbers via the value of the odd Euler polynomials at $0$:
for every $n \ge 1$, $G_{2n} = 2n E_{2n-1}(0)$. -/
theorem genocchiNumber_two_mul_eq_euler_eval_zero {n : ℕ} (hn : 1 ≤ n) :
    genocchiNumber (2 * n) = 2 * (n : ℚ) * (Polynomial.euler (2 * n - 1)).eval 0 := by
  conv_lhs =>
    rw [← Polynomial.eval_genocchi_zero (2 * n), show 2 * n = (2 * n - 1) + 1 by omega]
  rw [Polynomial.genocchi_succ_eq_mul_euler (2 * n - 1), eval_mul, eval_add, eval_natCast, eval_one]
  have hcast : ((2 * n - 1 : ℕ) : ℚ) + 1 = 2 * (n : ℚ) :=
    mod_cast (by omega : (2 * n - 1) + 1 = 2 * n)
  rw [hcast]

private lemma sum_range_two_mul_eq_of_odd_zero {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) (hodd : ∀ k : ℕ, g (2 * k + 1) = 0) (n : ℕ) :
    (∑ j ∈ range (2 * n), g j) = ∑ k ∈ range n, g (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      hodd n, add_zero, ih, sum_range_succ]

/-- Expansion of the even Genocchi numbers $G_{2n}$ ($n \ge 1$) in terms of the even classical
Euler numbers $E_{2k}$:
$G_{2n} = - \sum_{k=0}^{n-1} (n - k) \binom{2n}{2k} \frac{E_{2k}}{2^{2n - 2}}$. -/
theorem genocchiNumber_two_mul_eq_sum_eulerNumber {n : ℕ} (hn : 1 ≤ n) :
    genocchiNumber (2 * n) =
      - ∑ k ∈ Finset.range n,
          ((n - k : ℕ) : ℚ) * ((2 * n).choose (2 * k) : ℚ) * eulerNumber (2 * k) /
            2 ^ (2 * n - 2) := by
  rw [genocchiNumber_two_mul_eq_euler_eval_zero hn]
  have happ := Polynomial.aeval_euler_add (R := ℚ) (2 * n - 1) (1 / 2) (-1 / 2)
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id] at happ
  rw [show (1 / 2 : ℚ) + -1 / 2 = 0 by ring, show 2 * n - 1 + 1 = 2 * n by omega] at happ
  rw [happ, sum_range_two_mul_eq_of_odd_zero _ (fun k ↦ by
    have he := eulerNumber_two_mul_add_one k; rw [eulerNumber_def] at he
    rw [(mul_eq_zero.mp he).resolve_left (by positivity), mul_zero, zero_mul]),
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := mem_range.mp hk
  have hev : (Polynomial.euler (2 * k)).eval (1 / 2) = eulerNumber (2 * k) / 2 ^ (2 * k) := by
    rw [eulerNumber_def, mul_div_cancel_left₀ _ (by positivity)]
  have hodd_exp : (-1 / 2 : ℚ) ^ (2 * n - 1 - 2 * k) = -(1 / 2 ^ (2 * n - 1 - 2 * k)) := by
    have hodd : Odd (2 * n - 1 - 2 * k) := ⟨n - 1 - k, by omega⟩
    rw [show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by ring, hodd.neg_pow, one_div_pow]
  have h2comb : (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * n - 1 - 2 * k) = 2 * (2 : ℚ) ^ (2 * n - 2) := by
    rw [← pow_add, show 2 * k + (2 * n - 1 - 2 * k) = (2 * n - 2) + 1 by omega, pow_succ']
  have hbinom_nat :
      (2 * n) * (2 * n - 1).choose (2 * k) = 2 * (n - k) * (2 * n).choose (2 * k) := by
    have h1 := Nat.add_one_mul_choose_eq (2 * n - 1) (2 * k)
    have h2 : (2 * n - 1 + 1).choose (2 * k + 1) * (2 * k + 1) =
        (2 * n).choose (2 * k) * (2 * n - 2 * k) := by
      rw [show 2 * n - 1 + 1 = 2 * n by omega]
      exact Nat.choose_succ_right_eq (2 * n) (2 * k)
    nlinarith [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 2 * k = 2 * (n - k) by omega]
  have hbinom : 2 * (n : ℚ) * ((2 * n - 1).choose (2 * k) : ℚ) =
      2 * ((n - k : ℕ) : ℚ) * ((2 * n).choose (2 * k) : ℚ) := mod_cast hbinom_nat
  rw [hev, hodd_exp]
  calc 2 * (n : ℚ) * (((2 * n - 1).choose (2 * k) : ℚ) * (eulerNumber (2 * k) / 2 ^ (2 * k)) *
          -(1 / 2 ^ (2 * n - 1 - 2 * k)))
      = -((2 * (n : ℚ) * ((2 * n - 1).choose (2 * k) : ℚ)) * eulerNumber (2 * k) /
          ((2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * n - 1 - 2 * k))) := by
        field_simp [show (2 : ℚ) ^ (2 * k) ≠ 0 by positivity,
          show (2 : ℚ) ^ (2 * n - 1 - 2 * k) ≠ 0 by positivity]
    _ = -(2 * ((n - k : ℕ) : ℚ) * ((2 * n).choose (2 * k) : ℚ) * eulerNumber (2 * k) /
          (2 * (2 : ℚ) ^ (2 * n - 2))) := by rw [hbinom, h2comb]
    _ = -(((n - k : ℕ) : ℚ) * ((2 * n).choose (2 * k) : ℚ) * eulerNumber (2 * k) /
          2 ^ (2 * n - 2)) := by field_simp [show (2 : ℚ) ^ (2 * n - 2) ≠ 0 by positivity]

/-- Unsigned Euler-number expansion of `unsignedGenocchiNumber (2 * n)` for $n \ge 1$, expressed in
terms of the positive unsigned Euler numbers $(-1)^k E_{2k}$:
$G_{2n}^{\mathrm{unsigned}} =
\sum_{k=0}^{n-1} (-1)^{n - 1 - k} (n - k) \binom{2n}{2k} \frac{(-1)^k E_{2k}}{2^{2n - 2}}$. -/
theorem unsignedGenocchiNumber_two_mul_eq_sum_unsigned_euler {n : ℕ} (hn : 1 ≤ n) :
    unsignedGenocchiNumber (2 * n) =
      ∑ k ∈ Finset.range n,
        (-1 : ℚ) ^ (n - 1 - k) * ((n - k : ℕ) : ℚ) * ((2 * n).choose (2 * k) : ℚ) *
          ((-1 : ℚ) ^ k * eulerNumber (2 * k)) / 2 ^ (2 * n - 2) := by
  rw [unsignedGenocchiNumber_two_mul, genocchiNumber_two_mul_eq_sum_eulerNumber hn, mul_neg,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := mem_range.mp hk
  have hsign : -((-1 : ℚ) ^ n) = (-1 : ℚ) ^ (n - 1 - k) * (-1 : ℚ) ^ k := by
    rw [← pow_add, show n - 1 - k + k = n - 1 by omega]
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  linear_combination
    (((n - k : ℕ) : ℚ) * ((2 * n).choose (2 * k) : ℚ) * eulerNumber (2 * k) / 2 ^ (2 * n - 2)) *
      hsign

/-- At $n = 8$, the eighth Genocchi number is $G_8 = 17$. -/
@[simp, grind =]
theorem genocchiNumber_eight : genocchiNumber 8 = 17 := by
  have hg7 : genocchiNumber 7 = 0 := genocchiNumber_eq_zero_of_odd ⟨3, by ring⟩ (by decide)
  have hr := sum_choose_genocchiNumber_add_genocchiNumber 8
  simp only [sum_range_succ, sum_range_zero, genocchiNumber_zero, genocchiNumber_one,
    genocchiNumber_two, genocchiNumber_three, genocchiNumber_four, genocchiNumber_five,
    genocchiNumber_six, hg7] at hr
  norm_num [Nat.choose] at hr; linarith

/-- At $n = 10$, the tenth Genocchi number is $G_{10} = -155$. -/
@[simp, grind =]
theorem genocchiNumber_ten : genocchiNumber 10 = -155 := by
  have hg7 : genocchiNumber 7 = 0 := genocchiNumber_eq_zero_of_odd ⟨3, by ring⟩ (by decide)
  have hg9 : genocchiNumber 9 = 0 := genocchiNumber_eq_zero_of_odd ⟨4, by ring⟩ (by decide)
  have hr := sum_choose_genocchiNumber_add_genocchiNumber 10
  simp only [sum_range_succ, sum_range_zero, genocchiNumber_zero, genocchiNumber_one,
    genocchiNumber_two, genocchiNumber_three, genocchiNumber_four, genocchiNumber_five,
    genocchiNumber_six, hg7, genocchiNumber_eight, hg9] at hr
  norm_num [Nat.choose] at hr; linarith

/-- At $n = 12$, the twelfth Genocchi number is $G_{12} = 2073$. -/
@[simp, grind =]
theorem genocchiNumber_twelve : genocchiNumber 12 = 2073 := by
  have hg7 : genocchiNumber 7 = 0 := genocchiNumber_eq_zero_of_odd ⟨3, by ring⟩ (by decide)
  have hg9 : genocchiNumber 9 = 0 := genocchiNumber_eq_zero_of_odd ⟨4, by ring⟩ (by decide)
  have hg11 : genocchiNumber 11 = 0 := genocchiNumber_eq_zero_of_odd ⟨5, by ring⟩ (by decide)
  have hr := sum_choose_genocchiNumber_add_genocchiNumber 12
  simp only [sum_range_succ, sum_range_zero, genocchiNumber_zero, genocchiNumber_one,
    genocchiNumber_two, genocchiNumber_three, genocchiNumber_four, genocchiNumber_five,
    genocchiNumber_six, hg7, genocchiNumber_eight, hg9, genocchiNumber_ten, hg11] at hr
  norm_num [Nat.choose] at hr; linarith

end ClassicalGenocchiIdentities

namespace Polynomial

section ExplicitGenocchiAndDegree

open Finset _root_.Polynomial

/-- Explicit formula for the third Genocchi polynomial: $G_3(X) = 3 X^2 - 3 X$. -/
theorem genocchi_three : Polynomial.genocchi 3 = 3 * X ^ 2 - 3 * X := by
  rw [genocchi_succ_eq_mul_euler 2, euler_two]; norm_num; ring

/-- Explicit formula for the fourth Genocchi polynomial: $G_4(X) = 4 X^3 - 6 X^2 + 1$. -/
theorem genocchi_four : Polynomial.genocchi 4 = 4 * X ^ 3 - 6 * X ^ 2 + 1 := by
  apply Polynomial.funext; intro x
  rw [genocchi_succ_eq_mul_euler 3, euler_three]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_natCast, eval_one]
  norm_num; ring

/-- Explicit formula for the fifth Genocchi polynomial: $G_5(X) = 5 X^4 - 10 X^3 + 5 X$. -/
theorem genocchi_five : Polynomial.genocchi 5 = 5 * X ^ 4 - 10 * X ^ 3 + 5 * X := by
  apply Polynomial.funext; intro x
  simp only [eval_genocchi, sum_range_succ, sum_range_zero, genocchiNumber_zero, genocchiNumber_one,
    genocchiNumber_two, genocchiNumber_three, genocchiNumber_four, genocchiNumber_five, eval_add,
    eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X]; norm_num [Nat.choose]; ring

/-- Explicit formula for the sixth Genocchi polynomial: $G_6(X) = 6 X^5 - 15 X^4 + 15 X^2 - 3$. -/
theorem genocchi_six : Polynomial.genocchi 6 = 6 * X ^ 5 - 15 * X ^ 4 + 15 * X ^ 2 - 3 := by
  apply Polynomial.funext; intro x
  simp only [eval_genocchi, sum_range_succ, sum_range_zero, genocchiNumber_zero, genocchiNumber_one,
    genocchiNumber_two, genocchiNumber_three, genocchiNumber_four, genocchiNumber_five,
    genocchiNumber_six, eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X]
  norm_num [Nat.choose]; ring

private lemma genocchi_succ_decomp (m : ℕ) :
    ∃ q : ℚ[X], q.degree < (m : WithBot ℕ) ∧
      Polynomial.genocchi (m + 1) = q + monomial m ((m : ℚ) + 1) := by
  rw [Polynomial.genocchi_def, sum_range_succ', sum_range_succ']
  simp only [Nat.sub_zero, genocchiNumber_zero, mul_zero, monomial_zero_right, add_zero, zero_add,
    Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, genocchiNumber_one,
    mul_one]
  refine ⟨∑ i ∈ range m, monomial (m + 1 - (i + 1 + 1))
    (((m + 1).choose (i + 1 + 1) : ℚ) * genocchiNumber (i + 1 + 1)), ?_, rfl⟩
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi ↦ ?_)
  have him : m + 1 - (i + 1 + 1) < m := by have := mem_range.mp hi; omega
  exact (degree_monomial_le _ _).trans_lt (Nat.cast_lt.mpr him)

/-- Exact `WithBot ℕ` degree of the $k$-th Genocchi polynomial for $k \ge 1$:
$\deg G_k(X) = k - 1$. -/
@[simp]
theorem degree_genocchi {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.genocchi k).degree = ((k - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨q, hq, hdecomp⟩ := genocchi_succ_decomp m
  have hm_deg : (monomial m ((m : ℚ) + 1)).degree = (m : WithBot ℕ) :=
    degree_monomial m (by positivity)
  rw [Nat.add_sub_cancel, hdecomp, degree_add_eq_right_of_degree_lt (hq.trans_eq hm_deg.symm),
    hm_deg]

/-- Exact natural degree of the $k$-th Genocchi polynomial for $k \ge 1$:
$\mathrm{natDegree}\,G_k(X) = k - 1$. -/
@[simp]
theorem natDegree_genocchi {k : ℕ} (hk : 1 ≤ k) : (Polynomial.genocchi k).natDegree = k - 1 :=
  natDegree_eq_of_degree_eq_some (degree_genocchi hk)

/-- Leading coefficient of the $k$-th Genocchi polynomial for $k \ge 1$: the coefficient of
$X^{k-1}$ in $G_k(X)$ equals $k$. -/
@[simp]
theorem leadingCoeff_genocchi {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.genocchi k).leadingCoeff = k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨q, hq, hdecomp⟩ := genocchi_succ_decomp m
  have hm_deg : (monomial m ((m : ℚ) + 1)).degree = (m : WithBot ℕ) :=
    degree_monomial m (by positivity)
  rw [hdecomp, leadingCoeff_add_of_degree_lt (hq.trans_eq hm_deg.symm),
    leadingCoeff_monomial, Nat.cast_add, Nat.cast_one]

end ExplicitGenocchiAndDegree

end Polynomial

section HigherOrderKernelPDE

open Complex
open scoped Topology

/-- The higher-order Genocchi generating kernel
$\phi(x, t; \alpha) = \left(\frac{2t}{e^t + 1}\right)^\alpha e^{xt}$ on $\mathbb{C}^3$, evaluated
via the principal branch of the complex power off its singular locus $t = 0$ and $e^t + 1 = 0$ (and
set to $0$ on the singular locus so division by zero and $0^\alpha$ are never evaluated). -/
@[nolint defsWithUnderscore]
noncomputable def genocchiKernelPhi (x t α : ℂ) : ℂ :=
  @ite ℂ (t ≠ 0 ∧ Complex.exp t + 1 ≠ 0) (Classical.propDecidable _)
    ((2 * t / (Complex.exp t + 1)) ^ α * Complex.exp (x * t)) 0

/-- Definitional formula for `genocchiKernelPhi`. -/
theorem genocchiKernelPhi_def (x t α : ℂ) :
    genocchiKernelPhi x t α =
      @ite ℂ (t ≠ 0 ∧ Complex.exp t + 1 ≠ 0) (Classical.propDecidable _)
        ((2 * t / (Complex.exp t + 1)) ^ α * Complex.exp (x * t)) 0 := by rfl

/-- Off the singular locus $t = 0$ and $e^t + 1 = 0$, `genocchiKernelPhi x t α` equals
$\left(\frac{2t}{e^t + 1}\right)^\alpha e^{xt}$. -/
@[simp, grind =]
theorem genocchiKernelPhi_of_ne_zero (x : ℂ) {t : ℂ} (ht0 : t ≠ 0) (ht : Complex.exp t + 1 ≠ 0)
    (α : ℂ) :
    genocchiKernelPhi x t α = (2 * t / (Complex.exp t + 1)) ^ α * Complex.exp (x * t) := by
  rw [genocchiKernelPhi_def, ite_eq_left ⟨ht0, ht⟩]

/-- At $x = 0$ off the singular locus, `genocchiKernelPhi 0 t α` reduces to
$\left(\frac{2t}{e^t + 1}\right)^\alpha$. -/
theorem genocchiKernelPhi_zero_left {t : ℂ} (ht0 : t ≠ 0) (ht : Complex.exp t + 1 ≠ 0) (α : ℂ) :
    genocchiKernelPhi 0 t α = (2 * t / (Complex.exp t + 1)) ^ α := by
  rw [genocchiKernelPhi_of_ne_zero 0 ht0 ht α, zero_mul, Complex.exp_zero, mul_one]

/-- Partial derivative of `genocchiKernelPhi` with respect to the spatial variable $x$ away from the
singular locus ($t \ne 0$ and $e^t + 1 \ne 0$):
$\frac{\partial \phi}{\partial x}(x, t; \alpha) = t\,\phi(x, t; \alpha)$. -/
theorem deriv_genocchiKernelPhi_left (x : ℂ) {t : ℂ} (ht0 : t ≠ 0) (ht : Complex.exp t + 1 ≠ 0)
    (α : ℂ) :
    deriv (fun u : ℂ ↦ genocchiKernelPhi u t α) x = t * genocchiKernelPhi x t α := by
  have hd : HasDerivAt (fun u : ℂ ↦ genocchiKernelPhi u t α)
      ((2 * t / (Complex.exp t + 1)) ^ α * (Complex.exp (x * t) * t)) x := by
    simpa only [genocchiKernelPhi_of_ne_zero _ ht0 ht, one_mul] using
      (((hasDerivAt_id' x).mul_const t).cexp).const_mul ((2 * t / (Complex.exp t + 1)) ^ α)
  rw [hd.deriv, genocchiKernelPhi_of_ne_zero x ht0 ht α]; ring

/-- Partial differential equation satisfied by `genocchiKernelPhi` for every $x, \alpha \in
\mathbb{C}$ and every complex $t \in \mathbb{C}$ off the principal-branch cut
($\frac{2t}{e^t + 1} \in \mathbb{C} \setminus (-\infty, 0]$, `main.tex:251-257`):
$t \frac{\partial \phi}{\partial t}(x, t; \alpha) -
\left(\frac{\alpha + tx}{t} - \frac{\alpha e^t}{e^t + 1}\right)
\frac{\partial \phi}{\partial x}(x, t; \alpha) = 0$. -/
theorem pde_genocchiKernelPhi_slitPlane (x α : ℂ) {t : ℂ}
    (ht : 2 * t / (Complex.exp t + 1) ∈ Complex.slitPlane) :
    t * deriv (fun s : ℂ ↦ genocchiKernelPhi x s α) t -
      ((α + t * x) / t - α * Complex.exp t / (Complex.exp t + 1)) *
        deriv (fun u : ℂ ↦ genocchiKernelPhi u t α) x = 0 := by
  let g : ℂ → ℂ := fun s ↦ 2 * s / (Complex.exp s + 1)
  have hg_ne : g t ≠ 0 := Complex.slitPlane_ne_zero ht
  have ht_ne : t ≠ 0 := by
    intro h0; apply hg_ne; simp [g, h0]
  have hep_ne : Complex.exp t + 1 ≠ 0 := by
    intro h0; apply hg_ne; simp [g, h0]
  have hg_deriv : HasDerivAt g
      ((2 * (Complex.exp t + 1) - 2 * t * Complex.exp t) / (Complex.exp t + 1) ^ 2) t := by
    have hnum : HasDerivAt (fun s : ℂ ↦ 2 * s) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℂ)
    exact hnum.div ((Complex.hasDerivAt_exp t).add_const 1) hep_ne
  have hexp_deriv : HasDerivAt (fun s : ℂ ↦ Complex.exp (x * s))
      (Complex.exp (x * t) * x) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul x).cexp
  have hphi_eq : (fun s : ℂ ↦ genocchiKernelPhi x s α) =ᶠ[𝓝 t]
      fun s ↦ g s ^ α * Complex.exp (x * s) := by
    have hopen : IsOpen {s : ℂ | s ≠ 0 ∧ Complex.exp s + 1 ≠ 0} :=
      isOpen_ne.inter (isOpen_ne.preimage (Complex.continuous_exp.add continuous_const))
    filter_upwards [hopen.mem_nhds ⟨ht_ne, hep_ne⟩] with s hs
    exact genocchiKernelPhi_of_ne_zero x hs.1 hs.2 α
  have hphi_deriv : HasDerivAt (fun s : ℂ ↦ genocchiKernelPhi x s α) _ t :=
    ((hg_deriv.cpow_const ht (c := α)).fun_mul hexp_deriv).congr_of_eventuallyEq hphi_eq
  have hpow_sub : g t ^ (α - 1) * g t = g t ^ α := by
    rw [Complex.cpow_sub _ _ hg_ne, Complex.cpow_one, div_mul_cancel₀ _ hg_ne]
  have hg_logderiv : (2 * (Complex.exp t + 1) - 2 * t * Complex.exp t) /
      (Complex.exp t + 1) ^ 2 = g t * (1 / t - Complex.exp t / (Complex.exp t + 1)) := by
    dsimp only [g]; field_simp [ht_ne, hep_ne]
  rw [hphi_deriv.deriv, deriv_genocchiKernelPhi_left x ht_ne hep_ne α,
    genocchiKernelPhi_of_ne_zero x ht_ne hep_ne α]
  change t * _ - _ * (t * (g t ^ α * Complex.exp (x * t))) = 0
  rw [hg_logderiv, show α * g t ^ (α - 1) * (g t * (1 / t - Complex.exp t /
      (Complex.exp t + 1))) = α * (g t ^ (α - 1) * g t) *
      (1 / t - Complex.exp t / (Complex.exp t + 1)) by ring, hpow_sub]
  field_simp [ht_ne, hep_ne]; ring

/-- Partial differential equation satisfied by `genocchiKernelPhi` for every $x, \alpha \in
\mathbb{C}$ and real $t > 0$ (`main.tex:251-257`):
$t \frac{\partial \phi}{\partial t}(x, t; \alpha) -
\left(\frac{\alpha + tx}{t} - \frac{\alpha e^t}{e^t + 1}\right)
\frac{\partial \phi}{\partial x}(x, t; \alpha) = 0$. -/
theorem pde_genocchiKernelPhi (x α : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * deriv (fun s : ℂ ↦ genocchiKernelPhi x s α) (t : ℂ) -
      ((α + (t : ℂ) * x) / (t : ℂ) - α * Complex.exp t / (Complex.exp t + 1)) *
        deriv (fun u : ℂ ↦ genocchiKernelPhi u (t : ℂ) α) x = 0 := by
  have hep_pos : 0 < Real.exp t + 1 := by positivity
  have hep_eq : Complex.exp (t : ℂ) + 1 = ((Real.exp t + 1 : ℝ) : ℂ) := by
    simp [Complex.ofReal_exp]
  have hg_slit : 2 * (t : ℂ) / (Complex.exp (t : ℂ) + 1) ∈ Complex.slitPlane := by
    rw [hep_eq, show 2 * (t : ℂ) / ((Real.exp t + 1 : ℝ) : ℂ) =
      ((2 * t / (Real.exp t + 1) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.mpr (div_pos (by positivity) hep_pos)
  simpa only [Complex.ofReal_exp] using pde_genocchiKernelPhi_slitPlane x α hg_slit

end HigherOrderKernelPDE

section OrderIntegralityCharacterization

open Complex Filter Set
open scoped Topology NNReal ENNReal

private lemma ofReal_exp_add_one_ne_zero {t : ℝ} : Complex.exp (t : ℂ) + 1 ≠ 0 := by
  have hep_eq : Complex.exp (t : ℂ) + 1 = ((Real.exp t + 1 : ℝ) : ℂ) := by
    simp [Complex.ofReal_exp]
  exact hep_eq ▸ Complex.ofReal_ne_zero.mpr (by positivity)

private lemma eq_zero_of_tendsto_ofReal_cpow_nhdsGT {β L : ℂ} (hL : L ≠ 0)
    (h : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ β) (𝓝[>] 0) (𝓝 L)) : β = 0 := by
  have hexp_nhds : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      (Eventually.of_forall fun u ↦ Real.exp_pos (-u))
  have hf_eq : (fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ) ^ β) =
      fun u : ℝ ↦ Complex.exp (-(u : ℂ) * β) := funext fun u ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-u)).ne'),
      ← Complex.ofReal_log (Real.exp_pos (-u)).le, Real.log_exp, Complex.ofReal_neg]
  have hf : Tendsto (fun u : ℝ ↦ Complex.exp (-(u : ℂ) * β)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, hf_eq] using h.comp hexp_nhds
  have hconst : ∀ τ : ℝ, Complex.exp (-(τ : ℂ) * β) = 1 := fun τ ↦ by
    have hshift : Tendsto (fun u : ℝ ↦ Complex.exp (-((u + τ : ℝ) : ℂ) * β)) atTop (𝓝 L) :=
      hf.comp (tendsto_atTop_add_const_right atTop τ tendsto_id)
    rw [show (fun u : ℝ ↦ Complex.exp (-((u + τ : ℝ) : ℂ) * β)) =
      fun u : ℝ ↦ Complex.exp (-(u : ℂ) * β) * Complex.exp (-(τ : ℂ) * β) from funext fun u ↦ by
        rw [← Complex.exp_add]; congr 1; push_cast; ring] at hshift
    exact mul_left_cancel₀ hL ((tendsto_nhds_unique (hf.mul_const _) hshift).trans (mul_one L).symm)
  have hd1 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-(τ : ℂ) * β))
      (Complex.exp (-(0 : ℂ) * β) * (-β)) 0 :=
    (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg.mul_const β) :
      HasDerivAt (fun τ : ℝ ↦ -(τ : ℂ) * β) (-β) 0).cexp
  have hd0 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-(τ : ℂ) * β)) 0 0 := by
    simpa only [funext hconst] using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  simpa only [neg_zero, zero_mul, Complex.exp_zero, one_mul, neg_eq_zero] using hd1.unique hd0

private lemma hasSum_genocchiKernelPhi_of_natCast (k : ℕ) :
    ∃ (c : ℕ → ℂ) (r : ℝ), 0 < r ∧ ∀ t ∈ Set.Ioo (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ n / (n.factorial : ℂ))
        (genocchiKernelPhi 0 (t : ℂ) (k : ℂ)) := by
  let F : ℂ → ℂ := fun z ↦ (2 * z / (Complex.exp z + 1)) ^ k
  let Rnn : ℝ≥0 := ⟨1, zero_le_one⟩
  have hd : DifferentiableOn ℂ F (Metric.closedBall 0 Rnn) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, show (Rnn : ℝ) = 1 from rfl] at hz
    have hz_pi : ‖z‖ < Real.pi := lt_of_le_of_lt hz (by linarith [Real.pi_gt_three])
    exact (((differentiableAt_id.const_mul 2).div (Complex.differentiableAt_exp.add_const 1)
      (Complex.exp_add_one_ne_zero_of_norm_lt_pi hz_pi)).pow k).differentiableWithinAt
  have hfps := hd.hasFPowerSeriesOnBall (by exact_mod_cast zero_lt_one : (0 : ℝ≥0) < Rnn)
  refine ⟨fun n ↦ (n.factorial : ℂ) * cauchyPowerSeries F 0 Rnn n (fun _ ↦ 1), 1, zero_lt_one,
    fun t ht ↦ ?_⟩
  have hmem : (t : ℂ) ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
    exact_mod_cast (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2 :
      ‖(t : ℂ)‖ < 1)
  have hsum := hfps.hasSum hmem
  rw [zero_add, show F (t : ℂ) = genocchiKernelPhi 0 (t : ℂ) (k : ℂ) by
    rw [genocchiKernelPhi_zero_left (Complex.ofReal_ne_zero.mpr ht.1.ne')
      ofReal_exp_add_one_ne_zero, Complex.cpow_natCast]] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hw : cauchyPowerSeries F 0 Rnn n (fun _ ↦ (t : ℂ)) =
      (t : ℂ) ^ n * cauchyPowerSeries F 0 Rnn n (fun _ ↦ (1 : ℂ)) := by
    conv_lhs => rw [show (fun _ : Fin n ↦ (t : ℂ)) = fun _ ↦ (t : ℂ) • (1 : ℂ) by ext; simp]
    rw [(cauchyPowerSeries F 0 Rnn n).map_smul_univ]; simp
  rw [hw]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Sharp Maclaurin-series integrality characterization for the higher-order Genocchi kernel: for
any $\alpha \in \mathbb{C}$, $\phi(0, t; \alpha) = \left(\frac{2t}{e^t + 1}\right)^\alpha$ admits a
convergent Maclaurin expansion $\sum_{n=0}^\infty c_n \frac{t^n}{n!}$ on some open interval
$(0, r)$ ($r > 0$) if and only if $\alpha \in \mathbb{N}$ (as a subset of $\mathbb{C}$). -/
theorem exists_hasSum_genocchiKernelPhi_iff_mem_range_natCast (α : ℂ) :
    (∃ (c : ℕ → ℂ) (r : ℝ), 0 < r ∧ ∀ t ∈ Set.Ioo (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ n / (n.factorial : ℂ))
        (genocchiKernelPhi 0 (t : ℂ) α)) ↔
      α ∈ Set.range (Nat.cast : ℕ → ℂ) := by
  constructor
  · rintro ⟨c, r, hr, hsum⟩
    let r₀ : ℝ := min (r / 2) 1
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr) zero_lt_one
    have hr₀_lt_r : r₀ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) r := ⟨hr₀_pos, hr₀_lt_r⟩
    have hphi_ne : ∀ t : ℝ, 0 < t → genocchiKernelPhi 0 (t : ℂ) α ≠ 0 := fun t ht ↦ by
      rw [genocchiKernelPhi_zero_left (Complex.ofReal_ne_zero.mpr ht.ne')
        ofReal_exp_add_one_ne_zero]
      have hpos : 0 < 2 * t / (Real.exp t + 1) := div_pos (by positivity) (by positivity)
      have hcast : 2 * (t : ℂ) / (Complex.exp (t : ℂ) + 1) =
          ((2 * t / (Real.exp t + 1) : ℝ) : ℂ) := by rw [← Complex.ofReal_exp]; push_cast; rfl
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (hcast ▸ Complex.ofReal_ne_zero.mpr hpos.ne'))
    have hex_c : ∃ n : ℕ, c n ≠ 0 := by
      by_contra hall; push Not at hall; have h0 := hsum r₀ hr₀_mem
      simp only [hall, zero_mul, zero_div] at h0
      exact hphi_ne r₀ hr₀_pos (hasSum_zero.unique h0).symm
    classical
    let k : ℕ := Nat.find hex_c
    have hlt_zero : ∀ j < k, c j = 0 := fun j hj ↦ not_ne_iff.mp (Nat.find_min hex_c hj)
    let b : ℕ → ℂ := fun m ↦ c (m + k) / ((m + k).factorial : ℂ)
    have hb0_ne : b 0 ≠ 0 := by
      dsimp only [b]; rw [zero_add]
      exact div_ne_zero (Nat.find_spec hex_c) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hb_sum : ∀ t ∈ Set.Ioo (0 : ℝ) r, HasSum (fun m : ℕ ↦ b m * (t : ℂ) ^ m)
        (((t : ℂ) ^ k)⁻¹ * genocchiKernelPhi 0 (t : ℂ) α) := fun t ht ↦ by
      have htk_ne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht.1.ne')
      have hsh := (hasSum_nat_add_iff' k).mpr (hsum t ht)
      rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [hlt_zero i (Finset.mem_range.mp hi), zero_mul, zero_div], sub_zero] at hsh
      refine (hsh.mul_left ((t : ℂ) ^ k)⁻¹).congr_fun fun m ↦ ?_
      dsimp only [b]; rw [pow_add]; field_simp [htk_ne]
    let q := FormalMultilinearSeries.ofScalars ℂ b
    let r₀_nn : ℝ≥0 := ⟨r₀, hr₀_pos.le⟩
    have hr₀_nn_pos : (0 : ℝ≥0∞) < r₀_nn := by exact_mod_cast hr₀_pos
    have hrad : (r₀_nn : ℝ≥0∞) ≤ q.radius := by
      have hnorm := (hb_sum r₀ hr₀_mem).summable.tendsto_atTop_zero.norm
      rw [norm_zero] at hnorm
      refine q.le_radius_of_tendsto (r := r₀_nn) (l := 0) (hnorm.congr fun m ↦ ?_)
      dsimp only [q]
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr₀_pos, show (r₀_nn : ℝ) = r₀ from rfl]
    have hq_fps : HasFPowerSeriesOnBall q.sum q 0 r₀_nn :=
      (q.hasFPowerSeriesOnBall (lt_of_lt_of_le hr₀_nn_pos hrad)).mono hr₀_nn_pos hrad
    have hq_zero : q.sum 0 = b 0 := by
      have hs0 := hq_fps.hasSum (Metric.mem_eball_self hr₀_nn_pos); rw [zero_add] at hs0
      refine hs0.unique ((hasSum_ite_eq (0 : ℕ) (b 0)).congr_fun fun m ↦ ?_)
      dsimp only [q]; rw [FormalMultilinearSeries.ofScalars_apply_eq]
      rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [hm]]
    have hq_tendsto : Tendsto (fun t : ℝ ↦ q.sum (t : ℂ)) (𝓝[>] 0) (𝓝 (b 0)) := by
      have h1 : Tendsto q.sum (𝓝 0) (𝓝 (b 0)) := hq_zero ▸ hq_fps.analyticAt.continuousAt.tendsto
      have h2 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      exact (h1.comp h2).mono_left nhdsWithin_le_nhds
    have hker_tendsto : Tendsto
        (fun t : ℝ ↦ (((2 / (Real.exp t + 1) : ℝ) : ℂ)) ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun w : ℂ ↦ w ^ (-α)) (𝓝 1) (𝓝 1) := by
        simpa only [id_eq, one_cpow] using ((differentiableAt_id (x := (1 : ℂ))).cpow_const
          (c := -α) (by simp [Complex.mem_slitPlane_iff])).continuousAt.tendsto
      have hc : ContinuousAt (fun t : ℝ ↦ ((2 / (Real.exp t + 1) : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div (Real.continuous_exp.continuousAt.add continuousAt_const)
            (by positivity))
      have h2 : Tendsto (fun t : ℝ ↦ ((2 / (Real.exp t + 1) : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
        simpa only [Real.exp_zero, show ((2 / (1 + 1) : ℝ) : ℂ) = 1 by norm_num] using hc.tendsto
      exact (h1.comp h2).mono_left nhdsWithin_le_nhds
    have hprod_tendsto : Tendsto
        (fun t : ℝ ↦ q.sum (t : ℂ) * (((2 / (Real.exp t + 1) : ℝ) : ℂ)) ^ (-α))
        (𝓝[>] 0) (𝓝 (b 0)) := by simpa only [mul_one] using hq_tendsto.mul hker_tendsto
    have hev_eq : (fun t : ℝ ↦ (t : ℂ) ^ (α - (k : ℂ))) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ q.sum (t : ℂ) * (((2 / (Real.exp t + 1) : ℝ) : ℂ)) ^ (-α) := by
      filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with t ht
      have hmem : (t : ℂ) ∈ Metric.eball (0 : ℂ) r₀_nn := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
        exact_mod_cast (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2 :
          ‖(t : ℂ)‖ < r₀)
      have hq_t : q.sum (t : ℂ) = ((t : ℂ) ^ k)⁻¹ * genocchiKernelPhi 0 (t : ℂ) α := by
        have hs1 := hq_fps.hasSum hmem; rw [zero_add] at hs1
        refine (hs1.congr_fun fun m ↦ ?_).unique (hb_sum t ⟨ht.1, ht.2.trans hr₀_lt_r⟩)
        dsimp only [q]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
      have htC_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      let w : ℂ := ((2 / (Real.exp t + 1) : ℝ) : ℂ)
      have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hsplit : genocchiKernelPhi 0 (t : ℂ) α = (t : ℂ) ^ α * w ^ α := by
        rw [genocchiKernelPhi_zero_left htC_ne ofReal_exp_add_one_ne_zero,
          show 2 * (t : ℂ) / (Complex.exp (t : ℂ) + 1) = (t : ℂ) * w by
            dsimp only [w]; rw [← Complex.ofReal_exp]; push_cast; ring,
          TauCeti.ofReal_mul_cpow ht.1.le w α]
      rw [hq_t, hsplit, mul_assoc, mul_assoc, ← Complex.cpow_add _ _ hw_ne, add_neg_cancel,
        Complex.cpow_zero, mul_one, Complex.cpow_sub _ _ htC_ne, Complex.cpow_natCast,
        div_eq_inv_mul]
    exact ⟨k, (sub_eq_zero.mp (eq_zero_of_tendsto_ofReal_cpow_nhdsGT hb0_ne
      (hprod_tendsto.congr' hev_eq.symm))).symm⟩
  · rintro ⟨k, rfl⟩
    exact hasSum_genocchiKernelPhi_of_natCast k

/-- At $\alpha = -1$, the higher-order Genocchi kernel $\phi(0, t; -1) = \frac{e^t + 1}{2t}$ admits
no convergent Maclaurin expansion $\sum_{n=0}^\infty c_n \frac{t^n}{n!}$ on any interval $(0, r)$
with $r > 0$. -/
theorem not_exists_hasSum_genocchiKernelPhi_neg_one :
    ¬ ∃ (c : ℕ → ℂ) (r : ℝ), 0 < r ∧ ∀ t ∈ Set.Ioo (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ n / (n.factorial : ℂ))
        (genocchiKernelPhi 0 (t : ℂ) (-1)) := by
  rw [exists_hasSum_genocchiKernelPhi_iff_mem_range_natCast]
  rintro ⟨k, hk⟩
  have hre := congr_arg Complex.re hk
  simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

end OrderIntegralityCharacterization

end Papers.arxiv_1104_1501
