module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany and Hesam Sharifi,
"Some Results for the Apostol-Genocchi Polynomials of Higher Order", arXiv:1104.1501 (v1),
https://arxiv.org/abs/1104.1501. Original paper copyright (c) 2011 Hassan Jolany and Hesam
Sharifi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenocchi
public import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution

import Papers.arxiv_1104_1501.Preliminaries
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Generalized $(a, b, c)$-Apostol–Genocchi Polynomials and Convolution Identities

This module formalizes the $(a, b, c)$-parametric generating series from Section 1 and all results
of Section 3 ("Generalized Apostol Genocchi polynomials with $a, b, c$ parameters") of Hassan
Jolany and Hesam Sharifi, *"Some results for the Apostol-Genocchi polynomials of higher order"*
(`arXiv:1104.1501v1`), building on `PaperLib.NumberTheory.BernoulliPolynomial`.

## Main declarations

- `PowerSeries.posPowSeries`, `PowerSeries.posCPowSeries`,
  `PowerSeries.genBernoulliAbcSeries`, `genBernoulliAbcPoly`, `genBernoulliAbPoly`,
  `PowerSeries.genEulerAbSeries`, `genEulerAbNumber`, `PowerSeries.genApostolGenocchiKernel`,
  `genApostolGenocchiPoly`, `genApostolGenocchiAbPoly`, `genApostolGenocchiNumber`
- `PowerSeries.genApostolGenocchiKernel_eq_mul_rescale`,
  `genApostolGenocchiNumber_eq_apostolGenocchi`, `genApostolGenocchiPoly_eq_apostolGenocchi`
- `genApostolGenocchiPoly_add_one`, `genApostolGenocchiPoly_add_order_shift`,
  `genApostolGenocchiPoly_order_sub`, `genApostolGenocchiPoly_add_order_conv`,
  `iteratedDeriv_genApostolGenocchiPoly`, `iteratedDeriv_genApostolGenocchiPoly_of_le`,
  `mul_intervalIntegral_genApostolGenocchiPoly`, `intervalIntegral_genApostolGenocchiPoly`
- `counterexample_rem34_unhalved`, `genApostolGenocchiPoly_deriv_recurrence`,
  `Polynomial.aeval_bernoulli_eq_sum_erase_one_euler`, `counterexample_rem35_unshifted`,
  `genBernoulliAbPoly_add_eq_sum_genocchi`, `Polynomial.aeval_genocchi_add_eq_sum_euler`,
  `Polynomial.aeval_genocchi_add_eq_sum_pow_euler`,
  `Polynomial.aeval_genocchi_add_eq_sum_zpow_euler`

## Source correspondence

- `arXiv:1104.1501v1`, Section 1 (`main.tex:192-227`, pp. 3–4): `PowerSeries.posPowSeries`,
  `PowerSeries.posCPowSeries`, `PowerSeries.genBernoulliAbcSeries`,
  `PowerSeries.mul_genBernoulliAbcSeries`, `genBernoulliAbcPoly`, `genBernoulliAbPoly`,
  `PowerSeries.genEulerAbSeries`, `PowerSeries.mul_genEulerAbSeries`, `genEulerAbNumber`,
  `PowerSeries.genApostolGenocchiKernel`, `PowerSeries.mul_genApostolGenocchiKernel`,
  `genApostolGenocchiPoly`, `genApostolGenocchiAbPoly`, `genApostolGenocchiNumber`,
  `genApostolGenocchiPoly_zero`, `genApostolGenocchiAbPoly_one`,
  `genApostolGenocchiPoly_one_exp_exp`
- `arXiv:1104.1501v1`, Section 3 (`main.tex:549-661`, pp. 9–11):
  - Theorem 3.1 (`main.tex:565-568`): `genApostolGenocchiNumber_eq_apostolGenocchi`
  - Theorem 3.2 (`main.tex:581-584`): `genApostolGenocchiPoly_eq_apostolGenocchi`
  - Theorem 3.3 (Eqs. (2)–(7), `main.tex:604-624`):
    `genApostolGenocchiPoly_add_one`, `genApostolGenocchiPoly_add_order_shift`,
    `genApostolGenocchiPoly_order_sub`, `genApostolGenocchiPoly_add_order_conv`,
    `iteratedDeriv_genApostolGenocchiPoly_of_le`, `iteratedDeriv_genApostolGenocchiPoly`,
    `intervalIntegral_genApostolGenocchiPoly`, `mul_intervalIntegral_genApostolGenocchiPoly`
  - Remark 3.4 (`main.tex:636-644`): `counterexample_rem34_unhalved`,
    `genApostolGenocchiPoly_deriv_recurrence`
  - Remark 3.5 (`main.tex:645-661`): `Polynomial.aeval_bernoulli_eq_sum_erase_one_euler`,
    `counterexample_rem35_unshifted`, `genBernoulliAbPoly_add_eq_sum_genocchi`,
    `Polynomial.aeval_genocchi_add_eq_sum_euler`,
    `Polynomial.aeval_genocchi_add_eq_sum_pow_euler`,
    `Polynomial.aeval_genocchi_add_eq_sum_zpow_euler`

## Formalization notes

- Section 3, Remark 3.4 (p. 11) omits $2^\alpha$ in the generating function, dropping a factor of
  $1 / 2$ on the left-hand side of the recurrence (`counterexample_rem34_unhalved`; repaired in
  `genApostolGenocchiPoly_deriv_recurrence`).
- Section 3, Remark 3.5 (p. 11) writes $G_{n-k}(x)$ instead of $G_{n-k+1}(x)$ in the $(a, b)$
  Bernoulli–Genocchi convolution; since $G_{m+1}(x) = (m + 1) E_m(x)$, the shifted index
  $G_{n-k+1}(x)$ is needed (`counterexample_rem35_unshifted`; repaired in
  `genBernoulliAbPoly_add_eq_sum_genocchi`).
-/

public section

open Finset PowerSeries

namespace Papers.arxiv_1104_1501

/-! ### 1. Generalized $(a, b, c)$-Bernoulli, $(a, b)$-Euler, and Apostol–Genocchi series -/

section GeneralizedSeries

private lemma mul_shift_inv_eq_X {K : Type*} [Field K] {φ : K⟦X⟧} (h0 : constantCoeff φ = 0)
    (h1 : coeff 1 φ ≠ 0) : φ * (mk fun p ↦ coeff (p + 1) φ)⁻¹ = X := by
  let ψ : K⟦X⟧ := mk fun p ↦ coeff (p + 1) φ
  have hshift : φ = X * ψ := by simpa [ψ, h0] using sub_const_eq_X_mul_shift φ
  have hc : constantCoeff ψ ≠ 0 := by rwa [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add]
  calc φ * ψ⁻¹ = X * (ψ * ψ⁻¹) := by rw [hshift, mul_assoc]
    _ = X := by rw [PowerSeries.mul_inv_cancel ψ hc, mul_one]

private lemma constantCoeff_rescale_eq {R : Type*} [CommSemiring R] (r : R) (f : R⟦X⟧) :
    constantCoeff (rescale r f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

private lemma log_sub_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log b - Real.log a ≠ 0 :=
  sub_ne_zero.mpr fun hlog ↦ hab (Real.log_injOn_pos ha hb hlog.symm)

private lemma coeff_one_rescale_exp {K : Type*} [Field K] [CharZero K] (r : K) :
    coeff 1 (rescale r (exp K)) = r := by simp [coeff_rescale, coeff_exp]

private lemma derivative_rescale_exp_field {K : Type*} [Field K] [CharZero K] (r : K) :
    d⁄dX (rescale r (exp K)) = C r * rescale r (exp K) := by
  ext n; rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp]
  simp only [Algebra.algebraMap_eq_smul_one, one_div, Rat.smul_one_eq_cast, Rat.cast_inv,
    Rat.cast_natCast, pow_succ']
  rw [show ((n + 1).factorial : K) = ((n : K) + 1) * (n.factorial : K) by
    rw [Nat.factorial_succ]; push_cast; ring]
  field_simp [show (n : K) + 1 ≠ 0 from mod_cast Nat.succ_ne_zero n,
    Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma factorial_mul_inv_mul_inv_choose {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hk : k ≤ n) :
    (n.factorial : K) * (k.factorial : K)⁻¹ * ((n - k).factorial : K)⁻¹ = (n.choose k : K) := by
  have hmul : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
      (n.factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]; linear_combination -hmul

private lemma mul_factorial_coeff_mul_rescale_exp (f : ℂ⟦X⟧) (r : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * coeff n (f * rescale r (exp ℂ)) =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((k.factorial : ℂ) * coeff k f) * r ^ (n - k) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_; rw [mem_range_succ_iff] at hk
  rw [coeff_rescale, coeff_exp, Algebra.algebraMap_eq_smul_one, one_div, Rat.smul_one_eq_cast,
    Rat.cast_inv, Rat.cast_natCast]
  have hfk : coeff k f = (k.factorial : ℂ)⁻¹ * ((k.factorial : ℂ) * coeff k f) := by
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  conv_lhs => rw [hfk]
  linear_combination ((k.factorial : ℂ) * coeff k f) * r ^ (n - k) *
    factorial_mul_inv_mul_inv_choose (K := ℂ) hk

private lemma mul_factorial_coeff_mul_eulerPoly {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧)
    (x : R) (n : ℕ) :
    algebraMap ℚ R (n.factorial : ℚ) * coeff n (f * eulerPoly x) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (algebraMap ℚ R (k.factorial : ℚ) * coeff k f) *
        Polynomial.aeval x (Polynomial.euler (n - k)) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_; have hk_le : k ≤ n := mem_range_succ_iff.mp hk
  rw [coeff_eulerPoly, Algebra.smul_def]
  have hch : algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ =
      (n.choose k : R) * algebraMap ℚ R (k.factorial : ℚ) := by
    rw [← map_natCast (algebraMap ℚ R) (n.choose k), ← map_mul, ← map_mul]; congr 1
    rw [Nat.cast_choose ℚ hk_le]
    field_simp [show ((n - k).factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero (n - k)]
  linear_combination coeff k f * Polynomial.aeval x (Polynomial.euler (n - k)) * hch

namespace PowerSeries

/-- Real formal exponential power series $a^{u X} = \exp(u (\ln a) X) \in \mathbb{R}\llbracket X
\rrbracket$ for a positive real base $a > 0$ (set to $0$ when $a \le 0$ so `Real.log` is never
evaluated on nonpositive reals). -/
@[expose, nolint defsWithUnderscore]
noncomputable def posPowSeries (a u : ℝ) : ℝ⟦X⟧ :=
  @ite ℝ⟦X⟧ (0 < a) (Classical.propDecidable _) (rescale (u * Real.log a) (exp ℝ)) 0

/-- Definitional formula for `PowerSeries.posPowSeries`. -/
theorem posPowSeries_def (a u : ℝ) :
    posPowSeries a u =
      @ite ℝ⟦X⟧ (0 < a) (Classical.propDecidable _) (rescale (u * Real.log a) (exp ℝ)) 0 := rfl

/-- For $a > 0$, `posPowSeries a u` unfolds to `rescale (u * Real.log a) (exp ℝ)`. -/
@[simp, grind =]
theorem posPowSeries_of_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    posPowSeries a u = rescale (u * Real.log a) (exp ℝ) := by
  rw [posPowSeries_def, ite_eq_left ha]

/-- Complex formal exponential power series $a^{u X} = \exp(u (\ln a) X) \in \mathbb{C}\llbracket X
\rrbracket$ for a positive real base $a > 0$ (set to $0$ when $a \le 0$ so `Real.log` is never
evaluated on nonpositive reals). -/
@[expose, nolint defsWithUnderscore]
noncomputable def posCPowSeries (a u : ℝ) : ℂ⟦X⟧ :=
  @ite ℂ⟦X⟧ (0 < a) (Classical.propDecidable _)
    (rescale ((u * Real.log a : ℝ) : ℂ) (exp ℂ)) 0

/-- Definitional formula for `PowerSeries.posCPowSeries`. -/
theorem posCPowSeries_def (a u : ℝ) :
    posCPowSeries a u =
      @ite ℂ⟦X⟧ (0 < a) (Classical.propDecidable _)
        (rescale ((u * Real.log a : ℝ) : ℂ) (exp ℂ)) 0 := rfl

/-- For $a > 0$, `posCPowSeries a u` unfolds to `rescale ((u * Real.log a : ℝ) : ℂ) (exp ℂ)`. -/
@[simp, grind =]
theorem posCPowSeries_of_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    posCPowSeries a u = rescale ((u * Real.log a : ℝ) : ℂ) (exp ℂ) := by
  rw [posCPowSeries_def, ite_eq_left ha]

/-- Formal exponential generating power series $\frac{X c^{x X}}{b^X - a^X} \in
\mathbb{R}\llbracket X \rrbracket$ of the generalized $(a, b, c)$-Bernoulli polynomials for
$a, b, c > 0$ with $a \ne b$ (and $0$ outside that domain). -/
@[expose, nolint defsWithUnderscore]
noncomputable def genBernoulliAbcSeries (a b c x : ℝ) : ℝ⟦X⟧ :=
  @ite ℝ⟦X⟧ (0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b) (Classical.propDecidable _)
    (posPowSeries c x * (mk fun p ↦ coeff (p + 1) (posPowSeries b 1 - posPowSeries a 1))⁻¹) 0

/-- Definitional formula for `PowerSeries.genBernoulliAbcSeries`. -/
theorem genBernoulliAbcSeries_def (a b c x : ℝ) :
    genBernoulliAbcSeries a b c x =
      @ite ℝ⟦X⟧ (0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b) (Classical.propDecidable _)
        (posPowSeries c x *
          (mk fun p ↦ coeff (p + 1) (posPowSeries b 1 - posPowSeries a 1))⁻¹) 0 := rfl

private lemma rescale_exp_sub_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    rescale (Real.log b) (exp ℝ) - rescale (Real.log a) (exp ℝ) ≠ 0 := fun h ↦ by
  have h1 := congrArg (coeff 1) h
  rw [map_sub, coeff_one_rescale_exp, coeff_one_rescale_exp, map_zero] at h1
  exact log_sub_ne_zero ha hb hab h1

/-- Defining formal power series equation for `PowerSeries.genBernoulliAbcSeries`: for positive
$a, b, c \in \mathbb{R}$ with $a \ne b$, $(b^X - a^X)\,\mathcal{B}(x; a, b, c)(X) = X c^{x X}$. -/
theorem mul_genBernoulliAbcSeries {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b)
    (x : ℝ) :
    (rescale (Real.log b) (exp ℝ) - rescale (Real.log a) (exp ℝ)) *
        genBernoulliAbcSeries a b c x = X * rescale (x * Real.log c) (exp ℝ) := by
  let D : ℝ⟦X⟧ := rescale (Real.log b) (exp ℝ) - rescale (Real.log a) (exp ℝ)
  have h1 : coeff 1 D ≠ 0 := by
    dsimp only [D]; rw [map_sub, coeff_one_rescale_exp, coeff_one_rescale_exp]
    exact log_sub_ne_zero ha hb hab
  rw [genBernoulliAbcSeries_def, ite_eq_left ⟨ha, hb, hc, hab⟩, posPowSeries_of_pos hc,
    posPowSeries_of_pos hb, posPowSeries_of_pos ha, one_mul, one_mul]
  linear_combination rescale (x * Real.log c) (exp ℝ) *
    mul_shift_inv_eq_X (by simp [D, constantCoeff_rescale_eq]) h1

/-- Uniqueness characterization of `PowerSeries.genBernoulliAbcSeries` for positive $a, b, c \in
\mathbb{R}$ with $a \ne b$. -/
theorem eq_genBernoulliAbcSeries_of_mul_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) {x : ℝ} {f : ℝ⟦X⟧}
    (hf : (rescale (Real.log b) (exp ℝ) - rescale (Real.log a) (exp ℝ)) * f =
      X * rescale (x * Real.log c) (exp ℝ)) : f = genBernoulliAbcSeries a b c x :=
  mul_left_cancel₀ (rescale_exp_sub_ne_zero ha hb hab)
    (hf.trans (mul_genBernoulliAbcSeries ha hb hc hab x).symm)

/-- At $(a, b, c) = (1, e, e)$, `genBernoulliAbcSeries` equals `bernoulliPoly`. -/
@[simp]
theorem genBernoulliAbcSeries_one_exp_exp (x : ℝ) :
    genBernoulliAbcSeries 1 (Real.exp 1) (Real.exp 1) x = bernoulliPoly x := by
  have hne : (1 : ℝ) ≠ Real.exp 1 :=
    ne_of_lt (lt_of_le_of_lt (by norm_num) (Real.add_one_lt_exp one_ne_zero))
  symm; apply eq_genBernoulliAbcSeries_of_mul_eq zero_lt_one (Real.exp_pos 1) (Real.exp_pos 1) hne
  rw [Real.log_exp, Real.log_one, mul_one, rescale_one, RingHom.id_apply, rescale_zero,
    RingHom.comp_apply, constantCoeff_exp, map_one, bernoulliPoly_eq_mul_exp]
  linear_combination rescale x (exp ℝ) * bernoulliPowerSeries_mul_exp_sub_one ℝ

/-- Formal exponential generating power series $\frac{2}{b^X + a^X} \in \mathbb{R}\llbracket X
\rrbracket$ of the generalized $(a, b)$-Euler numbers for $a, b > 0$ (and $0$ otherwise). -/
@[expose, nolint defsWithUnderscore]
noncomputable def genEulerAbSeries (a b : ℝ) : ℝ⟦X⟧ :=
  @ite ℝ⟦X⟧ (0 < a ∧ 0 < b) (Classical.propDecidable _)
    (2 * (posPowSeries b 1 + posPowSeries a 1)⁻¹) 0

/-- Definitional formula for `PowerSeries.genEulerAbSeries`. -/
theorem genEulerAbSeries_def (a b : ℝ) : genEulerAbSeries a b =
    @ite ℝ⟦X⟧ (0 < a ∧ 0 < b) (Classical.propDecidable _)
      (2 * (posPowSeries b 1 + posPowSeries a 1)⁻¹) 0 := rfl

/-- Defining formal power series equation $(b^X + a^X)\,\mathcal{E}(a, b)(X) = 2$ for positive
$a, b \in \mathbb{R}$. -/
@[simp]
theorem mul_genEulerAbSeries {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rescale (Real.log b) (exp ℝ) + rescale (Real.log a) (exp ℝ)) * genEulerAbSeries a b = 2 := by
  let S : ℝ⟦X⟧ := rescale (Real.log b) (exp ℝ) + rescale (Real.log a) (exp ℝ)
  rw [genEulerAbSeries_def, ite_eq_left ⟨ha, hb⟩, posPowSeries_of_pos hb, posPowSeries_of_pos ha,
    one_mul, one_mul]
  linear_combination 2 * PowerSeries.mul_inv_cancel S (by simp [S, constantCoeff_rescale_eq])

@[simp, grind =]
theorem constantCoeff_genEulerAbSeries {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    constantCoeff (genEulerAbSeries a b) = 1 := by
  rw [genEulerAbSeries_def, ite_eq_left ⟨ha, hb⟩]
  simp only [posPowSeries_of_pos hb, posPowSeries_of_pos ha, one_mul, map_mul, map_ofNat,
    constantCoeff_inv, map_add, constantCoeff_rescale_eq, constantCoeff_exp]; norm_num

@[simp]
theorem genEulerAbSeries_one_exp : genEulerAbSeries 1 (Real.exp 1) = eulerPoly (0 : ℝ) := by
  have hS : rescale (Real.log (Real.exp 1)) (exp ℝ) + rescale (Real.log 1) (exp ℝ) = exp ℝ + 1 := by
    rw [Real.log_exp, Real.log_one, rescale_one, RingHom.id_apply, rescale_zero,
      RingHom.comp_apply, constantCoeff_exp, map_one]
  have hne : (exp ℝ + 1 : ℝ⟦X⟧) ≠ 0 := fun h ↦ by simpa using congrArg constantCoeff h
  apply mul_left_cancel₀ hne
  rw [← hS, mul_genEulerAbSeries zero_lt_one (Real.exp_pos 1), hS, exp_add_one_mul_eulerPoly_zero]

/-- Formal generating kernel $\frac{2 X}{\lambda b^X + a^X} \in \mathbb{C}\llbracket X \rrbracket$
of the generalized $(a, b, c)$-Apostol–Genocchi family for $a, b > 0$ away from the singular locus
$(a = b \wedge \lambda = -1)$ (and $0$ outside that domain), constructed from
$D(X) = \lambda \exp((\ln b) X) + \exp((\ln a) X)$ via $2 X D(X)^{-1}$ when $\lambda \ne -1$ and
by cancelling $X$ when $\lambda = -1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def genApostolGenocchiKernel (a b : ℝ) (lam : ℂ) : ℂ⟦X⟧ :=
  @ite ℂ⟦X⟧ (0 < a ∧ 0 < b ∧ (a ≠ b ∨ lam ≠ -1)) (Classical.propDecidable _)
    (let D : ℂ⟦X⟧ := C lam * posCPowSeries b 1 + posCPowSeries a 1
     @ite ℂ⟦X⟧ (lam = -1) (Classical.propDecidable _)
       (2 * (mk fun p ↦ coeff (p + 1) D)⁻¹) (2 * X * D⁻¹)) 0

/-- Definitional formula for `PowerSeries.genApostolGenocchiKernel`. -/
theorem genApostolGenocchiKernel_def (a b : ℝ) (lam : ℂ) : genApostolGenocchiKernel a b lam =
    @ite ℂ⟦X⟧ (0 < a ∧ 0 < b ∧ (a ≠ b ∨ lam ≠ -1)) (Classical.propDecidable _)
      (let D : ℂ⟦X⟧ := C lam * posCPowSeries b 1 + posCPowSeries a 1
       @ite ℂ⟦X⟧ (lam = -1) (Classical.propDecidable _)
         (2 * (mk fun p ↦ coeff (p + 1) D)⁻¹) (2 * X * D⁻¹)) 0 := rfl

private lemma genApostolGenocchiDenom_ne_zero {a b : ℝ} {lam : ℂ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≠ b ∨ lam ≠ -1) :
    C lam * rescale (Real.log b : ℂ) (exp ℂ) + rescale (Real.log a : ℂ) (exp ℂ) ≠ 0 := fun h0 ↦ by
  rcases eq_or_ne lam (-1) with rfl | hlam
  · have hab : a ≠ b := h.resolve_right (not_not.mpr rfl)
    have h1 := congrArg (coeff 1) h0
    rw [map_add, coeff_C_mul, coeff_one_rescale_exp, coeff_one_rescale_exp, map_zero] at h1
    exact log_sub_ne_zero hb ha hab.symm
      (Complex.ofReal_eq_zero.mp (by push_cast; linear_combination h1))
  · have hc := congrArg constantCoeff h0
    simp only [map_add, map_mul, constantCoeff_C, constantCoeff_rescale_eq, constantCoeff_exp,
      mul_one, map_zero] at hc
    exact hlam (eq_neg_of_add_eq_zero_left hc)

/-- Defining formal power series equation for `PowerSeries.genApostolGenocchiKernel`: whenever
$a > 0$, $b > 0$, and either $a \ne b$ or $\lambda \ne -1$,
$(\lambda b^X + a^X)\,K_G(a, b; \lambda)(X) = 2 X$. -/
theorem mul_genApostolGenocchiKernel {a b : ℝ} {lam : ℂ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≠ b ∨ lam ≠ -1) :
    (C lam * rescale (Real.log b : ℂ) (exp ℂ) + rescale (Real.log a : ℂ) (exp ℂ)) *
        genApostolGenocchiKernel a b lam = 2 * X := by
  let D : ℂ⟦X⟧ := C lam * rescale (Real.log b : ℂ) (exp ℂ) + rescale (Real.log a : ℂ) (exp ℂ)
  rw [genApostolGenocchiKernel_def, ite_eq_left ⟨ha, hb, h⟩]
  simp only [posCPowSeries_of_pos hb, posCPowSeries_of_pos ha, one_mul]
  change D * @ite ℂ⟦X⟧ (lam = -1) (Classical.propDecidable _)
    (2 * (mk fun p ↦ coeff (p + 1) D)⁻¹) (2 * X * D⁻¹) = 2 * X
  split_ifs with hlam
  · have hab : a ≠ b := h.resolve_right (not_not.mpr hlam)
    have h1 : coeff 1 D ≠ 0 := fun hc ↦ by
      dsimp only [D] at hc
      rw [hlam, map_add, coeff_C_mul, coeff_one_rescale_exp, coeff_one_rescale_exp] at hc
      exact log_sub_ne_zero hb ha hab.symm
        (Complex.ofReal_eq_zero.mp (by push_cast; linear_combination hc))
    linear_combination 2 * mul_shift_inv_eq_X (by simp [D, hlam, constantCoeff_rescale_eq]) h1
  · have hc : constantCoeff D ≠ 0 := by
      simp only [D, map_add, map_mul, constantCoeff_C, constantCoeff_rescale_eq, constantCoeff_exp,
        mul_one]
      exact fun h0 ↦ hlam (eq_neg_of_add_eq_zero_left h0)
    linear_combination 2 * X * PowerSeries.mul_inv_cancel D hc

/-- Uniqueness characterization of `PowerSeries.genApostolGenocchiKernel` whenever $a > 0$, $b > 0$,
and $a \ne b$ or $\lambda \ne -1$. -/
theorem eq_genApostolGenocchiKernel_of_mul_eq {a b : ℝ} {lam : ℂ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≠ b ∨ lam ≠ -1) {f : ℂ⟦X⟧}
    (hf : (C lam * rescale (Real.log b : ℂ) (exp ℂ) + rescale (Real.log a : ℂ) (exp ℂ)) * f =
      2 * X) : f = genApostolGenocchiKernel a b lam :=
  mul_left_cancel₀ (genApostolGenocchiDenom_ne_zero ha hb h)
    (hf.trans (mul_genApostolGenocchiKernel ha hb h).symm)

@[simp]
theorem genApostolGenocchiKernel_one_exp (lam : ℂ) :
    genApostolGenocchiKernel 1 (Real.exp 1) lam = apostolGenocchiKernel lam := by
  have hne : (1 : ℝ) ≠ Real.exp 1 :=
    ne_of_lt (lt_of_le_of_lt (by norm_num) (Real.add_one_lt_exp one_ne_zero))
  apply eq_apostolGenocchiKernel_of_mul_eq
  simpa [Real.log_exp, Real.log_one, rescale_one, rescale_zero, constantCoeff_exp] using
    mul_genApostolGenocchiKernel zero_lt_one (Real.exp_pos 1) (Or.inl hne) (lam := lam)

end PowerSeries

open PowerSeries

/-- Generalized $(a, b, c)$-Bernoulli polynomial $B_n(x; a, b, c) \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def genBernoulliAbcPoly (n : ℕ) (x a b c : ℝ) : ℝ :=
  (n.factorial : ℝ) * coeff n (PowerSeries.genBernoulliAbcSeries a b c x)

theorem genBernoulliAbcPoly_def (n : ℕ) (x a b c : ℝ) : genBernoulliAbcPoly n x a b c =
    (n.factorial : ℝ) * coeff n (PowerSeries.genBernoulliAbcSeries a b c x) := rfl

/-- Generalized $(a, b)$-Bernoulli polynomial $B_n(x; a, b) = B_n(x; a, b, e) \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def genBernoulliAbPoly (n : ℕ) (x a b : ℝ) : ℝ :=
  genBernoulliAbcPoly n x a b (Real.exp 1)

theorem genBernoulliAbPoly_def (n : ℕ) (x a b : ℝ) :
    genBernoulliAbPoly n x a b = genBernoulliAbcPoly n x a b (Real.exp 1) := rfl

@[simp, grind =]
theorem PowerSeries.coeff_genBernoulliAbcSeries (a b c x : ℝ) (n : ℕ) :
    coeff n (PowerSeries.genBernoulliAbcSeries a b c x) =
      (n.factorial : ℝ)⁻¹ * genBernoulliAbcPoly n x a b c := by
  rw [genBernoulliAbcPoly_def, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

@[simp]
theorem genBernoulliAbcPoly_one_exp_exp (n : ℕ) (x : ℝ) :
    genBernoulliAbcPoly n x 1 (Real.exp 1) (Real.exp 1) =
      Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [genBernoulliAbcPoly_def, PowerSeries.genBernoulliAbcSeries_one_exp_exp, coeff_bernoulliPoly,
    Algebra.algebraMap_eq_smul_one, one_div, Rat.smul_one_eq_cast, Rat.cast_inv, Rat.cast_natCast,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

@[simp]
theorem genBernoulliAbPoly_one_exp (n : ℕ) (x : ℝ) : genBernoulliAbPoly n x 1 (Real.exp 1) =
    Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [genBernoulliAbPoly_def, genBernoulliAbcPoly_one_exp_exp]

/-- Generalized $(a, b)$-Euler number $E_n(a, b) = n!\,[X^n]\mathcal{E}(a, b)(X) \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def genEulerAbNumber (n : ℕ) (a b : ℝ) : ℝ :=
  (n.factorial : ℝ) * coeff n (PowerSeries.genEulerAbSeries a b)

theorem genEulerAbNumber_def (n : ℕ) (a b : ℝ) :
    genEulerAbNumber n a b = (n.factorial : ℝ) * coeff n (PowerSeries.genEulerAbSeries a b) := rfl

@[simp, grind =]
theorem genEulerAbNumber_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : genEulerAbNumber 0 a b = 1 := by
  rw [genEulerAbNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_genEulerAbSeries ha hb]

@[simp]
theorem genEulerAbNumber_one_exp (n : ℕ) : genEulerAbNumber n 1 (Real.exp 1) = eulerFun n 0 := by
  rw [genEulerAbNumber_def, PowerSeries.genEulerAbSeries_one_exp, coeff_eulerPoly, eulerFun_def,
    Algebra.smul_def, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_inv,
    Rat.cast_natCast, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Generalized higher-order $(a, b, c)$-Apostol–Genocchi polynomial
$G_n^{(l)}(x; a, b, c; \lambda) \in \mathbb{C}$, defined for positive bases $a, b, c > 0$ away from
the singular locus $(a = b \wedge \lambda = -1)$ via `PowerSeries.genApostolGenocchiKernel` and
`PowerSeries.posCPowSeries`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def genApostolGenocchiPoly (l : ℕ) (a b c : ℝ) (lam : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (n.factorial : ℂ) *
    coeff n (PowerSeries.genApostolGenocchiKernel a b lam ^ l * PowerSeries.posCPowSeries c x)

theorem genApostolGenocchiPoly_def (l : ℕ) (a b c : ℝ) (lam : ℂ) (n : ℕ) (x : ℝ) :
    genApostolGenocchiPoly l a b c lam n x = (n.factorial : ℂ) *
      coeff n (PowerSeries.genApostolGenocchiKernel a b lam ^ l * PowerSeries.posCPowSeries c x) :=
  rfl

/-- Generalized higher-order $(a, b)$-Apostol–Genocchi polynomial
$G_n^{(l)}(x, a, b; \lambda) = G_n^{(l)}(x; a, b, e; \lambda) \in \mathbb{C}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def genApostolGenocchiAbPoly (l : ℕ) (a b : ℝ) (lam : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  genApostolGenocchiPoly l a b (Real.exp 1) lam n x

theorem genApostolGenocchiAbPoly_def (l : ℕ) (a b : ℝ) (lam : ℂ) (n : ℕ) (x : ℝ) :
    genApostolGenocchiAbPoly l a b lam n x = genApostolGenocchiPoly l a b (Real.exp 1) lam n x :=
  rfl

/-- Generalized higher-order $(a, b)$-Apostol–Genocchi number
$G_n^{(l)}(a, b; \lambda) = n!\,[X^n]\bigl(K_G(a, b; \lambda)(X)^l\bigr) \in \mathbb{C}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def genApostolGenocchiNumber (l : ℕ) (a b : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (PowerSeries.genApostolGenocchiKernel a b lam ^ l)

theorem genApostolGenocchiNumber_def (l : ℕ) (a b : ℝ) (lam : ℂ) (n : ℕ) :
    genApostolGenocchiNumber l a b lam n =
      (n.factorial : ℂ) * coeff n (PowerSeries.genApostolGenocchiKernel a b lam ^ l) := rfl

/-- At $x = 0$ for $c > 0$, $G_n^{(l)}(0; a, b, c; \lambda)$ recovers $G_n^{(l)}(a, b; \lambda)$. -/
@[simp, grind =]
theorem genApostolGenocchiPoly_zero (l : ℕ) (a b : ℝ) {c : ℝ} (hc : 0 < c) (lam : ℂ) (n : ℕ) :
    genApostolGenocchiPoly l a b c lam n 0 = genApostolGenocchiNumber l a b lam n := by
  rw [genApostolGenocchiPoly_def, PowerSeries.posCPowSeries_of_pos hc, zero_mul,
    Complex.ofReal_zero, rescale_zero, RingHom.comp_apply, constantCoeff_exp, map_one, mul_one,
    genApostolGenocchiNumber_def]

@[simp, grind =]
theorem genApostolGenocchiAbPoly_zero (l : ℕ) (a b : ℝ) (lam : ℂ) (n : ℕ) :
    genApostolGenocchiAbPoly l a b lam n 0 = genApostolGenocchiNumber l a b lam n := by
  rw [genApostolGenocchiAbPoly_def, genApostolGenocchiPoly_zero l a b (Real.exp_pos 1) lam n]

/-- At order $l = 1$, `genApostolGenocchiAbPoly 1 a b lam n x` equals
$n!\,[X^n]\bigl(K_G(a, b; \lambda)(X)\exp(x X)\bigr)$. -/
theorem genApostolGenocchiAbPoly_one (a b : ℝ) (lam : ℂ) (n : ℕ) (x : ℝ) :
    genApostolGenocchiAbPoly 1 a b lam n x =
      (n.factorial : ℂ) *
        coeff n (PowerSeries.genApostolGenocchiKernel a b lam * rescale (x : ℂ) (exp ℂ)) := by
  rw [genApostolGenocchiAbPoly_def, genApostolGenocchiPoly_def, PowerSeries.posCPowSeries_of_pos
    (Real.exp_pos 1), pow_one, Real.log_exp, mul_one]

@[simp]
theorem genApostolGenocchiNumber_one_exp (l : ℕ) (lam : ℂ) (n : ℕ) :
    genApostolGenocchiNumber l 1 (Real.exp 1) lam n = apostolGenocchiNumber l lam n := by
  rw [genApostolGenocchiNumber_def, PowerSeries.genApostolGenocchiKernel_one_exp,
    apostolGenocchiNumber_def]

/-- Specialization of `genApostolGenocchiPoly` at $(a, b, c) = (1, e, e)$ to
`Polynomial.apostolGenocchi`. -/
@[simp]
theorem genApostolGenocchiPoly_one_exp_exp (l : ℕ) (lam : ℂ) (n : ℕ) (x : ℝ) :
    genApostolGenocchiPoly l 1 (Real.exp 1) (Real.exp 1) lam n x =
      Polynomial.aeval (x : ℂ) (Polynomial.apostolGenocchi l lam n) := by
  rw [genApostolGenocchiPoly_def, PowerSeries.posCPowSeries_of_pos (Real.exp_pos 1),
    PowerSeries.genApostolGenocchiKernel_one_exp, Real.log_exp, mul_one, ← apostolGenocchiPoly_def,
    coeff_apostolGenocchiPoly, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

@[simp]
theorem genApostolGenocchiAbPoly_one_exp (l : ℕ) (lam : ℂ) (n : ℕ) (x : ℝ) :
    genApostolGenocchiAbPoly l 1 (Real.exp 1) lam n x = Polynomial.aeval (x : ℂ)
      (Polynomial.apostolGenocchi l lam n) := by
  rw [genApostolGenocchiAbPoly_def, genApostolGenocchiPoly_one_exp_exp]

end GeneralizedSeries

/-! ### 2. Reduction to classical Apostol–Genocchi polynomials and structural identities -/

section ReductionAndStructure

/-- Generating-kernel factorization for positive distinct $a, b \in \mathbb{R}$: factoring
$a^X = \exp((\ln a) X)$ out of $\lambda b^X + a^X$ expresses `PowerSeries.genApostolGenocchiKernel`
via `PowerSeries.apostolGenocchiKernel` rescaled by $\ln b - \ln a$. -/
theorem PowerSeries.genApostolGenocchiKernel_eq_mul_rescale {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (lam : ℂ) :
    PowerSeries.genApostolGenocchiKernel a b lam =
      C (((Real.log b - Real.log a : ℝ) : ℂ)⁻¹) * rescale (-(Real.log a : ℂ)) (exp ℂ) *
        rescale ((Real.log b - Real.log a : ℝ) : ℂ) (apostolGenocchiKernel lam) := by
  set δ : ℂ := ((Real.log b - Real.log a : ℝ) : ℂ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (log_sub_ne_zero ha hb hab)
  symm; apply PowerSeries.eq_genApostolGenocchiKernel_of_mul_eq ha hb (Or.inl hab)
  have hexpb : rescale (Real.log b : ℂ) (exp ℂ) =
      rescale (Real.log a : ℂ) (exp ℂ) * rescale δ (exp ℂ) := by
    rw [exp_mul_exp_eq_exp_add, show (Real.log b : ℂ) = (Real.log a : ℂ) + δ by
      dsimp [δ]; push_cast; ring]
  have hexpa : rescale (Real.log a : ℂ) (exp ℂ) * rescale (-(Real.log a : ℂ)) (exp ℂ) = 1 := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero, RingHom.comp_apply, constantCoeff_exp,
      map_one]
  have hres : (C lam * rescale δ (exp ℂ) + 1) * rescale δ (apostolGenocchiKernel lam) =
      2 * C δ * X := by
    simpa only [map_mul, map_add, rescale_C, map_one, map_ofNat, rescale_X, mul_assoc] using
      congrArg (rescale δ) (mul_apostolGenocchiKernel lam)
  rw [show (C lam * rescale (Real.log b : ℂ) (exp ℂ) + rescale (Real.log a : ℂ) (exp ℂ)) *
      (C δ⁻¹ * rescale (-(Real.log a : ℂ)) (exp ℂ) * rescale δ (apostolGenocchiKernel lam)) =
    C δ⁻¹ * (rescale (Real.log a : ℂ) (exp ℂ) * rescale (-(Real.log a : ℂ)) (exp ℂ)) *
      ((C lam * rescale δ (exp ℂ) + 1) * rescale δ (apostolGenocchiKernel lam)) by
      rw [hexpb]; ring,
    hexpa, mul_one, hres]
  calc C δ⁻¹ * (2 * C δ * X) = 2 * (C δ⁻¹ * C δ) * X := by ring
    _ = 2 * X := by rw [← map_mul, inv_mul_cancel₀ hδ, map_one, mul_one]

/-- Reduction of $G_n^{(l)}(x; a, b, c; \lambda)$ to `Polynomial.apostolGenocchi` for positive
$a, b, c \in \mathbb{R}$ with $a \ne b$ (Theorem 3.2, `main.tex:581-584`). -/
theorem genApostolGenocchiPoly_eq_apostolGenocchi (x : ℝ) (n l : ℕ) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (lam : ℂ) :
    genApostolGenocchiPoly l a b c lam n x =
      Polynomial.aeval
          (((-(l : ℝ) * Real.log a + x * Real.log c) / (Real.log b - Real.log a) : ℝ) : ℂ)
          (Polynomial.apostolGenocchi l lam n) *
        ((Real.log b - Real.log a : ℝ) : ℂ) ^ ((n : ℤ) - (l : ℤ)) := by
  set δr : ℝ := Real.log b - Real.log a; set δ : ℂ := (δr : ℂ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (log_sub_ne_zero ha hb hab)
  set u : ℂ := (((-(l : ℝ) * Real.log a + x * Real.log c) / δr : ℝ) : ℂ)
  have hexp_pow : rescale (-(Real.log a : ℂ)) (exp ℂ) ^ l =
      rescale ((-((l : ℝ) * Real.log a) : ℝ) : ℂ) (exp ℂ) := by
    induction l with
    | zero => simp [rescale_zero, constantCoeff_exp]
    | succ k ih =>
      rw [pow_succ', ih, exp_mul_exp_eq_exp_add, show -(Real.log a : ℂ) +
        ((-((k : ℝ) * Real.log a) : ℝ) : ℂ) = ((-(((k + 1 : ℕ) : ℝ) * Real.log a) : ℝ) : ℂ) by
          push_cast; ring]
  have hsum : ((-((l : ℝ) * Real.log a) : ℝ) : ℂ) + ((x * Real.log c : ℝ) : ℂ) = u * δ := by
    rw [show u * δ = (((-(l : ℝ) * Real.log a + x * Real.log c) : ℝ) : ℂ) by
      dsimp [u, δ]; push_cast; exact div_mul_cancel₀ _ hδ]; push_cast; ring
  have hk := PowerSeries.genApostolGenocchiKernel_eq_mul_rescale ha hb hab lam
  have hser : PowerSeries.genApostolGenocchiKernel a b lam ^ l *
      rescale ((x * Real.log c : ℝ) : ℂ) (exp ℂ) =
      C ((δ ^ l)⁻¹) * rescale δ (apostolGenocchiPoly l lam u) := by
    rw [hk, mul_pow, mul_pow, ← map_pow, inv_pow, hexp_pow, ← map_pow (rescale δ),
      apostolGenocchiPoly_def, map_mul (rescale δ), rescale_rescale, ← hsum,
      ← exp_mul_exp_eq_exp_add]; ring
  rw [genApostolGenocchiPoly_def, PowerSeries.posCPowSeries_of_pos hc, hser, coeff_C_mul,
    coeff_rescale, coeff_apostolGenocchiPoly, zpow_sub₀ hδ, zpow_natCast, zpow_natCast]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, pow_ne_zero l hδ]

/-- Reduction of $G_n^{(l)}(a, b; \lambda)$ to `Polynomial.apostolGenocchi` for positive
distinct $a, b \in \mathbb{R}$ (Theorem 3.1, `main.tex:565-568`). -/
theorem genApostolGenocchiNumber_eq_apostolGenocchi (n l : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (lam : ℂ) :
    genApostolGenocchiNumber l a b lam n =
      Polynomial.aeval (((l : ℝ) * Real.log a / (Real.log a - Real.log b) : ℝ) : ℂ)
          (Polynomial.apostolGenocchi l lam n) *
        ((Real.log b - Real.log a : ℝ) : ℂ) ^ ((n : ℤ) - (l : ℤ)) := by
  rw [← genApostolGenocchiPoly_zero l a b zero_lt_one lam n,
    genApostolGenocchiPoly_eq_apostolGenocchi 0 n l ha hb zero_lt_one hab lam]
  rw [show (-(l : ℝ) * Real.log a + 0 * Real.log 1) / (Real.log b - Real.log a) =
      (l : ℝ) * Real.log a / (Real.log a - Real.log b) by
    rw [zero_mul, add_zero, ← neg_div_neg_eq]; congr 1 <;> ring]

private lemma coeff_genApostolGenocchiPoly_series (l : ℕ) (a b : ℝ) {c : ℝ} (hc : 0 < c) (lam : ℂ)
    (n : ℕ) (x : ℝ) :
    coeff n (PowerSeries.genApostolGenocchiKernel a b lam ^ l *
        rescale ((x * Real.log c : ℝ) : ℂ) (exp ℂ)) =
      (n.factorial : ℂ)⁻¹ * genApostolGenocchiPoly l a b c lam n x := by
  rw [genApostolGenocchiPoly_def, PowerSeries.posCPowSeries_of_pos hc,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Unit-step translation identity for $G_n^{(l)}(x; a, b, c; \lambda)$ for positive
$a, b, c \in \mathbb{R}$ with $a \ne b$ (Theorem 3.3, Eq. (2), `main.tex:604-608`). -/
theorem genApostolGenocchiPoly_add_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (x : ℝ) (n l : ℕ) (lam : ℂ) :
    genApostolGenocchiPoly l a b c lam n (x + 1) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (Real.log c : ℂ) ^ (n - k) * genApostolGenocchiPoly l a b c lam k x := by
  rw [genApostolGenocchiPoly_eq_apostolGenocchi (x + 1) n l ha hb hc hab lam]
  set δr : ℝ := Real.log b - Real.log a; set δ : ℂ := (δr : ℂ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (log_sub_ne_zero ha hb hab)
  set u : ℂ := (((-(l : ℝ) * Real.log a + x * Real.log c) / δr : ℝ) : ℂ)
  set v : ℂ := ((Real.log c / δr : ℝ) : ℂ)
  have harg : (((-(l : ℝ) * Real.log a + (x + 1) * Real.log c) / δr : ℝ) : ℂ) = u + v := by
    dsimp [u, v]; push_cast; ring
  rw [harg, Polynomial.aeval_apostolGenocchi_add l lam n u v, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := mem_range_succ_iff.mp hk
  rw [genApostolGenocchiPoly_eq_apostolGenocchi x k l ha hb hc hab lam,
    show v = (Real.log c : ℂ) * δ⁻¹ by dsimp [v, δ]; push_cast; rw [div_eq_mul_inv], mul_pow]
  have hzpow : δ⁻¹ ^ (n - k) * δ ^ ((n : ℤ) - (l : ℤ)) = δ ^ ((k : ℤ) - (l : ℤ)) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hδ]
    congr 1; omega
  calc (n.choose k : ℂ) * Polynomial.aeval u (Polynomial.apostolGenocchi l lam k) *
          ((Real.log c : ℂ) ^ (n - k) * δ⁻¹ ^ (n - k)) * δ ^ ((n : ℤ) - (l : ℤ))
      = (n.choose k : ℂ) * (Real.log c : ℂ) ^ (n - k) *
          (Polynomial.aeval u (Polynomial.apostolGenocchi l lam k) *
            (δ⁻¹ ^ (n - k) * δ ^ ((n : ℤ) - (l : ℤ)))) := by ring
    _ = (n.choose k : ℂ) * (Real.log c : ℂ) ^ (n - k) *
          (Polynomial.aeval u (Polynomial.apostolGenocchi l lam k) *
            δ ^ ((k : ℤ) - (l : ℤ))) := by rw [hzpow]

/-- Order-shift parameter-rescaling identity for $G_n^{(l)}(x; a, b, c; \lambda)$ ($a, b, c > 0$,
$a \ne b$; Theorem 3.3, Eq. (3), `main.tex:609-611`). -/
theorem genApostolGenocchiPoly_add_order_shift {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (x : ℝ) (n l : ℕ) (lam : ℂ) :
    genApostolGenocchiPoly l a b c lam n (x + l) =
      genApostolGenocchiPoly l (a / c) (b / c) c lam n x := by
  have habc : a / c ≠ b / c := fun h ↦ hab ((div_left_inj₀ hc.ne').mp h)
  rw [genApostolGenocchiPoly_eq_apostolGenocchi (x + l) n l ha hb hc hab lam,
    genApostolGenocchiPoly_eq_apostolGenocchi x n l (div_pos ha hc) (div_pos hb hc) hc habc lam,
    Real.log_div ha.ne' hc.ne', Real.log_div hb.ne' hc.ne',
    show Real.log b - Real.log c - (Real.log a - Real.log c) = Real.log b - Real.log a by ring,
    show -(l : ℝ) * (Real.log a - Real.log c) + x * Real.log c =
      -(l : ℝ) * Real.log a + (x + (l : ℝ)) * Real.log c by ring]

/-- Order-reflection parameter-rescaling identity for $G_n^{(l)}(x; a, b, c; \lambda)$
($a, b, c > 0$, $a \ne b$; Theorem 3.3, Eq. (4), `main.tex:612-614`). -/
theorem genApostolGenocchiPoly_order_sub {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (x : ℝ) (n l : ℕ) (lam : ℂ) :
    genApostolGenocchiPoly l a b c lam n ((l : ℝ) - x) =
      genApostolGenocchiPoly l (a / c) (b / c) c lam n (-x) := by
  rw [show (l : ℝ) - x = -x + (l : ℝ) by ring]
  exact genApostolGenocchiPoly_add_order_shift ha hb hc hab (-x) n l lam

/-- Order-addition binomial convolution for $G_n^{(l)}(x; a, b, c; \lambda)$ for positive
$a, b, c \in \mathbb{R}$ with $a \ne b$ (Theorem 3.3, Eq. (5), `main.tex:615-617`). -/
theorem genApostolGenocchiPoly_add_order_conv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (x y : ℝ) (n l m : ℕ) (lam : ℂ) :
    genApostolGenocchiPoly (l + m) a b c lam n (x + y) =
      ∑ r ∈ range (n + 1), (n.choose r : ℂ) * genApostolGenocchiPoly l a b c lam (n - r) x *
        genApostolGenocchiPoly m a b c lam r y := by
  rw [add_comm l m, add_comm x y,
    genApostolGenocchiPoly_eq_apostolGenocchi (y + x) n (m + l) ha hb hc hab lam]
  set δr : ℝ := Real.log b - Real.log a; set δ : ℂ := (δr : ℂ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (log_sub_ne_zero ha hb hab)
  set ux : ℂ := (((-(l : ℝ) * Real.log a + x * Real.log c) / δr : ℝ) : ℂ)
  set uy : ℂ := (((-(m : ℝ) * Real.log a + y * Real.log c) / δr : ℝ) : ℂ)
  have harg : (((-((m + l : ℕ) : ℝ) * Real.log a + (y + x) * Real.log c) / δr : ℝ) : ℂ) =
      uy + ux := by dsimp [ux, uy]; push_cast; ring
  rw [harg, Polynomial.aeval_apostolGenocchi_add_order m l lam n uy ux, sum_mul]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n := mem_range_succ_iff.mp hr
  rw [genApostolGenocchiPoly_eq_apostolGenocchi x (n - r) l ha hb hc hab lam,
    genApostolGenocchiPoly_eq_apostolGenocchi y r m ha hb hc hab lam]
  have hzpow : δ ^ (((n - r : ℕ) : ℤ) - (l : ℤ)) * δ ^ ((r : ℤ) - (m : ℤ)) =
      δ ^ ((n : ℤ) - ((m + l : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hδ]; congr 1; omega
  calc (n.choose r : ℂ) * Polynomial.aeval uy (Polynomial.apostolGenocchi m lam r) *
          Polynomial.aeval ux (Polynomial.apostolGenocchi l lam (n - r)) *
          δ ^ ((n : ℤ) - ((m + l : ℕ) : ℤ))
      = (n.choose r : ℂ) * Polynomial.aeval uy (Polynomial.apostolGenocchi m lam r) *
          Polynomial.aeval ux (Polynomial.apostolGenocchi l lam (n - r)) *
          (δ ^ (((n - r : ℕ) : ℤ) - (l : ℤ)) * δ ^ ((r : ℤ) - (m : ℤ))) := by rw [hzpow]
    _ = (n.choose r : ℂ) *
          (Polynomial.aeval ux (Polynomial.apostolGenocchi l lam (n - r)) *
            δ ^ (((n - r : ℕ) : ℤ) - (l : ℤ))) *
          (Polynomial.aeval uy (Polynomial.apostolGenocchi m lam r) *
            δ ^ ((r : ℤ) - (m : ℤ))) := by ring

private lemma genApostolGenocchiPoly_eq_sum_pow (l : ℕ) (a b : ℝ) {c : ℝ} (hc : 0 < c) (lam : ℂ)
    (n : ℕ) (x : ℝ) :
    genApostolGenocchiPoly l a b c lam n x =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) * genApostolGenocchiNumber l a b lam k *
        ((x * Real.log c : ℝ) : ℂ) ^ (n - k) := by
  rw [genApostolGenocchiPoly_def, PowerSeries.posCPowSeries_of_pos hc,
    mul_factorial_coeff_mul_rescale_exp]
  exact sum_congr rfl fun k _ ↦ by rw [← genApostolGenocchiNumber_def]

private lemma hasDerivAt_genApostolGenocchiPoly (l : ℕ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a ≠ b) (lam : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ genApostolGenocchiPoly l a b c lam n u)
      ((n : ℂ) * (Real.log c : ℂ) * genApostolGenocchiPoly l a b c lam (n - 1) x) x := by
  have hfun : (fun u : ℝ ↦ genApostolGenocchiPoly l a b c lam n u) = fun u : ℝ ↦
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) *
        (Polynomial.aeval (((l : ℝ) * Real.log a / (Real.log a - Real.log b) : ℝ) : ℂ)
          (Polynomial.apostolGenocchi l lam k) *
          ((Real.log b - Real.log a : ℝ) : ℂ) ^ ((k : ℤ) - (l : ℤ))) *
        ((u * Real.log c : ℝ) : ℂ) ^ (n - k) := funext fun u ↦ by
    rw [genApostolGenocchiPoly_eq_sum_pow l a b hc lam n u]
    exact sum_congr rfl fun k _ ↦ by
      rw [genApostolGenocchiNumber_eq_apostolGenocchi k l ha hb hab lam]
  rw [hfun]
  cases n with
  | zero =>
    simpa [sum_range_one] using hasDerivAt_const x
      (Polynomial.aeval (((l : ℝ) * Real.log a / (Real.log a - Real.log b) : ℝ) : ℂ)
        (Polynomial.apostolGenocchi l lam 0) *
        ((Real.log b - Real.log a : ℝ) : ℂ) ^ ((0 : ℤ) - (l : ℤ)))
  | succ m =>
    rw [Nat.add_sub_cancel]
    have hlin : HasDerivAt (fun t : ℝ ↦ ((t * Real.log c : ℝ) : ℂ)) (Real.log c : ℂ) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (Real.log c : ℂ))
          ((1 : ℂ) * (Real.log c : ℂ)) x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (Real.log c : ℂ)
      simpa only [← Complex.ofReal_mul, one_mul] using h1
    refine (HasDerivAt.fun_sum (u := range (m + 1 + 1)) fun k _ ↦
      (hlin.fun_pow (m + 1 - k)).const_mul
        (((m + 1).choose k : ℂ) *
          (Polynomial.aeval (((l : ℝ) * Real.log a / (Real.log a - Real.log b) : ℝ) : ℂ)
            (Polynomial.apostolGenocchi l lam k) *
            ((Real.log b - Real.log a : ℝ) : ℂ) ^ ((k : ℤ) - (l : ℤ))))).congr_deriv ?_
    rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, mul_zero, add_zero,
      genApostolGenocchiPoly_eq_sum_pow l a b hc lam m x, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [genApostolGenocchiNumber_eq_apostolGenocchi k l ha hb hab lam]
    have hch : ((m + 1).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (m.choose k : ℂ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.choose_mul_succ_eq m k, mul_comm]
    rw [show m + 1 - k - 1 = m - k by have := mem_range.mp hk; omega]
    linear_combination
      (Polynomial.aeval (((l : ℝ) * Real.log a / (Real.log a - Real.log b) : ℝ) : ℂ)
        (Polynomial.apostolGenocchi l lam k) *
        ((Real.log b - Real.log a : ℝ) : ℂ) ^ ((k : ℤ) - (l : ℤ))) *
      ((x * Real.log c : ℝ) : ℂ) ^ (m - k) * (Real.log c : ℂ) * hch

/-- Spatial $\ell$-th derivative of $G_n^{(l)}(x; a, b, c; \lambda)$ via $n^{\underline{\ell}}$
for positive $a, b, c \in \mathbb{R}$ with $a \ne b$ (Theorem 3.3, Eq. (6), `main.tex:618-620`):
$\frac{\partial^\ell}{\partial x^\ell} G_n^{(l)}(x; a, b, c; \lambda) =
n^{\underline{\ell}}\,(\ln c)^\ell\,G_{n-\ell}^{(l)}(x; a, b, c; \lambda)$. -/
theorem iteratedDeriv_genApostolGenocchiPoly {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (ℓ n l : ℕ) (lam : ℂ) (x : ℝ) :
    iteratedDeriv ℓ (fun u : ℝ ↦ genApostolGenocchiPoly l a b c lam n u) x =
      (Nat.descFactorial n ℓ : ℂ) * (Real.log c : ℂ) ^ ℓ *
        genApostolGenocchiPoly l a b c lam (n - ℓ) x := by
  induction ℓ generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun u : ℝ ↦
        genApostolGenocchiPoly l a b c lam n u) = fun u : ℝ ↦
      ((Nat.descFactorial n k : ℂ) * (Real.log c : ℂ) ^ k) *
        genApostolGenocchiPoly l a b c lam (n - k) u from funext fun u ↦ ih u]
    have hd := (hasDerivAt_genApostolGenocchiPoly l ha hb hc hab lam (n - k) x).const_mul
      ((Nat.descFactorial n k : ℂ) * (Real.log c : ℂ) ^ k)
    rw [hd.deriv, Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Nat.sub_sub]; ring

/-- Spatial $\ell$-th derivative of $G_n^{(l)}(x; a, b, c; \lambda)$ for $\ell \le n$ and positive
$a, b, c \in \mathbb{R}$ with $a \ne b$ (Theorem 3.3, Eq. (6), `main.tex:618-620`):
$\frac{\partial^\ell}{\partial x^\ell} G_n^{(l)}(x; a, b, c; \lambda) =
\frac{n!}{(n - \ell)!}\,(\ln c)^\ell\,G_{n-\ell}^{(l)}(x; a, b, c; \lambda)$. -/
theorem iteratedDeriv_genApostolGenocchiPoly_of_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a ≠ b) {ℓ n : ℕ} (hℓ : ℓ ≤ n) (l : ℕ) (lam : ℂ) (x : ℝ) :
    iteratedDeriv ℓ (fun u : ℝ ↦ genApostolGenocchiPoly l a b c lam n u) x =
      ((n.factorial : ℂ) / ((n - ℓ).factorial : ℂ)) * (Real.log c : ℂ) ^ ℓ *
        genApostolGenocchiPoly l a b c lam (n - ℓ) x := by
  rw [iteratedDeriv_genApostolGenocchiPoly ha hb hc hab]
  rw [← show ((n - ℓ).factorial : ℂ) * (Nat.descFactorial n ℓ : ℂ) = (n.factorial : ℂ) from
    mod_cast Nat.factorial_mul_descFactorial hℓ,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - ℓ)))]

/-- Division-free interval integral identity for $G_n^{(l)}(x; a, b, c; \lambda)$ for positive
$a, b, c \in \mathbb{R}$ with $a \ne b$ (including $c = 1$;
Theorem 3.3, Eq. (7), `main.tex:621-623`). -/
theorem mul_intervalIntegral_genApostolGenocchiPoly {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a ≠ b) (n l : ℕ) (lam : ℂ) (s t : ℝ) :
    (((n + 1 : ℕ) : ℂ) * (Real.log c : ℂ)) *
        (∫ x in s..t, genApostolGenocchiPoly l a b c lam n x) =
      genApostolGenocchiPoly l a b c lam (n + 1) t -
        genApostolGenocchiPoly l a b c lam (n + 1) s := by
  have hcont : Continuous (fun x : ℝ ↦ genApostolGenocchiPoly l a b c lam n x) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_genApostolGenocchiPoly l ha hb hc hab lam n x).differentiableAt.continuousAt
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ by simpa only [Nat.add_sub_cancel] using
      hasDerivAt_genApostolGenocchiPoly l ha hb hc hab lam (n + 1) x)
    ((continuous_const.mul hcont).intervalIntegrable s t)

/-- Interval integral of $G_n^{(l)}(x; a, b, c; \lambda)$ for positive $a, b, c \in \mathbb{R}$
with $a \ne b$ and $c \ne 1$ (Theorem 3.3, Eq. (7), `main.tex:621-623`). -/
theorem intervalIntegral_genApostolGenocchiPoly {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hc1 : c ≠ 1) (n l : ℕ) (lam : ℂ) (s t : ℝ) :
    (∫ x in s..t, genApostolGenocchiPoly l a b c lam n x) =
      (1 / (((n + 1 : ℕ) : ℂ) * (Real.log c : ℂ))) *
        (genApostolGenocchiPoly l a b c lam (n + 1) t -
           genApostolGenocchiPoly l a b c lam (n + 1) s) := by
  have hdenom : ((n + 1 : ℕ) : ℂ) * (Real.log c : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hc hc1))
  rw [← mul_intervalIntegral_genApostolGenocchiPoly ha hb hc hab n l lam s t, one_div,
    inv_mul_cancel_left₀ hdenom]

end ReductionAndStructure

/-! ### 3. Differential recurrence and Cheon–Srivastava convolutions -/

section DifferentialRecurrenceAndConvolutions

/-- Concrete refutation of the unhalved differential recurrence in Remark 3.4 (`main.tex:636-644`)
at $a = 1$, $b = c = e$, $x = 0$, $\lambda = 1$, $l = 1$, and $n = 2$ (satisfying $a > 0$, $b > 0$,
$c > 0$, $a \ne b$, $a \ne -b$): the unhalved left-hand side equals $2$, whereas the right-hand
side equals $1$. -/
theorem counterexample_rem34_unhalved :
    (0 : ℝ) < 1 ∧ 0 < Real.exp 1 ∧ (1 : ℝ) ≠ Real.exp 1 ∧ (1 : ℝ) ≠ -Real.exp 1 ∧
      ((1 : ℕ) : ℂ) * (1 : ℂ) * (Real.log (Real.exp 1 / 1) : ℂ) *
          (∑ k ∈ range (2 + 1), (Nat.choose 2 k : ℂ) * (Real.log (Real.exp 1) : ℂ) ^ k *
            genApostolGenocchiPoly (1 + 1) 1 (Real.exp 1) (Real.exp 1) 1 (2 - k) 0) ≠
        (((1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) *
            genApostolGenocchiPoly 1 1 (Real.exp 1) (Real.exp 1) 1 2 0 +
          ((2 : ℕ) : ℂ) * (((0 : ℝ) * Real.log (Real.exp 1) - ((1 : ℕ) : ℝ) * Real.log 1 : ℝ) : ℂ) *
            genApostolGenocchiPoly 1 1 (Real.exp 1) (Real.exp 1) 1 (2 - 1) 0 := by
  have he1 : (1 : ℝ) < Real.exp 1 := lt_of_le_of_lt (by norm_num) (Real.add_one_lt_exp one_ne_zero)
  refine ⟨zero_lt_one, Real.exp_pos 1, ne_of_lt he1, by linarith [Real.exp_pos 1], ?_⟩
  have hg22 : apostolGenocchiNumber 2 (1 : ℂ) 2 = 2 := by
    simpa only [map_apostolGenocchiNumber, map_one, map_ofNat] using
      congrArg (algebraMap ℚ ℂ) apostolGenocchiNumber_two_one_two
  simp only [genApostolGenocchiPoly_zero _ _ _ (Real.exp_pos 1), genApostolGenocchiNumber_one_exp,
    div_one, Real.log_exp, Real.log_one, sum_range_succ, sum_range_zero, hg22,
    apostolGenocchiNumber_eq_zero_of_lt (l := 2) (n := 1) (lam := (1 : ℂ)) (by norm_num)
      (by decide),
    apostolGenocchiNumber_eq_zero_of_lt (l := 2) (n := 0) (lam := (1 : ℂ)) (by norm_num)
      (by decide),
    apostolGenocchiNumber_one_one, genocchiNumber_two]; norm_num

/-- Repaired differential recurrence for $G_n^{(l)}(x; a, b, c; \lambda)$ for positive
$a, b, c \in \mathbb{R}$ away from the singular locus $(a = b \wedge \lambda = -1)$ ($n \ge 1$;
Remark 3.4, `main.tex:636-644`). -/
theorem genApostolGenocchiPoly_deriv_recurrence {a b c : ℝ} {lam : ℂ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h : a ≠ b ∨ lam ≠ -1) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (x : ℝ) :
    (1 / 2 : ℂ) * (l : ℂ) * lam * (Real.log (b / a) : ℂ) *
        (∑ k ∈ range (n + 1), (n.choose k : ℂ) * (Real.log b : ℂ) ^ k *
          genApostolGenocchiPoly (l + 1) a b c lam (n - k) x) =
      ((l : ℂ) - (n : ℂ)) * genApostolGenocchiPoly l a b c lam n x +
        (n : ℂ) * ((x * Real.log c - (l : ℝ) * Real.log a : ℝ) : ℂ) *
          genApostolGenocchiPoly l a b c lam (n - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  let K : ℂ⟦X⟧ := PowerSeries.genApostolGenocchiKernel a b lam
  let D : ℂ⟦X⟧ := C lam * rescale (Real.log b : ℂ) (exp ℂ) + rescale (Real.log a : ℂ) (exp ℂ)
  have hDK : D * K = 2 * X := PowerSeries.mul_genApostolGenocchiKernel ha hb h
  have hD_deriv : d⁄dX D = C (Real.log a : ℂ) * D +
      C (lam * (Real.log (b / a) : ℂ)) * rescale (Real.log b : ℂ) (exp ℂ) := by
    dsimp only [D]; rw [map_add, Derivation.leibniz, derivative_C, derivative_rescale_exp_field,
      derivative_rescale_exp_field, Real.log_div hb.ne' ha.ne']
    simp only [smul_eq_mul, mul_zero, add_zero, Complex.ofReal_sub, map_mul, map_sub]; ring
  have hric : X * d⁄dX K = K - C (Real.log a : ℂ) * X * K - C ((1 / 2 : ℂ) * lam *
      (Real.log (b / a) : ℂ)) * rescale (Real.log b : ℂ) (exp ℂ) * K ^ 2 := by
    apply mul_left_cancel₀
      (show D ≠ 0 from PowerSeries.genApostolGenocchiDenom_ne_zero ha hb h)
    have hd := congrArg (derivative (R := ℂ)) hDK
    rw [Derivation.leibniz, ← map_ofNat C 2, Derivation.leibniz, derivative_C, derivative_X,
      map_ofNat, hD_deriv] at hd
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hd
    have hhalf : C ((1 / 2 : ℂ) * lam * (Real.log (b / a) : ℂ)) * 2 =
        C (lam * (Real.log (b / a) : ℂ)) := by rw [← map_ofNat C 2, ← map_mul]; congr 1; ring
    linear_combination X * hd - hDK +
      C ((1 / 2 : ℂ) * lam * (Real.log (b / a) : ℂ)) * rescale (Real.log b : ℂ) (exp ℂ) * K * hDK +
      X * rescale (Real.log b : ℂ) (exp ℂ) * K * hhalf
  let E : ℂ⟦X⟧ := rescale ((x * Real.log c : ℝ) : ℂ) (exp ℂ)
  let Φ : ℕ → ℂ⟦X⟧ := fun r ↦ K ^ r * E
  have hΦ_coeff : ∀ r p : ℕ, (p.factorial : ℂ) * coeff p (Φ r) =
      genApostolGenocchiPoly r a b c lam p x := fun r p ↦ by
    dsimp only [Φ, E]
    rw [genApostolGenocchiPoly_def, PowerSeries.posCPowSeries_of_pos hc]
  have hser : C ((1 / 2 : ℂ) * (l : ℂ) * lam * (Real.log (b / a) : ℂ)) *
        (rescale (Real.log b : ℂ) (exp ℂ) * Φ (l + 1)) =
      C (l : ℂ) * Φ l - X * d⁄dX (Φ l) +
        C ((x * Real.log c - (l : ℝ) * Real.log a : ℝ) : ℂ) * X * Φ l := by
    dsimp only [Φ, E]
    rw [Derivation.leibniz, derivative_pow, derivative_rescale_exp_field]
    simp only [smul_eq_mul]; rw [← map_natCast C l]
    rcases eq_or_ne l 0 with rfl | hl0
    · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_sub, pow_zero, one_mul, map_zero]
      push_cast; ring
    · have hk1 : K ^ (l - 1) * K = K ^ l := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hl0)]
      have hk2 : K ^ (l - 1) * K ^ 2 = K ^ (l + 1) := by
        rw [← pow_add, show l - 1 + 2 = l + 1 by omega]
      have hcast : C ((x * Real.log c - (l : ℝ) * Real.log a : ℝ) : ℂ) =
          C ((x * Real.log c : ℝ) : ℂ) - C (l : ℂ) * C (Real.log a : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_mul ((l : ℝ)), Complex.ofReal_natCast, map_sub,
          map_mul]
      have hch : C ((1 / 2 : ℂ) * (l : ℂ) * lam * (Real.log (b / a) : ℂ)) =
          C (l : ℂ) * C ((1 / 2 : ℂ) * lam * (Real.log (b / a) : ℂ)) := by
        rw [← map_mul]; congr 1; ring
      rw [hcast, hch, ← hk2, ← hk1]
      linear_combination C (l : ℂ) * K ^ (l - 1) * rescale ((x * Real.log c : ℝ) : ℂ) (exp ℂ) *
        hric
  have hc_eq := congrArg (fun f ↦ ((m + 1).factorial : ℂ) * coeff (m + 1) f) hser
  have hLHS : ((m + 1).factorial : ℂ) * coeff (m + 1)
        (C ((1 / 2 : ℂ) * (l : ℂ) * lam * (Real.log (b / a) : ℂ)) *
          (rescale (Real.log b : ℂ) (exp ℂ) * Φ (l + 1))) =
      (1 / 2 : ℂ) * (l : ℂ) * lam * (Real.log (b / a) : ℂ) *
        ∑ k ∈ range (m + 1 + 1), ((m + 1).choose k : ℂ) * (Real.log b : ℂ) ^ k *
          genApostolGenocchiPoly (l + 1) a b c lam (m + 1 - k) x := by
    rw [coeff_C_mul, mul_left_comm, mul_comm (rescale _ _) (Φ (l + 1)),
      mul_factorial_coeff_mul_rescale_exp, ← sum_flip]
    congr 1; refine sum_congr rfl fun k hk ↦ ?_
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), Nat.sub_sub_self (mem_range_succ_iff.mp hk),
      hΦ_coeff]; ring
  have hRHS : ((m + 1).factorial : ℂ) * coeff (m + 1)
        (C (l : ℂ) * Φ l - X * d⁄dX (Φ l) +
          C ((x * Real.log c - (l : ℝ) * Real.log a : ℝ) : ℂ) * X * Φ l) =
      ((l : ℂ) - ((m + 1 : ℕ) : ℂ)) * genApostolGenocchiPoly l a b c lam (m + 1) x +
        ((m + 1 : ℕ) : ℂ) * ((x * Real.log c - (l : ℝ) * Real.log a : ℝ) : ℂ) *
          genApostolGenocchiPoly l a b c lam m x := by
    rw [map_add, map_sub, coeff_C_mul, mul_assoc (C _), coeff_C_mul, coeff_succ_X_mul,
      coeff_derivative, coeff_succ_X_mul, ← hΦ_coeff l (m + 1), ← hΦ_coeff l m,
      show ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) from
        mod_cast Nat.factorial_succ m]; push_cast; ring
  rwa [hLHS, hRHS] at hc_eq

/-- Cheon–Srivastava expansion of $B_n(x)$ in terms of $E_{n-k}(x)$ over any commutative
$\mathbb{Q}$-algebra $R$ (Remark 3.5, `main.tex:645-647`):
$B_n(x) = \sum_{k \in \{0, \dots, n\} \setminus \{1\}} \binom{n}{k} B_k E_{n-k}(x)$. -/
theorem Polynomial.aeval_bernoulli_eq_sum_erase_one_euler {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.bernoulli n) =
      ∑ k ∈ (range (n + 1)).erase 1, (n.choose k : R) * algebraMap ℚ R (_root_.bernoulli k) *
        Polynomial.aeval x (Polynomial.euler (n - k)) := by
  have hC2 : PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (2 : R⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hbp : bernoulliPowerSeries R * (exp R + 1) = PowerSeries.X + 2 * bernoulliPowerSeries R :=
    by linear_combination bernoulliPowerSeries_mul_exp_sub_one R
  have hser : bernoulliPoly x =
      (bernoulliPowerSeries R + PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.X) *
        eulerPoly x := by
    calc bernoulliPoly x = bernoulliPowerSeries R * (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
            ((2 : R⟦X⟧) * rescale x (exp R))) := by
            rw [bernoulliPoly_eq_mul_exp, ← mul_assoc (PowerSeries.C _), hC2, one_mul]
      _ = PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (bernoulliPowerSeries R * (exp R + 1)) *
            eulerPoly x := by rw [← exp_add_one_mul_eulerPoly]; ring
      _ = (bernoulliPowerSeries R + PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.X) *
            eulerPoly x := by
          rw [hbp, mul_add, ← mul_assoc (PowerSeries.C _) 2, hC2, one_mul, add_comm]
  have hc := congrArg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hser
  rw [coeff_bernoulliPoly, ← mul_assoc, ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one, one_mul,
    mul_factorial_coeff_mul_eulerPoly] at hc
  have hsum_ite : Polynomial.aeval x (Polynomial.bernoulli n) = ∑ k ∈ range (n + 1),
      if k = 1 then 0 else (n.choose k : R) * algebraMap ℚ R (_root_.bernoulli k) *
        Polynomial.aeval x (Polynomial.euler (n - k)) := by
    rw [hc]; refine sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [ite_eq_left rfl, map_add, bernoulliPowerSeries, coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, ite_eq_left rfl, Nat.factorial_one, Nat.cast_one, _root_.bernoulli_one]
      norm_num
    · simp only [hk1, ↓reduceIte, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_zero,
        add_zero, bernoulliPowerSeries, coeff_mk]
      rw [← map_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  rw [hsum_ite]
  by_cases h1 : 1 ∈ range (n + 1)
  · rw [← sum_erase_add _ _ h1, ite_eq_left rfl, add_zero]
    exact sum_congr rfl fun k hk ↦ by have hk1 := (mem_erase.mp hk).1; simp only [hk1, ↓reduceIte]
  · rw [erase_eq_of_notMem h1]
    exact sum_congr rfl fun k hk ↦ by
      have hk1 : k ≠ 1 := fun heq ↦ h1 (heq ▸ hk); simp only [hk1, ↓reduceIte]

/-- Concrete refutation of the unshifted $(a, b)$-Bernoulli–Genocchi identity in Remark 3.5
(`main.tex:650`) at $n = 0$, $a = 1$, $b = e$, and $x = y = 0$ ($a > 0$, $b > 0$, $a \ne b$):
$B_0(0 + 0; 1, e) = 1$, whereas replacing $G_{n-k+1}(x)$ by $G_{n-k}(x)$ produces $G_0(0) = 0$. -/
theorem counterexample_rem35_unshifted :
    (0 : ℝ) < 1 ∧ 0 < Real.exp 1 ∧ (1 : ℝ) ≠ Real.exp 1 ∧
      genBernoulliAbPoly 0 (0 + 0) 1 (Real.exp 1) ≠
        (1 / 2 : ℝ) * ∑ k ∈ range (0 + 1), (1 / ((0 - k + 1 : ℕ) : ℝ)) * (Nat.choose 0 k : ℝ) *
          (genBernoulliAbPoly k 0 1 (Real.exp 1) + genBernoulliAbPoly k (0 + 1) 1 (Real.exp 1)) *
          Polynomial.aeval (0 : ℝ) (Polynomial.genocchi (0 - k)) :=
  ⟨zero_lt_one, Real.exp_pos 1, ne_of_lt (lt_of_le_of_lt (by norm_num)
    (Real.add_one_lt_exp one_ne_zero)), by simp⟩

/-- Repaired $(a, b)$-Bernoulli–Genocchi convolution for positive distinct $a, b \in \mathbb{R}$
(Remark 3.5, `main.tex:650`). -/
theorem genBernoulliAbPoly_add_eq_sum_genocchi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (n : ℕ) (x y : ℝ) :
    genBernoulliAbPoly n (x + y) a b =
      (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), (1 / ((n - k + 1 : ℕ) : ℝ)) * (n.choose k : ℝ) *
        (genBernoulliAbPoly k y a b + genBernoulliAbPoly k (y + 1) a b) *
        Polynomial.aeval x (Polynomial.genocchi (n - k + 1)) := by
  have hser : C (1 / 2 : ℝ) * (PowerSeries.genBernoulliAbcSeries a b (Real.exp 1) y +
      PowerSeries.genBernoulliAbcSeries a b (Real.exp 1) (y + 1)) * eulerPoly x =
      PowerSeries.genBernoulliAbcSeries a b (Real.exp 1) (x + y) := by
    apply PowerSeries.eq_genBernoulliAbcSeries_of_mul_eq ha hb (Real.exp_pos 1) hab
    have hy0 := PowerSeries.mul_genBernoulliAbcSeries ha hb (Real.exp_pos 1) hab y
    have hy1 := PowerSeries.mul_genBernoulliAbcSeries ha hb (Real.exp_pos 1) hab (y + 1)
    have hhalf2 : C (1 / 2 : ℝ) * (2 : ℝ⟦X⟧) = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
    rw [Real.log_exp, mul_one] at hy0 hy1 ⊢
    rw [← exp_mul_exp_eq_exp_add, rescale_one, RingHom.id_apply] at hy1
    rw [← show rescale y (exp ℝ) * rescale x (exp ℝ) = rescale (x + y) (exp ℝ) by
      rw [exp_mul_exp_eq_exp_add, add_comm]]
    linear_combination C (1 / 2 : ℝ) * eulerPoly x * (hy0 + hy1) +
      C (1 / 2 : ℝ) * X * rescale y (exp ℝ) * exp_add_one_mul_eulerPoly x +
      X * rescale y (exp ℝ) * rescale x (exp ℝ) * hhalf2
  have hc := congrArg (fun f ↦ algebraMap ℚ ℝ (n.factorial : ℚ) * coeff n f) hser.symm
  rw [map_natCast, PowerSeries.coeff_genBernoulliAbcSeries, ← genBernoulliAbPoly_def,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_assoc, coeff_C_mul,
    mul_left_comm, ← map_natCast (algebraMap ℚ ℝ), mul_factorial_coeff_mul_eulerPoly] at hc
  rw [hc]; congr 1; refine sum_congr rfl fun k _ ↦ ?_
  have hgeul : Polynomial.aeval x (Polynomial.euler (n - k)) =
      (1 / ((n - k + 1 : ℕ) : ℝ)) * Polynomial.aeval x (Polynomial.genocchi (n - k + 1)) := by
    have hpoly := congrArg (Polynomial.aeval x) (Polynomial.genocchi_succ_eq_mul_euler (n - k))
    rw [map_mul, map_add, map_natCast, map_one, ← Nat.cast_one (R := ℝ), ← Nat.cast_add] at hpoly
    rw [hpoly, one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n - k)))]
  rw [map_natCast, map_add, mul_add, ← genBernoulliAbcPoly_def, ← genBernoulliAbcPoly_def,
    ← genBernoulliAbPoly_def, ← genBernoulliAbPoly_def, hgeul]; ring

/-- Classical Genocchi–Euler binomial convolution over any commutative $\mathbb{Q}$-algebra $R$
(Remark 3.5, `main.tex:651`). -/
theorem Polynomial.aeval_genocchi_add_eq_sum_euler {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x y : R) :
    Polynomial.aeval (x + y) (Polynomial.genocchi n) =
      algebraMap ℚ R (1 / 2) * ∑ k ∈ range (n + 1), (n.choose k : R) *
        (Polynomial.aeval y (Polynomial.genocchi k) +
          Polynomial.aeval (y + 1) (Polynomial.genocchi k)) *
        Polynomial.aeval x (Polynomial.euler (n - k)) := by
  have hC2 : PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (2 : R⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hser : genocchiPoly (x + y) = PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
      ((genocchiPoly y + genocchiPoly (y + 1)) * eulerPoly x) := by
    rw [genocchiPoly_eq_genocchi_mul_rescale_exp, genocchiPoly_eq_genocchi_mul_rescale_exp y,
      genocchiPoly_eq_genocchi_mul_rescale_exp (y + 1),
      show rescale (y + 1) (exp R) = rescale y (exp R) * exp R by
        rw [← exp_mul_exp_eq_exp_add, rescale_one, RingHom.id_apply],
      add_comm x y, ← exp_mul_exp_eq_exp_add]
    linear_combination -PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.genocchi R *
      rescale y (exp R) * exp_add_one_mul_eulerPoly x -
      PowerSeries.genocchi R * rescale y (exp R) * rescale x (exp R) * hC2
  have hc := congrArg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hser
  rw [coeff_genocchiPoly, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one, one_mul,
    PowerSeries.coeff_C_mul, mul_left_comm, mul_factorial_coeff_mul_eulerPoly] at hc
  rw [hc]; congr 1; refine sum_congr rfl fun k _ ↦ ?_
  rw [map_add, coeff_genocchiPoly, coeff_genocchiPoly, Algebra.smul_def, Algebra.smul_def, mul_add,
    ← mul_assoc, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), map_one, one_mul, one_mul]

private lemma range_succ_eq_insert_Icc (n : ℕ) : range (n + 1) = insert 0 (Icc 1 n) := by
  ext k; simp only [mem_range, mem_insert, mem_Icc]; omega

/-- Monomial-weighted Euler polynomial expansion of $G_n(x + y)$ over any commutative
$\mathbb{Q}$-algebra $R$, summed over $1 \le k \le n$ (valid for all $x, y \in R$;
Remark 3.5, `main.tex:659`). -/
theorem Polynomial.aeval_genocchi_add_eq_sum_pow_euler {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x y : R) : Polynomial.aeval (x + y) (Polynomial.genocchi n) = ∑ k ∈ Icc 1 n,
      (k : R) * (n.choose k : R) * y ^ (k - 1) * Polynomial.aeval x (Polynomial.euler (n - k)) := by
  have hhalf : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [Polynomial.aeval_genocchi_add_eq_sum_euler n x y, mul_sum, range_succ_eq_insert_Icc n,
    sum_insert (by simp : (0 : ℕ) ∉ Icc 1 n), Polynomial.genocchi_zero, map_zero, map_zero,
    add_zero, mul_zero, zero_mul, mul_zero, zero_add]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_comm (Polynomial.aeval y _) (Polynomial.aeval (y + 1) _),
    Polynomial.aeval_genocchi_add_one_add]
  linear_combination (k : R) * (n.choose k : R) * y ^ (k - 1) *
    Polynomial.aeval x (Polynomial.euler (n - k)) * hhalf

/-- Monomial-weighted Euler polynomial expansion of $G_n(x + y)$ over any characteristic-zero
field $K$ for $y \ne 0$, summed over $0 \le k \le n$ with integer exponent $(k : \mathbb{Z}) - 1$
(Remark 3.5, `main.tex:659`):
$G_n(x + y) = \sum_{k=0}^n k \binom{n}{k} y^{k-1} E_{n-k}(x)$. -/
theorem Polynomial.aeval_genocchi_add_eq_sum_zpow_euler {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (x : K) {y : K} (hy : y ≠ 0) :
    Polynomial.aeval (x + y) (Polynomial.genocchi n) = ∑ k ∈ range (n + 1),
      (k : K) * (n.choose k : K) * y ^ ((k : ℤ) - 1) *
        Polynomial.aeval x (Polynomial.euler (n - k)) := by
  rw [Polynomial.aeval_genocchi_add_eq_sum_pow_euler n x y, range_succ_eq_insert_Icc n,
    sum_insert (by simp : (0 : ℕ) ∉ Icc 1 n), Nat.cast_zero, zero_mul, zero_mul, zero_mul,
    zero_add]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hzpow : y ^ (k - 1) = y ^ ((k : ℤ) - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, zpow_sub_one₀ hy, zpow_add_one₀ hy,
      zpow_natCast, mul_inv_cancel_right₀ hy]
  rw [hzpow]

end DifferentialRecurrenceAndConvolutions

end Papers.arxiv_1104_1501
