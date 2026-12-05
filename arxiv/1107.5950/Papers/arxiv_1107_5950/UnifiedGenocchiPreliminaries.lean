module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Açikgöz, Hassan Jolany,
   and Jong Jin Seo, "A Unified Generating Function of the q-Genocchi Polynomials with their
   Interpolation Functions", arXiv:1107.5950 (v1), https://arxiv.org/abs/1107.5950. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Classical Genocchi Generating Series, Ozden's Unified Kernel, and $q$-Genocchi Series

This module formalizes the introductory definitions, generating-function identities, classical
specializations, and $q$-series preliminaries from Section 1 of Araci, Açikgöz, Jolany, and Seo
(`arXiv:1107.5950v1`):
* the formal exponential generating-series bridge $G(x, X) = X\,\mathcal{E}(x, X)$ between
  classical Genocchi and Euler polynomials, the resulting polynomial identity
  $G_n(X) = n E_{n-1}(X)$, and the convergent complex and real analytic Genocchi generating series
  $\sum_{n=0}^\infty G_n(x) \frac{z^n}{n!} = \frac{2 z e^{x z}}{e^z + 1}$ on the open disk
  $\|z\| < \pi$;
* Ozden's unified generating kernel `Papers.«arxiv-1107.5950».ozdenGenKernel` and
  Taylor-coefficient polynomials `Papers.«arxiv-1107.5950».ozdenUnifiedPoly`, including their
  removable-singularity Bernoulli reduction when $\beta^b = a^b \ne 0$ and $k \ge 1$,
  specializations to classical Euler, Genocchi, and Bernoulli polynomials, convergent Taylor
  expansions on zero-free open disks around $0$, and a counterexample to the shifted-disk
  convergence radius $\lvert t + b \ln(\beta / a) \rvert < 2\pi$ printed in the source paper;
* the classical limit $\lim_{q \to 1} [x]_q = x$ for `Real.qBracket`, together with Kim's
  $q$-Genocchi and $(h, q)$-Genocchi infinite series `Papers.«arxiv-1107.5950».kimQGenocchiSeries`
  and `Papers.«arxiv-1107.5950».hqGenocchiSeries`, their absolute convergence for $0 < q < 1$
  (with $h > 1$), and their evaluation at $x = 0$ in terms of `qGenocchiNumber` and
  `hqGenocchiNumber`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-1107.5950»`:

- `genocchiPoly_eq_X_mul_eulerPoly`, `genocchi_succ_eq_mul_euler`,
  `genocchi_eq_mul_euler_sub_one`, `aeval_genocchi_eq_mul_euler`: formal EGF and polynomial
  bridges between classical Genocchi and Euler polynomials
- `genocchiGenKernel`, `hasSum_aeval_genocchi_mul_pow_div_factorial`,
  `tsum_aeval_genocchi_mul_pow_div_factorial`, `hasSum_real_aeval_genocchi_mul_pow_div_factorial`,
  `iteratedDeriv_genocchiGenKernel_zero`: analytic Genocchi generating kernel, complex and real
  Taylor expansions on $\|z\| < \pi$, and derivatives at $0$
- `ozdenGenKernel`, `ozdenUnifiedPoly`, `ozdenGenKernel_eq_of_cpow_eq`, `ozdenUnifiedPoly_euler`,
  `ozdenUnifiedPoly_genocchi`, `ozdenUnifiedPoly_one_neg_one_one`, `ozdenUnifiedPoly_bernoulli`,
  `hasSum_ozdenUnifiedPoly_of_cpow_ne`, `hasSum_ozdenUnifiedPoly_of_cpow_eq`,
  `not_summable_ozdenUnifiedPoly_at_two_exp_one`: Ozden's unified generating kernel, classical
  specializations, repaired disk convergence, and shifted-disk counterexample
- `tendsto_qBracket_nhds_one`, `tendsto_qBracket_nhdsWithin_one`: classical $q \to 1$ limit of the
  real $q$-bracket
- `kimQGenocchiSeries`, `hqGenocchiSeries`, `hqGenocchiSeries_two`,
  `summable_norm_hqGenocchiSeries_term`, `summable_norm_kimQGenocchiSeries_term`,
  `hqGenocchiSeries_zero_eq_hqGenocchiNumber`, `kimQGenocchiSeries_zero_eq_qGenocchiNumber`:
  $q$-Genocchi and $(h, q)$-Genocchi series, absolute convergence, and umbral-number bridge at
  $x = 0$

## Source correspondence

- `unification_of_q-extension_Genocchi_polynomials.tex`, Section 1:
  - Eq. (1.1): `ozdenGenKernel`, `ozdenUnifiedPoly`, `ozdenGenKernel_eq_of_cpow_eq`,
    `ozdenUnifiedPoly_euler`, `ozdenUnifiedPoly_genocchi`, `ozdenUnifiedPoly_one_neg_one_one`,
    `ozdenUnifiedPoly_bernoulli`, `hasSum_ozdenUnifiedPoly_of_cpow_ne`,
    `hasSum_ozdenUnifiedPoly_of_cpow_eq`, `not_summable_ozdenUnifiedPoly_at_two_exp_one`
  - Eq. (1.3): `genocchiGenKernel`, `hasSum_aeval_genocchi_mul_pow_div_factorial`,
    `tsum_aeval_genocchi_mul_pow_div_factorial`,
    `hasSum_real_aeval_genocchi_mul_pow_div_factorial`,
    `tsum_real_aeval_genocchi_mul_pow_div_factorial`
  - Eq. (1.4): `genocchiPoly_eq_X_mul_eulerPoly`, `genocchi_succ_eq_mul_euler`,
    `genocchi_eq_mul_euler_sub_one`, `aeval_genocchi_succ_eq_mul_euler`,
    `aeval_genocchi_eq_mul_euler`, `eval_genocchi_eq_mul_euler`
  - Section 1 $q$-number limit and $q$-Genocchi / $(h, q)$-Genocchi series:
    `tendsto_qBracket_nhds_one`, `tendsto_qBracket_nhdsWithin_one`, `kimQGenocchiSeries`,
    `hqGenocchiSeries`, `hqGenocchiSeries_two`, `summable_norm_hqGenocchiSeries_term`,
    `summable_hqGenocchiSeries_term`, `summable_norm_kimQGenocchiSeries_term`,
    `summable_kimQGenocchiSeries_term`, `hqGenocchiSeries_zero_eq_hqGenocchiNumber`,
    `kimQGenocchiSeries_zero_eq_qGenocchiNumber`

## Formalization Notes

- In Eq. (1.1), the source prints the shifted disk $\lvert t + b \ln(\beta / a) \rvert < 2\pi$ as
  the convergence condition for the Maclaurin series centered at $t = 0$. The actual convergence
  disk around $0$ is bounded by the modulus of the nearest nonzero pole of $\beta^b e^t - a^b$; in
  particular, at $\beta = e$, $a = b = k = 1$, $x = 0$, and $t = 2$, we have
  $\lvert 2 + \ln e \rvert = 3 < 2\pi$ while the pole at $t = -1$ causes the Maclaurin series at
  $t = 2$ to diverge (`not_summable_ozdenUnifiedPoly_at_two_exp_one`).
- In the same generating function, specializing to the Euler polynomials uses $k = 0$ even though
  the surrounding text writes $k \in \mathbb{N} = \{1, 2, 3, \dots\}$; specializing to the Genocchi
  polynomials $G_n(x)$ requires $(\beta, k, a, b) = (1/2, 1, -1/2, 1)$
  (`ozdenUnifiedPoly_genocchi`), whereas $(\beta, k, a, b) = (1, 1, -1, 1)$ yields
  $\frac{1}{2} G_n(x)$ (`ozdenUnifiedPoly_one_neg_one_one`).
- For the $(h, q)$-Genocchi series $\sum_{l=0}^\infty (-1)^l q^{(h - 1) l} [x + l]_q^n$, absolute
  convergence for $0 < q < 1$ requires $h > 1$, and at $x = 0$ the parameter $h \in \mathbb{Z}$
  corresponds to `hqGenocchiNumber q (h - 1) (n + 1)` under the index convention where
  `qGenocchiNumber q = hqGenocchiNumber q 1` corresponds to $h = 2$.
-/

@[expose] public section

namespace Papers.arxiv_1107_5950

section ClassicalGenocchiEulerBridge

open scoped Polynomial

/-- Formal exponential generating series bridge between classical Genocchi and Euler polynomials
over any commutative $\mathbb{Q}$-algebra $R$: $G(x, X) = X\,\mathcal{E}(x, X)$. -/
theorem genocchiPoly_eq_X_mul_eulerPoly {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.genocchiPoly x = PowerSeries.X * PowerSeries.eulerPoly x := by
  have hu : IsUnit (PowerSeries.exp R + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one,
      one_add_one_eq_two]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ R)
  apply hu.mul_left_cancel
  calc
    (PowerSeries.exp R + 1) * PowerSeries.genocchiPoly x
        = (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp R) :=
          PowerSeries.exp_add_one_mul_genocchiPoly x
    _ = PowerSeries.X * ((2 : PowerSeries R) * PowerSeries.rescale x (PowerSeries.exp R)) := by
          rw [two_smul, two_mul]; ring
    _ = PowerSeries.X * ((PowerSeries.exp R + 1) * PowerSeries.eulerPoly x) := by
          rw [PowerSeries.exp_add_one_mul_eulerPoly x]
    _ = (PowerSeries.exp R + 1) * (PowerSeries.X * PowerSeries.eulerPoly x) := by ring

/-- Successor identity relating classical Genocchi and Euler polynomials in $\mathbb{Q}[X]$:
$G_{n+1}(X) = (n + 1) E_n(X)$. -/
theorem genocchi_succ_eq_mul_euler (n : ℕ) :
    Polynomial.genocchi (n + 1) = ((n + 1 : ℕ) : ℚ[X]) * Polynomial.euler n := by
  apply Polynomial.funext
  intro x
  have hc := congr_arg (PowerSeries.coeff (n + 1))
    (genocchiPoly_eq_X_mul_eulerPoly (R := ℚ) x)
  rw [PowerSeries.coeff_genocchiPoly, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_eulerPoly,
    Polynomial.coe_aeval_eq_eval, smul_eq_mul, smul_eq_mul] at hc
  have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) :=
    mod_cast Nat.factorial_succ n
  have hn_inv : (n.factorial : ℚ) * (n.factorial : ℚ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hsucc_inv : ((n + 1).factorial : ℚ) * ((n + 1).factorial : ℚ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))
  rw [Polynomial.eval_mul, Polynomial.eval_natCast]
  linear_combination
    ((n + 1).factorial : ℚ) * hc -
      (Polynomial.genocchi (n + 1)).eval x * hsucc_inv +
      (n.factorial : ℚ)⁻¹ * (Polynomial.euler n).eval x * hfac +
      ((n + 1 : ℕ) : ℚ) * (Polynomial.euler n).eval x * hn_inv

/-- Polynomial identity relating classical Genocchi and Euler polynomials in $\mathbb{Q}[X]$ for
every $n \in \mathbb{N}$: $G_n(X) = n E_{n-1}(X)$ (with both sides vanishing at $n = 0$). -/
theorem genocchi_eq_mul_euler_sub_one (n : ℕ) :
    Polynomial.genocchi n = (n : ℚ[X]) * Polynomial.euler (n - 1) := by
  cases n with
  | zero => simp
  | succ m => simpa only [Nat.add_sub_cancel] using genocchi_succ_eq_mul_euler m

/-- Evaluation of $G_{n+1}(X) = (n + 1) E_n(X)$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem aeval_genocchi_succ_eq_mul_euler {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.genocchi (n + 1)) =
      ((n + 1 : ℕ) : R) * Polynomial.aeval x (Polynomial.euler n) := by
  simpa [map_mul, map_natCast] using congr_arg (Polynomial.aeval x) (genocchi_succ_eq_mul_euler n)

/-- Evaluation of $G_n(X) = n E_{n-1}(X)$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem aeval_genocchi_eq_mul_euler {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.genocchi n) =
      (n : R) * Polynomial.aeval x (Polynomial.euler (n - 1)) := by
  simpa [map_mul, map_natCast] using
    congr_arg (Polynomial.aeval x) (genocchi_eq_mul_euler_sub_one n)

/-- Rational evaluation of $G_n(X) = n E_{n-1}(X)$ at $x \in \mathbb{Q}$. -/
theorem eval_genocchi_eq_mul_euler (n : ℕ) (x : ℚ) :
    (Polynomial.genocchi n).eval x = (n : ℚ) * (Polynomial.euler (n - 1)).eval x := by
  simpa using aeval_genocchi_eq_mul_euler (R := ℚ) n x

open Complex Topology
open scoped NNReal ENNReal

/-- The complex exponential generating kernel of the classical Genocchi polynomials,
$K_G(x, z) = \frac{2 z e^{x z}}{e^z + 1}$. -/
noncomputable def genocchiGenKernel (x z : ℂ) : ℂ :=
  2 * z * Complex.exp (x * z) / (Complex.exp z + 1)

/-- Definitional formula for `genocchiGenKernel`. -/
theorem genocchiGenKernel_def (x z : ℂ) :
    genocchiGenKernel x z = 2 * z * Complex.exp (x * z) / (Complex.exp z + 1) := rfl

/-- At $z = 0$, the Genocchi generating kernel vanishes: $K_G(x, 0) = 0$. -/
@[simp, grind =]
theorem genocchiGenKernel_zero (x : ℂ) : genocchiGenKernel x 0 = 0 := by
  simp [genocchiGenKernel_def]

/-- Factorization of `genocchiGenKernel` in terms of `eulerGenKernel`:
$K_G(x, z) = z K_E(x, z)$. -/
theorem genocchiGenKernel_eq_mul_eulerGenKernel (x z : ℂ) :
    genocchiGenKernel x z = z * eulerGenKernel x z := by
  rw [genocchiGenKernel_def, eulerGenKernel_def]; ring

/-- Convergent exponential generating series of the classical Genocchi polynomials on the open disk
$\|z\| < \pi$: for every $x \in \mathbb{C}$ and $\|z\| < \pi$,
$\sum_{n=0}^\infty G_n(x) \frac{z^n}{n!} = \frac{2 z e^{x z}}{e^z + 1}$. -/
theorem hasSum_aeval_genocchi_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (Polynomial.genocchi n) * z ^ n / (n.factorial : ℂ))
      (2 * z * Complex.exp (x * z) / (Complex.exp z + 1)) := by
  have hE : HasSum
      (fun n : ℕ ↦ z * (Polynomial.aeval x (Polynomial.euler n) * z ^ n / (n.factorial : ℂ)))
      (2 * z * Complex.exp (x * z) / (Complex.exp z + 1)) := by
    rw [← genocchiGenKernel_def, genocchiGenKernel_eq_mul_eulerGenKernel]
    exact (hasSum_aeval_euler_mul_pow_div_factorial x hz).mul_left z
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Polynomial.genocchi_zero, map_zero, zero_mul, zero_div, sub_zero]
  refine hE.congr_fun fun n ↦ ?_
  rw [aeval_genocchi_succ_eq_mul_euler, Nat.factorial_succ, Nat.cast_mul, pow_succ']
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hfn]

/-- `tsum` evaluation of the classical Genocchi polynomial exponential generating series on
$\|z\| < \pi$: $\sum_{n=0}^\infty G_n(x) \frac{z^n}{n!} = \frac{2 z e^{x z}}{e^z + 1}$. -/
theorem tsum_aeval_genocchi_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    (∑' n : ℕ, Polynomial.aeval x (Polynomial.genocchi n) * z ^ n / (n.factorial : ℂ)) =
      2 * z * Complex.exp (x * z) / (Complex.exp z + 1) :=
  (hasSum_aeval_genocchi_mul_pow_div_factorial x hz).tsum_eq

private lemma ofReal_aeval_genocchi (n : ℕ) (x : ℝ) :
    ((Polynomial.aeval x (Polynomial.genocchi n) : ℝ) : ℂ) =
      Polynomial.aeval (x : ℂ) (Polynomial.genocchi n) := by
  simpa using Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℚ) (ψ := Complex.ofRealHom)
    (Subsingleton.elim _ _) (Polynomial.genocchi n) x

/-- Convergent real exponential generating series of the classical Genocchi polynomials on
$\lvert t \rvert < \pi$: for every $x \in \mathbb{R}$ and $\lvert t \rvert < \pi$,
$\sum_{n=0}^\infty G_n(x) \frac{t^n}{n!} = \frac{2 t e^{x t}}{e^t + 1}$. -/
theorem hasSum_real_aeval_genocchi_mul_pow_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (Polynomial.genocchi n) * t ^ n / (n.factorial : ℝ))
      (2 * t * Real.exp (x * t) / (Real.exp t + 1)) := by
  have hC := hasSum_aeval_genocchi_mul_pow_div_factorial (x : ℂ) (z := (t : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht)
  have hval : Complex.reCLM (2 * (t : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ)) /
      (Complex.exp (t : ℂ) + 1)) = 2 * t * Real.exp (x * t) / (Real.exp t + 1) := by
    have hc : 2 * (t : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ)) / (Complex.exp (t : ℂ) + 1) =
        (((2 * t * Real.exp (x * t) / (Real.exp t + 1) : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      push_cast; rfl
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  rw [← hval]
  refine (Complex.reCLM.hasSum hC).congr_fun fun n ↦ ?_
  have hc : Polynomial.aeval (x : ℂ) (Polynomial.genocchi n) * (t : ℂ) ^ n / (n.factorial : ℂ) =
      (((Polynomial.aeval x (Polynomial.genocchi n) * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
    rw [← ofReal_aeval_genocchi]; push_cast; rfl
  rw [hc, Complex.reCLM_apply, Complex.ofReal_re]

/-- `tsum` evaluation of the real classical Genocchi polynomial exponential generating series on
$\lvert t \rvert < \pi$:
$\sum_{n=0}^\infty G_n(x) \frac{t^n}{n!} = \frac{2 t e^{x t}}{e^t + 1}$. -/
theorem tsum_real_aeval_genocchi_mul_pow_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    (∑' n : ℕ, Polynomial.aeval x (Polynomial.genocchi n) * t ^ n / (n.factorial : ℝ)) =
      2 * t * Real.exp (x * t) / (Real.exp t + 1) :=
  (hasSum_real_aeval_genocchi_mul_pow_div_factorial x ht).tsum_eq

/-- At $z = 0$, the $n$-th complex derivative of $z \mapsto K_G(x, z)$ equals the $n$-th classical
Genocchi polynomial evaluated at $x \in \mathbb{C}$. -/
theorem iteratedDeriv_genocchiGenKernel_zero (x : ℂ) (n : ℕ) :
    iteratedDeriv n (genocchiGenKernel x) 0 = Polynomial.aeval x (Polynomial.genocchi n) := by
  have hfun : genocchiGenKernel x = (fun z : ℂ ↦ z) * eulerGenKernel x := by
    ext z; exact genocchiGenKernel_eq_mul_eulerGenKernel x z
  rw [hfun]
  have hcd1 : ContDiffAt ℂ (n : WithTop ℕ∞) (fun z : ℂ ↦ z) 0 := contDiff_id.contDiffAt
  have hcd2 : ContDiffAt ℂ (n : WithTop ℕ∞) (eulerGenKernel x) 0 :=
    (analyticOnNhd_eulerGenKernel x 0 (by simp [Real.pi_pos])).contDiffAt.of_le le_top
  rw [iteratedDeriv_mul (x := (0 : ℂ)) hcd1 hcd2]
  have hid : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ z) 0 = if k = 1 then 1 else 0 := fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      rw [iteratedDeriv_succ', deriv_id'']
      cases m with
      | zero => simp
      | succ r =>
        rw [iteratedDeriv_succ', deriv_const']
        simp
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp only [hid 1, ↓reduceIte, mul_one, Nat.add_sub_cancel, Nat.choose_one_right,
        iteratedDeriv_eulerGenKernel_zero, aeval_genocchi_succ_eq_mul_euler]
    · intro i _ hi
      simp [hid i, hi]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

end ClassicalGenocchiEulerBridge

section OzdenUnifiedGenerating

open Complex Topology
open scoped NNReal ENNReal

/-- Ozden's unified generating kernel
$K_{\mathrm{Oz}}(\beta, x; k, a, b; t) = \frac{2^{1-k} t^k e^{x t}}{\beta^b e^t - a^b}$, with the
removable singularity at $t = 0$ filled by $(\beta^b)^{-1}$ when $\beta^b = a^b$ and $k = 1$. -/
noncomputable def ozdenGenKernel (β x : ℂ) (k : ℕ) (a b : ℝ) (t : ℂ) : ℂ :=
  if t = 0 ∧ β ^ (b : ℂ) = (a : ℂ) ^ (b : ℂ) ∧ k = 1 then (β ^ (b : ℂ))⁻¹
  else
    (2 : ℂ) ^ (1 - (k : ℤ)) * t ^ k * Complex.exp (x * t) /
      (β ^ (b : ℂ) * Complex.exp t - (a : ℂ) ^ (b : ℂ))

/-- Definitional formula for `ozdenGenKernel`. -/
theorem ozdenGenKernel_def (β x : ℂ) (k : ℕ) (a b : ℝ) (t : ℂ) :
    ozdenGenKernel β x k a b t =
      if t = 0 ∧ β ^ (b : ℂ) = (a : ℂ) ^ (b : ℂ) ∧ k = 1 then (β ^ (b : ℂ))⁻¹
      else
        (2 : ℂ) ^ (1 - (k : ℤ)) * t ^ k * Complex.exp (x * t) /
          (β ^ (b : ℂ) * Complex.exp t - (a : ℂ) ^ (b : ℂ)) := rfl

/-- Ozden's unified polynomials $y_{n, \beta}(x; k, a, b)$, defined as the $n$-th complex
derivative of `ozdenGenKernel` at $t = 0$. -/
noncomputable def ozdenUnifiedPoly (n : ℕ) (β x : ℂ) (k : ℕ) (a b : ℝ) : ℂ :=
  iteratedDeriv n (ozdenGenKernel β x k a b) 0

/-- Definitional formula for `ozdenUnifiedPoly`. -/
theorem ozdenUnifiedPoly_def (n : ℕ) (β x : ℂ) (k : ℕ) (a b : ℝ) :
    ozdenUnifiedPoly n β x k a b = iteratedDeriv n (ozdenGenKernel β x k a b) 0 := rfl

/-- When $\beta^b \ne a^b$, `ozdenGenKernel` takes its rational exponential form for every
$t \in \mathbb{C}$. -/
theorem ozdenGenKernel_of_cpow_ne {β : ℂ} {a b : ℝ} (hneq : β ^ (b : ℂ) ≠ (a : ℂ) ^ (b : ℂ))
    (x : ℂ) (k : ℕ) (t : ℂ) :
    ozdenGenKernel β x k a b t =
      (2 : ℂ) ^ (1 - (k : ℤ)) * t ^ k * Complex.exp (x * t) /
        (β ^ (b : ℂ) * Complex.exp t - (a : ℂ) ^ (b : ℂ)) := by
  rw [ozdenGenKernel_def, ite_eq_right]
  rintro ⟨_, heq, _⟩
  exact hneq heq

/-- When $\beta^b = a^b \ne 0$ and $1 \le k$, Ozden's generating kernel factors globally across
$\mathbb{C}$ in terms of `Bernoulli.bernoulliGenKernel`:
$K_{\mathrm{Oz}}(\beta, x; k, a, b; t) = 2^{1-k} (\beta^b)^{-1} t^{k-1} g(x, t)$. -/
theorem ozdenGenKernel_eq_of_cpow_eq {β : ℂ} {a b : ℝ} (heq : β ^ (b : ℂ) = (a : ℂ) ^ (b : ℂ))
    (hβ : β ^ (b : ℂ) ≠ 0) {k : ℕ} (hk : 1 ≤ k) (x t : ℂ) :
    ozdenGenKernel β x k a b t =
      (2 : ℂ) ^ (1 - (k : ℤ)) * (β ^ (b : ℂ))⁻¹ * t ^ (k - 1) *
        Bernoulli.bernoulliGenKernel x t := by
  by_cases ht : t = 0
  · subst ht
    rw [ozdenGenKernel_def, Bernoulli.bernoulliGenKernel_zero, mul_one]
    by_cases hk1 : k = 1
    · subst hk1
      simp [heq]
    · have hk2 : k - 1 ≠ 0 := by omega
      have hk0 : k ≠ 0 := by omega
      simp [hk1, zero_pow hk0, zero_pow hk2]
  · rw [ozdenGenKernel_def, ite_eq_right (by tauto), Bernoulli.bernoulliGenKernel_of_ne_zero x ht,
      ← heq]
    have hpow : t ^ (k - 1) * t = t ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hden : β ^ (b : ℂ) * Complex.exp t - β ^ (b : ℂ) = β ^ (b : ℂ) * (Complex.exp t - 1) := by
      ring
    rw [hden]
    by_cases he : Complex.exp t - 1 = 0
    · simp [he]
    · field_simp [hβ, he]
      rw [← hpow]; ring

/-- Specialization of `ozdenGenKernel` to the classical Euler generating kernel at
$(\beta, k, a, b) = (1, 0, -1, 1)$. -/
theorem ozdenGenKernel_euler (x t : ℂ) :
    ozdenGenKernel 1 x 0 (-1) 1 t = eulerGenKernel x t := by
  rw [ozdenGenKernel_def, ite_eq_right (by simp), eulerGenKernel_def]
  simp only [Complex.ofReal_one, Complex.cpow_one, Nat.cast_zero, sub_zero, zpow_one, pow_zero,
    mul_one, one_mul, Complex.ofReal_neg, sub_neg_eq_add]

/-- Specialization of `ozdenUnifiedPoly` to the classical Euler polynomials at
$(\beta, k, a, b) = (1, 0, -1, 1)$: $y_{n, 1}(x; 0, -1, 1) = E_n(x)$. -/
theorem ozdenUnifiedPoly_euler (n : ℕ) (x : ℂ) :
    ozdenUnifiedPoly n 1 x 0 (-1) 1 = Polynomial.aeval x (Polynomial.euler n) := by
  rw [ozdenUnifiedPoly_def]
  have hfun : ozdenGenKernel 1 x 0 (-1) 1 = eulerGenKernel x := funext (ozdenGenKernel_euler x)
  rw [hfun, iteratedDeriv_eulerGenKernel_zero]

/-- Specialization of `ozdenGenKernel` to the classical Genocchi generating kernel at
$(\beta, k, a, b) = (1/2, 1, -1/2, 1)$. -/
theorem ozdenGenKernel_genocchi (x t : ℂ) :
    ozdenGenKernel (1 / 2) x 1 (-(1 / 2)) 1 t = genocchiGenKernel x t := by
  have hneq : (1 / 2 : ℂ) ^ ((1 : ℝ) : ℂ) ≠ ((-(1 / 2) : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_one, Complex.cpow_one, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    norm_num
  rw [ozdenGenKernel_of_cpow_ne hneq, genocchiGenKernel_def]
  simp only [Complex.ofReal_one, Complex.cpow_one, Nat.cast_one, sub_self, zpow_zero, one_mul,
    pow_one, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hden : (1 / 2 : ℂ) * Complex.exp t - -(1 / 2 : ℂ) = (1 / 2 : ℂ) * (Complex.exp t + 1) := by
    ring
  rw [hden, div_mul_eq_div_div_swap]
  ring

/-- Specialization of `ozdenUnifiedPoly` to the classical Genocchi polynomials at
$(\beta, k, a, b) = (1/2, 1, -1/2, 1)$: $y_{n, 1/2}(x; 1, -1/2, 1) = G_n(x)$. -/
theorem ozdenUnifiedPoly_genocchi (n : ℕ) (x : ℂ) :
    ozdenUnifiedPoly n (1 / 2) x 1 (-(1 / 2)) 1 = Polynomial.aeval x (Polynomial.genocchi n) := by
  rw [ozdenUnifiedPoly_def]
  have hfun : ozdenGenKernel (1 / 2) x 1 (-(1 / 2)) 1 = genocchiGenKernel x :=
    funext (ozdenGenKernel_genocchi x)
  rw [hfun, iteratedDeriv_genocchiGenKernel_zero]

/-- At $(\beta, k, a, b) = (1, 1, -1, 1)$, `ozdenGenKernel` equals half of the classical
Genocchi generating kernel: $K_{\mathrm{Oz}}(1, x; 1, -1, 1; t) = \frac{1}{2} K_G(x, t)$. -/
theorem ozdenGenKernel_one_neg_one_one (x t : ℂ) :
    ozdenGenKernel 1 x 1 (-1) 1 t = (1 / 2 : ℂ) * genocchiGenKernel x t := by
  have hneq : (1 : ℂ) ^ ((1 : ℝ) : ℂ) ≠ ((-1 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_one, Complex.cpow_one, Complex.ofReal_neg]
    norm_num
  rw [ozdenGenKernel_of_cpow_ne hneq, genocchiGenKernel_def]
  simp only [Complex.ofReal_one, Complex.cpow_one, Nat.cast_one, sub_self, zpow_zero, one_mul,
    pow_one, Complex.ofReal_neg, sub_neg_eq_add]
  ring

/-- At $(\beta, k, a, b) = (1, 1, -1, 1)$, `ozdenUnifiedPoly` equals half of the classical
Genocchi polynomial: $y_{n, 1}(x; 1, -1, 1) = \frac{1}{2} G_n(x)$. -/
theorem ozdenUnifiedPoly_one_neg_one_one (n : ℕ) (x : ℂ) :
    ozdenUnifiedPoly n 1 x 1 (-1) 1 = (1 / 2 : ℂ) * Polynomial.aeval x (Polynomial.genocchi n) := by
  rw [ozdenUnifiedPoly_def]
  have hfun : ozdenGenKernel 1 x 1 (-1) 1 = fun t ↦ (1 / 2 : ℂ) * genocchiGenKernel x t :=
    funext (ozdenGenKernel_one_neg_one_one x)
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_genocchiGenKernel_zero]

/-- Specialization of `ozdenGenKernel` to the classical Bernoulli generating kernel at
$(\beta, k, a, b) = (1, 1, 1, 1)$. -/
theorem ozdenGenKernel_bernoulli (x t : ℂ) :
    ozdenGenKernel 1 x 1 1 1 t = Bernoulli.bernoulliGenKernel x t := by
  have heq : (1 : ℂ) ^ ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ) := by simp
  have h1 : (1 : ℂ) ^ ((1 : ℝ) : ℂ) ≠ 0 := by simp
  rw [ozdenGenKernel_eq_of_cpow_eq heq h1 le_rfl x t]
  simp

/-- Specialization of `ozdenUnifiedPoly` to the classical Bernoulli polynomials at
$(\beta, k, a, b) = (1, 1, 1, 1)$: $y_{n, 1}(x; 1, 1, 1) = B_n(x)$. -/
theorem ozdenUnifiedPoly_bernoulli (n : ℕ) (x : ℂ) :
    ozdenUnifiedPoly n 1 x 1 1 1 = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [ozdenUnifiedPoly_def]
  have hfun : ozdenGenKernel 1 x 1 1 1 = Bernoulli.bernoulliGenKernel x :=
    funext (ozdenGenKernel_bernoulli x)
  rw [hfun, Bernoulli.iteratedDeriv_bernoulliGenKernel_zero]

private lemma hasSum_iteratedDeriv_of_differentiableOn_ball {f : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ f {z : ℂ | ‖z‖ < R}) {t : ℂ} (ht : ‖t‖ < R) :
    HasSum (fun n : ℕ ↦ iteratedDeriv n f 0 * t ^ n / (n.factorial : ℂ)) (f t) := by
  let R' : ℝ := (‖t‖ + R) / 2
  have hR'0 : 0 < R' := by dsimp only [R']; linarith [norm_nonneg t]
  have hR'R : R' < R := by dsimp only [R']; linarith
  have htR' : ‖t‖ < R' := by dsimp only [R']; linarith
  have hd_cb : DifferentiableOn ℂ f (Metric.closedBall 0 R') :=
    hd.mono fun w hw ↦ lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
      hR'R
  let R'nn : ℝ≥0 := ⟨R', hR'0.le⟩
  have hR'nn : (0 : ℝ≥0) < R'nn := by exact_mod_cast hR'0
  have hps := hd_cb.hasFPowerSeriesOnBall hR'nn
  have hmem : t ∈ Metric.eball (0 : ℂ) R'nn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast htR'
  have hsum := hps.hasSum hmem
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hfac := hps.factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    nsmul_eq_mul] at hfac
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hone : cauchyPowerSeries f 0 (R'nn : ℝ) n (fun _ ↦ (1 : ℂ)) =
      iteratedDeriv n f 0 / (n.factorial : ℂ) := by
    rwa [eq_div_iff hfn, mul_comm]
  have hw : cauchyPowerSeries f 0 (R'nn : ℝ) n (fun _ ↦ t) =
      t ^ n * cauchyPowerSeries f 0 (R'nn : ℝ) n (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin n ↦ t) = fun _ : Fin n ↦ t • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(cauchyPowerSeries f 0 (R'nn : ℝ) n).map_smul_univ]; simp
  rw [hw, hone]; ring

/-- When $\beta^b \ne a^b$ and $\beta^b e^z - a^b$ has no zeros on $\|z\| < R$, Ozden's generating
kernel is complex differentiable on $\{z \in \mathbb{C} : \|z\| < R\}$. -/
theorem differentiableOn_ozdenGenKernel_of_cpow_ne {β : ℂ} {a b : ℝ}
    (hneq : β ^ (b : ℂ) ≠ (a : ℂ) ^ (b : ℂ)) (x : ℂ) (k : ℕ) {R : ℝ}
    (hden : ∀ z : ℂ, ‖z‖ < R → β ^ (b : ℂ) * Complex.exp z - (a : ℂ) ^ (b : ℂ) ≠ 0) :
    DifferentiableOn ℂ (ozdenGenKernel β x k a b) {z : ℂ | ‖z‖ < R} := by
  have hfun : ozdenGenKernel β x k a b = fun z : ℂ ↦
      (2 : ℂ) ^ (1 - (k : ℤ)) * z ^ k * Complex.exp (x * z) /
        (β ^ (b : ℂ) * Complex.exp z - (a : ℂ) ^ (b : ℂ)) :=
    funext (ozdenGenKernel_of_cpow_ne hneq x k)
  rw [hfun]
  intro z hz
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ ↦ (2 : ℂ) ^ (1 - (k : ℤ)) * w ^ k * Complex.exp (x * w)) z :=
    (((differentiableAt_id.pow k).const_mul _).mul ((differentiableAt_id.const_mul x).cexp))
  have hden_diff : DifferentiableAt ℂ
      (fun w : ℂ ↦ β ^ (b : ℂ) * Complex.exp w - (a : ℂ) ^ (b : ℂ)) z :=
    (Complex.differentiableAt_exp.const_mul _).sub_const _
  exact (hnum.fun_div hden_diff (hden z hz)).differentiableWithinAt

/-- When $\beta^b \ne a^b$ and $\beta^b e^z - a^b$ has no zeros on $\|z\| < R$, Ozden's generating
kernel is complex analytic on $\{z \in \mathbb{C} : \|z\| < R\}$. -/
theorem analyticOnNhd_ozdenGenKernel_of_cpow_ne {β : ℂ} {a b : ℝ}
    (hneq : β ^ (b : ℂ) ≠ (a : ℂ) ^ (b : ℂ)) (x : ℂ) (k : ℕ) {R : ℝ}
    (hden : ∀ z : ℂ, ‖z‖ < R → β ^ (b : ℂ) * Complex.exp z - (a : ℂ) ^ (b : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (ozdenGenKernel β x k a b) {z : ℂ | ‖z‖ < R} :=
  (differentiableOn_ozdenGenKernel_of_cpow_ne hneq x k hden).analyticOnNhd
    (isOpen_lt continuous_norm continuous_const)

/-- Convergent Taylor expansion of Ozden's unified generating function in the non-degenerate case
$\beta^b \ne a^b$ on any zero-free open disk $\|z\| < R$ around $0$. -/
theorem hasSum_ozdenUnifiedPoly_of_cpow_ne {β : ℂ} {a b : ℝ}
    (hneq : β ^ (b : ℂ) ≠ (a : ℂ) ^ (b : ℂ)) (x : ℂ) (k : ℕ) {R : ℝ}
    (hden : ∀ z : ℂ, ‖z‖ < R → β ^ (b : ℂ) * Complex.exp z - (a : ℂ) ^ (b : ℂ) ≠ 0)
    {t : ℂ} (ht : ‖t‖ < R) :
    HasSum (fun n : ℕ ↦ ozdenUnifiedPoly n β x k a b * t ^ n / (n.factorial : ℂ))
      (ozdenGenKernel β x k a b t) :=
  hasSum_iteratedDeriv_of_differentiableOn_ball
    (differentiableOn_ozdenGenKernel_of_cpow_ne hneq x k hden) ht

/-- `tsum` form of `hasSum_ozdenUnifiedPoly_of_cpow_ne`. -/
theorem tsum_ozdenUnifiedPoly_of_cpow_ne {β : ℂ} {a b : ℝ}
    (hneq : β ^ (b : ℂ) ≠ (a : ℂ) ^ (b : ℂ)) (x : ℂ) (k : ℕ) {R : ℝ}
    (hden : ∀ z : ℂ, ‖z‖ < R → β ^ (b : ℂ) * Complex.exp z - (a : ℂ) ^ (b : ℂ) ≠ 0)
    {t : ℂ} (ht : ‖t‖ < R) :
    (∑' n : ℕ, ozdenUnifiedPoly n β x k a b * t ^ n / (n.factorial : ℂ)) =
      ozdenGenKernel β x k a b t :=
  (hasSum_ozdenUnifiedPoly_of_cpow_ne hneq x k hden ht).tsum_eq

/-- When $\beta^b = a^b \ne 0$ and $1 \le k$, Ozden's generating kernel is complex differentiable
on $\{z \in \mathbb{C} : \|z\| < 2\pi\}$. -/
theorem differentiableOn_ozdenGenKernel_of_cpow_eq {β : ℂ} {a b : ℝ}
    (heq : β ^ (b : ℂ) = (a : ℂ) ^ (b : ℂ)) (hβ : β ^ (b : ℂ) ≠ 0) {k : ℕ} (hk : 1 ≤ k) (x : ℂ) :
    DifferentiableOn ℂ (ozdenGenKernel β x k a b) {z : ℂ | ‖z‖ < 2 * Real.pi} := by
  have hfun : ozdenGenKernel β x k a b = fun z : ℂ ↦
      (2 : ℂ) ^ (1 - (k : ℤ)) * (β ^ (b : ℂ))⁻¹ * z ^ (k - 1) *
        Bernoulli.bernoulliGenKernel x z :=
    funext (ozdenGenKernel_eq_of_cpow_eq heq hβ hk x)
  rw [hfun]
  intro z hz
  have hpoly : DifferentiableAt ℂ
      (fun w : ℂ ↦ (2 : ℂ) ^ (1 - (k : ℤ)) * (β ^ (b : ℂ))⁻¹ * w ^ (k - 1)) z :=
    (differentiableAt_id.pow (k - 1)).const_mul _
  exact (hpoly.mul (Bernoulli.differentiableAt_bernoulliGenKernel x hz)).differentiableWithinAt

/-- When $\beta^b = a^b \ne 0$ and $1 \le k$, Ozden's generating kernel is complex analytic on
$\{z \in \mathbb{C} : \|z\| < 2\pi\}$. -/
theorem analyticOnNhd_ozdenGenKernel_of_cpow_eq {β : ℂ} {a b : ℝ}
    (heq : β ^ (b : ℂ) = (a : ℂ) ^ (b : ℂ)) (hβ : β ^ (b : ℂ) ≠ 0) {k : ℕ} (hk : 1 ≤ k) (x : ℂ) :
    AnalyticOnNhd ℂ (ozdenGenKernel β x k a b) {z : ℂ | ‖z‖ < 2 * Real.pi} :=
  (differentiableOn_ozdenGenKernel_of_cpow_eq heq hβ hk x).analyticOnNhd
    (isOpen_lt continuous_norm continuous_const)

/-- Convergent Taylor expansion of Ozden's unified generating function in the removable-singularity
case $\beta^b = a^b \ne 0$, $1 \le k$, on the open disk $\|t\| < 2\pi$. -/
theorem hasSum_ozdenUnifiedPoly_of_cpow_eq {β : ℂ} {a b : ℝ}
    (heq : β ^ (b : ℂ) = (a : ℂ) ^ (b : ℂ)) (hβ : β ^ (b : ℂ) ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (x : ℂ) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ ozdenUnifiedPoly n β x k a b * t ^ n / (n.factorial : ℂ))
      (ozdenGenKernel β x k a b t) :=
  hasSum_iteratedDeriv_of_differentiableOn_ball
    (differentiableOn_ozdenGenKernel_of_cpow_eq heq hβ hk x) ht

/-- `tsum` form of `hasSum_ozdenUnifiedPoly_of_cpow_eq`. -/
theorem tsum_ozdenUnifiedPoly_of_cpow_eq {β : ℂ} {a b : ℝ}
    (heq : β ^ (b : ℂ) = (a : ℂ) ^ (b : ℂ)) (hβ : β ^ (b : ℂ) ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (x : ℂ) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    (∑' n : ℕ, ozdenUnifiedPoly n β x k a b * t ^ n / (n.factorial : ℂ)) =
      ozdenGenKernel β x k a b t :=
  (hasSum_ozdenUnifiedPoly_of_cpow_eq heq hβ hk x ht).tsum_eq

/-- Shifted-disk inequality witness in $\mathbb{C}$: for $t = 2$, $b = 1$, $\beta = e$, and
$a = 1$, we have $\|t + b \log(\beta / a)\| = 3 < 2\pi$. -/
theorem norm_two_add_log_exp_one_lt_two_pi :
    ‖(2 : ℂ) + (1 : ℂ) * Complex.log ((Real.exp 1 : ℂ) / (1 : ℂ))‖ < 2 * Real.pi := by
  have hlog : Complex.log ((Real.exp 1 : ℂ) / (1 : ℂ)) = 1 := by
    rw [div_one, ← Complex.ofReal_log (Real.exp_pos 1).le, Real.log_exp, Complex.ofReal_one]
  rw [hlog, mul_one]
  have hnorm : ‖(2 : ℂ) + 1‖ = 3 := by
    rw [show (2 : ℂ) + 1 = (3 : ℂ) by norm_num, Complex.norm_ofNat]
  rw [hnorm]
  linarith [Real.pi_gt_three]

/-- Shifted-disk inequality witness in $\mathbb{R}$: for $t = 2$, $b = 1$, $\beta = e$, and
$a = 1$, we have $\lvert t + b \ln(\beta / a) \rvert = 3 < 2\pi$. -/
theorem abs_two_add_log_exp_one_lt_two_pi :
    |(2 : ℝ) + 1 * Real.log (Real.exp 1 / 1)| < 2 * Real.pi := by
  rw [div_one, Real.log_exp]
  norm_num
  linarith [Real.pi_gt_three]

/-- Counterexample to the printed shifted-disk convergence condition
$\lvert t + b \ln(\beta / a) \rvert < 2\pi$ for Ozden's generating series: at $\beta = e$,
$x = 0$, $k = 1$, $a = 1$, $b = 1$, and $t = 2$ (where $\lvert 2 + \ln e \rvert = 3 < 2\pi$), the
Maclaurin series at $t = 2$ is not summable because the kernel has a simple pole at $t = -1$. -/
theorem not_summable_ozdenUnifiedPoly_at_two_exp_one :
    ¬ Summable (fun n : ℕ ↦
      ozdenUnifiedPoly n (Real.exp 1 : ℂ) 0 1 1 1 * (2 : ℂ) ^ n / (n.factorial : ℂ)) := by
  intro hs
  have hneq : ((Real.exp 1 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ) ≠ ((1 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_one, Complex.cpow_one]
    intro h
    have hr : Real.exp 1 = 1 := by exact_mod_cast h
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hkernel : ∀ z : ℂ, ozdenGenKernel (Real.exp 1 : ℂ) 0 1 1 1 z =
      z / (Complex.exp (z + 1) - 1) := fun z ↦ by
    rw [ozdenGenKernel_of_cpow_ne hneq 0 1 z]
    simp only [Nat.cast_one, sub_self, zpow_zero, one_mul, pow_one, zero_mul, Complex.exp_zero,
      mul_one, Complex.ofReal_one, Complex.cpow_one]
    rw [Complex.ofReal_exp, Complex.ofReal_one, ← Complex.exp_add, add_comm (1 : ℂ) z]
  have hden : ∀ z : ℂ, ‖z‖ < 1 →
      ((Real.exp 1 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ) * Complex.exp z - ((1 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ) ≠
        0 := fun z hz h0 ↦ by
    simp only [Complex.ofReal_one, Complex.cpow_one] at h0
    rw [Complex.ofReal_exp, Complex.ofReal_one, ← Complex.exp_add, sub_eq_zero] at h0
    have hnorm := congr_arg (fun w : ℂ ↦ ‖w‖) h0
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at hnorm
    have hre : (1 + z).re = 1 + z.re := by simp
    rw [hre] at hnorm
    have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    linarith [(abs_le.mp (habs.trans hz.le)).1, abs_lt.mp (habs.trans_lt hz)]
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ
    fun n ↦ ozdenUnifiedPoly n (Real.exp 1 : ℂ) 0 1 1 1 / (n.factorial : ℂ)
  have hrad : (2 : ℝ≥0∞) ≤ p.radius := by
    have hnorm := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    have hle := p.le_radius_of_tendsto (r := (2 : ℝ≥0)) (l := 0) (hnorm.congr fun n ↦ by
      dsimp only [p]
      rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow,
        Complex.norm_ofNat, NNReal.coe_ofNat, norm_div]; ring)
    exact_mod_cast hle
  have hsum_eq : ∀ z : ℂ, ‖z‖ < 1 → p.sum z = z / (Complex.exp (z + 1) - 1) := fun z hz ↦ by
    have hhs := hasSum_ozdenUnifiedPoly_of_cpow_ne hneq 0 1 hden hz
    rw [hkernel z] at hhs
    exact (hhs.congr_fun fun n ↦ by
      dsimp only [p]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_div_right_comm]).tsum_eq
  have hmem_neg_one : (-1 : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg, eNorm_one]
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hrad
  have hcont : ContinuousAt p.sum (-1 : ℂ) :=
    p.continuousOn.continuousAt (Metric.isOpen_eball.mem_nhds hmem_neg_one)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let u : ℕ → ℂ := fun n ↦ ((-1 + ε n : ℝ) : ℂ)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_le : ∀ n : ℕ, ε n ≤ 1 / 2 := fun n ↦ by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    have h : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (h.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_apply, ε]; push_cast; ring
  have hεC_tendsto : Filter.Tendsto (fun n : ℕ ↦ (ε n : ℂ)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hε_tendsto
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (-1 : ℂ)) := by
    have hR : Filter.Tendsto (fun n : ℕ ↦ -1 + ε n) Filter.atTop (𝓝 (-1 : ℝ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hε_tendsto
    simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ (ε n : ℂ) * p.sum (u n)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      hεC_tendsto.mul (hcont.tendsto.comp hu_tendsto)
  have hu_norm : ∀ n : ℕ, ‖u n‖ < 1 := fun n ↦ by
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hε_pos n, hε_le n]
  have hexp_slope : Filter.Tendsto (fun n : ℕ ↦ (Complex.exp (ε n : ℂ) - 1) / (ε n : ℂ))
      Filter.atTop (𝓝 (1 : ℂ)) := by
    have hderiv := (Complex.hasDerivAt_exp (0 : ℂ)).tendsto_slope_zero
    have hne : Filter.Tendsto (fun n : ℕ ↦ (ε n : ℂ)) Filter.atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hεC_tendsto
        (Filter.Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (hε_pos n).ne')
    have hcomp := hderiv.comp hne
    simpa only [Function.comp_def, smul_eq_mul, zero_add, Complex.exp_zero, inv_mul_eq_div]
      using hcomp
  have hlim_neg_one : Filter.Tendsto (fun n : ℕ ↦ (ε n : ℂ) * p.sum (u n))
      Filter.atTop (𝓝 (-1 : ℂ)) := by
    have hquot : Filter.Tendsto
        (fun n : ℕ ↦ u n / ((Complex.exp (ε n : ℂ) - 1) / (ε n : ℂ)))
        Filter.atTop (𝓝 (-1 : ℂ)) := by
      simpa only [Pi.div_def, div_one] using hu_tendsto.div hexp_slope one_ne_zero
    refine hquot.congr fun n ↦ ?_
    rw [hsum_eq (u n) (hu_norm n)]
    have hu1 : u n + 1 = (ε n : ℂ) := by dsimp only [u]; push_cast; ring
    rw [hu1, div_div_eq_mul_div, mul_comm, mul_div_assoc]
  exact zero_ne_one (by linear_combination -(tendsto_nhds_unique hlim0 hlim_neg_one) : (0 : ℂ) = 1)

end OzdenUnifiedGenerating

section QBracketAndQGenocchiSeries

open Topology

/-- Classical limit $\lim_{q \to 1} [x]_q = x$ for the real $q$-bracket `Real.qBracket`. -/
theorem tendsto_qBracket_nhds_one (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ Real.qBracket q x) (𝓝 1) (𝓝 x) := by
  have hd : HasDerivAt (fun q : ℝ ↦ q ^ x) x 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (p := x) (x := (1 : ℝ)) (Or.inl one_ne_zero))
  have hcont : ContinuousAt (dslope (fun q : ℝ ↦ q ^ x) 1) 1 :=
    continuousAt_dslope_same.mpr hd.differentiableAt
  have hval : dslope (fun q : ℝ ↦ q ^ x) 1 1 = x := by
    rw [dslope_same, hd.deriv]
  have hfun : (fun q : ℝ ↦ Real.qBracket q x) = dslope (fun q : ℝ ↦ q ^ x) 1 := by
    ext q
    by_cases hq : q = 1
    · subst hq; rw [Real.qBracket_one_left, hval]
    · rw [Real.qBracket_def, ite_eq_right hq, dslope_of_ne _ hq, slope_def_field, Real.one_rpow]
      have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
      field_simp [h1q, hq1]; ring
  rw [hfun]
  simpa only [hval] using hcont.tendsto

/-- Punctured-neighborhood classical limit $\lim_{q \to 1,\, q \ne 1} [x]_q = x$ for
`Real.qBracket`. -/
theorem tendsto_qBracket_nhdsWithin_one (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ Real.qBracket q x) (𝓝[≠] 1) (𝓝 x) :=
  (tendsto_qBracket_nhds_one x).mono_left nhdsWithin_le_nhds

/-- Kim's $q$-Genocchi polynomial series
$G_{n+1, q}(x) = (n + 1) [2]_q \sum_{l=0}^\infty (-1)^l q^l [x + l]_q^n$. -/
noncomputable def kimQGenocchiSeries (q x : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * Real.qBracket q 2 *
    ∑' l : ℕ, (-1 : ℝ) ^ l * q ^ l * (Real.qBracket q (x + (l : ℝ))) ^ n

/-- Definitional formula for `kimQGenocchiSeries`. -/
theorem kimQGenocchiSeries_def (q x : ℝ) (n : ℕ) :
    kimQGenocchiSeries q x n =
      ((n + 1 : ℕ) : ℝ) * Real.qBracket q 2 *
        ∑' l : ℕ, (-1 : ℝ) ^ l * q ^ l * (Real.qBracket q (x + (l : ℝ))) ^ n := rfl

/-- Generalized $(h, q)$-Genocchi polynomial series
$G_{n+1, q}^{(h)}(x) = (n + 1) [2]_q \sum_{l=0}^\infty (-1)^l q^{(h - 1) l} [x + l]_q^n$. -/
noncomputable def hqGenocchiSeries (h q x : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * Real.qBracket q 2 *
    ∑' l : ℕ, (-1 : ℝ) ^ l * q ^ ((h - 1) * (l : ℝ)) * (Real.qBracket q (x + (l : ℝ))) ^ n

/-- Definitional formula for `hqGenocchiSeries`. -/
theorem hqGenocchiSeries_def (h q x : ℝ) (n : ℕ) :
    hqGenocchiSeries h q x n =
      ((n + 1 : ℕ) : ℝ) * Real.qBracket q 2 *
        ∑' l : ℕ,
          (-1 : ℝ) ^ l * q ^ ((h - 1) * (l : ℝ)) * (Real.qBracket q (x + (l : ℝ))) ^ n := rfl

/-- Specialization of `hqGenocchiSeries` at $h = 2$ recovers
`kimQGenocchiSeries`. -/
@[simp, grind =]
theorem hqGenocchiSeries_two (q x : ℝ) (n : ℕ) :
    hqGenocchiSeries 2 q x n = kimQGenocchiSeries q x n := by
  rw [hqGenocchiSeries_def, kimQGenocchiSeries_def]
  congr 1
  refine tsum_congr fun l ↦ ?_
  rw [show ((2 : ℝ) - 1) * (l : ℝ) = (l : ℝ) by ring, Real.rpow_natCast]

private lemma abs_qBracket_add_nat_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) (l : ℕ) :
    |Real.qBracket q (x + (l : ℝ))| ≤ (1 + q ^ x) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [Real.qBracket_def, ite_eq_right hq1.ne, abs_div, abs_of_pos h1q]
  refine div_le_div_of_nonneg_right ?_ h1q.le
  have hql : q ^ (l : ℝ) ≤ 1 := by
    rw [Real.rpow_natCast]
    exact pow_le_one₀ hq0.le hq1.le
  have hqxl_pos : 0 < q ^ (x + (l : ℝ)) := Real.rpow_pos_of_pos hq0 _
  have hqxl_le : q ^ (x + (l : ℝ)) ≤ q ^ x := by
    rw [Real.rpow_add hq0]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hq0 x).le hql
  exact (abs_sub _ _).trans (by rw [abs_one, abs_of_pos hqxl_pos]; linarith)

/-- Absolute summability of the $(h, q)$-Genocchi series for $h > 1$ and $0 < q < 1$. -/
theorem summable_norm_hqGenocchiSeries_term {h q : ℝ} (hh : 1 < h) (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℝ) (n : ℕ) :
    Summable (fun l : ℕ ↦
      ‖(-1 : ℝ) ^ l * q ^ ((h - 1) * (l : ℝ)) * (Real.qBracket q (x + (l : ℝ))) ^ n‖) := by
  let M : ℝ := (1 + q ^ x) / (1 - q)
  have hM : 0 ≤ M := div_nonneg (by positivity) (sub_pos.mpr hq1).le
  have hr0 : 0 ≤ q ^ (h - 1) := (Real.rpow_pos_of_pos hq0 (h - 1)).le
  have hr1 : q ^ (h - 1) < 1 := Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr hh)
  have hgeom : Summable (fun l : ℕ ↦ M ^ n * (q ^ (h - 1)) ^ l) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (M ^ n)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.rpow_pos_of_pos hq0 _), abs_pow, Real.rpow_mul hq0.le, Real.rpow_natCast]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_qBracket_add_nat_le hq0 hq1 x l) n) (by positivity)

/-- Summability of the $(h, q)$-Genocchi series for $h > 1$ and $0 < q < 1$. -/
theorem summable_hqGenocchiSeries_term {h q : ℝ} (hh : 1 < h) (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℝ) (n : ℕ) :
    Summable (fun l : ℕ ↦
      (-1 : ℝ) ^ l * q ^ ((h - 1) * (l : ℝ)) * (Real.qBracket q (x + (l : ℝ))) ^ n) :=
  (summable_norm_hqGenocchiSeries_term hh hq0 hq1 x n).of_norm

/-- Absolute summability of Kim's $q$-Genocchi series for $0 < q < 1$. -/
theorem summable_norm_kimQGenocchiSeries_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℝ) (n : ℕ) :
    Summable (fun l : ℕ ↦ ‖(-1 : ℝ) ^ l * q ^ l * (Real.qBracket q (x + (l : ℝ))) ^ n‖) := by
  refine (summable_norm_hqGenocchiSeries_term (h := 2) (by norm_num) hq0 hq1 x n).congr fun l ↦ ?_
  rw [show ((2 : ℝ) - 1) * (l : ℝ) = (l : ℝ) by ring, Real.rpow_natCast]

/-- Summability of Kim's $q$-Genocchi series for $0 < q < 1$. -/
theorem summable_kimQGenocchiSeries_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) (n : ℕ) :
    Summable (fun l : ℕ ↦ (-1 : ℝ) ^ l * q ^ l * (Real.qBracket q (x + (l : ℝ))) ^ n) :=
  (summable_norm_kimQGenocchiSeries_term hq0 hq1 x n).of_norm

/-- Bridge at $x = 0$ between the $(h, q)$-Genocchi series and the recursive $(h - 1, q)$-Genocchi
numbers `hqGenocchiNumber` for $h \in \mathbb{Z}$ with $2 \le h$ and $0 < q < 1$:
$G_{n+1, q}^{(h)}(0) = G_{n+1, q}^{(h - 1)}$ (under the index convention where `qGenocchiNumber`
is `hqGenocchiNumber q 1`). -/
theorem hqGenocchiSeries_zero_eq_hqGenocchiNumber {h : ℤ} (hh : 2 ≤ h) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (n : ℕ) :
    hqGenocchiSeries (h : ℝ) q 0 n = hqGenocchiNumber q (h - 1) (n + 1) := by
  have hhR : (1 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < h)
  let g : ℕ → ℝ := fun m ↦
    match m with
    | 0 => 0
    | r + 1 => hqGenocchiSeries (h : ℝ) q 0 r
  have hden : ∀ k : ℕ, k + 1 ≤ n + 1 → 1 + q ^ ((h - 1) + (k : ℤ)) ≠ 0 := fun k _ ↦
    ne_of_gt (add_pos one_pos (zpow_pos hq0 _))
  change g (n + 1) = hqGenocchiNumber q (h - 1) (n + 1)
  refine eq_hqGenocchiNumber_of_umbral hq0.ne' hden rfl fun m _ ↦ ?_
  cases m with
  | zero => simp [g]
  | succ r =>
    let a : ℕ → ℝ := fun l ↦
      (-1 : ℝ) ^ l * q ^ (((h : ℝ) - 1) * (l : ℝ)) * (Real.qBracket q (l : ℝ)) ^ r
    have ha_sum : Summable a := by
      simpa only [a, zero_add] using summable_hqGenocchiSeries_term hhR hq0 hq1 0 r
    have hsplit : (∑ k ∈ Finset.range (r + 2), ((r + 1).choose k : ℝ) * q ^ k * g k) =
        ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose (j + 1) : ℝ) * q ^ (j + 1) * hqGenocchiSeries (h : ℝ) q 0 j := by
      rw [Finset.sum_range_succ']
      simp [g]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        ((r + 1).choose (j + 1) : ℝ) * q ^ (j + 1) * hqGenocchiSeries (h : ℝ) q 0 j =
          ((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 * q *
            ∑' l : ℕ, (-1 : ℝ) ^ l * q ^ (((h : ℝ) - 1) * (l : ℝ)) *
              ((r.choose j : ℝ) * (q * Real.qBracket q (l : ℝ)) ^ j) := fun j _ ↦ by
      rw [hqGenocchiSeries_def, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
      have hch : ((r + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((r + 1 : ℕ) : ℝ) * (r.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq r j).symm
      refine tsum_congr fun l ↦ ?_
      rw [zero_add, mul_pow, pow_succ']
      linear_combination
        (q * q ^ j * Real.qBracket q 2 * (-1 : ℝ) ^ l *
          q ^ (((h : ℝ) - 1) * (l : ℝ)) * (Real.qBracket q (l : ℝ)) ^ j) * hch
    have hsum_j : ∀ j ∈ Finset.range (r + 1),
        Summable (fun l : ℕ ↦ (-1 : ℝ) ^ l * q ^ (((h : ℝ) - 1) * (l : ℝ)) *
          ((r.choose j : ℝ) * (q * Real.qBracket q (l : ℝ)) ^ j)) := fun j _ ↦ by
      have hsj := summable_hqGenocchiSeries_term hhR hq0 hq1 0 j
      refine (hsj.mul_left ((r.choose j : ℝ) * q ^ j)).congr fun l ↦ ?_
      rw [zero_add, mul_pow]; ring
    have hfin_tsum :
        (∑ j ∈ Finset.range (r + 1),
            ∑' l : ℕ, (-1 : ℝ) ^ l * q ^ (((h : ℝ) - 1) * (l : ℝ)) *
              ((r.choose j : ℝ) * (q * Real.qBracket q (l : ℝ)) ^ j)) =
          ∑' l : ℕ, (-1 : ℝ) ^ l * q ^ (((h : ℝ) - 1) * (l : ℝ)) *
            (Real.qBracket q ((l + 1 : ℕ) : ℝ)) ^ r := by
      rw [← Summable.tsum_finsetSum hsum_j]
      refine tsum_congr fun l ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      have hbin : (∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℝ) * (q * Real.qBracket q (l : ℝ)) ^ j) =
          (q * Real.qBracket q (l : ℝ) + 1) ^ r := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
      have hqsucc : q * Real.qBracket q (l : ℝ) + 1 = Real.qBracket q ((l + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm (l : ℝ) 1, Real.qBracket_add hq0 1 (l : ℝ),
          Real.qBracket_one, Real.rpow_one, add_comm]
      rw [hbin, hqsucc]
    have hpow_z : q ^ ((h - 1) - 1) * q = q ^ (h - 1) := by
      conv_lhs => rhs; rw [← zpow_one q]
      rw [← zpow_add₀ hq0.ne']; congr 1; omega
    have hshift : q ^ (h - 1) *
        (∑' l : ℕ, (-1 : ℝ) ^ l * q ^ (((h : ℝ) - 1) * (l : ℝ)) *
          (Real.qBracket q ((l + 1 : ℕ) : ℝ)) ^ r) =
        -(∑' l : ℕ, a (l + 1)) := by
      rw [← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun l ↦ ?_
      dsimp only [a]
      have hexp : q ^ (h - 1) * q ^ (((h : ℝ) - 1) * (l : ℝ)) =
          q ^ (((h : ℝ) - 1) * ((l + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_intCast q (h - 1), ← Real.rpow_add hq0]
        congr 1; push_cast; ring
      rw [pow_succ (-1 : ℝ) l]
      linear_combination
        ((-1 : ℝ) ^ l * (Real.qBracket q ((l + 1 : ℕ) : ℝ)) ^ r) * hexp
    have hcomb : q ^ ((h - 1) - 1) *
        (∑ k ∈ Finset.range (r + 2), ((r + 1).choose k : ℝ) * q ^ k * g k) =
        ((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 * -(∑' l : ℕ, a (l + 1)) := by
      rw [hsplit, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hfin_tsum]
      calc
        q ^ ((h - 1) - 1) *
            (((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 * q *
              ∑' l : ℕ, (-1 : ℝ) ^ l * q ^ (((h : ℝ) - 1) * (l : ℝ)) *
                (Real.qBracket q ((l + 1 : ℕ) : ℝ)) ^ r)
            = ((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 *
                ((q ^ ((h - 1) - 1) * q) *
                  ∑' l : ℕ, (-1 : ℝ) ^ l * q ^ (((h : ℝ) - 1) * (l : ℝ)) *
                    (Real.qBracket q ((l + 1 : ℕ) : ℝ)) ^ r) := by ring
        _ = ((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 * -(∑' l : ℕ, a (l + 1)) := by
              rw [hpow_z, hshift]
    have hg_eq : g (r + 1) = ((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 * (∑' l : ℕ, a l) := by
      dsimp only [g, a]
      rw [hqGenocchiSeries_def]
      congr 1
      refine tsum_congr fun l ↦ by rw [zero_add]
    rw [hcomb, hg_eq, ha_sum.tsum_eq_zero_add]
    have hcancel :
        ((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 * -(∑' l : ℕ, a (l + 1)) +
          ((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 * (a 0 + ∑' l : ℕ, a (l + 1)) =
        ((r + 1 : ℕ) : ℝ) * Real.qBracket q 2 * a 0 := by ring
    rw [hcancel]
    have ha0 : a 0 = if r = 0 then 1 else 0 := by
      dsimp only [a]
      cases r <;> simp
    rw [ha0]
    cases r with
    | zero =>
      simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul, mul_one]
      simpa only [Int.cast_ofNat] using Real.qBracket_intCast hq0 2
    | succ s =>
      simp

/-- Bridge at $x = 0$ between Kim's $q$-Genocchi series and `qGenocchiNumber` for $0 < q < 1$:
$G_{n+1, q}(0) = G_{n+1, q}$. -/
theorem kimQGenocchiSeries_zero_eq_qGenocchiNumber {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    kimQGenocchiSeries q 0 n = qGenocchiNumber q (n + 1) := by
  have h := hqGenocchiSeries_zero_eq_hqGenocchiNumber (h := 2) le_rfl hq0 hq1 n
  simpa only [Int.cast_ofNat, hqGenocchiSeries_two, qGenocchiNumber_def,
    show (2 : ℤ) - 1 = 1 by rfl] using h

end QBracketAndQGenocchiSeries

end Papers.arxiv_1107_5950
