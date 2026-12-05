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

public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unified $q$-Genocchi Generating Functions, Polynomials, and Algebraic Identities

This module formalizes Section 2 of Araci, Açikgöz, Jolany, and Seo (`arXiv:1107.5950v1`),
constructing the unified $q$-Genocchi generating function
$\mathcal{F}_{\beta,q}(t, x \mid k, a, b)$, the unified $q$-Genocchi polynomials
$S_{n,\beta,q}(x \mid k, a, b)$, the unified $q$-Genocchi numbers
$S_{n,\beta,q}(k, a, b) = S_{n,\beta,q}(0 \mid k, a, b)$, and their meromorphic closed-form
finite-sum representation.

## Main declarations

All declarations live in `namespace Papers.«arxiv-1107.5950»`:

- `real_qBracket_two`: evaluation $[2]_q = 1 + q$ for `Real.qBracket`
- `unifiedWeight`: geometric weight $(a^b)^{-1}(\beta^b / a^b)^m$
- `unifiedQGenocchiGenFun`: generating function $\mathcal{F}_{\beta,q}(t, x \mid k, a, b)$
- `unifiedQGenocchiPoly`, `unifiedQGenocchiNumber`: unified $q$-Genocchi polynomials
  $S_{n,\beta,q}(x \mid k, a, b)$ and numbers $S_{n,\beta,q}(k, a, b)$
- `unifiedQGenocchiClosedForm`: rational finite-sum representation
- `summable_unifiedQGenocchiGenFun_term`, `summable_unifiedQGenocchiPoly_term`,
  `hasSum_unifiedQGenocchiPoly_mul_pow_div_factorial`,
  `tsum_unifiedQGenocchiPoly_mul_pow_div_factorial`: convergence and exponential
  generating-function expansion
- `tendsto_unifiedQGenocchiGenFun_nhdsLT_one`: classical $q \to 1^-$ limit recovering Ozden's
  generating function
- `unifiedQGenocchiGenFun_eq_mul_zero`, `unifiedQGenocchiPoly_eq_q_shift_sum`:
  generating-function factorization and $q$-shift expansion
- `unifiedQGenocchiPoly_eq_factorial_div_tsum`: explicit factorial-series representation
- `unifiedQGenocchiPoly_eq_closedForm`: finite-sum closed form for $0 < q < 1$
- `unifiedQGenocchiClosedForm_symm`: reflection symmetry under
  $(x, \beta, q, a) \mapsto (1 - x, \beta^{-1}, q^{-1}, a^{-1})$
- `unifiedQGenocchiGenFun_shift`, `unifiedQGenocchiNumber_sub_mul_one`,
  `unifiedQGenocchiNumber_sub_umbral_sum`: difference and umbral recurrences
- `unifiedQGenocchiPoly_distribution`: distribution identity for $d \ge 1$
- Counterexamples refuting the printed discrepancies:
  `unifiedQGenocchiPoly_ne_printed_thm1`, `unifiedQGenocchiPoly_ne_printed_cor1`,
  `unifiedQGenocchiPoly_ne_printed_thm3`, `unifiedQGenocchiClosedForm_ne_printed_thm4`,
  `unifiedQGenocchiNumber_ne_printed_thm5_sign`, `unifiedQGenocchiNumber_ne_printed_thm5_exp`,
  `unifiedQGenocchiNumber_ne_printed_cor2`, `unifiedQGenocchiPoly_ne_printed_thm6`

## Source correspondence

- `unification_of_q-extension_Genocchi_polynomials.tex` (Section 2):
  - Eq. (2.1), Eq. (2.2): `unifiedQGenocchiGenFun`, `unifiedQGenocchiPoly`,
    `unifiedQGenocchiNumber`, `hasSum_unifiedQGenocchiPoly_mul_pow_div_factorial`,
    `tsum_unifiedQGenocchiPoly_mul_pow_div_factorial`
  - Classical $q \to 1^-$ limit (Eq. (1.1)): `tendsto_unifiedQGenocchiGenFun_nhdsLT_one`
  - Eq. (2.3), Theorem 1, Corollary 1 (Eq. (2.4)): `unifiedQGenocchiGenFun_eq_mul_zero`,
    `unifiedQGenocchiPoly_eq_q_shift_sum`, `unifiedQGenocchiPoly_ne_printed_thm1`,
    `unifiedQGenocchiPoly_ne_printed_cor1`
  - Theorem 2 (Eq. (2.5)): `unifiedQGenocchiPoly_eq_factorial_div_tsum`
  - Theorem 3 (Eq. (2.7)): `unifiedQGenocchiClosedForm`, `unifiedQGenocchiPoly_eq_closedForm`,
    `unifiedQGenocchiPoly_ne_printed_thm3`
  - Theorem 4 (reflection symmetry): `unifiedQGenocchiClosedForm_symm`,
    `unifiedQGenocchiClosedForm_ne_printed_thm4`
  - Eq. (2.8), Theorem 5 (Eq. (2.9)), Corollary 2: `unifiedQGenocchiGenFun_shift`,
    `unifiedQGenocchiNumber_sub_mul_one`, `unifiedQGenocchiNumber_sub_umbral_sum`,
    `unifiedQGenocchiNumber_ne_printed_thm5_sign`, `unifiedQGenocchiNumber_ne_printed_thm5_exp`,
    `unifiedQGenocchiNumber_ne_printed_cor2`
  - Theorem 6 (distribution formula): `unifiedQGenocchiPoly_distribution`,
    `unifiedQGenocchiPoly_ne_printed_thm6`

## Formalization Notes

Several statements in Section 2 of `arXiv:1107.5950v1` contain algebraic discrepancies relative to
their defining generating function Eq. (2.2); each is stated in repaired form and accompanied by a
concrete counterexample at $0 < q < 1$, $a > 0$, $k \ge 1$, $\|\beta^b / a^b\| < 1$:
- The $q$-shift identity (Theorem 1) omits the prefactor $q^{-kx}$ (and its umbral corollary,
  Corollary 1 / Eq. (2.4), drops both $q^{-kx}$ and $q^{lx}$).
- The closed-form rational sum Theorem 3 (Eq. (2.7)) retains a redundant factor $a^{-b}$ already
  absorbed into $(\beta^b q^{l-k} - a^b)^{-1}$.
- Due to that extra $a^{-b}$, the reflection symmetry (Theorem 4) lists $a^{3b}$ in place of $a^b$.
- The difference relation Eq. (2.8), Theorem 5 (Eq. (2.9)), and Corollary 2 write $\beta / a$
  instead of $\beta^b / a^b$ and carry the opposite sign on the $n = k$ term.
- The distribution formula (Theorem 6) omits the prefactor $(a^b)^{d - 1}$.
-/

@[expose] public section

namespace Papers.arxiv_1107_5950

/-- Evaluation $[2]_q = 1 + q$ for the real $q$-bracket `Real.qBracket`. -/
theorem real_qBracket_two (q : ℝ) : Real.qBracket q 2 = 1 + q := by
  by_cases hq : q = 1
  · subst hq; norm_num
  · rw [Real.qBracket_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq, Real.rpow_two]
    have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    field_simp [h1q]; ring

section Definitions

/-- Geometric series weight $(a^b)^{-1} (\beta^b / a^b)^m$ appearing in the unified $q$-Genocchi
generating function and polynomials. -/
noncomputable def unifiedWeight (β : ℂ) (a b : ℝ) (m : ℕ) : ℂ :=
  ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m

/-- Unfolding of `unifiedWeight`. -/
theorem unifiedWeight_def (β : ℂ) (a b : ℝ) (m : ℕ) :
    unifiedWeight β a b m = ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m := rfl

/-- Base value of `unifiedWeight` at $m = 0$. -/
@[simp, grind =] theorem unifiedWeight_zero (β : ℂ) (a b : ℝ) :
    unifiedWeight β a b 0 = ((a : ℂ) ^ (b : ℂ))⁻¹ := by
  simp [unifiedWeight_def]

/-- Successor recurrence for `unifiedWeight`. -/
theorem unifiedWeight_succ (β : ℂ) (a b : ℝ) (m : ℕ) :
    unifiedWeight β a b (m + 1) = (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) * unifiedWeight β a b m := by
  rw [unifiedWeight_def, unifiedWeight_def, pow_succ]; ring

/-- For nonzero $\beta \in \mathbb{C}$ and $a \in \mathbb{R}$, `unifiedWeight` equals the
explicit complex power product $\beta^{bm} a^{-bm - b}$. -/
theorem unifiedWeight_eq_cpow {β : ℂ} (hβ : β ≠ 0) {a : ℝ} (ha : a ≠ 0) (b : ℝ) (m : ℕ) :
    unifiedWeight β a b m =
      β ^ ((b : ℂ) * (m : ℂ)) * (a : ℂ) ^ (-(b : ℂ) * (m : ℂ) - (b : ℂ)) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  rw [unifiedWeight_def, div_pow, Complex.cpow_def_of_ne_zero hβ,
    Complex.cpow_def_of_ne_zero hβ, Complex.cpow_def_of_ne_zero haC,
    Complex.cpow_def_of_ne_zero haC]
  have h1 : Complex.exp (Complex.log β * ((b : ℂ) * (m : ℂ))) =
      (Complex.exp (Complex.log β * (b : ℂ))) ^ m := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have h2 : Complex.exp (Complex.log (a : ℂ) * (-(b : ℂ) * (m : ℂ) - (b : ℂ))) =
      (Complex.exp (Complex.log (a : ℂ) * (b : ℂ)))⁻¹ *
        ((Complex.exp (Complex.log (a : ℂ) * (b : ℂ))) ^ m)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; ring
  rw [h1, h2]; ring

/-- Unified $q$-Genocchi generating function
$\mathcal{F}_{\beta,q}(t, x \mid k, a, b) =
  -[2]_q^{1 - k} t^k \sum_{m=0}^{\infty} w_m e^{[m+x]_q t}$. -/
noncomputable def unifiedQGenocchiGenFun (β : ℂ) (q x : ℝ) (k : ℕ) (a b : ℝ) (t : ℂ) : ℂ :=
  -((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * t ^ k *
    ∑' m : ℕ, unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t)

/-- Unfolding of `unifiedQGenocchiGenFun`. -/
theorem unifiedQGenocchiGenFun_def (β : ℂ) (q x : ℝ) (k : ℕ) (a b : ℝ) (t : ℂ) :
    unifiedQGenocchiGenFun β q x k a b t =
      -((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * t ^ k *
        ∑' m : ℕ, unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t) :=
  rfl

/-- Unified $q$-Genocchi polynomials
$S_{n,\beta,q}(x \mid k, a, b) = -(n)_k [2]_q^{1 - k} \sum_{m=0}^{\infty} w_m [m + x]_q^{n - k}$,
using the descending factorial $(n)_k = \mathrm{descFactorial}(n, k)$ so that terms with $n < k$
vanish. -/
noncomputable def unifiedQGenocchiPoly (n : ℕ) (β : ℂ) (q x : ℝ) (k : ℕ) (a b : ℝ) : ℂ :=
  -((Nat.descFactorial n k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
    ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ (n - k)

/-- Unfolding of `unifiedQGenocchiPoly`. -/
theorem unifiedQGenocchiPoly_def (n : ℕ) (β : ℂ) (q x : ℝ) (k : ℕ) (a b : ℝ) :
    unifiedQGenocchiPoly n β q x k a b =
      -((Nat.descFactorial n k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
        ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ (n - k) := rfl

/-- Unified $q$-Genocchi numbers $S_{n,\beta,q}(k, a, b) = S_{n,\beta,q}(0 \mid k, a, b)$. -/
noncomputable def unifiedQGenocchiNumber (n : ℕ) (β : ℂ) (q : ℝ) (k : ℕ) (a b : ℝ) : ℂ :=
  unifiedQGenocchiPoly n β q 0 k a b

/-- Unfolding of `unifiedQGenocchiNumber`. -/
theorem unifiedQGenocchiNumber_def (n : ℕ) (β : ℂ) (q : ℝ) (k : ℕ) (a b : ℝ) :
    unifiedQGenocchiNumber n β q k a b = unifiedQGenocchiPoly n β q 0 k a b := rfl

/-- Specialization $S_{n,\beta,q}(0 \mid k, a, b) = S_{n,\beta,q}(k, a, b)$. -/
@[simp, grind =] theorem unifiedQGenocchiPoly_zero_x (n : ℕ) (β : ℂ) (q : ℝ) (k : ℕ) (a b : ℝ) :
    unifiedQGenocchiPoly n β q 0 k a b = unifiedQGenocchiNumber n β q k a b := rfl

/-- Vanishing of `unifiedQGenocchiPoly` when $n < k$. -/
theorem unifiedQGenocchiPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) (β : ℂ) (q x : ℝ) (a b : ℝ) :
    unifiedQGenocchiPoly n β q x k a b = 0 := by
  rw [unifiedQGenocchiPoly_def, Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

/-- Vanishing of `unifiedQGenocchiNumber` when $n < k$. -/
theorem unifiedQGenocchiNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) (β : ℂ) (q : ℝ) (a b : ℝ) :
    unifiedQGenocchiNumber n β q k a b = 0 :=
  unifiedQGenocchiPoly_eq_zero_of_lt h β q 0 a b

/-- Rational finite-sum expression for the unified $q$-Genocchi polynomials, meromorphic in
$(q^x, q, \beta^b, a^b)$ and defined even when $\|\beta^b / a^b\| \ge 1$. -/
noncomputable def unifiedQGenocchiClosedForm (n : ℕ) (β : ℂ) (q x : ℝ) (k : ℕ) (a b : ℝ) : ℂ :=
  (k.factorial : ℂ) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * ((1 - (q : ℂ))⁻¹) ^ (n - k) *
    ∑ l ∈ Finset.Icc k n,
      (n.choose l : ℂ) * (l.choose k : ℂ) * (-1 : ℂ) ^ (l - k) *
        ((q ^ x : ℝ) : ℂ) ^ (l - k) * (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹

/-- Unfolding of `unifiedQGenocchiClosedForm`. -/
theorem unifiedQGenocchiClosedForm_def (n : ℕ) (β : ℂ) (q x : ℝ) (k : ℕ) (a b : ℝ) :
    unifiedQGenocchiClosedForm n β q x k a b =
      (k.factorial : ℂ) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
        ((1 - (q : ℂ))⁻¹) ^ (n - k) *
        ∑ l ∈ Finset.Icc k n,
          (n.choose l : ℂ) * (l.choose k : ℂ) * (-1 : ℂ) ^ (l - k) *
            ((q ^ x : ℝ) : ℂ) ^ (l - k) *
              (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹ := rfl

/-- Vanishing of `unifiedQGenocchiClosedForm` when $n < k$. -/
theorem unifiedQGenocchiClosedForm_eq_zero_of_lt {n k : ℕ} (h : n < k) (β : ℂ) (q x : ℝ)
    (a b : ℝ) :
    unifiedQGenocchiClosedForm n β q x k a b = 0 := by
  rw [unifiedQGenocchiClosedForm_def, Finset.Icc_eq_empty_of_lt h]; simp

/-- Concrete evaluation $S_{1, 1, 1/2}(x \mid 1, 2, 1) = -1$ for all $x \in \mathbb{R}$. -/
theorem unifiedQGenocchiPoly_one_one (x : ℝ) :
    unifiedQGenocchiPoly 1 1 (1 / 2) x 1 2 1 = -1 := by
  rw [unifiedQGenocchiPoly_def]
  have htsum : ∑' m : ℕ, unifiedWeight 1 2 1 m *
      (Real.qBracket (1 / 2) ((m : ℝ) + x) : ℂ) ^ (1 - 1) = 1 := by
    have hterm : ∀ m : ℕ,
        unifiedWeight 1 2 1 m * (Real.qBracket (1 / 2) ((m : ℝ) + x) : ℂ) ^ (1 - 1) =
          (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹) ^ m := fun m ↦ by simp [unifiedWeight_def]
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(2 : ℂ)⁻¹‖ < 1)]
    norm_num
  rw [htsum]; norm_num

end Definitions

section ConvergenceAndLimit

private lemma qBracket_eq_div_of_ne_one {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    Real.qBracket q x = (1 - q ^ x) / (1 - q) := by
  rw [Real.qBracket_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq]

private lemma norm_qBracket_add_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) (m : ℕ) :
    ‖(Real.qBracket q ((m : ℝ) + x) : ℂ)‖ ≤ (1 + q ^ x) / (1 - q) := by
  rw [Complex.norm_real, Real.norm_eq_abs, qBracket_eq_div_of_ne_one hq1.ne, abs_div,
    abs_of_pos (sub_pos.mpr hq1)]
  gcongr
  have h1 : 0 ≤ q ^ ((m : ℝ) + x) := Real.rpow_nonneg hq0.le _
  have h2 : q ^ ((m : ℝ) + x) ≤ q ^ x := by
    rw [Real.rpow_add hq0, Real.rpow_natCast]
    calc q ^ m * q ^ x ≤ 1 * q ^ x :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hq0.le hq1.le) (Real.rpow_nonneg hq0.le x)
      _ = q ^ x := one_mul _
  calc |1 - q ^ ((m : ℝ) + x)| ≤ |1| + |q ^ ((m : ℝ) + x)| := abs_sub _ _
    _ = 1 + q ^ ((m : ℝ) + x) := by rw [abs_one, abs_of_nonneg h1]
    _ ≤ 1 + q ^ x := by linarith

/-- Summability of the series defining `unifiedQGenocchiGenFun` for $0 < q < 1$ and
$\|\beta^b / a^b\| < 1$. -/
theorem summable_unifiedQGenocchiGenFun_term {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℝ) {a b : ℝ} (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) (t : ℂ) :
    Summable (fun m : ℕ ↦
      unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t)) := by
  set M : ℝ := (1 + q ^ x) / (1 - q)
  have hdom : Summable (fun m : ℕ ↦
      ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * Real.exp (M * |t.re|) *
        ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left _
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  rw [norm_mul, unifiedWeight_def, norm_mul, norm_pow, Complex.norm_exp]
  have hre : ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t).re ≤ M * |t.re| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc Real.qBracket q ((m : ℝ) + x) * t.re
        ≤ |Real.qBracket q ((m : ℝ) + x) * t.re| := le_abs_self _
      _ = |Real.qBracket q ((m : ℝ) + x)| * |t.re| := abs_mul _ _
      _ ≤ M * |t.re| := by
          gcongr
          simpa [Complex.norm_real, Real.norm_eq_abs] using norm_qBracket_add_le hq0 hq1 x m
  have hexp : Real.exp (((Real.qBracket q ((m : ℝ) + x) : ℂ) * t).re) ≤ Real.exp (M * |t.re|) :=
    Real.exp_le_exp.mpr hre
  have hnn : 0 ≤ ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m := by positivity
  calc ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m *
        Real.exp (((Real.qBracket q ((m : ℝ) + x) : ℂ) * t).re)
      ≤ ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m *
          Real.exp (M * |t.re|) := mul_le_mul_of_nonneg_left hexp hnn
    _ = ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * Real.exp (M * |t.re|) *
          ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m := by ring

/-- Summability of the series defining `unifiedQGenocchiPoly` for $0 < q < 1$ and
$\|\beta^b / a^b\| < 1$. -/
theorem summable_unifiedQGenocchiPoly_term (n : ℕ) {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℝ) (k : ℕ) {a b : ℝ} (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    Summable (fun m : ℕ ↦
      unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ (n - k)) := by
  set M : ℝ := (1 + q ^ x) / (1 - q)
  have hdom : Summable (fun m : ℕ ↦
      ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * M ^ (n - k) *
        ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left _
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  rw [norm_mul, unifiedWeight_def, norm_mul, norm_pow, norm_pow]
  have hpow : ‖(Real.qBracket q ((m : ℝ) + x) : ℂ)‖ ^ (n - k) ≤ M ^ (n - k) :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_qBracket_add_le hq0 hq1 x m) _
  have hnn : 0 ≤ ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m := by positivity
  calc ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m *
        ‖(Real.qBracket q ((m : ℝ) + x) : ℂ)‖ ^ (n - k)
      ≤ ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m * M ^ (n - k) :=
        mul_le_mul_of_nonneg_left hpow hnn
    _ = ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * M ^ (n - k) *
          ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m := by ring

/-- Exponential generating-function expansion of `unifiedQGenocchiPoly` for every
$t \in \mathbb{C}$, $0 < q < 1$, and $\|\beta^b / a^b\| < 1$. -/
theorem hasSum_unifiedQGenocchiPoly_mul_pow_div_factorial {β : ℂ} {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (x : ℝ) (k : ℕ) {a b : ℝ}
    (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) (t : ℂ) :
    HasSum (fun n : ℕ ↦ unifiedQGenocchiPoly n β q x k a b * t ^ n / (n.factorial : ℂ))
      (unifiedQGenocchiGenFun β q x k a b t) := by
  have hinit : ∑ i ∈ Finset.range k,
      unifiedQGenocchiPoly i β q x k a b * t ^ i / (i.factorial : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [unifiedQGenocchiPoly_eq_zero_of_lt (Finset.mem_range.mp hi)]; simp
  rw [← hasSum_nat_add_iff' k, hinit, sub_zero]
  set F : ℕ → ℕ → ℂ := fun m j ↦
    unifiedWeight β a b m * ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t) ^ j / (j.factorial : ℂ)
  set M : ℝ := (1 + q ^ x) / (1 - q)
  have hM : 0 ≤ M := div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
  have hF_summable : Summable (Function.uncurry F) := by
    have h1 : Summable (fun m : ℕ ↦
        ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ ^ m) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left _
    have h2 : Summable (fun j : ℕ ↦ (M * ‖t‖) ^ j / (j.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (M * ‖t‖)
    refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)) fun p ↦ ?_
    simp only [Function.uncurry, F, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    rw [unifiedWeight_def, norm_mul, norm_pow, norm_div, mul_div_assoc]
    have hnum : (‖(Real.qBracket q ((p.1 : ℝ) + x) : ℂ)‖ * ‖t‖) ^ p.2 ≤ (M * ‖t‖) ^ p.2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (norm_qBracket_add_le hq0 hq1 x p.1) (norm_nonneg _)) _
    have hnonneg : 0 ≤ ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * (‖β ^ (b : ℂ)‖ / ‖(a : ℂ) ^ (b : ℂ)‖) ^ p.1 := by
      positivity
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p.2.factorial)) hnonneg
  have hrow : ∀ m : ℕ, HasSum (fun j : ℕ ↦ F m j)
      (unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t)) := by
    intro m
    have hexp : HasSum
        (fun j : ℕ ↦ ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t) ^ j / (j.factorial : ℂ))
        (Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t)) := by
      simpa [Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t)
    simpa [F, mul_div_assoc] using hexp.mul_left (unifiedWeight β a b m)
  have hcol_sum : HasSum (fun j : ℕ ↦ ∑' m : ℕ, F m j)
      (∑' m : ℕ,
        unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t)) := by
    have hswap : ∑' j : ℕ, ∑' m : ℕ, F m j = ∑' m : ℕ, ∑' j : ℕ, F m j := hF_summable.tsum_comm
    have hsum_j : Summable (fun j : ℕ ↦ ∑' m : ℕ, F m j) :=
      (hF_summable.comp_injective (Equiv.prodComm ℕ ℕ).injective).prod
    have htsum_eq : ∑' j : ℕ, ∑' m : ℕ, F m j =
        ∑' m : ℕ,
          unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t) := by
      rw [hswap]
      exact tsum_congr fun m ↦ (hrow m).tsum_eq
    simpa [htsum_eq] using hsum_j.hasSum
  have hscaled := hcol_sum.mul_left (-((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * t ^ k)
  rw [← unifiedQGenocchiGenFun_def] at hscaled
  refine hscaled.congr_fun fun j ↦ ?_
  rw [unifiedQGenocchiPoly_def, Nat.add_sub_cancel]
  have hfact : ((j + k).factorial : ℂ) = (Nat.descFactorial (j + k) k : ℂ) * (j.factorial : ℂ) := by
    have hnat : (j + k).factorial = Nat.descFactorial (j + k) k * j.factorial := by
      rw [mul_comm, ← Nat.factorial_mul_descFactorial (Nat.le_add_left k j), Nat.add_sub_cancel]
    exact_mod_cast hnat
  have hdesc_ne : (Nat.descFactorial (j + k) k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_left k j)).ne'
  have hj_ne : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hterm : ∀ m : ℕ, F m j =
      (t ^ j / (j.factorial : ℂ)) *
        (unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ j) := fun m ↦ by
    simp only [F, mul_pow]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [hfact, pow_add]
  field_simp [hdesc_ne, hj_ne]

/-- `tsum` form of the exponential generating-function expansion for
`unifiedQGenocchiPoly`. -/
theorem tsum_unifiedQGenocchiPoly_mul_pow_div_factorial {β : ℂ} {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (x : ℝ) (k : ℕ) {a b : ℝ}
    (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) (t : ℂ) :
    ∑' n : ℕ, unifiedQGenocchiPoly n β q x k a b * t ^ n / (n.factorial : ℂ) =
      unifiedQGenocchiGenFun β q x k a b t :=
  (hasSum_unifiedQGenocchiPoly_mul_pow_div_factorial hq0 hq1 x k hr t).tsum_eq

private lemma tendsto_qBracket_nhdsLT_one (u : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ Real.qBracket q u) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds u) := by
  have hderiv : HasDerivAt (fun q : ℝ ↦ q ^ u) u 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := u) (Or.inl one_ne_zero)
  have hslope : Filter.Tendsto (fun q : ℝ ↦ (q ^ u - 1) / (q - 1))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds u) := by
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ ({1}ᶜ : Set ℝ) := fun q hq ↦ ne_of_lt hq.2
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 1 hsub)
    refine h1.congr fun q ↦ ?_
    rw [slope_def_field, Real.one_rpow]
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [qBracket_eq_div_of_ne_one hq.2.ne]
  have h1 : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq.2.ne
  have h2 : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
  field_simp [h1, h2]; ring

private lemma geom_div_le_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    (1 - q ^ N) / (1 - q) ≤ (N : ℝ) := by
  have hgeom : (1 - q ^ N) / (1 - q) = ∑ j ∈ Finset.range N, q ^ j := by
    rw [geom_sum_eq hq1.ne]
    have h1 : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
    have h2 : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp [h1, h2]; ring
  rw [hgeom]
  calc ∑ j ∈ Finset.range N, q ^ j
      ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hq0.le hq1.le
    _ = (N : ℝ) := by simp

private lemma qBracket_le_add_one {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 ≤ u) :
    Real.qBracket q u ≤ u + 1 := by
  rw [qBracket_eq_div_of_ne_one hq1.ne]
  set N : ℕ := Nat.ceil u
  have hpow : q ^ (N : ℝ) ≤ q ^ u :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (Nat.le_ceil u)
  calc (1 - q ^ u) / (1 - q)
      ≤ (1 - q ^ (N : ℝ)) / (1 - q) := by gcongr
    _ = (1 - q ^ N) / (1 - q) := by rw [Real.rpow_natCast]
    _ ≤ (N : ℝ) := geom_div_le_nat hq0 hq1 N
    _ ≤ u + 1 := (Nat.ceil_lt_add_one hu).le

private lemma abs_qBracket_le_of_neg {q u : ℝ} (hqhalf : (1 / 2 : ℝ) < q) (hq1 : q < 1)
    (hu : u < 0) :
    |Real.qBracket q u| ≤ (Nat.ceil (-u) : ℝ) * (2 : ℝ) ^ (Nat.ceil (-u)) := by
  have hq0 : 0 < q := by linarith
  rw [qBracket_eq_div_of_ne_one hq1.ne]
  set N : ℕ := Nat.ceil (-u)
  have hpow1 : 1 ≤ q ^ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 hq1.le hu.le
  have hpow2 : q ^ u ≤ q ^ (-(N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (neg_le.mp (Nat.le_ceil (-u)))
  have hneg : (1 - q ^ u) / (1 - q) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow1) (sub_nonneg.mpr hq1.le)
  rw [abs_of_nonpos hneg, ← neg_div, neg_sub]
  have hqN_pos : 0 < q ^ N := pow_pos hq0 N
  have hqN_inv : (q ^ N)⁻¹ ≤ (2 : ℝ) ^ N := by
    have hhalfN : ((1 / 2 : ℝ) ^ N) ≤ q ^ N := pow_le_pow_left₀ (by norm_num) hqhalf.le N
    calc (q ^ N)⁻¹ ≤ ((1 / 2 : ℝ) ^ N)⁻¹ := inv_anti₀ (by positivity) hhalfN
      _ = (2 : ℝ) ^ N := by rw [one_div, inv_pow, inv_inv]
  have heq : (q ^ (-(N : ℝ)) - 1) / (1 - q) = ((1 - q ^ N) / (1 - q)) * (q ^ N)⁻¹ := by
    rw [Real.rpow_neg hq0.le, Real.rpow_natCast]
    have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp [h1q, hqN_pos.ne']
  have hnn : 0 ≤ (1 - q ^ N) / (1 - q) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) (sub_nonneg.mpr hq1.le)
  calc (q ^ u - 1) / (1 - q)
      ≤ (q ^ (-(N : ℝ)) - 1) / (1 - q) := by gcongr
    _ = ((1 - q ^ N) / (1 - q)) * (q ^ N)⁻¹ := heq
    _ ≤ (N : ℝ) * (2 : ℝ) ^ N :=
        mul_le_mul (geom_div_le_nat hq0 hq1 N) hqN_inv (by positivity) (by positivity)

/-- Classical $q \to 1^-$ limit of `unifiedQGenocchiGenFun`, recovering Ozden's unified
generating function $2^{1 - k} t^k e^{xt} / (\beta^b e^t - a^b)$ when $a^b \neq 0$,
$\|\beta^b / a^b\| < 1$, and $\|(\beta^b / a^b) e^t\| < 1$. -/
theorem tendsto_unifiedQGenocchiGenFun_nhdsLT_one {β : ℂ} (x : ℝ) (k : ℕ) {a b : ℝ}
    (ha : (a : ℂ) ^ (b : ℂ) ≠ 0) (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1)
    {t : ℂ} (hrt : ‖(β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) * Complex.exp t‖ < 1) :
    Filter.Tendsto (fun q : ℝ ↦ unifiedQGenocchiGenFun β q x k a b t)
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds ((2 : ℂ) ^ (1 - (k : ℤ)) * t ^ k * Complex.exp ((x : ℂ) * t) /
        (β ^ (b : ℂ) * Complex.exp t - (a : ℂ) ^ (b : ℂ)))) := by
  set r : ℂ := β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)
  have hpre : Filter.Tendsto
      (fun q : ℝ ↦ -((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * t ^ k)
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (-((2 : ℂ) ^ (1 - (k : ℤ))) * t ^ k)) := by
    have hq2 : Filter.Tendsto (fun q : ℝ ↦ (Real.qBracket q 2 : ℂ))
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (2 : ℂ)) := by
      have h1 : Filter.Tendsto (fun q : ℝ ↦ (1 + q : ℝ))
          (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (2 : ℝ)) := by
        have hadd : Filter.Tendsto (fun q : ℝ ↦ (1 : ℝ) + q) (nhds (1 : ℝ)) (nhds ((1 : ℝ) + 1)) :=
          tendsto_const_nhds.add Filter.tendsto_id
        simpa [one_add_one_eq_two] using
          hadd.mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
      have h2 := (Complex.continuous_ofReal.tendsto 2).comp h1
      simpa [Function.comp_def, real_qBracket_two] using h2
    have hzpow : Filter.Tendsto (fun q : ℝ ↦ (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)))
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds ((2 : ℂ) ^ (1 - (k : ℤ)))) :=
      (continuousAt_zpow₀ (2 : ℂ) (1 - (k : ℤ)) (Or.inl two_ne_zero)).tendsto.comp hq2
    exact (hzpow.neg).mul_const (t ^ k)
  set bound : ℕ → ℝ := fun m ↦
    if (m : ℝ) + x < 0 then
      ‖unifiedWeight β a b m‖ *
        Real.exp ((Nat.ceil (-((m : ℝ) + x)) : ℝ) * (2 : ℝ) ^ (Nat.ceil (-((m : ℝ) + x))) * |t.re|)
    else
      ‖unifiedWeight β a b m‖ * (Real.exp (((m : ℝ) + x + 1) * t.re) + 1)
  have hbound_summable : Summable bound := by
    set N0 : ℕ := Nat.ceil (-x)
    set g : ℕ → ℝ := fun m ↦ ‖unifiedWeight β a b m‖ * (Real.exp (((m : ℝ) + x + 1) * t.re) + 1)
    have hg : Summable g := by
      have hrt_real : ‖r‖ * Real.exp t.re < 1 := by simpa [norm_mul, Complex.norm_exp] using hrt
      have h1 : Summable (fun m : ℕ ↦
          ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * Real.exp ((x + 1) * t.re) * (‖r‖ * Real.exp t.re) ^ m) :=
        (summable_geometric_of_lt_one (by positivity) hrt_real).mul_left _
      have h2 : Summable (fun m : ℕ ↦ ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖r‖ ^ m) :=
        (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left _
      refine (h1.add h2).congr fun m ↦ ?_
      simp only [g, unifiedWeight_def, norm_mul, norm_pow]
      have hexp_split : Real.exp (((m : ℝ) + x + 1) * t.re) =
          Real.exp ((x + 1) * t.re) * (Real.exp t.re) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [hexp_split, mul_pow]; ring
    rw [← summable_nat_add_iff N0]
    refine ((summable_nat_add_iff N0).mpr hg).congr fun m ↦ ?_
    have hge : ¬ (((m + N0 : ℕ) : ℝ) + x < 0) := by
      push Not
      have h1 : -x ≤ (N0 : ℝ) := Nat.le_ceil (-x)
      push_cast; linarith
    simp only [bound, g, hge, ↓reduceIte]
  have hev : ∀ᶠ q in nhdsWithin 1 (Set.Ioo 0 1), q ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    have hmem : Set.Ioi (1 / 2 : ℝ) ∈ nhds (1 : ℝ) := Ioi_mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with q hq1 hq2
    exact ⟨hq1, hq2.2⟩
  have htsum_tendsto : Filter.Tendsto
      (fun q : ℝ ↦ ∑' m : ℕ,
        unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t))
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (∑' m : ℕ, unifiedWeight β a b m * Complex.exp ((((m : ℝ) + x : ℝ) : ℂ) * t))) := by
    refine tendsto_tsum_of_dominated_convergence hbound_summable (fun m ↦ ?_) ?_
    · have h1 := (Complex.continuous_ofReal.tendsto ((m : ℝ) + x)).comp
        (tendsto_qBracket_nhdsLT_one ((m : ℝ) + x))
      exact ((Complex.continuous_exp.tendsto _).comp (h1.mul_const t)).const_mul
        (unifiedWeight β a b m)
    · filter_upwards [hev] with q hq m
      have hq0 : 0 < q := by linarith [hq.1]
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      by_cases hmx : (m : ℝ) + x < 0
      · simp only [bound, hmx, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        calc Real.qBracket q ((m : ℝ) + x) * t.re
            ≤ |Real.qBracket q ((m : ℝ) + x) * t.re| := le_abs_self _
          _ = |Real.qBracket q ((m : ℝ) + x)| * |t.re| := abs_mul _ _
          _ ≤ (Nat.ceil (-((m : ℝ) + x)) : ℝ) * (2 : ℝ) ^ (Nat.ceil (-((m : ℝ) + x))) * |t.re| :=
              mul_le_mul_of_nonneg_right (abs_qBracket_le_of_neg hq.1 hq.2 hmx) (abs_nonneg _)
      · simp only [bound, hmx, ↓reduceIte]
        have hmx_nn : 0 ≤ (m : ℝ) + x := not_lt.mp hmx
        have hqb_nn : 0 ≤ Real.qBracket q ((m : ℝ) + x) := Real.qBracket_nonneg hq0 hmx_nn
        have hqb_le : Real.qBracket q ((m : ℝ) + x) ≤ (m : ℝ) + x + 1 :=
          qBracket_le_add_one hq0 hq.2 hmx_nn
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        by_cases htre : 0 ≤ t.re
        · calc Real.exp (Real.qBracket q ((m : ℝ) + x) * t.re)
              ≤ Real.exp (((m : ℝ) + x + 1) * t.re) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hqb_le htre)
            _ ≤ Real.exp (((m : ℝ) + x + 1) * t.re) + 1 := by linarith
        · have hle0 : Real.qBracket q ((m : ℝ) + x) * t.re ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hqb_nn (le_of_not_ge htre)
          calc Real.exp (Real.qBracket q ((m : ℝ) + x) * t.re)
              ≤ Real.exp 0 := Real.exp_le_exp.mpr hle0
            _ = 1 := Real.exp_zero
            _ ≤ Real.exp (((m : ℝ) + x + 1) * t.re) + 1 := by
                linarith [Real.exp_pos (((m : ℝ) + x + 1) * t.re)]
  have hlimit_eq :
      (-((2 : ℂ) ^ (1 - (k : ℤ))) * t ^ k) *
          (∑' m : ℕ, unifiedWeight β a b m * Complex.exp ((((m : ℝ) + x : ℝ) : ℂ) * t)) =
        (2 : ℂ) ^ (1 - (k : ℤ)) * t ^ k * Complex.exp ((x : ℂ) * t) /
          (β ^ (b : ℂ) * Complex.exp t - (a : ℂ) ^ (b : ℂ)) := by
    have hterm : ∀ m : ℕ,
        unifiedWeight β a b m * Complex.exp ((((m : ℝ) + x : ℝ) : ℂ) * t) =
          (((a : ℂ) ^ (b : ℂ))⁻¹ * Complex.exp ((x : ℂ) * t)) * (r * Complex.exp t) ^ m := by
      intro m
      rw [unifiedWeight_def, Complex.ofReal_add, add_mul, Complex.exp_add, mul_pow,
        ← Complex.exp_nat_mul]
      simp only [r, Complex.ofReal_natCast]; ring
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hrt]
    have hden1 : (1 : ℂ) - r * Complex.exp t ≠ 0 := by
      intro h0
      have h1 : r * Complex.exp t = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hrt
      exact lt_irrefl 1 hrt
    have hden2 : β ^ (b : ℂ) * Complex.exp t - (a : ℂ) ^ (b : ℂ) ≠ 0 := by
      intro h0
      have h1 : β ^ (b : ℂ) * Complex.exp t = (a : ℂ) ^ (b : ℂ) := sub_eq_zero.mp h0
      apply hden1
      simp only [r]
      rw [div_mul_eq_mul_div, h1, div_self ha, sub_self]
    have hfrac : -(((a : ℂ) ^ (b : ℂ))⁻¹ * (1 - r * Complex.exp t)⁻¹) =
        (β ^ (b : ℂ) * Complex.exp t - (a : ℂ) ^ (b : ℂ))⁻¹ := by
      rw [← mul_inv, ← inv_neg]
      congr 1
      simp only [r]
      field_simp [ha]
      ring
    calc (-((2 : ℂ) ^ (1 - (k : ℤ))) * t ^ k) *
          (((a : ℂ) ^ (b : ℂ))⁻¹ * Complex.exp ((x : ℂ) * t) * (1 - r * Complex.exp t)⁻¹)
        = (2 : ℂ) ^ (1 - (k : ℤ)) * t ^ k * Complex.exp ((x : ℂ) * t) *
            (-(((a : ℂ) ^ (b : ℂ))⁻¹ * (1 - r * Complex.exp t)⁻¹)) := by ring
      _ = (2 : ℂ) ^ (1 - (k : ℤ)) * t ^ k * Complex.exp ((x : ℂ) * t) /
            (β ^ (b : ℂ) * Complex.exp t - (a : ℂ) ^ (b : ℂ)) := by
          rw [hfrac, div_eq_mul_inv]
  rw [← hlimit_eq]
  simpa only [unifiedQGenocchiGenFun_def] using hpre.mul htsum_tendsto

end ConvergenceAndLimit

section ShiftAndFactorialIdentities

/-- Generating-function factorization
$\mathcal{F}_{\beta,q}(t, x \mid k, a, b) =
  q^{-kx} e^{[x]_q t} \mathcal{F}_{\beta,q}(q^x t, 0 \mid k, a, b)$
for $q > 0$. -/
theorem unifiedQGenocchiGenFun_eq_mul_zero (β : ℂ) {q : ℝ} (hq0 : 0 < q) (x : ℝ) (k : ℕ)
    (a b : ℝ) (t : ℂ) :
    unifiedQGenocchiGenFun β q x k a b t =
      ((q ^ (-(k : ℝ) * x) : ℝ) : ℂ) * Complex.exp ((Real.qBracket q x : ℂ) * t) *
        unifiedQGenocchiGenFun β q 0 k a b (((q ^ x : ℝ) : ℂ) * t) := by
  rw [unifiedQGenocchiGenFun_def, unifiedQGenocchiGenFun_def]
  have hpow : ((q ^ (-(k : ℝ) * x) : ℝ) : ℂ) * ((q ^ x : ℝ) : ℂ) ^ k = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hreal : q ^ (-(k : ℝ) * x) * (q ^ x) ^ k = 1 := by
      rw [← Real.rpow_natCast (q ^ x) k, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
      have hexp : -(k : ℝ) * x + x * (k : ℝ) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [hreal, Complex.ofReal_one]
  have htsum :
      Complex.exp ((Real.qBracket q x : ℂ) * t) *
          (∑' m : ℕ, unifiedWeight β a b m *
            Complex.exp ((Real.qBracket q ((m : ℝ) + 0) : ℂ) * (((q ^ x : ℝ) : ℂ) * t))) =
        ∑' m : ℕ, unifiedWeight β a b m *
          Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hqb : Real.qBracket q ((m : ℝ) + x) =
        Real.qBracket q x + q ^ x * Real.qBracket q (m : ℝ) := by
      rw [add_comm, Real.qBracket_add hq0]
    rw [add_zero, hqb, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
    ring_nf
  calc -((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * t ^ k *
        ∑' m : ℕ, unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * t)
      = -((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) *
          (((q ^ (-(k : ℝ) * x) : ℝ) : ℂ) * ((q ^ x : ℝ) : ℂ) ^ k) * t ^ k *
          (Complex.exp ((Real.qBracket q x : ℂ) * t) *
            ∑' m : ℕ, unifiedWeight β a b m *
              Complex.exp ((Real.qBracket q ((m : ℝ) + 0) : ℂ) * (((q ^ x : ℝ) : ℂ) * t))) := by
        rw [hpow, mul_one, htsum]
    _ = ((q ^ (-(k : ℝ) * x) : ℝ) : ℂ) * Complex.exp ((Real.qBracket q x : ℂ) * t) *
          (-((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * (((q ^ x : ℝ) : ℂ) * t) ^ k *
            ∑' m : ℕ, unifiedWeight β a b m *
              Complex.exp ((Real.qBracket q ((m : ℝ) + 0) : ℂ) * (((q ^ x : ℝ) : ℂ) * t))) := by
        rw [mul_pow]; ring

private lemma descFactorial_mul_choose_eq {n k l : ℕ} (hkl : k ≤ l) (hln : l ≤ n) :
    Nat.descFactorial n k * (n - k).choose (l - k) = n.choose l * Nat.descFactorial l k := by
  have hkn : k ≤ n := le_trans hkl hln
  have h1 : Nat.descFactorial n k * (n - k).factorial = n.factorial := by
    rw [mul_comm, Nat.factorial_mul_descFactorial hkn]
  have h2 : Nat.descFactorial l k * (l - k).factorial = l.factorial := by
    rw [mul_comm, Nat.factorial_mul_descFactorial hkl]
  have h3 : (n - k).choose (l - k) * (l - k).factorial * (n - l).factorial = (n - k).factorial := by
    have hsub : n - k - (l - k) = n - l := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hln k)
  have h4 : n.choose l * l.factorial * (n - l).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hln
  have hpos : 0 < (l - k).factorial * (n - l).factorial :=
    Nat.mul_pos (Nat.factorial_pos (l - k)) (Nat.factorial_pos (n - l))
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc Nat.descFactorial n k * (n - k).choose (l - k) * ((l - k).factorial * (n - l).factorial)
      = Nat.descFactorial n k *
          ((n - k).choose (l - k) * (l - k).factorial * (n - l).factorial) := by ring
    _ = Nat.descFactorial n k * (n - k).factorial := by rw [h3]
    _ = n.factorial := h1
    _ = n.choose l * l.factorial * (n - l).factorial := h4.symm
    _ = n.choose l * (Nat.descFactorial l k * (l - k).factorial) * (n - l).factorial := by rw [h2]
    _ = n.choose l * Nat.descFactorial l k * ((l - k).factorial * (n - l).factorial) := by ring

/-- Repaired $q$-shift identity expressing $S_{n,\beta,q}(x \mid k, a, b)$ in terms of the unified
$q$-Genocchi numbers $S_{l,\beta,q}(k, a, b)$, restoring the factor $q^{-kx}$. -/
theorem unifiedQGenocchiPoly_eq_q_shift_sum (n : ℕ) {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℝ) (k : ℕ) {a b : ℝ} (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    unifiedQGenocchiPoly n β q x k a b =
      ((q ^ (-(k : ℝ) * x) : ℝ) : ℂ) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℂ) * ((q ^ ((l : ℝ) * x) : ℝ) : ℂ) *
            unifiedQGenocchiNumber l β q k a b * (Real.qBracket q x : ℂ) ^ (n - l) := by
  by_cases hnk : n < k
  · rw [unifiedQGenocchiPoly_eq_zero_of_lt hnk]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l hl ↦ ?_)
    have hlk : l < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hnk
    rw [unifiedQGenocchiNumber_eq_zero_of_lt hlk]; simp
  · have hkn : k ≤ n := not_lt.mp hnk
    rw [unifiedQGenocchiPoly_def]
    have hterm : ∀ m : ℕ,
        unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ (n - k) =
          ∑ j ∈ Finset.range (n - k + 1),
            ((n - k).choose j : ℂ) * ((q ^ x : ℝ) : ℂ) ^ j *
              (Real.qBracket q x : ℂ) ^ (n - k - j) *
              (unifiedWeight β a b m * (Real.qBracket q (m : ℝ) : ℂ) ^ j) := by
      intro m
      have hqb : Real.qBracket q ((m : ℝ) + x) =
          q ^ x * Real.qBracket q (m : ℝ) + Real.qBracket q x := by
        rw [add_comm, Real.qBracket_add hq0, add_comm]
      rw [hqb, Complex.ofReal_add, Complex.ofReal_mul, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    simp_rw [hterm]
    have hsumm : ∀ j ∈ Finset.range (n - k + 1),
        Summable (fun m : ℕ ↦
          ((n - k).choose j : ℂ) * ((q ^ x : ℝ) : ℂ) ^ j *
            (Real.qBracket q x : ℂ) ^ (n - k - j) *
            (unifiedWeight β a b m * (Real.qBracket q (m : ℝ) : ℂ) ^ j)) := by
      intro j _
      have hs := summable_unifiedQGenocchiPoly_term (j + k) hq0 hq1 0 k hr
      simp only [add_zero, Nat.add_sub_cancel] at hs
      exact hs.mul_left _
    rw [Summable.tsum_finsetSum hsumm, Finset.mul_sum]
    have hrhs_split :
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℂ) * ((q ^ ((l : ℝ) * x) : ℝ) : ℂ) *
            unifiedQGenocchiNumber l β q k a b * (Real.qBracket q x : ℂ) ^ (n - l) =
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose (j + k) : ℂ) * ((q ^ (((j + k : ℕ) : ℝ) * x) : ℝ) : ℂ) *
            unifiedQGenocchiNumber (j + k) β q k a b *
              (Real.qBracket q x : ℂ) ^ (n - (j + k)) := by
      have hrange : Finset.range (n + 1) = Finset.range k ∪ Finset.Ico k (n + 1) := by
        ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_union (Finset.disjoint_left.mpr fun l h1 h2 ↦
        not_lt_of_ge (Finset.mem_Ico.mp h2).1 (Finset.mem_range.mp h1))]
      have hzero : ∑ l ∈ Finset.range k,
          (n.choose l : ℂ) * ((q ^ ((l : ℝ) * x) : ℝ) : ℂ) *
            unifiedQGenocchiNumber l β q k a b * (Real.qBracket q x : ℂ) ^ (n - l) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [unifiedQGenocchiNumber_eq_zero_of_lt (Finset.mem_range.mp hl)]; simp
      rw [hzero, zero_add]
      refine Finset.sum_bij (fun l _ ↦ l - k)
        (fun l hl ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega)
        (fun l1 h1 l2 h2 heq ↦ by simp only [Finset.mem_Ico] at h1 h2; omega)
        (fun j hj ↦ ⟨j + k, by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega,
          Nat.add_sub_cancel j k⟩)
        (fun l hl ↦ by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hl).1])
    rw [hrhs_split, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk_le : j + k ≤ n := by omega
    rw [tsum_mul_left, unifiedQGenocchiNumber_def, unifiedQGenocchiPoly_def, Nat.add_sub_cancel]
    simp only [add_zero]
    have hcomb : (Nat.descFactorial n k : ℂ) * ((n - k).choose j : ℂ) =
        (n.choose (j + k) : ℂ) * (Nat.descFactorial (j + k) k : ℂ) := by
      have h := descFactorial_mul_choose_eq (Nat.le_add_left k j) hjk_le
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h
    have hqpow : ((q ^ (-(k : ℝ) * x) : ℝ) : ℂ) * ((q ^ (((j + k : ℕ) : ℝ) * x) : ℝ) : ℂ) =
        ((q ^ x : ℝ) : ℂ) ^ j := by
      norm_cast
      rw [← Real.rpow_natCast (q ^ x) j, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
      congr 1; push_cast; ring
    have hsub : n - k - j = n - (j + k) := by omega
    rw [hsub]
    calc -((Nat.descFactorial n k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
          (((n - k).choose j : ℂ) * ((q ^ x : ℝ) : ℂ) ^ j *
            (Real.qBracket q x : ℂ) ^ (n - (j + k)) *
            ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q (m : ℝ) : ℂ) ^ j)
        = -(((Nat.descFactorial n k : ℂ) * ((n - k).choose j : ℂ)) *
            (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * ((q ^ x : ℝ) : ℂ) ^ j *
            (Real.qBracket q x : ℂ) ^ (n - (j + k)) *
            ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q (m : ℝ) : ℂ) ^ j) := by ring
      _ = -(((n.choose (j + k) : ℂ) * (Nat.descFactorial (j + k) k : ℂ)) *
            (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
            (((q ^ (-(k : ℝ) * x) : ℝ) : ℂ) * ((q ^ (((j + k : ℕ) : ℝ) * x) : ℝ) : ℂ)) *
            (Real.qBracket q x : ℂ) ^ (n - (j + k)) *
            ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q (m : ℝ) : ℂ) ^ j) := by
          rw [hcomb, hqpow]
      _ = ((q ^ (-(k : ℝ) * x) : ℝ) : ℂ) *
            ((n.choose (j + k) : ℂ) * ((q ^ (((j + k : ℕ) : ℝ) * x) : ℝ) : ℂ) *
              (-((Nat.descFactorial (j + k) k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
                ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q (m : ℝ) : ℂ) ^ j) *
              (Real.qBracket q x : ℂ) ^ (n - (j + k))) := by ring

/-- Counterexample refuting the printed $q$-shift identity (which omits $q^{-kx}$) at
$n = 1, k = 1, q = 1/2, x = 1, a = 2, b = 1, \beta = 1$ (giving $-1 \neq -1/2$). -/
theorem unifiedQGenocchiPoly_ne_printed_thm1 :
    unifiedQGenocchiPoly 1 1 (1 / 2) 1 1 2 1 ≠
      ∑ l ∈ Finset.range 2,
        (Nat.choose 1 l : ℂ) * (((1 / 2 : ℝ) ^ ((l : ℝ) * 1) : ℝ) : ℂ) *
          unifiedQGenocchiNumber l 1 (1 / 2) 1 2 1 * (Real.qBracket (1 / 2) 1 : ℂ) ^ (1 - l) := by
  rw [unifiedQGenocchiPoly_one_one, Finset.sum_range_succ, Finset.sum_range_one]
  rw [unifiedQGenocchiNumber_eq_zero_of_lt (by norm_num : 0 < 1), unifiedQGenocchiNumber_def,
    unifiedQGenocchiPoly_one_one]
  norm_num

/-- Counterexample refuting the printed umbral shift identity (which omits both $q^{-kx}$ and
$q^{lx}$) at $n = 2, k = 1, q = 1/2, x = 1, a = 2, b = 1, \beta = 1$ (giving $-8/3 \neq -10/3$). -/
theorem unifiedQGenocchiPoly_ne_printed_cor1 :
    unifiedQGenocchiPoly 2 1 (1 / 2) 1 1 2 1 ≠
      ∑ l ∈ Finset.range 3,
        (Nat.choose 2 l : ℂ) * unifiedQGenocchiNumber l 1 (1 / 2) 1 2 1 *
          (Real.qBracket (1 / 2) 1 : ℂ) ^ (2 - l) := by
  have hS10 : unifiedQGenocchiNumber 1 1 (1 / 2) 1 2 1 = -1 := by
    rw [unifiedQGenocchiNumber_def, unifiedQGenocchiPoly_one_one]
  have hS20 : unifiedQGenocchiNumber 2 1 (1 / 2) 1 2 1 = -(4 / 3 : ℂ) := by
    rw [unifiedQGenocchiNumber_def, unifiedQGenocchiPoly_def]
    have hterm : ∀ m : ℕ,
        unifiedWeight 1 2 1 m * (Real.qBracket (1 / 2) ((m : ℝ) + 0) : ℂ) ^ (2 - 1) =
          ((1 / 2 : ℂ) ^ m - (1 / 4 : ℂ) ^ m) := by
      intro m
      rw [unifiedWeight_def, add_zero, pow_one, qBracket_eq_div_of_ne_one (by norm_num),
        Real.rpow_natCast]
      have hq : ((1 / 2 : ℂ) ^ m) * ((1 / 2 : ℂ) ^ m) = (1 / 4 : ℂ) ^ m := by
        rw [← mul_pow]; norm_num
      simp only [Complex.cpow_one, one_div, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
      calc (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ m * ((1 - (2 : ℂ)⁻¹ ^ m) / (1 - (2 : ℂ)⁻¹))
          = (2 : ℂ)⁻¹ ^ m - (2 : ℂ)⁻¹ ^ m * (2 : ℂ)⁻¹ ^ m := by ring
        _ = (2 : ℂ)⁻¹ ^ m - (4 : ℂ)⁻¹ ^ m := by
            simpa [one_div] using congr_arg ((2 : ℂ)⁻¹ ^ m - ·) hq
    simp_rw [hterm]
    have h1 : Summable (fun m : ℕ ↦ (1 / 2 : ℂ) ^ m) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have h2 : Summable (fun m : ℕ ↦ (1 / 4 : ℂ) ^ m) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    rw [Summable.tsum_sub h1 h2, tsum_geometric_of_norm_lt_one (by norm_num),
      tsum_geometric_of_norm_lt_one (by norm_num)]
    norm_num [Nat.descFactorial]
  have hS21 : unifiedQGenocchiPoly 2 1 (1 / 2) 1 1 2 1 = -(8 / 3 : ℂ) := by
    rw [unifiedQGenocchiPoly_eq_q_shift_sum 2 (by norm_num) (by norm_num) 1 1 (by norm_num)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [unifiedQGenocchiNumber_eq_zero_of_lt (by norm_num : 0 < 1), hS10, hS20]
    norm_num [Real.rpow_two]
  rw [hS21, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [unifiedQGenocchiNumber_eq_zero_of_lt (by norm_num : 0 < 1), hS10, hS20]
  norm_num

/-- Explicit factorial-series formula for `unifiedQGenocchiPoly` when $k \le n$. -/
theorem unifiedQGenocchiPoly_eq_factorial_div_tsum {n k : ℕ} (hkn : k ≤ n) (β : ℂ) (q x : ℝ)
    (a b : ℝ) :
    unifiedQGenocchiPoly n β q x k a b =
      -((n.factorial : ℂ) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) / ((n - k).factorial : ℂ)) *
        ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ (n - k) := by
  rw [unifiedQGenocchiPoly_def]
  have hfact : (n.factorial : ℂ) = (Nat.descFactorial n k : ℂ) * ((n - k).factorial : ℂ) := by
    have hnat : n.factorial = Nat.descFactorial n k * (n - k).factorial := by
      rw [mul_comm, Nat.factorial_mul_descFactorial hkn]
    exact_mod_cast hnat
  have hne : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
  rw [hfact]; field_simp [hne]

end ShiftAndFactorialIdentities

section ClosedFormAndSymmetry

private lemma descFactorial_mul_choose_eq_factorial_mul_choose {n k l : ℕ} (hkl : k ≤ l)
    (hln : l ≤ n) :
    Nat.descFactorial n k * (n - k).choose (l - k) =
      k.factorial * n.choose l * l.choose k := by
  rw [descFactorial_mul_choose_eq hkl hln]
  have h1 : l.choose k * k.factorial = Nat.descFactorial l k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  calc n.choose l * Nat.descFactorial l k
      = n.choose l * (l.choose k * k.factorial) := by rw [h1]
    _ = k.factorial * n.choose l * l.choose k := by ring

/-- Repaired closed-form finite-sum evaluation of `unifiedQGenocchiPoly` for all
$n, k \in \mathbb{N}$, $0 < q < 1$, $a^b \neq 0$, and $\|\beta^b / a^b\| < 1$. -/
theorem unifiedQGenocchiPoly_eq_closedForm (n : ℕ) {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℝ) (k : ℕ) {a b : ℝ} (ha : (a : ℂ) ^ (b : ℂ) ≠ 0)
    (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    unifiedQGenocchiPoly n β q x k a b = unifiedQGenocchiClosedForm n β q x k a b := by
  by_cases hnk : n < k
  · rw [unifiedQGenocchiPoly_eq_zero_of_lt hnk, unifiedQGenocchiClosedForm_eq_zero_of_lt hnk]
  · have hkn : k ≤ n := not_lt.mp hnk
    set r : ℂ := β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)
    rw [unifiedQGenocchiPoly_def, unifiedQGenocchiClosedForm_def]
    have hterm : ∀ m : ℕ,
        unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ (n - k) =
          ∑ j ∈ Finset.range (n - k + 1),
            ((1 - (q : ℂ))⁻¹) ^ (n - k) * ((a : ℂ) ^ (b : ℂ))⁻¹ *
              ((n - k).choose j : ℂ) * (-1 : ℂ) ^ j * ((q ^ x : ℝ) : ℂ) ^ j *
              (r * (q : ℂ) ^ j) ^ m := by
      intro m
      have hqb : (Real.qBracket q ((m : ℝ) + x) : ℂ) =
          (1 - (q : ℂ))⁻¹ * (-(((q ^ x : ℝ) : ℂ) * (q : ℂ) ^ m) + 1) := by
        rw [qBracket_eq_div_of_ne_one hq1.ne, Real.rpow_add hq0, Real.rpow_natCast]
        push_cast; ring
      rw [hqb, mul_pow, add_pow, unifiedWeight_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_pow, mul_pow, mul_pow, one_pow, mul_one, ← pow_mul, mul_comm m j, pow_mul]
      simp only [r]; ring
    simp_rw [hterm]
    have hnorm_rq : ∀ j : ℕ, ‖r * (q : ℂ) ^ j‖ < 1 := by
      intro j
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc ‖r‖ * q ^ j ≤ ‖r‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) (norm_nonneg _)
        _ = ‖r‖ := mul_one _
        _ < 1 := hr
    have hsumm : ∀ j ∈ Finset.range (n - k + 1),
        Summable (fun m : ℕ ↦
          ((1 - (q : ℂ))⁻¹) ^ (n - k) * ((a : ℂ) ^ (b : ℂ))⁻¹ *
            ((n - k).choose j : ℂ) * (-1 : ℂ) ^ j * ((q ^ x : ℝ) : ℂ) ^ j *
            (r * (q : ℂ) ^ j) ^ m) :=
      fun j _ ↦ (summable_geometric_of_norm_lt_one (hnorm_rq j)).mul_left _
    rw [Summable.tsum_finsetSum hsumm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + k)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
      (fun j1 _ j2 _ heq ↦ by omega)
      (fun l hl ↦ ⟨l - k, by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega,
        Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1⟩)
      (fun j hj ↦ ?_)
    have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk_le : j + k ≤ n := by omega
    rw [Nat.add_sub_cancel, tsum_mul_left, tsum_geometric_of_norm_lt_one (hnorm_rq j)]
    have hden : -(((a : ℂ) ^ (b : ℂ))⁻¹ * (1 - r * (q : ℂ) ^ j)⁻¹) =
        (β ^ (b : ℂ) * (q : ℂ) ^ j - (a : ℂ) ^ (b : ℂ))⁻¹ := by
      rw [← mul_inv, ← inv_neg]
      congr 1
      simp only [r]
      field_simp [ha]
      ring
    have hcomb : (Nat.descFactorial n k : ℂ) * ((n - k).choose j : ℂ) =
        (k.factorial : ℂ) * (n.choose (j + k) : ℂ) * ((j + k).choose k : ℂ) := by
      have h := descFactorial_mul_choose_eq_factorial_mul_choose (Nat.le_add_left k j) hjk_le
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h
    calc -((Nat.descFactorial n k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
          (((1 - (q : ℂ))⁻¹) ^ (n - k) * ((a : ℂ) ^ (b : ℂ))⁻¹ *
            ((n - k).choose j : ℂ) * (-1 : ℂ) ^ j * ((q ^ x : ℝ) : ℂ) ^ j *
            (1 - r * (q : ℂ) ^ j)⁻¹)
        = ((Nat.descFactorial n k : ℂ) * ((n - k).choose j : ℂ)) *
            (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * ((1 - (q : ℂ))⁻¹) ^ (n - k) *
            (-1 : ℂ) ^ j * ((q ^ x : ℝ) : ℂ) ^ j *
            (-(((a : ℂ) ^ (b : ℂ))⁻¹ * (1 - r * (q : ℂ) ^ j)⁻¹)) := by ring
      _ = ((k.factorial : ℂ) * (n.choose (j + k) : ℂ) * ((j + k).choose k : ℂ)) *
            (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * ((1 - (q : ℂ))⁻¹) ^ (n - k) *
            (-1 : ℂ) ^ j * ((q ^ x : ℝ) : ℂ) ^ j *
            (β ^ (b : ℂ) * (q : ℂ) ^ j - (a : ℂ) ^ (b : ℂ))⁻¹ := by rw [hcomb, hden]
      _ = (k.factorial : ℂ) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
            ((1 - (q : ℂ))⁻¹) ^ (n - k) *
            ((n.choose (j + k) : ℂ) * ((j + k).choose k : ℂ) * (-1 : ℂ) ^ j *
              ((q ^ x : ℝ) : ℂ) ^ j *
              (β ^ (b : ℂ) * (q : ℂ) ^ j - (a : ℂ) ^ (b : ℂ))⁻¹) := by ring

/-- Counterexample refuting the printed closed-form formula (which retains a redundant factor
$a^{-b}$) at $n = 1, k = 1, q = 1/2, x = 0, a = 2, b = 1, \beta = 1$ (giving $-1 \neq -1/2$). -/
theorem unifiedQGenocchiPoly_ne_printed_thm3 :
    unifiedQGenocchiPoly 1 1 (1 / 2) 0 1 2 1 ≠
      ((1 : ℕ).factorial : ℂ) * (Real.qBracket (1 / 2) 2 : ℂ) ^ (1 - (1 : ℤ)) /
          ((2 : ℂ) ^ (1 : ℂ)) * ((1 - ((1 / 2 : ℝ) : ℂ))⁻¹) ^ (1 - 1) *
        ∑ l ∈ Finset.Icc 1 1,
          (Nat.choose 1 l : ℂ) * (Nat.choose l 1 : ℂ) * (-1 : ℂ) ^ (l - 1) *
            (((1 / 2 : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) ^ (l - 1) *
            ((1 : ℂ) ^ (1 : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (l - 1) - (2 : ℂ) ^ (1 : ℂ))⁻¹ := by
  rw [unifiedQGenocchiPoly_one_one]; norm_num

private lemma inv_cpow_eq_cpow_inv {z : ℂ} {b : ℝ}
    (hb : z.arg ≠ Real.pi ∨ ∃ m : ℤ, b = m) :
    z⁻¹ ^ (b : ℂ) = (z ^ (b : ℂ))⁻¹ := by
  rcases hb with harg | ⟨m, rfl⟩
  · rw [Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h harg]
  · rw [Complex.ofReal_intCast, Complex.cpow_intCast, Complex.cpow_intCast, inv_zpow]

/-- Repaired reflection symmetry for `unifiedQGenocchiClosedForm` under
$(x, \beta, q, a) \mapsto (1 - x, \beta^{-1}, q^{-1}, a^{-1})$, replacing the printed factor
$a^{3b}$ by $a^b$. -/
theorem unifiedQGenocchiClosedForm_symm (n : ℕ) {β : ℂ} (hβ : β ≠ 0) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≠ 1) (x : ℝ) (k : ℕ) {a b : ℝ} (ha0 : 0 < a)
    (hβarg : β.arg ≠ Real.pi ∨ ∃ m : ℤ, b = m)
    (hden : ∀ l ∈ Finset.Icc k n, β ^ (b : ℂ) * (q : ℂ) ^ (l - k) ≠ (a : ℂ) ^ (b : ℂ)) :
    unifiedQGenocchiClosedForm n β⁻¹ q⁻¹ (1 - x) k a⁻¹ b =
      (-1 : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) * (q : ℂ) ^ ((n : ℤ) - 1) *
        (a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ) * unifiedQGenocchiClosedForm n β q x k a b := by
  by_cases hnk : n < k
  · rw [unifiedQGenocchiClosedForm_eq_zero_of_lt hnk, unifiedQGenocchiClosedForm_eq_zero_of_lt hnk,
      mul_zero]
  · have hkn : k ≤ n := not_lt.mp hnk
    rw [unifiedQGenocchiClosedForm_def, unifiedQGenocchiClosedForm_def]
    have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by
      intro h0; exact hq1 (Complex.ofReal_injective (sub_eq_zero.mp h0).symm)
    have hq2_inv : (Real.qBracket q⁻¹ 2 : ℂ) ^ (1 - (k : ℤ)) =
        (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * (q : ℂ) ^ ((k : ℤ) - 1) := by
      have h1 : (Real.qBracket q⁻¹ 2 : ℂ) = (Real.qBracket q 2 : ℂ) * (q : ℂ)⁻¹ := by
        rw [real_qBracket_two, real_qBracket_two]; push_cast; field_simp [hqC]; ring
      rw [h1, mul_zpow, inv_zpow, ← zpow_neg, neg_sub]
    have h1qi : ((1 - ((q⁻¹ : ℝ) : ℂ))⁻¹) ^ (n - k) =
        (-1 : ℂ) ^ (n - k) * (q : ℂ) ^ (n - k) * ((1 - (q : ℂ))⁻¹) ^ (n - k) := by
      have h1 : (1 - ((q⁻¹ : ℝ) : ℂ))⁻¹ = (-1 : ℂ) * (q : ℂ) * (1 - (q : ℂ))⁻¹ := by
        have hmul : (1 - ((q⁻¹ : ℝ) : ℂ)) * ((-1 : ℂ) * (q : ℂ) * (1 - (q : ℂ))⁻¹) = 1 := by
          push_cast
          have hq1_mul : (1 - (q : ℂ)⁻¹) * (-1 * (q : ℂ)) = 1 - (q : ℂ) := by
            field_simp [hqC]; ring
          calc (1 - (q : ℂ)⁻¹) * (-1 * (q : ℂ) * (1 - (q : ℂ))⁻¹)
              = (1 - (q : ℂ)⁻¹) * (-1 * (q : ℂ)) * (1 - (q : ℂ))⁻¹ := by ring
            _ = (1 - (q : ℂ)) * (1 - (q : ℂ))⁻¹ := by rw [hq1_mul]
            _ = 1 := mul_inv_cancel₀ h1q
        exact inv_eq_of_mul_eq_one_right hmul
      rw [h1, mul_pow, mul_pow]
    have ha_inv : ((a⁻¹ : ℝ) : ℂ) ^ (b : ℂ) = ((a : ℂ) ^ (b : ℂ))⁻¹ := by
      rw [Complex.ofReal_inv]
      refine inv_cpow_eq_cpow_inv (Or.inl ?_)
      rw [Complex.arg_ofReal_of_nonneg ha0.le]; exact Real.pi_ne_zero.symm
    have hβ_inv : β⁻¹ ^ (b : ℂ) = (β ^ (b : ℂ))⁻¹ := inv_cpow_eq_cpow_inv hβarg
    have ha_cpow_ne : (a : ℂ) ^ (b : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ha0.ne'))
    have hβ_cpow_ne : β ^ (b : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hβ)
    have hsum :
        ∑ l ∈ Finset.Icc k n,
          (n.choose l : ℂ) * (l.choose k : ℂ) * (-1 : ℂ) ^ (l - k) *
            (((q⁻¹) ^ (1 - x) : ℝ) : ℂ) ^ (l - k) *
            (β⁻¹ ^ (b : ℂ) * ((q⁻¹ : ℝ) : ℂ) ^ (l - k) - ((a⁻¹ : ℝ) : ℂ) ^ (b : ℂ))⁻¹ =
        (-(a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ)) *
          ∑ l ∈ Finset.Icc k n,
            (n.choose l : ℂ) * (l.choose k : ℂ) * (-1 : ℂ) ^ (l - k) *
              ((q ^ x : ℝ) : ℂ) ^ (l - k) *
              (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hql_ne : (q : ℂ) ^ (l - k) ≠ 0 := pow_ne_zero _ hqC
      have hdl : β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (hden l hl)
      have hqx : (((q⁻¹) ^ (1 - x) : ℝ) : ℂ) ^ (l - k) =
          ((q ^ x : ℝ) : ℂ) ^ (l - k) * ((q : ℂ) ^ (l - k))⁻¹ := by
        have h1 : (q⁻¹) ^ (1 - x) = q ^ x * q⁻¹ := by
          rw [Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le, neg_sub, Real.rpow_sub hq0,
            Real.rpow_one, div_eq_mul_inv]
        rw [h1, Complex.ofReal_mul, Complex.ofReal_inv, mul_pow, inv_pow]
      have hinv_den :
          (β⁻¹ ^ (b : ℂ) * ((q⁻¹ : ℝ) : ℂ) ^ (l - k) - ((a⁻¹ : ℝ) : ℂ) ^ (b : ℂ))⁻¹ =
            -(a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ) * (q : ℂ) ^ (l - k) *
              (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹ := by
        rw [ha_inv, hβ_inv, Complex.ofReal_inv, inv_pow]
        refine inv_eq_of_mul_eq_one_right ?_
        have hmul :
            ((β ^ (b : ℂ))⁻¹ * ((q : ℂ) ^ (l - k))⁻¹ - ((a : ℂ) ^ (b : ℂ))⁻¹) *
              (-(a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ) * (q : ℂ) ^ (l - k)) =
            β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ) := by
          field_simp [ha_cpow_ne, hβ_cpow_ne, hql_ne]; ring
        calc ((β ^ (b : ℂ))⁻¹ * ((q : ℂ) ^ (l - k))⁻¹ - ((a : ℂ) ^ (b : ℂ))⁻¹) *
              (-(a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ) * (q : ℂ) ^ (l - k) *
                (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹)
            = (((β ^ (b : ℂ))⁻¹ * ((q : ℂ) ^ (l - k))⁻¹ - ((a : ℂ) ^ (b : ℂ))⁻¹) *
                (-(a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ) * (q : ℂ) ^ (l - k))) *
              (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹ := by ring
          _ = (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ)) *
                (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹ := by rw [hmul]
          _ = 1 := mul_inv_cancel₀ hdl
      rw [hqx, hinv_den]; field_simp [hql_ne]
    have hqexp : (q : ℂ) ^ ((k : ℤ) - 1) * (q : ℂ) ^ (n - k) = (q : ℂ) ^ ((n : ℤ) - 1) := by
      rw [← zpow_natCast (q : ℂ) (n - k), ← zpow_add₀ hqC]; congr 1; omega
    have hsign : (-1 : ℂ) ^ (n - k) * (-1 : ℂ) = (-1 : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) := by
      have h1 : (-1 : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) =
          (-1 : ℂ) ^ ((n - k : ℕ) : ℤ) * (-1 : ℂ) ^ (-1 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; omega
      rw [h1, zpow_natCast, zpow_neg_one, inv_neg, inv_one]
    rw [hq2_inv, h1qi, hsum]
    calc (k.factorial : ℂ) *
            ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * (q : ℂ) ^ ((k : ℤ) - 1)) *
            ((-1 : ℂ) ^ (n - k) * (q : ℂ) ^ (n - k) * ((1 - (q : ℂ))⁻¹) ^ (n - k)) *
            (-(a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ) *
              ∑ l ∈ Finset.Icc k n,
                (n.choose l : ℂ) * (l.choose k : ℂ) * (-1 : ℂ) ^ (l - k) *
                  ((q ^ x : ℝ) : ℂ) ^ (l - k) *
                  (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹)
        = ((-1 : ℂ) ^ (n - k) * (-1 : ℂ)) * ((q : ℂ) ^ ((k : ℤ) - 1) * (q : ℂ) ^ (n - k)) *
            (a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ) *
            ((k.factorial : ℂ) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
              ((1 - (q : ℂ))⁻¹) ^ (n - k) *
              ∑ l ∈ Finset.Icc k n,
                (n.choose l : ℂ) * (l.choose k : ℂ) * (-1 : ℂ) ^ (l - k) *
                  ((q ^ x : ℝ) : ℂ) ^ (l - k) *
                  (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹) := by ring
      _ = (-1 : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) * (q : ℂ) ^ ((n : ℤ) - 1) *
            (a : ℂ) ^ (b : ℂ) * β ^ (b : ℂ) *
            ((k.factorial : ℂ) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
              ((1 - (q : ℂ))⁻¹) ^ (n - k) *
              ∑ l ∈ Finset.Icc k n,
                (n.choose l : ℂ) * (l.choose k : ℂ) * (-1 : ℂ) ^ (l - k) *
                  ((q ^ x : ℝ) : ℂ) ^ (l - k) *
                  (β ^ (b : ℂ) * (q : ℂ) ^ (l - k) - (a : ℂ) ^ (b : ℂ))⁻¹) := by
          rw [hsign, hqexp]

/-- Counterexample refuting the printed reflection symmetry (which has $a^{3b}$ in place of $a^b$)
at $n = 1, k = 1, q = 1/2, x = 0, a = 2, b = 1, \beta = 1$ (giving $2 \neq 8$). -/
theorem unifiedQGenocchiClosedForm_ne_printed_thm4 :
    unifiedQGenocchiClosedForm 1 (1 : ℂ)⁻¹ (1 / 2 : ℝ)⁻¹ (1 - 0) 1 (2 : ℝ)⁻¹ 1 ≠
      (-1 : ℂ) ^ ((1 : ℤ) - (1 : ℤ) - 1) * ((1 / 2 : ℝ) : ℂ) ^ ((1 : ℤ) - 1) *
        (2 : ℂ) ^ (3 * (1 : ℂ)) * (1 : ℂ) ^ (1 : ℂ) *
        unifiedQGenocchiClosedForm 1 1 (1 / 2) 0 1 2 1 := by
  rw [unifiedQGenocchiClosedForm_def, unifiedQGenocchiClosedForm_def]; norm_num

end ClosedFormAndSymmetry

section DifferenceAndUmbralRecurrences

/-- Repaired difference identity for `unifiedQGenocchiGenFun`, restoring the exponent $b$
on $\beta / a$ and the positive sign on the right-hand side. -/
theorem unifiedQGenocchiGenFun_shift {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ)
    {a b : ℝ} (ha : (a : ℂ) ^ (b : ℂ) ≠ 0) (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1)
    (t : ℂ) :
    (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) * unifiedQGenocchiGenFun β q 1 k a b t -
        unifiedQGenocchiGenFun β q 0 k a b t =
      (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) / (a : ℂ) ^ (b : ℂ) * t ^ k := by
  have hs0 := summable_unifiedQGenocchiGenFun_term hq0 hq1 0 hr t
  rw [unifiedQGenocchiGenFun_def, unifiedQGenocchiGenFun_def, hs0.tsum_eq_zero_add]
  have hshift : ∀ m : ℕ,
      unifiedWeight β a b (m + 1) *
          Complex.exp ((Real.qBracket q (((m + 1 : ℕ) : ℝ) + 0) : ℂ) * t) =
        (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) *
          (unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + 1) : ℂ) * t)) := by
    intro m
    rw [unifiedWeight_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_zero]; ring
  simp_rw [hshift, tsum_mul_left]
  simp only [unifiedWeight_zero, Nat.cast_zero, add_zero, Real.qBracket_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one]
  set S : ℂ :=
    ∑' m : ℕ, unifiedWeight β a b m * Complex.exp ((Real.qBracket q ((m : ℝ) + 1) : ℂ) * t)
  field_simp [ha]; ring

/-- Repaired difference recurrence between `unifiedQGenocchiNumber` and
`unifiedQGenocchiPoly` at $x = 1$. -/
theorem unifiedQGenocchiNumber_sub_mul_one (n : ℕ) {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) {a b : ℝ} (ha : (a : ℂ) ^ (b : ℂ) ≠ 0)
    (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    unifiedQGenocchiNumber n β q k a b -
        (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) * unifiedQGenocchiPoly n β q 1 k a b =
      if n = k then -((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) / (a : ℂ) ^ (b : ℂ) *
        (k.factorial : ℂ)) else 0 := by
  have hs0 := summable_unifiedQGenocchiPoly_term n hq0 hq1 0 k hr
  rw [unifiedQGenocchiNumber_def, unifiedQGenocchiPoly_def, unifiedQGenocchiPoly_def,
    hs0.tsum_eq_zero_add]
  have hshift : ∀ m : ℕ,
      unifiedWeight β a b (m + 1) * (Real.qBracket q (((m + 1 : ℕ) : ℝ) + 0) : ℂ) ^ (n - k) =
        (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) *
          (unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + 1) : ℂ) ^ (n - k)) := by
    intro m
    rw [unifiedWeight_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_zero]; ring
  simp_rw [hshift, tsum_mul_left]
  simp only [unifiedWeight_zero, Nat.cast_zero, add_zero, Real.qBracket_zero, Complex.ofReal_zero]
  have hlhs :
      -((Nat.descFactorial n k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
          (((a : ℂ) ^ (b : ℂ))⁻¹ * (0 : ℂ) ^ (n - k) +
            (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) *
              ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + 1) : ℂ) ^ (n - k)) -
        (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) *
          (-((Nat.descFactorial n k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
            ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + 1) : ℂ) ^ (n - k)) =
      -((Nat.descFactorial n k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
        ((a : ℂ) ^ (b : ℂ))⁻¹ * (0 : ℂ) ^ (n - k) := by ring
  rw [hlhs]
  by_cases hnk : n = k
  · subst hnk
    simp only [↓reduceIte, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    field_simp [ha]
  · simp only [hnk, ↓reduceIte]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hgt), mul_zero]

/-- Repaired umbral recurrence for `unifiedQGenocchiNumber`. -/
theorem unifiedQGenocchiNumber_sub_umbral_sum (n : ℕ) {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) {a b : ℝ} (ha : (a : ℂ) ^ (b : ℂ) ≠ 0)
    (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    unifiedQGenocchiNumber n β q k a b -
        (β ^ (b : ℂ) / ((a : ℂ) ^ (b : ℂ) * (q : ℂ) ^ k)) *
          (∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℂ) * (q : ℂ) ^ l * unifiedQGenocchiNumber l β q k a b) =
      if n = k then -((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) / (a : ℂ) ^ (b : ℂ) *
        (k.factorial : ℂ)) else 0 := by
  rw [← unifiedQGenocchiNumber_sub_mul_one n hq0 hq1 k ha hr]
  congr 1
  rw [unifiedQGenocchiPoly_eq_q_shift_sum n hq0 hq1 1 k hr]
  have hqk : ((q ^ (-(k : ℝ) * 1) : ℝ) : ℂ) = ((q : ℂ) ^ k)⁻¹ := by
    rw [mul_one, Real.rpow_neg hq0.le, Real.rpow_natCast]; push_cast; rfl
  have hsum :
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℂ) * ((q ^ ((l : ℝ) * 1) : ℝ) : ℂ) *
          unifiedQGenocchiNumber l β q k a b * (Real.qBracket q 1 : ℂ) ^ (n - l) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℂ) * (q : ℂ) ^ l * unifiedQGenocchiNumber l β q k a b := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_one, Real.rpow_natCast, Real.qBracket_one]; push_cast; ring
  rw [hqk, hsum]; ring

/-- Counterexample refuting the sign in the printed difference recurrence at
$n = 1, k = 1, q = 1/2, a = 2, b = 1, \beta = 1$ (giving $-1/2 \neq 1/2$). -/
theorem unifiedQGenocchiNumber_ne_printed_thm5_sign :
    unifiedQGenocchiNumber 1 1 (1 / 2) 1 2 1 -
        ((1 : ℂ) / (2 : ℂ)) * unifiedQGenocchiPoly 1 1 (1 / 2) 1 1 2 1 ≠
      (Real.qBracket (1 / 2) 2 : ℂ) ^ (1 - (1 : ℤ)) / ((2 : ℂ) ^ (1 : ℂ)) *
        ((1 : ℕ).factorial : ℂ) := by
  rw [unifiedQGenocchiNumber_def, unifiedQGenocchiPoly_one_one, unifiedQGenocchiPoly_one_one]
  norm_num

/-- Counterexample refuting the omitted exponent $b$ in the printed difference recurrence at
$n = 1, k = 1, q = 1/2, a = 2, b = 2, \beta = 1$ (giving $-1/6 \neq 1/4$ and $-1/6 \neq -1/4$). -/
theorem unifiedQGenocchiNumber_ne_printed_thm5_exp :
    unifiedQGenocchiNumber 1 1 (1 / 2) 1 2 2 -
          ((1 : ℂ) / (2 : ℂ)) * unifiedQGenocchiPoly 1 1 (1 / 2) 1 1 2 2 ≠
        (Real.qBracket (1 / 2) 2 : ℂ) ^ (1 - (1 : ℤ)) / ((2 : ℂ) ^ (2 : ℂ)) *
          ((1 : ℕ).factorial : ℂ) ∧
    unifiedQGenocchiNumber 1 1 (1 / 2) 1 2 2 -
          ((1 : ℂ) / (2 : ℂ)) * unifiedQGenocchiPoly 1 1 (1 / 2) 1 1 2 2 ≠
        -((Real.qBracket (1 / 2) 2 : ℂ) ^ (1 - (1 : ℤ)) / ((2 : ℂ) ^ (2 : ℂ)) *
          ((1 : ℕ).factorial : ℂ)) := by
  have hval : ∀ x : ℝ, unifiedQGenocchiPoly 1 1 (1 / 2) x 1 2 2 = -(1 / 3 : ℂ) := by
    intro x
    rw [unifiedQGenocchiPoly_def]
    have hterm : ∀ m : ℕ,
        unifiedWeight 1 2 2 m * (Real.qBracket (1 / 2) ((m : ℝ) + x) : ℂ) ^ (1 - 1) =
          (4 : ℂ)⁻¹ * ((4 : ℂ)⁻¹) ^ m := fun m ↦ by
      rw [unifiedWeight_def, Nat.sub_self, pow_zero, mul_one]; norm_num
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(4 : ℂ)⁻¹‖ < 1)]
    norm_num
  rw [unifiedQGenocchiNumber_def, hval 0, hval 1]
  constructor <;> norm_num

/-- Counterexample refuting the printed umbral recurrence at
$n = 1, k = 1, q = 1/2, a = 2, b = 1, \beta = 1$ (giving $-1/2 \neq 1/2$). -/
theorem unifiedQGenocchiNumber_ne_printed_cor2 :
    unifiedQGenocchiNumber 1 1 (1 / 2) 1 2 1 -
        ((1 : ℂ) / ((2 : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ 1)) *
          (∑ l ∈ Finset.range 2,
            (Nat.choose 1 l : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ l *
              unifiedQGenocchiNumber l 1 (1 / 2) 1 2 1) ≠
      (Real.qBracket (1 / 2) 2 : ℂ) ^ (1 - (1 : ℤ)) / ((2 : ℂ) ^ (1 : ℂ)) *
        ((1 : ℕ).factorial : ℂ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [unifiedQGenocchiNumber_eq_zero_of_lt (by norm_num : 0 < 1), unifiedQGenocchiNumber_def,
    unifiedQGenocchiPoly_one_one]
  norm_num

end DifferenceAndUmbralRecurrences

section DistributionFormula

private lemma pow_cpow_eq_cpow_pow {z : ℂ} {d : ℕ} (hd : 1 ≤ d) {b : ℝ}
    (hz : z = 0 ∨ (∃ m : ℤ, b = m) ∨ (-Real.pi < (d : ℝ) * z.arg ∧ (d : ℝ) * z.arg ≤ Real.pi)) :
    (z ^ d) ^ (b : ℂ) = (z ^ (b : ℂ)) ^ d := by
  have hd0 : d ≠ 0 := by omega
  rcases hz with rfl | ⟨m, rfl⟩ | harg
  · rw [zero_pow hd0]
    by_cases hb : (b : ℂ) = 0
    · rw [hb, Complex.cpow_zero, one_pow]
    · rw [Complex.zero_cpow hb, zero_pow hd0]
  · rw [Complex.ofReal_intCast, Complex.cpow_intCast, Complex.cpow_intCast, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · by_cases hz0 : z = 0
    · subst hz0; rw [zero_pow hd0]
      by_cases hb : (b : ℂ) = 0
      · rw [hb, Complex.cpow_zero, one_pow]
      · rw [Complex.zero_cpow hb, zero_pow hd0]
    · have hzd0 : z ^ d ≠ 0 := pow_ne_zero d hz0
      have hlog : Complex.log (z ^ d) = (d : ℂ) * Complex.log z := by
        have hexp : Complex.exp ((d : ℂ) * Complex.log z) = z ^ d := by
          rw [Complex.exp_nat_mul, Complex.exp_log hz0]
        rw [← hexp, Complex.log_exp]
        · simpa [Complex.log_im] using harg.1
        · simpa [Complex.log_im] using harg.2
      rw [Complex.cpow_def_of_ne_zero hzd0, Complex.cpow_def_of_ne_zero hz0, hlog,
        ← Complex.exp_nat_mul]
      congr 1; ring

private lemma tsum_nat_div_mod {f : ℕ → ℂ} (hf : Summable f) {d : ℕ} (hd : 1 ≤ d) :
    ∑' m : ℕ, f m = ∑ l ∈ Finset.range d, ∑' j : ℕ, f (j * d + l) := by
  have hd_pos : 0 < d := hd
  let e : ℕ × Fin d ≃ ℕ :=
    { toFun := fun p ↦ p.1 * d + p.2.val
      invFun := fun m ↦ (m / d, ⟨m % d, Nat.mod_lt m hd_pos⟩)
      left_inv := fun ⟨j, ⟨l, hl⟩⟩ ↦ by
        ext
        · simp only [Nat.mul_add_div hd_pos, mul_comm j d, Nat.div_eq_of_lt hl, add_zero]
        · simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
      right_inv := fun m ↦ Nat.div_add_mod' m d }
  have hfe : Summable (fun p : Fin d × ℕ ↦ f (e (p.2, p.1))) :=
    (hf.comp_injective e.injective).comp_injective (Equiv.prodComm (Fin d) ℕ).injective
  rw [← e.tsum_eq f]
  have hswap : ∑' p : ℕ × Fin d, f (e p) = ∑' p : Fin d × ℕ, f (e (p.2, p.1)) :=
    ((Equiv.prodComm (Fin d) ℕ).tsum_eq (fun p : ℕ × Fin d ↦ f (e p))).symm
  rw [hswap, hfe.tsum_prod, tsum_fintype]
  simpa [e] using Fin.sum_univ_eq_sum_range (fun l ↦ ∑' j : ℕ, f (j * d + l)) d

/-- Repaired distribution formula for `unifiedQGenocchiPoly`, restoring the prefactor
$(a^b)^{d - 1}$. -/
theorem unifiedQGenocchiPoly_distribution (n : ℕ) {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : ℝ) (k : ℕ) {a b : ℝ} (ha0 : 0 < a) {d : ℕ} (hd : 1 ≤ d)
    (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1)
    (hβd : β = 0 ∨ (∃ m : ℤ, b = m) ∨ (-Real.pi < (d : ℝ) * β.arg ∧ (d : ℝ) * β.arg ≤ Real.pi)) :
    unifiedQGenocchiPoly n β q x k a b =
      ((a : ℂ) ^ (b : ℂ)) ^ (d - 1) *
        ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) /
          (Real.qBracket (q ^ d) 2 : ℂ) ^ (1 - (k : ℤ))) *
        (Real.qBracket q (d : ℝ) : ℂ) ^ (n - k) *
        ∑ l ∈ Finset.range d,
          (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l *
            unifiedQGenocchiPoly n (β ^ d) (q ^ d) ((x + (l : ℝ)) / (d : ℝ)) k (a ^ d) b := by
  have hd_pos : 0 < d := hd
  have hdR_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hqd0 : 0 < q ^ d := pow_pos hq0 d
  have hqd1 : q ^ d < 1 := pow_lt_one₀ hq0.le hq1 hd_pos.ne'
  have ha_cpow_ne : (a : ℂ) ^ (b : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ha0.ne'))
  have ha_pow : ((a ^ d : ℝ) : ℂ) ^ (b : ℂ) = ((a : ℂ) ^ (b : ℂ)) ^ d := by
    rw [Complex.ofReal_pow]
    refine pow_cpow_eq_cpow_pow hd (Or.inr (Or.inr ?_))
    rw [Complex.arg_ofReal_of_nonneg ha0.le, mul_zero]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hβ_pow : (β ^ d) ^ (b : ℂ) = (β ^ (b : ℂ)) ^ d := pow_cpow_eq_cpow_pow hd hβd
  have hqb_scale : ∀ (j l : ℕ),
      Real.qBracket q (((j * d + l : ℕ) : ℝ) + x) =
        Real.qBracket q (d : ℝ) * Real.qBracket (q ^ d) ((j : ℝ) + (x + (l : ℝ)) / (d : ℝ)) := by
    intro j l
    rw [qBracket_eq_div_of_ne_one hq1.ne, qBracket_eq_div_of_ne_one hq1.ne,
      qBracket_eq_div_of_ne_one hqd1.ne, Real.rpow_natCast]
    have h1qd : (1 : ℝ) - q ^ d ≠ 0 := sub_ne_zero.mpr hqd1.ne'
    have hexp :
        (q ^ d) ^ ((j : ℝ) + (x + (l : ℝ)) / (d : ℝ)) = q ^ (((j * d + l : ℕ) : ℝ) + x) := by
      rw [← Real.rpow_natCast q d, ← Real.rpow_mul hq0.le]
      congr 1; push_cast; field_simp [hdR_ne]; ring
    rw [hexp]; field_simp [h1qd]
  have hw_scale : ∀ (j l : ℕ),
      unifiedWeight β a b (j * d + l) =
        ((a : ℂ) ^ (b : ℂ)) ^ (d - 1) * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l *
          unifiedWeight (β ^ d) (a ^ d) b j := by
    intro j l
    rw [unifiedWeight_def, unifiedWeight_def, ha_pow, hβ_pow, ← div_pow, pow_add, mul_comm j d,
      pow_mul]
    have hpow_d : ((a : ℂ) ^ (b : ℂ)) ^ (d - 1) * (((a : ℂ) ^ (b : ℂ)) ^ d)⁻¹ =
        ((a : ℂ) ^ (b : ℂ))⁻¹ := by
      have h1 : ((a : ℂ) ^ (b : ℂ)) ^ d = ((a : ℂ) ^ (b : ℂ)) ^ (d - 1) * (a : ℂ) ^ (b : ℂ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd]
        rw [pow_succ]
      rw [h1]
      have hne : ((a : ℂ) ^ (b : ℂ)) ^ (d - 1) ≠ 0 := pow_ne_zero _ ha_cpow_ne
      field_simp [ha_cpow_ne, hne]
    calc ((a : ℂ) ^ (b : ℂ))⁻¹ *
            (((β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ d) ^ j *
              (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l)
        = (((a : ℂ) ^ (b : ℂ)) ^ (d - 1) * (((a : ℂ) ^ (b : ℂ)) ^ d)⁻¹) *
            (((β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ d) ^ j *
              (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l) := by rw [hpow_d]
      _ = ((a : ℂ) ^ (b : ℂ)) ^ (d - 1) * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l *
            ((((a : ℂ) ^ (b : ℂ)) ^ d)⁻¹ * ((β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ d) ^ j) := by
          ring
  have hq2d_ne : (Real.qBracket (q ^ d) 2 : ℂ) ^ (1 - (k : ℤ)) ≠ 0 := by
    refine zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr ?_)
    rw [real_qBracket_two]; linarith
  have hs := summable_unifiedQGenocchiPoly_term n hq0 hq1 x k hr
  rw [unifiedQGenocchiPoly_def, tsum_nat_div_mod hs hd, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [unifiedQGenocchiPoly_def]
  have hterm : ∀ j : ℕ,
      unifiedWeight β a b (j * d + l) *
          (Real.qBracket q (((j * d + l : ℕ) : ℝ) + x) : ℂ) ^ (n - k) =
        (((a : ℂ) ^ (b : ℂ)) ^ (d - 1) * (Real.qBracket q (d : ℝ) : ℂ) ^ (n - k) *
          (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l) *
          (unifiedWeight (β ^ d) (a ^ d) b j *
            (Real.qBracket (q ^ d) ((j : ℝ) + (x + (l : ℝ)) / (d : ℝ)) : ℂ) ^ (n - k)) := by
    intro j
    rw [hw_scale j l, hqb_scale j l, Complex.ofReal_mul, mul_pow]; ring
  simp_rw [hterm, tsum_mul_left]
  set S : ℂ := ∑' j : ℕ, unifiedWeight (β ^ d) (a ^ d) b j *
    (Real.qBracket (q ^ d) ((j : ℝ) + (x + (l : ℝ)) / (d : ℝ)) : ℂ) ^ (n - k)
  have hcancel :
      ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) / (Real.qBracket (q ^ d) 2 : ℂ) ^ (1 - (k : ℤ))) *
        (Real.qBracket (q ^ d) 2 : ℂ) ^ (1 - (k : ℤ)) =
      (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) := div_mul_cancel₀ _ hq2d_ne
  calc -((Nat.descFactorial n k : ℂ)) * (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
        (((a : ℂ) ^ (b : ℂ)) ^ (d - 1) * (Real.qBracket q (d : ℝ) : ℂ) ^ (n - k) *
          (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l * S)
      = -((Nat.descFactorial n k : ℂ)) *
          (((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) /
            (Real.qBracket (q ^ d) 2 : ℂ) ^ (1 - (k : ℤ))) *
            (Real.qBracket (q ^ d) 2 : ℂ) ^ (1 - (k : ℤ))) *
          (((a : ℂ) ^ (b : ℂ)) ^ (d - 1) * (Real.qBracket q (d : ℝ) : ℂ) ^ (n - k) *
            (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l * S) := by rw [hcancel]
    _ = ((a : ℂ) ^ (b : ℂ)) ^ (d - 1) *
          ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) /
            (Real.qBracket (q ^ d) 2 : ℂ) ^ (1 - (k : ℤ))) *
          (Real.qBracket q (d : ℝ) : ℂ) ^ (n - k) *
          ((β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ l *
            (-((Nat.descFactorial n k : ℂ)) * (Real.qBracket (q ^ d) 2 : ℂ) ^ (1 - (k : ℤ)) *
              S)) := by ring

/-- Counterexample refuting the printed distribution formula (which omits $(a^b)^{d - 1}$) at
$d = 2, n = 1, k = 1, q = 1/2, x = 0, a = 2, b = 1, \beta = 1$ (giving $-1 \neq -1/2$). -/
theorem unifiedQGenocchiPoly_ne_printed_thm6 :
    unifiedQGenocchiPoly 1 1 (1 / 2) 0 1 2 1 ≠
      ((Real.qBracket (1 / 2) 2 : ℂ) ^ (1 - (1 : ℤ)) /
          (Real.qBracket ((1 / 2 : ℝ) ^ 2) 2 : ℂ) ^ (1 - (1 : ℤ))) *
        (Real.qBracket (1 / 2) (2 : ℝ) : ℂ) ^ (1 - 1) *
        ∑ l ∈ Finset.range 2,
          ((1 : ℂ) ^ (1 : ℂ) / (2 : ℂ) ^ (1 : ℂ)) ^ l *
            unifiedQGenocchiPoly 1 ((1 : ℂ) ^ 2) ((1 / 2 : ℝ) ^ 2)
              ((0 + (l : ℝ)) / (2 : ℝ)) 1 ((2 : ℝ) ^ 2) 1 := by
  have hsub : ∀ x : ℝ,
      unifiedQGenocchiPoly 1 ((1 : ℂ) ^ 2) ((1 / 2 : ℝ) ^ 2) x 1 ((2 : ℝ) ^ 2) 1 =
        -(1 / 3 : ℂ) := by
    intro x
    rw [unifiedQGenocchiPoly_def]
    have hterm : ∀ m : ℕ,
        unifiedWeight ((1 : ℂ) ^ 2) ((2 : ℝ) ^ 2) 1 m *
            (Real.qBracket ((1 / 2 : ℝ) ^ 2) ((m : ℝ) + x) : ℂ) ^ (1 - 1) =
          (4 : ℂ)⁻¹ * ((4 : ℂ)⁻¹) ^ m := fun m ↦ by
      rw [unifiedWeight_def, Nat.sub_self, pow_zero, mul_one]; norm_num
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(4 : ℂ)⁻¹‖ < 1)]
    norm_num
  rw [unifiedQGenocchiPoly_one_one, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsub, hsub]; norm_num

end DistributionFormula

end Papers.arxiv_1107_5950

