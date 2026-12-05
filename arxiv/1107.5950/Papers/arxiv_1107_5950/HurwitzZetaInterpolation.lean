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
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1107_5950.UnifiedGenocchiPreliminaries
public import Papers.arxiv_1107_5950.UnifiedQGenocchiPolynomials

import PaperLib.Analysis.MellinTransform.Asymptotics
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.MellinTransform

/-!
# Unified $q$-Extension Hurwitz-Zeta Interpolation Function

This module formalizes Section 3 of Serkan Araci, Mehmet Açikgöz, Hassan Jolany, and Jong Jin Seo,
*A Unified Generating Function of the $q$-Genocchi Polynomials with their Interpolation Functions*
(`arXiv:1107.5950v1`), constructing the unified $q$-extension Hurwitz-zeta function
`Papers.«arxiv-1107.5950».unifiedQHurwitzZeta` ($\boldsymbol{\Im}_{\beta, q}(s; x, a, b)$) and
establishing its analytic continuation, Mellin integral representation, Gamma-pole residues,
negative-integer interpolation formulas relating to `Papers.«arxiv-1107.5950».unifiedQGenocchiPoly`,
and bridges to Section 1–2:

* `unifiedQHurwitzZeta`: the $q$-Hurwitz-zeta series
  $\boldsymbol{\Im}_{\beta, q}(s; x, a, b) = [2]_q^{1 - k} \sum_{m=0}^{\infty}
  \beta^{b m} a^{-b m - b} / [m + x]_q^s$;
* `summable_unifiedQHurwitzZeta_term`, `differentiable_unifiedQHurwitzZeta`,
  `analyticOnNhd_unifiedQHurwitzZeta`: absolute convergence for all $s \in \mathbb{C}$ when
  $0 < q < 1$ and $\|\beta^b / a^b\| < 1$, and entirety on the whole complex $s$-plane whenever
  $x \notin -\mathbb{N}$ (in particular for $x > 0$);
* `hasMellin_exp_neg_qBracket`, `inv_Gamma_mul_mellin_eq_unifiedQHurwitzZeta`,
  `hasMellin_unifiedQGenocchiGenFun_neg`, `inv_Gamma_mul_mellin_unifiedQGenocchiGenFun`: derivation
  of $\boldsymbol{\Im}_{\beta, q}(s; x, a, b)$ for $\mathrm{Re}(s) > 0$ via the Mellin transform of
  `unifiedQGenocchiGenFun`;
* `tendsto_add_natCast_mul_Gamma_nhdsNE_neg`, `unifiedQHurwitzZeta_neg_nat`,
  `unifiedQHurwitzZeta_neg_nat_eq_poly_add`, `unifiedQHurwitzZeta_neg_sub_eq_poly`,
  `unifiedQHurwitzZeta_neg_one_ne_printed_thm8`: simple-pole residue $(-1)^n / n!$ of $\Gamma(s)$
  at $s = -n$, repaired negative-integer interpolation in terms of `unifiedQGenocchiPoly`, and
  counterexample at $(\beta, q, x, k, a, b) = (1, 1/2, 1, 1, 2, 1)$;
* `tendsto_unifiedQGenocchiGenFun_nhdsLT_one_eq_ozdenGenKernel`,
  `unifiedQGenocchiPoly_succ_q_neg_one_eq_kimQGenocchiSeries`,
  `unifiedQGenocchiPoly_succ_eq_hqGenocchiSeries`: cross-section bridges linking
  `unifiedQGenocchiGenFun` and `unifiedQGenocchiPoly` to Ozden's kernel and Kim's $q$-Genocchi /
  $(h, q)$-Genocchi series.

## Main declarations

All declarations live in `namespace Papers.«arxiv-1107.5950»`:

- `unifiedQHurwitzZeta`, `unifiedQHurwitzZeta_def`, `unifiedQHurwitzZeta_eq_tsum_cpow`: definition
  and literal complex-power series form of the unified $q$-Hurwitz-zeta function.
- `summable_unifiedQHurwitzZeta_term`, `differentiable_unifiedQHurwitzZeta`,
  `analyticOnNhd_unifiedQHurwitzZeta`, `differentiable_unifiedQHurwitzZeta_of_pos`,
  `analyticOnNhd_unifiedQHurwitzZeta_of_pos`: series summability and entirety on $\mathbb{C}$.
- `hasMellin_exp_neg_qBracket`, `inv_Gamma_mul_mellin_eq_unifiedQHurwitzZeta`,
  `hasMellin_unifiedQGenocchiGenFun_neg`, `inv_Gamma_mul_mellin_unifiedQGenocchiGenFun`: Mellin
  transform representation on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0\}$.
- `tendsto_add_natCast_mul_Gamma_nhdsNE_neg`, `unifiedQHurwitzZeta_neg_nat`,
  `unifiedQHurwitzZeta_neg_nat_eq_poly_add`, `unifiedQHurwitzZeta_neg_sub_eq_poly`,
  `unifiedQHurwitzZeta_neg_one_witness`, `unifiedQHurwitzZeta_zero_witness`,
  `unifiedQHurwitzZeta_neg_one_ne_printed_thm8`: Gamma residue at $-n$, repaired negative-integer
  interpolation identities, and counterexample.
- `tendsto_unifiedQGenocchiGenFun_nhdsLT_one_eq_ozdenGenKernel`,
  `unifiedQGenocchiPoly_succ_q_neg_one_eq_kimQGenocchiSeries`,
  `unifiedQGenocchiPoly_succ_eq_hqGenocchiSeries`: bridges to Ozden's generating kernel and Kim's
  $q$-Genocchi / $(h, q)$-Genocchi series.

## Source correspondence

- `unification_of_q-extension_Genocchi_polynomials.tex`
  (Section 3, `lines 492–599`, and Section 1–2 bridges):
  - Mellin transform derivation (`lines 500–520`): `hasMellin_exp_neg_qBracket`,
    `inv_Gamma_mul_mellin_eq_unifiedQHurwitzZeta`, `hasMellin_unifiedQGenocchiGenFun_neg`,
    `inv_Gamma_mul_mellin_unifiedQGenocchiGenFun`.
  - Theorem 7 / Eq. (3.1) (`lines 524–548`): `unifiedQHurwitzZeta`, `unifiedQHurwitzZeta_def`,
    `unifiedQHurwitzZeta_eq_tsum_cpow`, `summable_unifiedQHurwitzZeta_term`,
    `differentiable_unifiedQHurwitzZeta`, `analyticOnNhd_unifiedQHurwitzZeta`,
    `differentiable_unifiedQHurwitzZeta_of_pos`, `analyticOnNhd_unifiedQHurwitzZeta_of_pos`.
  - Gamma simple-pole residue (`lines 589–595`): `tendsto_add_natCast_mul_Gamma_nhdsNE_neg`.
  - Theorem 8 (`lines 550–566, 596–598`): `unifiedQHurwitzZeta_neg_nat`,
    `unifiedQHurwitzZeta_neg_nat_eq_poly_add`, `unifiedQHurwitzZeta_neg_sub_eq_poly`,
    `unifiedQHurwitzZeta_neg_one_witness`, `unifiedQHurwitzZeta_zero_witness`,
    `unifiedQHurwitzZeta_neg_one_ne_printed_thm8`.
  - Section 1–2 bridges (`lines 143–156, 206–210`):
    `tendsto_unifiedQGenocchiGenFun_nhdsLT_one_eq_ozdenGenKernel`,
    `unifiedQGenocchiPoly_succ_q_neg_one_eq_kimQGenocchiSeries`,
    `unifiedQGenocchiPoly_succ_eq_hqGenocchiSeries`.

## Formalization Notes

In `arXiv:1107.5950v1`, Section 3 (Theorem 8, `lines 550–566`), substituting $s = -n$ into
Eq. (3.1) yields $\boldsymbol{\Im}_{\beta, q}(-n; x, a, b) = [2]_q^{1 - k} \sum_{m=0}^{\infty}
\beta^{b m} a^{-b m - b} [m + x]_q^n$ (`unifiedQHurwitzZeta_neg_nat`), which equals
$-\frac{n!}{(n + k)!} S_{n + k, \beta, q}(x \mid k, a, b)$
(`unifiedQHurwitzZeta_neg_nat_eq_poly_add`; equivalently,
$\boldsymbol{\Im}_{\beta, q}(-(n - k); x, a, b) = -\frac{(n - k)!}{n!}
S_{n, \beta, q}(x \mid k, a, b)$ for $n \ge k$, `unifiedQHurwitzZeta_neg_sub_eq_poly`) rather than
$-\frac{(n - k)!}{n!} S_{n, \beta, q}(x \mid k, a, b)$ at $s = -n$. At
$(\beta, q, x, k, a, b) = (1, 1 / 2, 1, 1, 2, 1)$ and $n = 1$,
`unifiedQHurwitzZeta_neg_one_ne_printed_thm8` proves
$\boldsymbol{\Im}_{1, 1/2}(-1; 1, 2, 1) = 4 / 3 \ne 1 = -\frac{(1 - 1)!}{1!}
S_{1, 1, 1/2}(1 \mid 1, 2, 1)$. Also, in Theorem 7 (`lines 536–548`), analyticity on the whole
complex $s$-plane requires $0 < q < 1$, $\|\beta^b / a^b\| < 1$, and $x \notin -\mathbb{N}$ so that
every base $[m + x]_q$ is nonzero (`analyticOnNhd_unifiedQHurwitzZeta`).
-/

@[expose] public section

namespace Papers.arxiv_1107_5950

section Definition

/-- The unified $q$-extension Hurwitz-zeta function
$\boldsymbol{\Im}_{\beta, q}(s; x, a, b) = [2]_q^{1 - k} \sum_{m=0}^{\infty}
a^{-b} (\beta^b / a^b)^m / [m + x]_q^s$ over $\mathbb{C}$. -/
noncomputable def unifiedQHurwitzZeta (β : ℂ) (q : ℝ) (s : ℂ) (x : ℝ) (k : ℕ) (a b : ℝ) : ℂ :=
  (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
    ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m /
      (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ s

/-- Definitional unfolding of `unifiedQHurwitzZeta`. -/
theorem unifiedQHurwitzZeta_def (β : ℂ) (q : ℝ) (s : ℂ) (x : ℝ) (k : ℕ) (a b : ℝ) :
    unifiedQHurwitzZeta β q s x k a b =
      (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
        ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m /
          (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ s := rfl

private lemma weight_eq_cpow_mul_cpow (β : ℂ) (a b : ℝ) (m : ℕ) :
    ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m =
      β ^ ((b : ℂ) * (m : ℂ)) * (a : ℂ) ^ (-(b : ℂ) * (m : ℂ) - (b : ℂ)) := by
  rw [Complex.cpow_mul_nat]
  rcases eq_or_ne (a : ℂ) 0 with ha0 | ha0
  · rw [ha0]
    rcases eq_or_ne (b : ℂ) 0 with hb0 | hb0
    · simp [hb0]
    · have hexp : -(b : ℂ) * (m : ℂ) - (b : ℂ) ≠ 0 := by
        have hm1 : (m : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero m
        rw [show -(b : ℂ) * (m : ℂ) - (b : ℂ) = -(b : ℂ) * ((m : ℂ) + 1) by ring]
        exact mul_ne_zero (neg_ne_zero.mpr hb0) hm1
      rw [Complex.zero_cpow hb0, Complex.zero_cpow hexp, inv_zero, zero_mul, mul_zero]
  · rw [show -(b : ℂ) * (m : ℂ) - (b : ℂ) = -((b : ℂ) * (m : ℂ) + (b : ℂ)) by ring,
      Complex.cpow_neg, Complex.cpow_add _ _ ha0, Complex.cpow_mul_nat, mul_inv, ← inv_pow,
      div_eq_mul_inv, mul_pow]
    ring

/-- Representation of `unifiedQHurwitzZeta` directly in terms of the complex-exponent
weights $\beta^{b m} a^{-b m - b}$. -/
theorem unifiedQHurwitzZeta_eq_tsum_cpow (β : ℂ) (q : ℝ) (s : ℂ) (x : ℝ) (k : ℕ) (a b : ℝ) :
    unifiedQHurwitzZeta β q s x k a b =
      (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
        ∑' m : ℕ, β ^ ((b : ℂ) * (m : ℂ)) * (a : ℂ) ^ (-(b : ℂ) * (m : ℂ) - (b : ℂ)) /
          (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ s := by
  rw [unifiedQHurwitzZeta_def]
  congr 1
  exact tsum_congr fun m ↦ by rw [weight_eq_cpow_mul_cpow]

end Definition

section Analyticity

private lemma qBracket_pos_of_pos {q y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hy : 0 < y) :
    0 < Real.qBracket q y := by
  rw [Real.qBracket_def, ite_eq_right hq1.ne]
  exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hy)) (sub_pos.mpr hq1)

private lemma qBracket_ne_zero_of_ne_zero {q y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hy : y ≠ 0) :
    Real.qBracket q y ≠ 0 := by
  rw [Real.qBracket_def, ite_eq_right hq1.ne, div_ne_zero_iff]
  refine ⟨sub_ne_zero.mpr fun h1 ↦ ?_, sub_ne_zero.mpr hq1.ne'⟩
  have hlog := congr_arg Real.log h1.symm
  rw [Real.log_rpow hq0, Real.log_one] at hlog
  exact mul_ne_zero hy (Real.log_neg hq0 hq1).ne hlog

private lemma qBracket_bounds_of_one_le {q y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hy : 1 ≤ y) :
    1 ≤ Real.qBracket q y ∧ Real.qBracket q y ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [Real.qBracket_def, ite_eq_right hq1.ne]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ h1q, one_mul]
    have hpow : q ^ y ≤ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hy
    linarith
  · rw [div_le_iff₀ h1q, inv_mul_cancel₀ h1q.ne']
    linarith [Real.rpow_pos_of_pos hq0 y]

private lemma norm_cpow_inv_le_of_bounds {c B R : ℝ} (hc1 : 1 ≤ c) (hcB : c ≤ B) (hR0 : 0 ≤ R)
    {s : ℂ} (hsR : -s.re ≤ R) :
    ‖((c : ℂ) ^ s)⁻¹‖ ≤ B ^ R := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hc_pos, ← Real.rpow_neg hc_pos.le]
  exact (Real.rpow_le_rpow_of_exponent_le hc1 hsR).trans (Real.rpow_le_rpow hc_pos.le hcB hR0)

private lemma one_le_add_of_ceil_le {x : ℝ} {n : ℕ} (hn : Nat.ceil (1 - x) ≤ n) :
    1 ≤ (n : ℝ) + x := by
  have hceil : 1 - x ≤ (n : ℝ) := (Nat.le_ceil (1 - x)).trans (Nat.cast_le.mpr hn)
  linarith

/-- For $0 < q < 1$ and $\|\beta^b / a^b\| < 1$, the defining series of
`unifiedQHurwitzZeta` is summable for every $s \in \mathbb{C}$ and $x \in \mathbb{R}$. -/
theorem summable_unifiedQHurwitzZeta_term {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℝ} (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) (s : ℂ) (x : ℝ) :
    Summable fun m : ℕ ↦
      ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m /
        (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ s := by
  let N₀ := Nat.ceil (1 - x)
  let r : ℂ := β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)
  let C : ℝ := ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖r‖ ^ N₀ * ((1 - q)⁻¹) ^ |s.re|
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg r) hβa).mul_left C) fun m ↦ ?_
  have hy : 1 ≤ (((m + N₀ : ℕ) : ℝ) + x) := one_le_add_of_ceil_le (Nat.le_add_left N₀ m)
  obtain ⟨hc1, hcB⟩ := qBracket_bounds_of_one_le hq0 hq1 hy
  have hinv : ‖((Real.qBracket q (((m + N₀ : ℕ) : ℝ) + x) : ℂ) ^ s)⁻¹‖ ≤ ((1 - q)⁻¹) ^ |s.re| :=
    norm_cpow_inv_le_of_bounds hc1 hcB (abs_nonneg s.re) (neg_le_abs s.re)
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, pow_add]
  calc
    ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * (‖r‖ ^ m * ‖r‖ ^ N₀) *
        ‖((Real.qBracket q (((m + N₀ : ℕ) : ℝ) + x) : ℂ) ^ s)⁻¹‖
      = (‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖r‖ ^ N₀ *
          ‖((Real.qBracket q (((m + N₀ : ℕ) : ℝ) + x) : ℂ) ^ s)⁻¹‖) * ‖r‖ ^ m := by ring
    _ ≤ C * ‖r‖ ^ m := by
      dsimp only [C]
      gcongr

private lemma differentiable_term_of_ne_neg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (w : ℂ)
    {m : ℕ} (hx : x ≠ -(m : ℝ)) :
    Differentiable ℂ fun s : ℂ ↦ w / (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ s := by
  have hy : (m : ℝ) + x ≠ 0 := fun h ↦ hx (by linarith)
  have hz : (Real.qBracket q ((m : ℝ) + x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (qBracket_ne_zero_of_ne_zero hq0 hq1 hy)
  have hfun : (fun s : ℂ ↦ w / (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ s) =
      fun s : ℂ ↦ w * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ (-s) := by
    ext s
    rw [div_eq_mul_inv, ← Complex.cpow_neg]
  rw [hfun]
  exact ((differentiable_id.neg).const_cpow (Or.inl hz)).const_mul w

/-- For $0 < q < 1$, $\|\beta^b / a^b\| < 1$, and $x \notin -\mathbb{N}$, the function
$s \mapsto \boldsymbol{\Im}_{\beta, q}(s; x, a, b)$ is complex-differentiable on all of
$\mathbb{C}$. -/
theorem differentiable_unifiedQHurwitzZeta {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (k : ℕ) {a b : ℝ}
    (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    Differentiable ℂ fun s : ℂ ↦ unifiedQHurwitzZeta β q s x k a b := by
  let r : ℂ := β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)
  let F : ℕ → ℂ → ℂ := fun m s ↦
    ((a : ℂ) ^ (b : ℂ))⁻¹ * r ^ m / (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ s
  let N₀ := Nat.ceil (1 - x)
  have hsplit : (fun s : ℂ ↦ unifiedQHurwitzZeta β q s x k a b) =
      fun s : ℂ ↦ (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
        ((∑ m ∈ Finset.range N₀, F m s) + ∑' m : ℕ, F (m + N₀) s) := by
    ext s
    rw [unifiedQHurwitzZeta_def,
      ← (summable_unifiedQHurwitzZeta_term hq0 hq1 hβa s x).sum_add_tsum_nat_add N₀]
  rw [hsplit]
  have hpref : Differentiable ℂ fun s : ℂ ↦ ∑ m ∈ Finset.range N₀, F m s :=
    Differentiable.fun_sum fun m _ ↦
      differentiable_term_of_ne_neg hq0 hq1 (((a : ℂ) ^ (b : ℂ))⁻¹ * r ^ m) (hx m)
  have htail : Differentiable ℂ fun s : ℂ ↦ ∑' m : ℕ, F (m + N₀) s := by
    intro s₀
    have hR0 : 0 ≤ |s₀.re| + 1 := by positivity
    let C : ℝ := ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖r‖ ^ N₀ * ((1 - q)⁻¹) ^ (|s₀.re| + 1)
    have hon : DifferentiableOn ℂ (fun s : ℂ ↦ ∑' m : ℕ, F (m + N₀) s) (Metric.ball s₀ 1) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((summable_geometric_of_lt_one (norm_nonneg r) hβa).mul_left C)
        (fun m ↦ (differentiable_term_of_ne_neg hq0 hq1
          (((a : ℂ) ^ (b : ℂ))⁻¹ * r ^ (m + N₀)) (hx (m + N₀))).differentiableOn)
        Metric.isOpen_ball fun m w hw ↦ ?_
      have hw_dist : ‖w - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have hw_re : -w.re ≤ |s₀.re| + 1 := by
        have hre_diff : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
        linarith [abs_lt.mp (lt_of_le_of_lt hre_diff hw_dist), neg_le_abs s₀.re]
      have hy : 1 ≤ (((m + N₀ : ℕ) : ℝ) + x) := one_le_add_of_ceil_le (Nat.le_add_left N₀ m)
      obtain ⟨hc1, hcB⟩ := qBracket_bounds_of_one_le hq0 hq1 hy
      have hinv := norm_cpow_inv_le_of_bounds hc1 hcB hR0 hw_re
      dsimp only [F]
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, pow_add]
      calc
        ‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * (‖r‖ ^ m * ‖r‖ ^ N₀) *
            ‖((Real.qBracket q (((m + N₀ : ℕ) : ℝ) + x) : ℂ) ^ w)⁻¹‖
          = (‖((a : ℂ) ^ (b : ℂ))⁻¹‖ * ‖r‖ ^ N₀ *
              ‖((Real.qBracket q (((m + N₀ : ℕ) : ℝ) + x) : ℂ) ^ w)⁻¹‖) * ‖r‖ ^ m := by ring
        _ ≤ C * ‖r‖ ^ m := by
          dsimp only [C]
          gcongr
    exact hon.differentiableAt (Metric.ball_mem_nhds s₀ zero_lt_one)
  exact (hpref.add htail).const_mul _

/-- Entirety of $s \mapsto \boldsymbol{\Im}_{\beta, q}(s; x, a, b)$ on the whole complex $s$-plane
(`Set.univ`) for $0 < q < 1$, $\|\beta^b / a^b\| < 1$, and $x \notin -\mathbb{N}$. -/
theorem analyticOnNhd_unifiedQHurwitzZeta {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (k : ℕ) {a b : ℝ}
    (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ unifiedQHurwitzZeta β q s x k a b) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_unifiedQHurwitzZeta hq0 hq1 hx k hβa)

/-- Complex differentiability of $s \mapsto \boldsymbol{\Im}_{\beta, q}(s; x, a, b)$ on all of
$\mathbb{C}$ when $0 < q < 1$, $0 < x$, and $\|\beta^b / a^b\| < 1$. -/
theorem differentiable_unifiedQHurwitzZeta_of_pos {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℝ} (hx : 0 < x) (k : ℕ) {a b : ℝ}
    (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    Differentiable ℂ fun s : ℂ ↦ unifiedQHurwitzZeta β q s x k a b :=
  differentiable_unifiedQHurwitzZeta hq0 hq1
    (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) k hβa

/-- Entirety of $s \mapsto \boldsymbol{\Im}_{\beta, q}(s; x, a, b)$ on `Set.univ` when
$0 < q < 1$, $0 < x$, and $\|\beta^b / a^b\| < 1$. -/
theorem analyticOnNhd_unifiedQHurwitzZeta_of_pos {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℝ} (hx : 0 < x) (k : ℕ) {a b : ℝ}
    (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ unifiedQHurwitzZeta β q s x k a b) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_unifiedQHurwitzZeta_of_pos hq0 hq1 hx k hβa)

end Analyticity

section MellinRepresentation

/-- For $0 < q < 1$, $0 < x$, $\|\beta^b / a^b\| < 1$, and $\mathrm{Re}(s) > 0$, the Mellin
transform of $t \mapsto [2]_q^{1 - k} \sum_{m=0}^{\infty} a^{-b} (\beta^b / a^b)^m
\exp(-[m + x]_q t)$ converges and equals $\Gamma(s) \, \boldsymbol{\Im}_{\beta, q}(s; x, a, b)$. -/
theorem hasMellin_exp_neg_qBracket {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℝ} (hx : 0 < x) (k : ℕ) {a b : ℝ}
    (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) {s : ℂ} (hs : 0 < s.re) :
    HasMellin
      (fun t : ℝ ↦
        (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
          ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
            Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ))))
      s (Complex.Gamma s * unifiedQHurwitzZeta β q s x k a b) := by
  let r : ℂ := β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)
  let lam : ℕ → ℂ := fun m ↦ ((a : ℂ) ^ (b : ℂ))⁻¹ * r ^ m
  let mu : ℕ → ℝ := fun m ↦ Real.qBracket q ((m : ℝ) + x)
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  let F : ℝ → ℂ := fun t ↦ ∑' m : ℕ, lam m * Complex.exp (-((mu m : ℂ) * (t : ℂ)))
  have hmu_pos : ∀ m : ℕ, 0 < mu m := fun m ↦
    qBracket_pos_of_pos hq0 hq1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hmu : ∀ m : ℕ, lam m = 0 ∨ 0 < mu m := fun m ↦ Or.inr (hmu_pos m)
  have hg : MellinConvergent g s := by
    simpa only [g, one_mul] using TauCeti.mellinConvergent_exp_neg_mul zero_lt_one hs
  have hsum : Summable fun m : ℕ ↦ ‖lam m‖ * (mu m) ^ (-s.re) := by
    refine (summable_unifiedQHurwitzZeta_term hq0 hq1 hβa s x).norm.congr fun m ↦ ?_
    have hm : 0 < mu m := hmu_pos m
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hm, Real.rpow_neg hm.le, div_eq_mul_inv]
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun m : ℕ ↦ lam m • g (mu m * t)) (F t) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hfun : (fun m : ℕ ↦ lam m • g (mu m * t)) =
        fun m : ℕ ↦ lam m * Complex.exp (-((mu m : ℂ) * (t : ℂ))) := by
      ext m
      simp [g, Complex.ofReal_exp]
    rw [hfun]
    refine (Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg r) hβa).mul_left ‖((a : ℂ) ^ (b : ℂ))⁻¹‖)
      fun m ↦ ?_).hasSum
    have hexp_le : ‖Complex.exp (-((mu m : ℂ) * (t : ℂ)))‖ ≤ 1 := by
      have hprod : 0 ≤ mu m * t := mul_nonneg (hmu_pos m).le ht_pos.le
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) hexp_le
  have hF_conv : MellinConvergent F s :=
    MeasureTheory.mellinConvergent_of_hasSum_smul_comp_mul hmu hg hsum hF
  have hF_mellin : mellin F s = (∑' m : ℕ, lam m / (mu m : ℂ) ^ s) * Complex.Gamma s := by
    rw [MeasureTheory.mellin_eq_tsum_smul_mellin_of_hasSum_smul_comp_mul hmu hg hsum hF,
      smul_eq_mul, ← congr_fun Complex.GammaIntegral_eq_mellin s, ← Complex.Gamma_eq_integral hs]
    congr 1
    exact tsum_congr fun m ↦ by rw [Complex.cpow_neg, div_eq_mul_inv]
  have hsmul := hasMellin_const_smul hF_conv ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)))
  refine ⟨by simpa only [smul_eq_mul] using hsmul.1, ?_⟩
  have hm_eq : mellin (fun t : ℝ ↦ (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * F t) s =
      (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * mellin F s := by
    simpa only [smul_eq_mul] using hsmul.2
  rw [hm_eq, hF_mellin, unifiedQHurwitzZeta_def]
  ring

/-- Normalized Mellin integral formula expressing `unifiedQHurwitzZeta` on
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0\}$ as
$\frac{(-1)^{k + 1}}{\Gamma(s)} \int_0^{\infty} t^{s - k - 1}
\mathcal{F}_{\beta, q}(-t, x \mid k, a, b)\, dt$. -/
theorem inv_Gamma_mul_mellin_eq_unifiedQHurwitzZeta {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℝ} (hx : 0 < x) (k : ℕ) {a b : ℝ}
    (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) {s : ℂ} (hs : 0 < s.re) :
    (Complex.Gamma s)⁻¹ *
      (∫ t : ℝ in Set.Ioi 0,
        (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (s - (k : ℂ) - 1) *
          (-((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * (-(t : ℂ)) ^ k *
            ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
              Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ))))) =
      unifiedQHurwitzZeta β q s x k a b := by
  have hmellin := (hasMellin_exp_neg_qBracket hq0 hq1 hx k hβa hs).2
  rw [mellin] at hmellin
  have hint_eq :
      (∫ t : ℝ in Set.Ioi 0,
        (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (s - (k : ℂ) - 1) *
          (-((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * (-(t : ℂ)) ^ k *
            ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
              Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ))))) =
      ∫ t : ℝ in Set.Ioi 0,
        (t : ℂ) ^ (s - 1) •
          ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
            ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
              Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ)))) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
    have hneg_pow : (-(t : ℂ)) ^ k = (-1 : ℂ) ^ k * (t : ℂ) ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : ℂ) ^ (k + 1) * (-((-1 : ℂ) ^ k)) = 1 := by
      calc
        (-1 : ℂ) ^ (k + 1) * (-((-1 : ℂ) ^ k)) = ((-1 : ℂ) * (-1 : ℂ)) ^ k := by
          rw [pow_succ, mul_pow]
          ring
        _ = 1 := by norm_num
    have hcpow : (t : ℂ) ^ (s - (k : ℂ) - 1) * (t : ℂ) ^ k = (t : ℂ) ^ (s - 1) := by
      rw [← Complex.cpow_natCast (t : ℂ) k, ← Complex.cpow_add _ _ ht_ne]
      congr 1
      ring
    dsimp only [smul_eq_mul]
    rw [hneg_pow]
    calc
      (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (s - (k : ℂ) - 1) *
          (-((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * ((-1 : ℂ) ^ k * (t : ℂ) ^ k) *
            ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
              Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ))))
        = ((-1 : ℂ) ^ (k + 1) * (-((-1 : ℂ) ^ k))) *
            ((t : ℂ) ^ (s - (k : ℂ) - 1) * (t : ℂ) ^ k) *
            ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
              ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
                Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ)))) := by ring
      _ = (t : ℂ) ^ (s - 1) *
            ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
              ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
                Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ)))) := by
        rw [hsign, one_mul, hcpow]
  rw [hint_eq, hmellin, inv_mul_cancel_left₀ (Complex.Gamma_ne_zero_of_re_pos hs)]

end MellinRepresentation

section NegativeIntegerEvaluation

/-- At each non-positive integer $-n$ ($n \in \mathbb{N}$), $\Gamma(s)$ has a simple pole with
residue $(-1)^n / n!$, expressed as the punctured limit
$\lim_{s \to -n,\, s \neq -n} (s + n)\,\Gamma(s) = (-1)^n / n!$. -/
theorem tendsto_add_natCast_mul_Gamma_nhdsNE_neg (n : ℕ) :
    Filter.Tendsto (fun s : ℂ ↦ (s + (n : ℂ)) * Complex.Gamma s)
      (nhdsWithin (-(n : ℂ)) {-(n : ℂ)}ᶜ)
      (nhds ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  induction n with
  | zero =>
    simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    let z₀ : ℂ := -((n + 1 : ℕ) : ℂ)
    have hz₀_ne : z₀ ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hshift_pt : z₀ + 1 = -(n : ℂ) := by
      simp [z₀]
    have hshift : Filter.Tendsto (fun s : ℂ ↦ s + 1) (nhdsWithin z₀ {z₀}ᶜ)
        (nhdsWithin (-(n : ℂ)) {-(n : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · rw [← hshift_pt]
        exact (continuous_add_const (1 : ℂ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
        rw [Set.mem_compl_singleton_iff] at hs ⊢
        intro h
        apply hs
        linear_combination h - hshift_pt
    have hcomp := ih.comp hshift
    have hinv : Filter.Tendsto (fun s : ℂ ↦ s⁻¹) (nhdsWithin z₀ {z₀}ᶜ) (nhds z₀⁻¹) :=
      (continuousAt_id.continuousWithinAt).inv₀ hz₀_ne
    have hprod := hcomp.mul hinv
    have hlim_eq : ((-1 : ℂ) ^ n / (n.factorial : ℂ)) * z₀⁻¹ =
        (-1 : ℂ) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ) := by
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [Nat.factorial_succ]
      simp only [z₀, Nat.cast_mul, pow_succ]
      field_simp [hfac, hn1]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    have hne0 : {(0 : ℂ)}ᶜ ∈ nhdsWithin z₀ {z₀}ᶜ :=
      nhdsWithin_le_nhds (compl_singleton_mem_nhds hz₀_ne)
    filter_upwards [hne0] with s hs0
    rw [Set.mem_compl_singleton_iff] at hs0
    dsimp only [Function.comp_apply]
    rw [Complex.Gamma_add_one s hs0]
    push_cast
    field_simp [hs0]
    ring

/-- Evaluation of `unifiedQHurwitzZeta` at non-positive integers $s = -n$
($n \in \mathbb{N}$):
$\boldsymbol{\Im}_{\beta, q}(-n; x, a, b) = [2]_q^{1 - k} \sum_{m=0}^{\infty}
a^{-b} (\beta^b / a^b)^m [m + x]_q^n$. -/
theorem unifiedQHurwitzZeta_neg_nat (β : ℂ) (q : ℝ) (n : ℕ) (x : ℝ) (k : ℕ) (a b : ℝ) :
    unifiedQHurwitzZeta β q (-(n : ℂ)) x k a b =
      (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
        ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
          (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ n := by
  simp only [unifiedQHurwitzZeta_def, Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul]

private lemma qBracket_one_half_add_one (m : ℕ) :
    Real.qBracket (1 / 2) ((m : ℝ) + 1) = 2 - (1 / 2 : ℝ) ^ m := by
  have hne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hadd : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one]
  rw [Real.qBracket_def]
  simp only [hne, ↓reduceIte, hadd, Real.rpow_natCast, pow_succ]
  ring

/-- Concrete evaluation at $(\beta, q, s, x, k, a, b) = (1, 1 / 2, -1, 1, 1, 2, 1)$:
$\boldsymbol{\Im}_{1, 1/2}(-1; 1, 2, 1) = 4 / 3$. -/
theorem unifiedQHurwitzZeta_neg_one_witness :
    unifiedQHurwitzZeta 1 (1 / 2) (-1) 1 1 2 1 = 4 / 3 := by
  rw [unifiedQHurwitzZeta_def]
  simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
  have hterm : (fun m : ℕ ↦
      (((2 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ))⁻¹ *
        ((1 : ℂ) ^ ((1 : ℝ) : ℂ) / ((2 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ)) ^ m /
        (Real.qBracket (1 / 2) ((m : ℝ) + 1) : ℂ) ^ (-1 : ℂ)) =
      fun m : ℕ ↦ (1 / 2 : ℂ) ^ m - (2 : ℂ)⁻¹ * (1 / 4 : ℂ) ^ m := by
    ext m
    rw [Complex.cpow_neg_one, div_inv_eq_mul, qBracket_one_half_add_one]
    simp only [Complex.ofReal_one, Complex.cpow_one, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div]
    have hmul : (1 / 2 : ℂ) ^ m * (1 / 2 : ℂ) ^ m = (1 / 4 : ℂ) ^ m := by
      rw [← mul_pow]
      norm_num
    calc
      (2 : ℂ)⁻¹ * (1 / 2 : ℂ) ^ m * (2 - (1 / 2 : ℂ) ^ m)
        = ((2 : ℂ)⁻¹ * 2) * (1 / 2 : ℂ) ^ m -
            (2 : ℂ)⁻¹ * ((1 / 2 : ℂ) ^ m * (1 / 2 : ℂ) ^ m) := by
          ring
      _ = (1 / 2 : ℂ) ^ m - (2 : ℂ)⁻¹ * (1 / 4 : ℂ) ^ m := by
        rw [inv_mul_cancel₀ (by norm_num), one_mul, hmul]
  rw [hterm]
  have hn1 : ‖(1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have hn2 : ‖(1 / 4 : ℂ)‖ < 1 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have hs1 : HasSum (fun m : ℕ ↦ (1 / 2 : ℂ) ^ m) (1 - (1 / 2 : ℂ))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hn1
  have hs2 : HasSum (fun m : ℕ ↦ (2 : ℂ)⁻¹ * (1 / 4 : ℂ) ^ m)
      ((2 : ℂ)⁻¹ * (1 - (1 / 4 : ℂ))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hn2).mul_left _
  rw [(hs1.sub hs2).tsum_eq]
  norm_num

/-- Concrete evaluation at $(\beta, q, s, x, k, a, b) = (1, 1 / 2, 0, 1, 1, 2, 1)$:
$\boldsymbol{\Im}_{1, 1/2}(0; 1, 2, 1) = 1$. -/
theorem unifiedQHurwitzZeta_zero_witness :
    unifiedQHurwitzZeta 1 (1 / 2) 0 1 1 2 1 = 1 := by
  rw [unifiedQHurwitzZeta_def]
  simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
  have hterm : (fun m : ℕ ↦
      (((2 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ))⁻¹ *
        ((1 : ℂ) ^ ((1 : ℝ) : ℂ) / ((2 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ)) ^ m /
        (Real.qBracket (1 / 2) ((m : ℝ) + 1) : ℂ) ^ (0 : ℂ)) =
      fun m : ℕ ↦ (2 : ℂ)⁻¹ * (1 / 2 : ℂ) ^ m := by
    ext m
    simp [Complex.cpow_zero]
  have hn1 : ‖(1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hn1]
  norm_num

end NegativeIntegerEvaluation

section CrossSectionBridges

/-- Mellin transform identity directly on `unifiedQGenocchiGenFun` for $0 < q < 1$,
$0 < x$, $\|\beta^b / a^b\| < 1$, and $\mathrm{Re}(s) > 0$:
`HasMellin (fun t ↦ (-1) ^ (k + 1) * t ^ (-k) * F_{β,q}(-t, x | k, a, b)) s (Γ(s) * ℑ)`. -/
theorem hasMellin_unifiedQGenocchiGenFun_neg {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℝ} (hx : 0 < x) (k : ℕ) {a b : ℝ}
    (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) {s : ℂ} (hs : 0 < s.re) :
    HasMellin
      (fun t : ℝ ↦
        (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (-(k : ℂ)) * unifiedQGenocchiGenFun β q x k a b (-(t : ℂ)))
      s (Complex.Gamma s * unifiedQHurwitzZeta β q s x k a b) := by
  have hm := hasMellin_exp_neg_qBracket hq0 hq1 hx k hβa hs
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) •
          ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (-(k : ℂ)) *
            unifiedQGenocchiGenFun β q x k a b (-(t : ℂ))) =
        (t : ℂ) ^ (s - 1) •
          ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) *
            ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
              Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ)))) := by
    intro t ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
    congr 1
    rw [unifiedQGenocchiGenFun_def]
    have hneg_pow : (-(t : ℂ)) ^ k = (-1 : ℂ) ^ k * (t : ℂ) ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : ℂ) ^ (k + 1) * (-((-1 : ℂ) ^ k)) = 1 := by
      calc
        (-1 : ℂ) ^ (k + 1) * (-((-1 : ℂ) ^ k)) = ((-1 : ℂ) * (-1 : ℂ)) ^ k := by
          rw [pow_succ, mul_pow]
          ring
        _ = 1 := by norm_num
    have hpow_t : (t : ℂ) ^ (-(k : ℂ)) * (t : ℂ) ^ k = 1 := by
      rw [Complex.cpow_neg, ← Complex.cpow_natCast (t : ℂ) k,
        inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl ht_ne))]
    have htsum_eq :
        (∑' m : ℕ, unifiedWeight β a b m *
            Complex.exp ((Real.qBracket q ((m : ℝ) + x) : ℂ) * (-(t : ℂ)))) =
          ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
            Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ))) := by
      refine tsum_congr fun m ↦ ?_
      rw [unifiedWeight_def, mul_neg]
    rw [htsum_eq, hneg_pow]
    set S : ℂ := ∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
      Complex.exp (-((Real.qBracket q ((m : ℝ) + x) : ℂ) * (t : ℂ)))
    symm
    calc
      (Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * S
        = ((-1 : ℂ) ^ (k + 1) * (-((-1 : ℂ) ^ k))) * ((t : ℂ) ^ (-(k : ℂ)) * (t : ℂ) ^ k) *
            ((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ)) * S) := by rw [hsign, hpow_t, one_mul, one_mul]
      _ = (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (-(k : ℂ)) *
            (-((Real.qBracket q 2 : ℂ) ^ (1 - (k : ℤ))) * ((-1 : ℂ) ^ k * (t : ℂ) ^ k) * S) := by
          ring
  refine ⟨hm.1.congr_fun (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioi, ?_⟩
  rw [mellin, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact hm.2

/-- Normalized Mellin integral representation directly in terms of `unifiedQGenocchiGenFun`
on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0\}$. -/
theorem inv_Gamma_mul_mellin_unifiedQGenocchiGenFun {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℝ} (hx : 0 < x) (k : ℕ) {a b : ℝ}
    (hβa : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1) {s : ℂ} (hs : 0 < s.re) :
    (Complex.Gamma s)⁻¹ *
      (∫ t : ℝ in Set.Ioi 0,
        (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (s - (k : ℂ) - 1) *
          unifiedQGenocchiGenFun β q x k a b (-(t : ℂ))) =
      unifiedQHurwitzZeta β q s x k a b := by
  have hm := (hasMellin_unifiedQGenocchiGenFun_neg hq0 hq1 hx k hβa hs).2
  rw [mellin] at hm
  have hint_eq :
      (∫ t : ℝ in Set.Ioi 0,
        (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (s - (k : ℂ) - 1) *
          unifiedQGenocchiGenFun β q x k a b (-(t : ℂ))) =
      ∫ t : ℝ in Set.Ioi 0,
        (t : ℂ) ^ (s - 1) •
          ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (-(k : ℂ)) *
            unifiedQGenocchiGenFun β q x k a b (-(t : ℂ))) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
    dsimp only [smul_eq_mul]
    have hcpow : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(k : ℂ)) = (t : ℂ) ^ (s - (k : ℂ) - 1) := by
      rw [← Complex.cpow_add _ _ ht_ne]
      congr 1
      ring
    calc
      (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (s - (k : ℂ) - 1) *
          unifiedQGenocchiGenFun β q x k a b (-(t : ℂ))
        = (-1 : ℂ) ^ (k + 1) * ((t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(k : ℂ))) *
            unifiedQGenocchiGenFun β q x k a b (-(t : ℂ)) := by rw [hcpow]
      _ = (t : ℂ) ^ (s - 1) *
            ((-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (-(k : ℂ)) *
              unifiedQGenocchiGenFun β q x k a b (-(t : ℂ))) := by ring
  rw [hint_eq, hm, inv_mul_cancel_left₀ (Complex.Gamma_ne_zero_of_re_pos hs)]

/-- Repaired negative-integer interpolation identity relating `unifiedQHurwitzZeta` at
$s = -n$ to `unifiedQGenocchiPoly` at degree $n + k$:
$\boldsymbol{\Im}_{\beta, q}(-n; x, a, b) = -\frac{n!}{(n + k)!}
S_{n + k, \beta, q}(x \mid k, a, b)$. -/
theorem unifiedQHurwitzZeta_neg_nat_eq_poly_add (β : ℂ) (q : ℝ) (n : ℕ) (x : ℝ) (k : ℕ)
    (a b : ℝ) :
    unifiedQHurwitzZeta β q (-(n : ℂ)) x k a b =
      -((n.factorial : ℂ) / ((n + k).factorial : ℂ)) *
        unifiedQGenocchiPoly (n + k) β q x k a b := by
  rw [unifiedQHurwitzZeta_neg_nat, unifiedQGenocchiPoly_def, Nat.add_sub_cancel]
  have hfact : ((n + k).factorial : ℂ) =
      (Nat.descFactorial (n + k) k : ℂ) * (n.factorial : ℂ) := by
    have hnat : (n + k).factorial = Nat.descFactorial (n + k) k * n.factorial := by
      rw [mul_comm, ← Nat.factorial_mul_descFactorial (Nat.le_add_left k n), Nat.add_sub_cancel]
    exact_mod_cast hnat
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk_ne : ((n + k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have htsum :
      (∑' m : ℕ, ((a : ℂ) ^ (b : ℂ))⁻¹ * (β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) ^ m *
          (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ n) =
        ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ n := by
    refine tsum_congr fun m ↦ ?_
    rw [unifiedWeight_def]
  rw [htsum, hfact]
  set S : ℂ := ∑' m : ℕ, unifiedWeight β a b m * (Real.qBracket q ((m : ℝ) + x) : ℂ) ^ n
  have hdesc_ne : (Nat.descFactorial (n + k) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_left k n)).ne'
  rw [hfact] at hnk_ne
  field_simp [hn_ne, hdesc_ne]

/-- Repaired negative-integer interpolation identity for $k \le n$ at $s = -(n - k)$:
$\boldsymbol{\Im}_{\beta, q}(-(n - k); x, a, b) = -\frac{(n - k)!}{n!}
S_{n, \beta, q}(x \mid k, a, b)$. -/
theorem unifiedQHurwitzZeta_neg_sub_eq_poly {n k : ℕ} (hkn : k ≤ n) (β : ℂ) (q : ℝ) (x : ℝ)
    (a b : ℝ) :
    unifiedQHurwitzZeta β q (-((n - k : ℕ) : ℂ)) x k a b =
      -(((n - k).factorial : ℂ) / (n.factorial : ℂ)) *
        unifiedQGenocchiPoly n β q x k a b := by
  have h := unifiedQHurwitzZeta_neg_nat_eq_poly_add β q (n - k) x k a b
  simpa only [Nat.sub_add_cancel hkn] using h

/-- Counterexample refuting the printed negative-integer interpolation identity
$\boldsymbol{\Im}_{\beta, q}(-n; x, a, b) = -\frac{(n - k)!}{n!} S_{n, \beta, q}(x \mid k, a, b)$
at $(\beta, q, x, k, a, b, n) = (1, 1/2, 1, 1, 2, 1, 1)$ (giving $4 / 3 \ne 1$). -/
theorem unifiedQHurwitzZeta_neg_one_ne_printed_thm8 :
    unifiedQHurwitzZeta 1 (1 / 2) (-1) 1 1 2 1 ≠
      -(((1 - 1).factorial : ℂ) / ((1 : ℕ).factorial : ℂ)) *
        unifiedQGenocchiPoly 1 1 (1 / 2) 1 1 2 1 := by
  rw [unifiedQHurwitzZeta_neg_one_witness, unifiedQGenocchiPoly_one_one]
  norm_num

/-- Classical $q \to 1^-$ limit of `unifiedQGenocchiGenFun` expressed directly as
`ozdenGenKernel` when $\|\beta^b / a^b\| < 1$ and $\|(\beta^b / a^b) e^t\| < 1$. -/
theorem tendsto_unifiedQGenocchiGenFun_nhdsLT_one_eq_ozdenGenKernel {β : ℂ} (x : ℝ) (k : ℕ)
    {a b : ℝ} (ha : (a : ℂ) ^ (b : ℂ) ≠ 0)
    (hr : ‖β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)‖ < 1)
    {t : ℂ} (hrt : ‖(β ^ (b : ℂ) / (a : ℂ) ^ (b : ℂ)) * Complex.exp t‖ < 1) :
    Filter.Tendsto (fun q : ℝ ↦ unifiedQGenocchiGenFun β q x k a b t)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (ozdenGenKernel β (x : ℂ) k a b t)) := by
  have hneq : β ^ (b : ℂ) ≠ (a : ℂ) ^ (b : ℂ) := by
    intro heq
    rw [heq, div_self ha, norm_one] at hr
    exact lt_irrefl 1 hr
  rw [ozdenGenKernel_of_cpow_ne hneq (x : ℂ) k t]
  exact tendsto_unifiedQGenocchiGenFun_nhdsLT_one x k ha hr hrt

/-- Bridge relating `unifiedQGenocchiPoly` at $(\beta, k, a, b) = (q^{h - 1}, 1, -1, 1)$
to the $(h, q)$-Genocchi series `hqGenocchiSeries` for $h > 1$ and $0 < q < 1$:
$S_{n+1, q^{h-1}, q}(x \mid 1, -1, 1) = [2]_q^{-1} G_{n+1, q}^{(h)}(x)$. -/
theorem unifiedQGenocchiPoly_succ_eq_hqGenocchiSeries {h q : ℝ} (hh : 1 < h) (hq0 : 0 < q)
    (hq1 : q < 1) (x : ℝ) (n : ℕ) :
    unifiedQGenocchiPoly (n + 1) ((q ^ (h - 1) : ℝ) : ℂ) q x 1 (-1) 1 =
      (Real.qBracket q 2 : ℂ)⁻¹ * (hqGenocchiSeries h q x n : ℂ) := by
  have hq2_pos : 0 < Real.qBracket q 2 := by
    rw [real_qBracket_two]
    linarith
  have hq2_ne : (Real.qBracket q 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq2_pos.ne'
  have hsum_R := summable_hqGenocchiSeries_term hh hq0 hq1 x n
  rw [unifiedQGenocchiPoly_def, hqGenocchiSeries_def]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel, Nat.cast_one,
    sub_self, zpow_zero, mul_one]
  push_cast
  have hterm : ∀ l : ℕ,
      unifiedWeight ((q ^ (h - 1) : ℝ) : ℂ) (-1) 1 l *
          (Real.qBracket q ((l : ℝ) + x) : ℂ) ^ n =
        -(((-1 : ℂ) ^ l * (((q ^ ((h - 1) * (l : ℝ)) : ℝ) : ℂ)) *
          (Real.qBracket q (x + (l : ℝ)) : ℂ) ^ n)) := by
    intro l
    rw [unifiedWeight_def]
    have ha1 : ((-1 : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ) = -1 := by
      simp [Complex.ofReal_one, Complex.cpow_one]
    have hpow_l : (((q ^ (h - 1) : ℝ) : ℂ) ^ ((1 : ℝ) : ℂ)) ^ l =
        ((q ^ ((h - 1) * (l : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_one, Complex.cpow_one, ← Complex.ofReal_pow,
        ← Real.rpow_natCast (q ^ (h - 1)) l, ← Real.rpow_mul hq0.le]
    rw [ha1, div_neg_eq_neg_div, div_one, neg_pow, hpow_l, add_comm (l : ℝ) x]
    ring
  simp_rw [hterm, tsum_neg]
  have hcancel : (Real.qBracket q 2 : ℂ)⁻¹ * ((Real.qBracket q 2 : ℂ) * ((n : ℂ) + 1)) =
      (n : ℂ) + 1 := by
    field_simp [hq2_ne]
  calc
    -((n : ℂ) + 1) *
        -∑' l : ℕ, (-1 : ℂ) ^ l * ((q ^ ((h - 1) * (l : ℝ)) : ℝ) : ℂ) *
          (Real.qBracket q (x + (l : ℝ)) : ℂ) ^ n
      = ((n : ℂ) + 1) *
          ∑' l : ℕ, (-1 : ℂ) ^ l * ((q ^ ((h - 1) * (l : ℝ)) : ℝ) : ℂ) *
            (Real.qBracket q (x + (l : ℝ)) : ℂ) ^ n := by ring
    _ = (Real.qBracket q 2 : ℂ)⁻¹ *
          (((n : ℂ) + 1) * (Real.qBracket q 2 : ℂ) *
            ∑' l : ℕ, (-1 : ℂ) ^ l * ((q ^ ((h - 1) * (l : ℝ)) : ℝ) : ℂ) *
              (Real.qBracket q (x + (l : ℝ)) : ℂ) ^ n) := by
        rw [← mul_assoc ((Real.qBracket q 2 : ℂ)⁻¹), mul_comm ((n : ℂ) + 1) (Real.qBracket q 2 : ℂ),
          hcancel]

/-- Bridge relating `unifiedQGenocchiPoly` at $(\beta, k, a, b) = (q, 1, -1, 1)$ to Kim's
$q$-Genocchi polynomial series `kimQGenocchiSeries` for $0 < q < 1$:
$S_{n+1, q, q}(x \mid 1, -1, 1) = [2]_q^{-1} G_{n+1, q}(x)$. -/
theorem unifiedQGenocchiPoly_succ_q_neg_one_eq_kimQGenocchiSeries {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (x : ℝ) (n : ℕ) :
    unifiedQGenocchiPoly (n + 1) (q : ℂ) q x 1 (-1) 1 =
      (Real.qBracket q 2 : ℂ)⁻¹ * (kimQGenocchiSeries q x n : ℂ) := by
  have h := unifiedQGenocchiPoly_succ_eq_hqGenocchiSeries (h := 2) (by norm_num) hq0 hq1 x n
  simpa only [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, hqGenocchiSeries_two] using h

end CrossSectionBridges

end Papers.arxiv_1107_5950
