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

public import Papers.arxiv_1112_4830.HermiteDensity
public import Papers.arxiv_1112_4830.SymmetricExpansions

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FinCases

/-!
# Generalizations of the Askey--Wilson Integral and Kernel-Product Expansions

Formalization of the $n$-parameter continuous $q$-Hermite kernel-product densities
$g_n(x \mid \mathbf{a}^{(n)}, q)$, their integral normalizations $A_n(\mathbf{a}^{(n)}, q)$ and
normalized $q$-Hermite moments $T_j^{(n)}(\mathbf{a}^{(n)}, q)$, recursive shift identities,
closed-form $n = 0, 1, 2, 3, 4$ evaluations, five-variable general and $q = 0$ free-case integrals,
and the $q = 1$ classical Gaussian--Hermite specialization for Paweł J. Szabłowski,
*"Askey--Wilson Integral and its Generalizations"* (`arXiv:1112.4830v3`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1112_4830.genQHermiteProd`,
  `Papers.arxiv_1112_4830.genQHermiteProd_nonneg`,
  `Papers.arxiv_1112_4830.genQHermiteProd_pos`,
  `Papers.arxiv_1112_4830.continuousOn_genQHermiteProd`,
  `Papers.arxiv_1112_4830.intervalIntegrable_genQHermiteProd`,
  `Papers.arxiv_1112_4830.genQHermiteProd_comp_perm`,
  `Papers.arxiv_1112_4830.genQHermiteProd_le_of_nonneg`,
  `Papers.arxiv_1112_4830.genQHermiteProd_zero_gt_bound_neg_half`.
* `Papers.arxiv_1112_4830.genIntegralA`, `Papers.arxiv_1112_4830.genCoeffT`,
  `Papers.arxiv_1112_4830.genIntegralA_pos`,
  `Papers.arxiv_1112_4830.genIntegralA_comp_perm`,
  `Papers.arxiv_1112_4830.genCoeffT_comp_perm`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_genQHermiteProd`,
  `Papers.arxiv_1112_4830.summable_abs_genCoeffT_mul_rogersSzego_one`,
  `Papers.arxiv_1112_4830.hasSum_genQHermiteProd`,
  `Papers.arxiv_1112_4830.genQHermiteProd_eq_tsum`,
  `Papers.arxiv_1112_4830.summable_sq_genCoeffT`,
  `Papers.arxiv_1112_4830.tsum_sq_genCoeffT_div_qPochhammer`,
  `Papers.arxiv_1112_4830.exists_genIntegralA_genCoeffT`.
* `Papers.arxiv_1112_4830.genIntegralA_zero`, `Papers.arxiv_1112_4830.genCoeffT_fin_zero`,
  `Papers.arxiv_1112_4830.genIntegralA_one_var`, `Papers.arxiv_1112_4830.genCoeffT_one_var`,
  `Papers.arxiv_1112_4830.genIntegralA_two`, `Papers.arxiv_1112_4830.genCoeffT_two`,
  `Papers.arxiv_1112_4830.genIntegralA_three`, `Papers.arxiv_1112_4830.genCoeffT_three`,
  `Papers.arxiv_1112_4830.genIntegralA_four`, `Papers.arxiv_1112_4830.genCoeffT_four`.
* `Papers.arxiv_1112_4830.genAuxH`,
  `Papers.arxiv_1112_4830.tsum_pow_div_qPochhammer_mul_genCoeffT_shift_eq_genAuxH_mul`,
  `Papers.arxiv_1112_4830.genIntegralA_succ`, `Papers.arxiv_1112_4830.genCoeffT_succ`,
  `Papers.arxiv_1112_4830.not_exists_genCoeffT_three_indep_last`.
* `Papers.arxiv_1112_4830.genIntegralA_five`,
  `Papers.arxiv_1112_4830.integral_genQHermiteProd_five`,
  `Papers.arxiv_1112_4830.integral_genQHermiteProd_five_ne_spurious_qPochhammerInf`,
  `Papers.arxiv_1112_4830.genIntegralA_five_zero_left`,
  `Papers.arxiv_1112_4830.integral_genQHermiteProd_five_zero_left`.
* `Papers.arxiv_1112_4830.genGaussianHermiteProd`,
  `Papers.arxiv_1112_4830.genGaussianIntegralA`,
  `Papers.arxiv_1112_4830.genGaussianCoeffT`,
  `Papers.arxiv_1112_4830.genGaussianHermiteProd_eq_exp_mul_shift`,
  `Papers.arxiv_1112_4830.hasSum_genGaussianHermiteProd`,
  `Papers.arxiv_1112_4830.genGaussianHermiteProd_eq_tsum`,
  `Papers.arxiv_1112_4830.integral_genGaussianHermiteProd`,
  `Papers.arxiv_1112_4830.integral_hermite_mul_genGaussianHermiteProd`,
  `Papers.arxiv_1112_4830.genGaussianIntegralA_eq`,
  `Papers.arxiv_1112_4830.genGaussianCoeffT_eq`.

## Source correspondence

Corresponds to Section 3.1 (lines 800--1014) and Section 4 (lines 1270--1373) of `main.tex`
(`arXiv:1112.4830v3`):

* Kernel-product density $g_n(x \mid \mathbf{a}^{(n)}, q)$ and Eq. (3.1) (lines 806--825):
  `genQHermiteProd`, `genQHermiteProd_zero`, `genQHermiteProd_succ`,
  `genQHermiteProd_one_eq_bigQHermiteDensity`, `genQHermiteProd_nonneg`, `genQHermiteProd_pos`,
  `continuousOn_genQHermiteProd`, `intervalIntegrable_genQHermiteProd`,
  `genQHermiteProd_comp_perm`, `genQHermiteProd_le_of_nonneg`,
  `genQHermiteProd_zero_gt_bound_neg_half`.
* Lemma 3, Eqs. (3.2)--(3.3) (lines 829--885): `genIntegralA`,
  `genCoeffT`, `genIntegralA_pos`, `genIntegralA_comp_perm`, `genCoeffT_comp_perm`,
  `integral_contQHermite_mul_genQHermiteProd`, `genCoeffT_zero`,
  `summable_abs_genCoeffT_mul_rogersSzego_one`, `hasSum_genQHermiteProd`,
  `genQHermiteProd_eq_tsum`, `summable_sq_genCoeffT`, `exists_genIntegralA_genCoeffT`, plus
  Section 2 specializations ($n = 0, 1, 2, 3, 4$) in `genIntegralA_zero`--`genCoeffT_four`.
* Proposition 3 (lines 890--916 and proof on lines 1270--1343): `genAuxH`,
  `tsum_pow_div_qPochhammer_mul_genCoeffT_pos`,
  `tsum_pow_div_qPochhammer_mul_genCoeffT_shift_eq_genAuxH_mul`, `genIntegralA_succ`,
  `genCoeffT_succ`, and counterexample `not_exists_genCoeffT_three_indep_last`.
* Remark 11, Eq. (3.4) (lines 931--941): `genIntegralA_five`, `integral_genQHermiteProd_five`,
  and counterexample `integral_genQHermiteProd_five_ne_spurious_qPochhammerInf`.
* Theorem 2 (lines 947--983 and proof on lines 1345--1373): part (i) is
  `sigma4_zero_left` (exported from `SymmetricExpansions`); part (ii) is
  `genIntegralA_five_zero_left` and `integral_genQHermiteProd_five_zero_left`.
* Proposition 4 (lines 990--1014): `genGaussianHermiteProd`,
  `genGaussianHermiteProd_eq_exp_div_sqrt`, `genGaussianHermiteProd_eq_exp_mul_shift`,
  `hasSum_genGaussianHermiteProd`, `genGaussianHermiteProd_eq_tsum`,
  `integral_genGaussianHermiteProd`, `integral_hermite_mul_genGaussianHermiteProd`,
  `genGaussianIntegralA`, `genGaussianCoeffT`, `genGaussianIntegralA_eq`, `genGaussianCoeffT_eq`.

## Formalization notes

* In `arXiv:1112.4830v3`, Proposition 3(ii) (`main.tex`, lines 890--916), after lines 891--900
  define $H_s^{(n)}(\mathbf{a}^{(n)}, q)$ as a function of all $n$ variables
  $\mathbf{a}^{(n)} = (a_1, \ldots, a_n)$, the recursion on lines 912--914 writes
  $H_s^{(n - 1)}(\mathbf{a}^{(n - 1)}, q)$ instead of $H_s^{(n)}(\mathbf{a}^{(n)}, q)$ (and lines
  1335--1341 in the proof similarly write $H_{r - j}^{(n)}(\mathbf{a}^{(n)}, q)$ at step
  $n \to n + 1$). Witnessed on genuine carriers by `not_exists_genCoeffT_three_indep_last` at
  $n = 3$, $q = 0$, $a_1 = a_2 = 1/2$, varying $a_3 \in \{0, 1/2\}$ (where
  $T_1^{(3)}(a_1, a_2, a_3, 0) - a_3 = a_1 + a_2 - a_1 a_2 a_3$ depends non-constantly on $a_3$),
  and repaired in `genCoeffT_succ` using `genAuxH q a s`.
* In `arXiv:1112.4830v3`, Remark 11, Eq. (3.4) (`main.tex`, lines 931--941), an extraneous
  factor $(q; q)_\infty$ is printed in the denominator (already included inside $f_h(x \mid q)$ in
  Eq. (1.16) and omitted when Eq. (3.4) is applied at $q = 0$ on lines 1370--1372 and in the open
  question on lines 1034--1040). Witnessed on genuine carriers by
  `integral_genQHermiteProd_five_ne_spurious_qPochhammerInf` at $q = 1/2$, $a = 0$, where
  $\int_{-1}^1 g_5(x \mid 0, 1/2) \, dx = 1 \ne 1 / (1/2; 1/2)_\infty$, and repaired in
  `genIntegralA_five` and `integral_genQHermiteProd_five`.
* The inline upper bound Eq. (3.1) (`main.tex`, lines 818--825) inherits the $q \ge 0$ restriction
  of Eq. (1.17): it holds for $0 \le q < 1$ (`genQHermiteProd_le_of_nonneg`) and fails for
  $-1 < q < 0$ (`genQHermiteProd_zero_gt_bound_neg_half`). No theorem depends on Eq. (3.1).
-/

public section

namespace Papers.arxiv_1112_4830

/-! ### Part 1: Generalized kernel-product density $g_n(x \mid \mathbf{a}^{(n)}, q)$ -/

section KernelProductDensity

/-- Generalized $n$-parameter continuous $q$-Hermite kernel-product density
$g_n(x \mid a, q) = f_h(x \mid q) \prod_{i = 0}^{n - 1} \varphi_h(x \mid a_i, q)$ on $[-1, 1]$. -/
noncomputable def genQHermiteProd (q : ℝ) {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : ℝ :=
  qHermiteDensity q x * ∏ i : Fin n, qHermiteKernel q (a i) x

/-- Defining product formula for `genQHermiteProd`. -/
theorem genQHermiteProd_def (q : ℝ) {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    genQHermiteProd q a x = qHermiteDensity q x * ∏ i : Fin n, qHermiteKernel q (a i) x := by
  rfl

/-- Zero-parameter specialization $g_0(x \mid a, q) = f_h(x \mid q)$. -/
@[simp, grind =]
theorem genQHermiteProd_zero (q : ℝ) (a : Fin 0 → ℝ) (x : ℝ) :
    genQHermiteProd q a x = qHermiteDensity q x := by
  simp [genQHermiteProd_def]

/-- Multiplicative step $g_{n + 1}(x \mid a, q) =
g_n(x \mid \mathrm{Fin.init}\,a, q) \, \varphi_h(x \mid a_{\mathrm{last}}, q)$. -/
@[simp, grind =]
theorem genQHermiteProd_succ (q : ℝ) {n : ℕ} (a : Fin (n + 1) → ℝ) (x : ℝ) :
    genQHermiteProd q a x =
      genQHermiteProd q (Fin.init a) x * qHermiteKernel q (a (Fin.last n)) x := by
  rw [genQHermiteProd_def, genQHermiteProd_def, Fin.prod_univ_castSucc]
  change qHermiteDensity q x * ((∏ i : Fin n, qHermiteKernel q (Fin.init a i) x) *
      qHermiteKernel q (a (Fin.last n)) x) = _
  ring

/-- One-parameter specialization $g_1(x \mid a, q) = f_{bh}(x \mid a_0, q)$ matching the big
$q$-Hermite density. -/
theorem genQHermiteProd_one_eq_bigQHermiteDensity (q : ℝ) (a : Fin 1 → ℝ) (x : ℝ) :
    genQHermiteProd q a x = bigQHermiteDensity q (a 0) x := by
  rw [genQHermiteProd_def, Fin.prod_univ_one, bigQHermiteDensity_def]

/-- Vanishing-parameter specialization $g_n(x \mid 0, q) = f_h(x \mid q)$. -/
@[simp, grind =]
theorem genQHermiteProd_zero_params (q : ℝ) {n : ℕ} (x : ℝ) :
    genQHermiteProd q (0 : Fin n → ℝ) x = qHermiteDensity q x := by
  simp [genQHermiteProd_def]

/-- Nonnegativity $0 \le g_n(x \mid a, q)$ on $[-1, 1]$ when $|q| < 1$ and $|a_i| < 1$. -/
theorem genQHermiteProd_nonneg {q x : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) (hx : |x| ≤ 1) :
    0 ≤ genQHermiteProd q a x := by
  rw [genQHermiteProd_def]
  exact mul_nonneg (qHermiteDensity_nonneg hq hx)
    (Finset.prod_nonneg fun i _ ↦ (qHermiteKernel_pos hq (ha i) hx).le)

/-- Strict positivity $0 < g_n(x \mid a, q)$ on $(-1, 1)$ when $|q| < 1$ and $|a_i| < 1$. -/
theorem genQHermiteProd_pos {q x : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) (hx : |x| < 1) :
    0 < genQHermiteProd q a x := by
  rw [genQHermiteProd_def]
  exact mul_pos (qHermiteDensity_pos hq hx)
    (Finset.prod_pos fun i _ ↦ qHermiteKernel_pos hq (ha i) hx.le)

/-- Continuity of $x \mapsto g_n(x \mid a, q)$ on $[-1, 1]$ when $|q| < 1$ and $|a_i| < 1$. -/
theorem continuousOn_genQHermiteProd {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) :
    ContinuousOn (genQHermiteProd q a) (Set.Icc (-1) 1) := by
  induction n with
  | zero =>
    exact (continuousOn_qHermiteDensity hq).congr fun x _ ↦ genQHermiteProd_zero q a x
  | succ n ih =>
    exact ((ih (a := Fin.init a) fun i ↦ ha i.castSucc).mul
      (continuousOn_qHermiteKernel hq (ha (Fin.last n)))).congr
      fun x _ ↦ genQHermiteProd_succ q a x

/-- Interval integrability of $g_n(x \mid a, q)$ on $[-1, 1]$ when $|q| < 1$ and $|a_i| < 1$. -/
theorem intervalIntegrable_genQHermiteProd {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) :
    IntervalIntegrable (genQHermiteProd q a) MeasureTheory.volume (-1) 1 := by
  have hc : ContinuousOn (genQHermiteProd q a) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact continuousOn_genQHermiteProd hq ha
  exact hc.intervalIntegrable

/-- Interval integrability of $h_j(x \mid q) \, g_n(x \mid a, q)$ on $[-1, 1]$ when $|q| < 1$ and
$|a_i| < 1$. -/
theorem intervalIntegrable_contQHermite_mul_genQHermiteProd {q : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hq : |q| < 1) (ha : ∀ i : Fin n, |a i| < 1) (j : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ contQHermite q x j * genQHermiteProd q a x)
      MeasureTheory.volume (-1) 1 := by
  have hp : Continuous fun x : ℝ ↦ contQHermite q x j := by
    simpa only [contQHermite_def] using (contQHermitePoly q j).continuous
  have hc : ContinuousOn (fun x : ℝ ↦ contQHermite q x j * genQHermiteProd q a x)
      (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact hp.continuousOn.mul (continuousOn_genQHermiteProd hq ha)
  exact hc.intervalIntegrable

/-- Full $\mathfrak{S}_n$-permutation symmetry of `genQHermiteProd` in its parameter vector `a`. -/
theorem genQHermiteProd_comp_perm (q : ℝ) {n : ℕ} (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (x : ℝ) :
    genQHermiteProd q (a ∘ π) x = genQHermiteProd q a x := by
  rw [genQHermiteProd_def, genQHermiteProd_def]
  congr 1
  exact Equiv.prod_comp π fun i ↦ qHermiteKernel q (a i) x

/-- Pointwise upper bound $g_n(x \mid \mathbf{a}^{(n)}, q) \le
\frac{2 (q; q)_\infty (-q; q)_\infty^2}{\pi} \prod_{j = 1}^n \frac{1}{(|a_j|; q)_\infty^2}$ on
$[-1, 1]$ for $0 \le q < 1$ and $|a_j| < 1$ (Eq. (3.1), restricted to $q \ge 0$). -/
theorem genQHermiteProd_le_of_nonneg {q x : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : ∀ i : Fin n, |a i| < 1) (hx : |x| ≤ 1) :
    genQHermiteProd q a x ≤
      2 * TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q ^ 2 / Real.pi *
        ∏ i : Fin n, 1 / TauCeti.qPochhammerInf |a i| q ^ 2 := by
  have hq : |q| < 1 := by rwa [abs_of_nonneg hq0]
  rw [genQHermiteProd_def]
  refine mul_le_mul (qHermiteDensity_le_of_nonneg hq0 hq1 hx) ?_
    (Finset.prod_nonneg fun i _ ↦ (qHermiteKernel_pos hq (ha i) hx).le) ?_
  · exact Finset.prod_le_prod₀ (fun i _ ↦ (qHermiteKernel_pos hq (ha i) hx).le)
      fun i _ ↦ qHermiteKernel_le hq (ha i) hx
  · have hqinf : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_pos_of_abs_lt_one hq hq
    positivity

/-- Counterexample witness showing that the inline upper bound Eq. (3.1) fails for negative $q$
(at $n = 0$, $q = -1/2$, $x = 1/2$). -/
theorem genQHermiteProd_zero_gt_bound_neg_half (a : Fin 0 → ℝ) :
    2 * TauCeti.qPochhammerInf (-1 / 2 : ℝ) (-1 / 2) *
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (-1 / 2) ^ 2 / Real.pi *
        (∏ i : Fin 0, 1 / TauCeti.qPochhammerInf |a i| (-1 / 2) ^ 2) <
      genQHermiteProd (-1 / 2) a (1 / 2) := by
  simp only [Fin.prod_univ_zero, mul_one, genQHermiteProd_zero]
  exact qHermiteDensity_gt_bound_neg_half

end KernelProductDensity

/-! ### Part 2: Generalized integral $A_n$, moments $T_j^{(n)}$, series expansion, and $n \le 4$ -/

section ExpansionAndMoments

/-- Generalized kernel-product integral $A_n(a, q) = \int_{-1}^1 g_n(x \mid a, q) \, dx$. -/
noncomputable def genIntegralA (q : ℝ) {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, genQHermiteProd q a x

/-- Defining integral formula for `genIntegralA`. -/
theorem genIntegralA_def (q : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    genIntegralA q a = ∫ x in (-1 : ℝ)..1, genQHermiteProd q a x := by
  rfl

/-- Normalized continuous $q$-Hermite moment sequence
$T_j^{(n)}(a, q) = \frac{1}{A_n(a, q)} \int_{-1}^1 h_j(x \mid q) \, g_n(x \mid a, q) \, dx$. -/
noncomputable def genCoeffT (q : ℝ) {n : ℕ} (a : Fin n → ℝ) (j : ℕ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, contQHermite q x j * genQHermiteProd q a x) / genIntegralA q a

/-- Defining normalized-moment formula for `genCoeffT`. -/
theorem genCoeffT_def (q : ℝ) {n : ℕ} (a : Fin n → ℝ) (j : ℕ) :
    genCoeffT q a j =
      (∫ x in (-1 : ℝ)..1, contQHermite q x j * genQHermiteProd q a x) / genIntegralA q a := by
  rfl

/-- Strict positivity $0 < A_n(a, q)$ when $|q| < 1$ and $|a_i| < 1$. -/
theorem genIntegralA_pos {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) :
    0 < genIntegralA q a := by
  rw [genIntegralA_def]
  refine intervalIntegral.integral_pos (by norm_num) (continuousOn_genQHermiteProd hq ha)
    (fun x hx ↦ genQHermiteProd_nonneg hq ha (abs_le.mpr ⟨hx.1.le, hx.2⟩))
    ⟨0, by norm_num, genQHermiteProd_pos hq ha (by norm_num)⟩

/-- Nonvanishing $A_n(a, q) \ne 0$ when $|q| < 1$ and $|a_i| < 1$. -/
theorem genIntegralA_ne_zero {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) :
    genIntegralA q a ≠ 0 :=
  (genIntegralA_pos hq ha).ne'

/-- Full $\mathfrak{S}_n$-permutation symmetry of `genIntegralA`. -/
theorem genIntegralA_comp_perm (q : ℝ) {n : ℕ} (a : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    genIntegralA q (a ∘ π) = genIntegralA q a := by
  simp only [genIntegralA_def, genQHermiteProd_comp_perm]

/-- Full $\mathfrak{S}_n$-permutation symmetry of `genCoeffT`. -/
theorem genCoeffT_comp_perm (q : ℝ) {n : ℕ} (a : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (j : ℕ) :
    genCoeffT q (a ∘ π) j = genCoeffT q a j := by
  simp only [genCoeffT_def, genQHermiteProd_comp_perm, genIntegralA_comp_perm]

/-- Moment identity $\int_{-1}^1 h_j(x \mid q) \, g_n(x \mid a, q) \, dx =
A_n(a, q) \, T_j^{(n)}(a, q)$ for $|q| < 1$ and $|a_i| < 1$. -/
theorem integral_contQHermite_mul_genQHermiteProd {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) (j : ℕ) :
    (∫ x in (-1 : ℝ)..1, contQHermite q x j * genQHermiteProd q a x) =
      genIntegralA q a * genCoeffT q a j := by
  rw [genCoeffT_def, mul_div_cancel₀ _ (genIntegralA_ne_zero hq ha)]

/-- Zeroth normalized moment $T_0^{(n)}(a, q) = 1$ for $|q| < 1$ and $|a_i| < 1$. -/
theorem genCoeffT_zero {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) :
    genCoeffT q a 0 = 1 := by
  rw [genCoeffT_def]
  simp only [contQHermite_zero, one_mul, ← genIntegralA_def]
  exact div_self (genIntegralA_ne_zero hq ha)

private noncomputable def kernelProdCoeff (q : ℝ) : ∀ {n : ℕ}, (Fin n → ℝ) → ℕ → ℝ
  | 0, _, j => if j = 0 then 1 else 0
  | n + 1, a, r =>
      contQHermiteBilinearCoeff q (kernelProdCoeff q (Fin.init a))
        (fun k ↦ (a (Fin.last n)) ^ k) r

private lemma summable_abs_bilinear_coeff_real {q : ℝ} (hq : |q| < 1) {c d : ℕ → ℝ}
    (hc : Summable fun j : ℕ ↦ |c j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (hd : Summable fun k : ℕ ↦ |d k| / TauCeti.qPochhammer q q k * rogersSzego q 1 k) :
    Summable fun r : ℕ ↦
      |contQHermiteBilinearCoeff q c d r| / TauCeti.qPochhammer q q r * rogersSzego q 1 r := by
  have hc' : Summable fun j : ℕ ↦ ‖(c j : ℂ)‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j :=
    hc.congr fun j ↦ by simp [Complex.norm_real]
  have hd' : Summable fun k : ℕ ↦ ‖(d k : ℂ)‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k :=
    hd.congr fun k ↦ by simp [Complex.norm_real]
  refine (summable_bilinear_coeff_mul_rogersSzego_one hq hc' hd').congr fun r ↦ ?_
  have hcoeff :
      contQHermiteBilinearCoeff (q : ℂ) (fun j ↦ (c j : ℂ)) (fun k ↦ (d k : ℂ)) r =
        ((contQHermiteBilinearCoeff q c d r : ℝ) : ℂ) := by
    rw [contQHermiteBilinearCoeff_def, contQHermiteBilinearCoeff_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hqb : QAnalogue.qBinom (q : ℂ) r s = ((QAnalogue.qBinom q r s : ℝ) : ℂ) :=
      (QAnalogue.map_qBinom Complex.ofRealHom q r s).symm
    rw [Complex.ofReal_mul, hqb, Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun m ↦ ?_
    have hpoch : TauCeti.qPochhammer (q : ℂ) (q : ℂ) m = ((TauCeti.qPochhammer q q m : ℝ) : ℂ) :=
      (TauCeti.map_qPochhammer Complex.ofRealHom q q m).symm
    rw [hpoch]; push_cast; rfl
  rw [hcoeff, Complex.norm_real, Real.norm_eq_abs]

private lemma summable_abs_pow_mul_rogersSzego_one {q t : ℝ} (hq : |q| < 1) (ht : |t| < 1) :
    Summable fun k : ℕ ↦ |t ^ k| / TauCeti.qPochhammer q q k * rogersSzego q 1 k := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have htr : ‖|t|‖ < 1 := by rwa [Real.norm_of_nonneg (abs_nonneg t)]
  exact (hasSum_rogersSzego_one hqr htr).summable.congr fun k ↦ by rw [abs_pow]

private lemma kernelProdCoeff_summable_and_tsum {q : ℝ} (hq : |q| < 1) :
    ∀ {n : ℕ} {a : Fin n → ℝ}, (∀ i : Fin n, |a i| < 1) →
      (Summable fun j : ℕ ↦
          |kernelProdCoeff q a j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j) ∧
        ∀ x : ℝ, |x| ≤ 1 →
          (∏ i : Fin n, qHermiteKernel q (a i) x) =
            ∑' j : ℕ, kernelProdCoeff q a j / TauCeti.qPochhammer q q j * contQHermite q x j
  | 0, _, _ => ⟨summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      simp [kernelProdCoeff, Finset.notMem_singleton.mp hj], fun x _ ↦ by
      rw [Fin.prod_univ_zero, tsum_eq_single 0 (fun j hj ↦ by simp [kernelProdCoeff, hj])]
      simp [kernelProdCoeff]⟩
  | n + 1, a, ha => by
      obtain ⟨hsum, htsum⟩ := kernelProdCoeff_summable_and_tsum hq (a := Fin.init a)
        fun i ↦ ha i.castSucc
      have hd := summable_abs_pow_mul_rogersSzego_one hq (ha (Fin.last n))
      refine ⟨summable_abs_bilinear_coeff_real hq hsum hd, fun x hx ↦ ?_⟩
      rw [Fin.prod_univ_castSucc]
      change (∏ i : Fin n, qHermiteKernel q (Fin.init a i) x) *
          qHermiteKernel q (a (Fin.last n)) x = _
      rw [htsum x hx, qHermiteKernel_def, tsum_contQHermite_bilinear_real hq hx hsum hd]; rfl

private lemma genIntegralA_mul_genCoeffT_eq_of_kernel_tsum {q : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hq : |q| < 1) {c : ℕ → ℝ}
    (hc : Summable fun j : ℕ ↦ |c j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (heq : ∀ x : ℝ, |x| ≤ 1 →
      (∏ i : Fin n, qHermiteKernel q (a i) x) =
        ∑' j : ℕ, c j / TauCeti.qPochhammer q q j * contQHermite q x j)
    (ha : ∀ i : Fin n, |a i| < 1) (j : ℕ) :
    genIntegralA q a * genCoeffT q a j = c j := by
  rw [← integral_contQHermite_mul_genQHermiteProd hq ha j]
  have hbd : ∀ k : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖c k / TauCeti.qPochhammer q q k * contQHermite q x k‖ ≤
        |c k| / TauCeti.qPochhammer q q k * rogersSzego q 1 k := fun k x hx ↦ by
    have hpoch := qPochhammer_self_pos_of_abs_lt_one hq k
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hpoch]
    exact mul_le_mul_of_nonneg_left
      (abs_contQHermite_le_rogersSzego_one hq (abs_le.mpr hx) k)
      (div_nonneg (abs_nonneg _) hpoch.le)
  refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
    (integral_contQHermite_mul_qHermiteDensity_tsum hq c hc hbd j)
  rw [Set.uIcc_of_le (by norm_num)] at hx
  rw [genQHermiteProd_def, heq x (abs_le.mpr hx)]; ring

private lemma kernelProdCoeff_eq_genIntegralA_mul_genCoeffT {q : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hq : |q| < 1) (ha : ∀ i : Fin n, |a i| < 1) (j : ℕ) :
    kernelProdCoeff q a j = genIntegralA q a * genCoeffT q a j := by
  obtain ⟨hsum, htsum⟩ := kernelProdCoeff_summable_and_tsum hq ha
  exact (genIntegralA_mul_genCoeffT_eq_of_kernel_tsum hq hsum htsum ha j).symm

/-- Positive $w_j(1 \mid q)$-majorant summability
$\sum_{j = 0}^\infty \frac{|T_j^{(n)}(a, q)|}{(q; q)_j} w_j(1 \mid q) < \infty$ when $|q| < 1$ and
$|a_i| < 1$. -/
theorem summable_abs_genCoeffT_mul_rogersSzego_one {q : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hq : |q| < 1) (ha : ∀ i : Fin n, |a i| < 1) :
    Summable fun j : ℕ ↦ |genCoeffT q a j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
  have hA := genIntegralA_pos hq ha
  obtain ⟨hsum, _⟩ := kernelProdCoeff_summable_and_tsum hq ha
  refine (hsum.mul_left (genIntegralA q a)⁻¹).congr fun j ↦ ?_
  rw [kernelProdCoeff_eq_genIntegralA_mul_genCoeffT hq ha j, abs_mul, abs_of_pos hA]
  field_simp [hA.ne']

/-- Pointwise `HasSum` expansion of the continuous $q$-Hermite kernel product on $[-1, 1]$ in terms
of $A_n(a, q)$ and $T_j^{(n)}(a, q)$. -/
theorem hasSum_prod_qHermiteKernel {q x : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) (hx : |x| ≤ 1) :
    HasSum
      (fun j : ℕ ↦
        genIntegralA q a * (genCoeffT q a j / TauCeti.qPochhammer q q j * contQHermite q x j))
      (∏ i : Fin n, qHermiteKernel q (a i) x) := by
  obtain ⟨hsum, htsum⟩ := kernelProdCoeff_summable_and_tsum hq ha
  have hs : Summable fun j : ℕ ↦
      kernelProdCoeff q a j / TauCeti.qPochhammer q q j * contQHermite q x j := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hsum)
    have hpoch := qPochhammer_self_pos_of_abs_lt_one hq j
    rw [abs_mul, abs_div, abs_of_pos hpoch]
    exact mul_le_mul_of_nonneg_left (abs_contQHermite_le_rogersSzego_one hq hx j)
      (div_nonneg (abs_nonneg _) hpoch.le)
  rw [htsum x hx]
  refine hs.hasSum.congr_fun fun j ↦ ?_
  rw [kernelProdCoeff_eq_genIntegralA_mul_genCoeffT hq ha j]; ring

/-- Pointwise `HasSum` continuous $q$-Hermite expansion of `genQHermiteProd` on $[-1, 1]$:
$\sum_{j = 0}^\infty A_n(a, q) \, f_h(x \mid q) \, \frac{T_j^{(n)}(a, q)}{(q; q)_j} h_j(x \mid q) =
g_n(x \mid a, q)$. -/
theorem hasSum_genQHermiteProd {q x : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) (hx : |x| ≤ 1) :
    HasSum
      (fun j : ℕ ↦
        genIntegralA q a * qHermiteDensity q x *
          (genCoeffT q a j / TauCeti.qPochhammer q q j * contQHermite q x j))
      (genQHermiteProd q a x) := by
  rw [genQHermiteProd_def]
  exact ((hasSum_prod_qHermiteKernel hq ha hx).mul_left (qHermiteDensity q x)).congr_fun
    fun _ ↦ by ring

/-- Pointwise `tsum` continuous $q$-Hermite expansion of `genQHermiteProd` on $[-1, 1]$:
$g_n(x \mid a, q) = A_n(a, q) \, f_h(x \mid q) \sum_{j = 0}^\infty \frac{T_j^{(n)}(a, q)}{(q; q)_j}
h_j(x \mid q)$. -/
theorem genQHermiteProd_eq_tsum {q x : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) (hx : |x| ≤ 1) :
    genQHermiteProd q a x =
      genIntegralA q a * qHermiteDensity q x *
        ∑' j : ℕ, genCoeffT q a j / TauCeti.qPochhammer q q j * contQHermite q x j := by
  rw [genQHermiteProd_def, ← (hasSum_prod_qHermiteKernel hq ha hx).tsum_eq, tsum_mul_left]; ring

private lemma one_le_rogersSzego_one {q : ℝ} (hq : |q| < 1) (j : ℕ) :
    1 ≤ rogersSzego q 1 j := by
  rw [rogersSzego_def]
  simpa using Finset.single_le_sum (f := fun k ↦ QAnalogue.qBinom q j k * (1 : ℝ) ^ k)
    (fun k _ ↦ by simp [qBinom_nonneg_of_abs_lt_one hq j k])
    (Finset.mem_range.mpr (Nat.succ_pos j))

/-- Absolute $\ell^1$-summability $\sum_{j = 0}^\infty |T_j^{(n)}(a, q)| < \infty$ when $|q| < 1$
and $|a_i| < 1$. -/
theorem summable_abs_genCoeffT {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) :
    Summable fun j : ℕ ↦ |genCoeffT q a j| := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  let M : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    ((summable_abs_genCoeffT_mul_rogersSzego_one hq ha).mul_left M)
  have hpoch_pos := qPochhammer_self_pos_of_abs_lt_one hq j
  have hpoch_le : TauCeti.qPochhammer q q j ≤ M :=
    (Real.le_norm_self _).trans (QCalculus.norm_qPochhammer_le_exp q hqr j)
  calc
    |genCoeffT q a j|
        = TauCeti.qPochhammer q q j * (|genCoeffT q a j| / TauCeti.qPochhammer q q j * 1) := by
          field_simp [hpoch_pos.ne']
    _ ≤ M * (|genCoeffT q a j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j) :=
          mul_le_mul hpoch_le (mul_le_mul_of_nonneg_left (one_le_rogersSzego_one hq j)
            (by positivity)) (by positivity) (Real.exp_nonneg _)

/-- Square-summability $\sum_{j = 0}^\infty (T_j^{(n)}(a, q))^2 < \infty$ when $|q| < 1$ and
$|a_i| < 1$. -/
theorem summable_sq_genCoeffT {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) :
    Summable fun j : ℕ ↦ (genCoeffT q a j) ^ 2 := by
  have hs := summable_abs_genCoeffT hq ha
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    (hs.mul_left (∑' k : ℕ, |genCoeffT q a k|))
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum j fun _ _ ↦ abs_nonneg _) (abs_nonneg _)

/-- Weighted $L^2(f_h)$ Parseval identity
$\sum_{m = 0}^\infty \frac{(T_m^{(n)}(a, q))^2}{(q; q)_m} =
\frac{1}{A_n(a, q)^2} \int_{-1}^1 \left(\prod_{i = 0}^{n - 1} \varphi_h(x \mid a_i, q)\right)^2
f_h(x \mid q) \, dx$ for $|q| < 1$ and $|a_i| < 1$. -/
theorem tsum_sq_genCoeffT_div_qPochhammer {q : ℝ} {n : ℕ} {a : Fin n → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin n, |a i| < 1) :
    (∑' m : ℕ, (genCoeffT q a m) ^ 2 / TauCeti.qPochhammer q q m) =
      (1 / genIntegralA q a ^ 2) *
        ∫ x in (-1 : ℝ)..1, (∏ i : Fin n, qHermiteKernel q (a i) x) ^ 2 * qHermiteDensity q x := by
  have hT := summable_abs_genCoeffT_mul_rogersSzego_one hq ha
  let B : ℕ → ℝ := contQHermiteBilinearCoeff q (genCoeffT q a) (genCoeffT q a)
  have hB_sum := summable_abs_bilinear_coeff_real hq hT hT
  have hbd : ∀ r : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖B r / TauCeti.qPochhammer q q r * contQHermite q x r‖ ≤
        |B r| / TauCeti.qPochhammer q q r * rogersSzego q 1 r := fun r x hx ↦ by
    have hpoch := qPochhammer_self_pos_of_abs_lt_one hq r
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hpoch]
    exact mul_le_mul_of_nonneg_left
      (abs_contQHermite_le_rogersSzego_one hq (abs_le.mpr hx) r)
      (div_nonneg (abs_nonneg _) hpoch.le)
  have hmom := integral_contQHermite_mul_qHermiteDensity_tsum hq B hB_sum hbd 0
  have hB0 : B 0 = ∑' m : ℕ, (genCoeffT q a m) ^ 2 / TauCeti.qPochhammer q q m := by
    dsimp only [B]
    rw [contQHermiteBilinearCoeff_def, Finset.sum_range_one]
    simp only [QAnalogue.qBinom_zero_right, zero_add, Nat.sub_self, one_mul]
    exact tsum_congr fun m ↦ by ring
  rw [← hB0, ← hmom, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hker :
      (∏ i : Fin n, qHermiteKernel q (a i) x) =
        genIntegralA q a *
          ∑' j : ℕ, genCoeffT q a j / TauCeti.qPochhammer q q j * contQHermite q x j := by
    rw [← (hasSum_prod_qHermiteKernel hq ha hx_abs).tsum_eq, tsum_mul_left]
  have hA_ne := genIntegralA_ne_zero hq ha
  dsimp only [B]
  rw [contQHermite_zero, one_mul, hker, ← tsum_contQHermite_bilinear_real hq hx_abs hT hT]
  field_simp [hA_ne]

/-- Existential symmetric continuous $q$-Hermite expansion and square-summability theorem for
`genQHermiteProd`. -/
theorem exists_genIntegralA_genCoeffT {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    ∃ (A : (Fin n → ℝ) → ℝ) (T : (Fin n → ℝ) → ℕ → ℝ),
      (∀ (a : Fin n → ℝ) (π : Equiv.Perm (Fin n)), A (a ∘ π) = A a) ∧
      (∀ (a : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (j : ℕ), T (a ∘ π) j = T a j) ∧
      (∀ a : Fin n → ℝ, (∀ i : Fin n, |a i| < 1) →
        (∀ x : ℝ, |x| ≤ 1 →
          genQHermiteProd q a x =
            A a * qHermiteDensity q x *
              ∑' j : ℕ, T a j / TauCeti.qPochhammer q q j * contQHermite q x j) ∧
        Summable (fun j : ℕ ↦ (T a j) ^ 2)) :=
  ⟨genIntegralA q, genCoeffT q, genIntegralA_comp_perm q, genCoeffT_comp_perm q,
    fun _ ha ↦ ⟨fun _ hx ↦ genQHermiteProd_eq_tsum hq ha hx, summable_sq_genCoeffT hq ha⟩⟩

/-! #### Explicit closed-form evaluations for $n = 0, 1, 2, 3, 4$ -/

private lemma genIntegralA_and_genCoeffT_of_kernel_tsum {q : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hq : |q| < 1) (ha : ∀ i : Fin n, |a i| < 1) {C : ℝ} {S : ℕ → ℝ} (hS0 : S 0 = 1)
    (hsum : Summable fun j : ℕ ↦ |S j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (htsum : ∀ x : ℝ, |x| ≤ 1 →
      (∏ i : Fin n, qHermiteKernel q (a i) x) =
        C * ∑' j : ℕ, S j / TauCeti.qPochhammer q q j * contQHermite q x j) :
    genIntegralA q a = C ∧ ∀ j : ℕ, genCoeffT q a j = S j := by
  have hsumC : Summable fun j : ℕ ↦ |C * S j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j :=
    (hsum.mul_left |C|).congr fun j ↦ by rw [abs_mul]; ring
  have htsumC : ∀ x : ℝ, |x| ≤ 1 →
      (∏ i : Fin n, qHermiteKernel q (a i) x) =
        ∑' j : ℕ, (C * S j) / TauCeti.qPochhammer q q j * contQHermite q x j := fun x hx ↦ by
    rw [htsum x hx, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  have hprod := genIntegralA_mul_genCoeffT_eq_of_kernel_tsum hq hsumC htsumC ha
  have hA : genIntegralA q a = C := by simpa [genCoeffT_zero hq ha, hS0] using hprod 0
  exact ⟨hA, fun j ↦ mul_left_cancel₀ (genIntegralA_ne_zero hq ha) (hA ▸ hprod j)⟩

/-- Base evaluation $A_0(a, q) = 1$ for $|q| < 1$. -/
theorem genIntegralA_zero {q : ℝ} (hq : |q| < 1) (a : Fin 0 → ℝ) :
    genIntegralA q a = 1 := by
  simpa [genIntegralA_def] using integral_qHermiteDensity hq

/-- Base evaluation $T_j^{(0)}(a, q) = \delta_{j, 0}$ for $|q| < 1$. -/
theorem genCoeffT_fin_zero {q : ℝ} (hq : |q| < 1) (a : Fin 0 → ℝ) (j : ℕ) :
    genCoeffT q a j = if j = 0 then 1 else 0 := by
  rw [genCoeffT_def, genIntegralA_zero hq a, div_one]
  simpa using integral_contQHermite_qHermiteDensity hq j

/-- One-variable evaluation $A_1(a, q) = 1$ for $|q| < 1$ and $|a_0| < 1$. -/
theorem genIntegralA_one_var {q : ℝ} {a : Fin 1 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 1, |a i| < 1) :
    genIntegralA q a = 1 := by
  refine (genIntegralA_and_genCoeffT_of_kernel_tsum hq ha (S := fun j ↦ (a 0) ^ j) (pow_zero _)
    (summable_abs_pow_mul_rogersSzego_one hq (ha 0)) fun x _ ↦ ?_).1
  rw [Fin.prod_univ_one, one_mul, qHermiteKernel_def]

/-- One-variable evaluation $T_j^{(1)}(a, q) = a_0^j$ for $|q| < 1$ and $|a_0| < 1$. -/
theorem genCoeffT_one_var {q : ℝ} {a : Fin 1 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 1, |a i| < 1)
    (j : ℕ) :
    genCoeffT q a j = (a 0) ^ j := by
  refine (genIntegralA_and_genCoeffT_of_kernel_tsum hq ha (C := 1) (pow_zero _)
    (summable_abs_pow_mul_rogersSzego_one hq (ha 0)) fun x _ ↦ ?_).2 j
  rw [Fin.prod_univ_one, one_mul, qHermiteKernel_def]

private lemma summable_abs_symQPoly_two_mul_rogersSzego_one {q a b : ℝ} (hq : |q| < 1)
    (ha : |a| < 1) (hb : |b| < 1) :
    Summable fun j : ℕ ↦
      |symQPoly q ![a, b] j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
  let r : ℝ := max |a| |b|
  have hr0 : 0 ≤ r := le_trans (abs_nonneg a) (le_max_left _ _)
  have hr1 : r < 1 := max_lt ha hb
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hrr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (div_nonneg (abs_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq j).le)
      (rogersSzego_one_pos_of_abs_lt_one hq j).le)
    (fun j ↦ ?_) (hasSum_rogersSzego_one_sq hqr hrr).summable
  have hle : |symQPoly q ![a, b] j| ≤ r ^ j * rogersSzego q 1 j := by
    rw [symQPoly_two_eq, rogersSzego_def, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (qBinom_nonneg_of_abs_lt_one hq j k),
      one_pow, mul_one, mul_comm (r ^ j), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (qBinom_nonneg_of_abs_lt_one hq j k)
    calc
      |a| ^ k * |b| ^ (j - k) ≤ r ^ k * r ^ (j - k) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) k)
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) (j - k))
          (pow_nonneg (abs_nonneg _) _) (pow_nonneg hr0 _)
      _ = r ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
  calc
    |symQPoly q ![a, b] j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j
        ≤ (r ^ j * rogersSzego q 1 j) / TauCeti.qPochhammer q q j * rogersSzego q 1 j :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hle (qPochhammer_self_pos_of_abs_lt_one hq j).le)
            (rogersSzego_one_pos_of_abs_lt_one hq j).le
    _ = r ^ j / TauCeti.qPochhammer q q j * rogersSzego q 1 j ^ 2 := by ring

/-- Two-variable evaluation $A_2(a, q) = 1 / (a_0 a_1; q)_\infty$ for $|q| < 1$ and $|a_i| < 1$. -/
theorem genIntegralA_two {q : ℝ} {a : Fin 2 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 2, |a i| < 1) :
    genIntegralA q a = 1 / TauCeti.qPochhammerInf (a 0 * a 1) q := by
  have heq : ![a 0, a 1] = a := by funext i; fin_cases i <;> rfl
  refine (genIntegralA_and_genCoeffT_of_kernel_tsum hq ha (S := symQPoly q a)
    (symQPoly_zero_deg q a)
    (heq ▸ summable_abs_symQPoly_two_mul_rogersSzego_one hq (ha 0) (ha 1)) fun x hx ↦ ?_).1
  rw [Fin.prod_univ_two, qHermiteKernel_def, qHermiteKernel_def,
    tsum_contQHermite_mul_two_real hq hx (ha 0) (ha 1), heq]

/-- Two-variable evaluation $T_j^{(2)}(a, q) = S_j^{(2)}(a_0, a_1 \mid q)$ for $|q| < 1$ and
$|a_i| < 1$. -/
theorem genCoeffT_two {q : ℝ} {a : Fin 2 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 2, |a i| < 1)
    (j : ℕ) :
    genCoeffT q a j = symQPoly q a j := by
  have heq : ![a 0, a 1] = a := by funext i; fin_cases i <;> rfl
  refine (genIntegralA_and_genCoeffT_of_kernel_tsum hq ha
    (C := 1 / TauCeti.qPochhammerInf (a 0 * a 1) q) (symQPoly_zero_deg q a)
    (heq ▸ summable_abs_symQPoly_two_mul_rogersSzego_one hq (ha 0) (ha 1)) fun x hx ↦ ?_).2 j
  rw [Fin.prod_univ_two, qHermiteKernel_def, qHermiteKernel_def,
    tsum_contQHermite_mul_two_real hq hx (ha 0) (ha 1), heq]

/-- Three-variable evaluation $A_3(a, q) =
1 / ((a_0 a_1; q)_\infty (a_0 a_2; q)_\infty (a_1 a_2; q)_\infty)$ for $|q| < 1$ and
$|a_i| < 1$. -/
theorem genIntegralA_three {q : ℝ} {a : Fin 3 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 3, |a i| < 1) :
    genIntegralA q a =
      1 / (TauCeti.qPochhammerInf (a 0 * a 1) q * TauCeti.qPochhammerInf (a 0 * a 2) q *
          TauCeti.qPochhammerInf (a 1 * a 2) q) := by
  refine (genIntegralA_and_genCoeffT_of_kernel_tsum hq ha (S := sigma3 q (a 0) (a 1) (a 2))
    (by simp [sigma3_def]) (summable_abs_sigma3_mul_rogersSzego_one hq (ha 0) (ha 1) (ha 2))
    fun x hx ↦ ?_).1
  rw [Fin.prod_univ_three, qHermiteKernel_def, qHermiteKernel_def, qHermiteKernel_def,
    tsum_contQHermite_mul_three hq hx (ha 0) (ha 1) (ha 2)]

/-- Three-variable evaluation $T_j^{(3)}(a, q) = \sigma_j^{(3)}(a_0, a_1, a_2 \mid q)$ for
$|q| < 1$ and $|a_i| < 1$. -/
theorem genCoeffT_three {q : ℝ} {a : Fin 3 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 3, |a i| < 1)
    (j : ℕ) :
    genCoeffT q a j = sigma3 q (a 0) (a 1) (a 2) j := by
  refine (genIntegralA_and_genCoeffT_of_kernel_tsum hq ha
    (C := 1 / (TauCeti.qPochhammerInf (a 0 * a 1) q * TauCeti.qPochhammerInf (a 0 * a 2) q *
        TauCeti.qPochhammerInf (a 1 * a 2) q)) (by simp [sigma3_def])
    (summable_abs_sigma3_mul_rogersSzego_one hq (ha 0) (ha 1) (ha 2)) fun x hx ↦ ?_).2 j
  rw [Fin.prod_univ_three, qHermiteKernel_def, qHermiteKernel_def, qHermiteKernel_def,
    tsum_contQHermite_mul_three hq hx (ha 0) (ha 1) (ha 2)]

/-- Four-variable Askey--Wilson evaluation
$A_4(a, q) = \frac{(a_0 a_1 a_2 a_3; q)_\infty}{\prod_{0 \le k < m < 4} (a_k a_m; q)_\infty}$ for
$|q| < 1$ and $|a_i| < 1$. -/
theorem genIntegralA_four {q : ℝ} {a : Fin 4 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 4, |a i| < 1) :
    genIntegralA q a =
      TauCeti.qPochhammerInf (a 0 * a 1 * a 2 * a 3) q /
        ∏ p ∈ Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ,
          TauCeti.qPochhammerInf (a p.1 * a p.2) q := by
  have hflt : Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hprod6 :
      (∏ p ∈ Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ,
          TauCeti.qPochhammerInf (a p.1 * a p.2) q) =
        TauCeti.qPochhammerInf (a 0 * a 1) q * TauCeti.qPochhammerInf (a 0 * a 2) q *
          TauCeti.qPochhammerInf (a 0 * a 3) q * TauCeti.qPochhammerInf (a 1 * a 2) q *
          TauCeti.qPochhammerInf (a 1 * a 3) q * TauCeti.qPochhammerInf (a 2 * a 3) q := by
    rw [hflt]; simp; ring
  rw [hprod6]
  refine (genIntegralA_and_genCoeffT_of_kernel_tsum hq ha (S := sigma4 q (a 0) (a 1) (a 2) (a 3))
    (by simp [sigma4_def])
    (summable_abs_sigma4_mul_rogersSzego_one hq (ha 0) (ha 1) (ha 2) (ha 3)) fun x hx ↦ ?_).1
  rw [Fin.prod_univ_four, qHermiteKernel_def, qHermiteKernel_def, qHermiteKernel_def,
    qHermiteKernel_def, tsum_contQHermite_mul_four hq hx (ha 0) (ha 1) (ha 2) (ha 3)]

/-- Four-variable evaluation $T_j^{(4)}(a, q) = \sigma_j^{(4)}(a_0, a_1, a_2, a_3 \mid q)$ for
$|q| < 1$ and $|a_i| < 1$. -/
theorem genCoeffT_four {q : ℝ} {a : Fin 4 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 4, |a i| < 1)
    (j : ℕ) :
    genCoeffT q a j = sigma4 q (a 0) (a 1) (a 2) (a 3) j := by
  refine (genIntegralA_and_genCoeffT_of_kernel_tsum hq ha
    (C := TauCeti.qPochhammerInf (a 0 * a 1 * a 2 * a 3) q /
      (TauCeti.qPochhammerInf (a 0 * a 1) q * TauCeti.qPochhammerInf (a 0 * a 2) q *
        TauCeti.qPochhammerInf (a 0 * a 3) q * TauCeti.qPochhammerInf (a 1 * a 2) q *
        TauCeti.qPochhammerInf (a 1 * a 3) q * TauCeti.qPochhammerInf (a 2 * a 3) q))
    (by simp [sigma4_def])
    (summable_abs_sigma4_mul_rogersSzego_one hq (ha 0) (ha 1) (ha 2) (ha 3)) fun x hx ↦ ?_).2 j
  rw [Fin.prod_univ_four, qHermiteKernel_def, qHermiteKernel_def, qHermiteKernel_def,
    qHermiteKernel_def, tsum_contQHermite_mul_four hq hx (ha 0) (ha 1) (ha 2) (ha 3)]

end ExpansionAndMoments

/-! ### Part 3: Recursive shift formulas for $A_n$ and $T_j^{(n)}$ -/

section RecursiveFormulas

/-- Auxiliary shifted-moment ratio sequence
$H_s^{(n + 1)}(a, q) =
\frac{\sum_{m = 0}^\infty \frac{a_n^m}{(q; q)_m} T_{s + m}^{(n)}(\mathrm{Fin.init}\,a, q)}
{\sum_{m = 0}^\infty \frac{a_n^m}{(q; q)_m} T_m^{(n)}(\mathrm{Fin.init}\,a, q)}$. -/
noncomputable def genAuxH (q : ℝ) {n : ℕ} (a : Fin (n + 1) → ℝ) (s : ℕ) : ℝ :=
  (∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
      genCoeffT q (Fin.init a) (s + m)) /
    (∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
      genCoeffT q (Fin.init a) m)

/-- Defining quotient formula for `genAuxH`. -/
theorem genAuxH_def (q : ℝ) {n : ℕ} (a : Fin (n + 1) → ℝ) (s : ℕ) :
    genAuxH q a s =
      (∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
          genCoeffT q (Fin.init a) (s + m)) /
        (∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
          genCoeffT q (Fin.init a) m) := by
  rfl

/-- Absolute summability of $\sum_{m = 0}^\infty \frac{t^m}{(q; q)_m} T_{s + m}^{(n)}(a, q)$ when
$|q| < 1$, $|a_i| < 1$, and $|t| < 1$. -/
theorem summable_abs_pow_div_qPochhammer_mul_genCoeffT_shift {q t : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hq : |q| < 1) (ha : ∀ i : Fin n, |a i| < 1) (ht : |t| < 1) (s : ℕ) :
    Summable fun m : ℕ ↦ |t ^ m / TauCeti.qPochhammer q q m * genCoeffT q a (s + m)| := by
  have hc' : Summable fun j : ℕ ↦
      ‖(genCoeffT q a j : ℂ)‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j :=
    (summable_abs_genCoeffT_mul_rogersSzego_one hq ha).congr fun j ↦ by simp [Complex.norm_real]
  have hd' : Summable fun k : ℕ ↦
      ‖((t : ℂ) ^ k)‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k :=
    (summable_abs_pow_mul_rogersSzego_one hq ht).congr fun k ↦ by
      simp [← Complex.ofReal_pow, Complex.norm_real]
  refine (summable_norm_contQHermite_bilinear_shift hq hc' hd' (le_refl s)).congr fun m ↦ ?_
  have hpoch : TauCeti.qPochhammer (q : ℂ) (q : ℂ) m = ((TauCeti.qPochhammer q q m : ℝ) : ℂ) :=
    (TauCeti.map_qPochhammer Complex.ofRealHom q q m).symm
  rw [Nat.sub_self, zero_add, hpoch]
  have hcast :
      1 / ((TauCeti.qPochhammer q q m : ℝ) : ℂ) * (genCoeffT q a (s + m) : ℂ) * (t : ℂ) ^ m =
        ((t ^ m / TauCeti.qPochhammer q q m * genCoeffT q a (s + m) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

private lemma genIntegralA_mul_genCoeffT_succ_raw {q : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (hq : |q| < 1) (ha : ∀ i : Fin (n + 1), |a i| < 1) (j : ℕ) :
    genIntegralA q a * genCoeffT q a j =
      genIntegralA q (Fin.init a) *
        ∑ s ∈ Finset.range (j + 1),
          QAnalogue.qBinom q j s * (a (Fin.last n)) ^ (j - s) *
            ∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
              genCoeffT q (Fin.init a) (s + m) := by
  have ha_init : ∀ i : Fin n, |Fin.init a i| < 1 := fun i ↦ ha i.castSucc
  rw [← kernelProdCoeff_eq_genIntegralA_mul_genCoeffT hq ha j]
  change contQHermiteBilinearCoeff q (kernelProdCoeff q (Fin.init a))
      (fun k ↦ (a (Fin.last n)) ^ k) j = _
  rw [contQHermiteBilinearCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have htsum :
      (∑' m : ℕ, 1 / TauCeti.qPochhammer q q m *
          kernelProdCoeff q (Fin.init a) (s + m) * (a (Fin.last n)) ^ (j - s + m)) =
        (genIntegralA q (Fin.init a) * (a (Fin.last n)) ^ (j - s)) *
          ∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
            genCoeffT q (Fin.init a) (s + m) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [kernelProdCoeff_eq_genIntegralA_mul_genCoeffT hq ha_init (s + m),
      pow_add (a (Fin.last n)) (j - s) m]; ring
  rw [htsum]; ring

/-- Recursion for the generalized integral:
$A_{n + 1}(a, q) = A_n(\mathrm{Fin.init}\,a, q) \sum_{m = 0}^\infty \frac{a_n^m}{(q; q)_m}
T_m^{(n)}(\mathrm{Fin.init}\,a, q)$ for $|q| < 1$ and $|a_i| < 1$. -/
theorem genIntegralA_succ {q : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin (n + 1), |a i| < 1) :
    genIntegralA q a =
      genIntegralA q (Fin.init a) *
        ∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
          genCoeffT q (Fin.init a) m := by
  simpa [genCoeffT_zero hq ha] using genIntegralA_mul_genCoeffT_succ_raw hq ha 0

/-- Strict positivity of the denominator series
$\sum_{m = 0}^\infty \frac{a_n^m}{(q; q)_m} T_m^{(n)}(\mathrm{Fin.init}\,a, q) =
A_{n + 1}(a, q) / A_n(\mathrm{Fin.init}\,a, q) > 0$ when $|q| < 1$ and $|a_i| < 1$. -/
theorem tsum_pow_div_qPochhammer_mul_genCoeffT_pos {q : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (hq : |q| < 1) (ha : ∀ i : Fin (n + 1), |a i| < 1) :
    0 < ∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
      genCoeffT q (Fin.init a) m := by
  have hA := genIntegralA_pos hq ha
  rw [genIntegralA_succ hq ha] at hA
  exact pos_of_mul_pos_right hA (genIntegralA_pos hq fun i ↦ ha i.castSucc).le

/-- Defining linear equation for `genAuxH`:
$\sum_{m = 0}^\infty \frac{a_n^m}{(q; q)_m} T_{s + m}^{(n)}(\mathrm{Fin.init}\,a, q) =
H_s^{(n + 1)}(a, q) \sum_{m = 0}^\infty \frac{a_n^m}{(q; q)_m} T_m^{(n)}(\mathrm{Fin.init}\,a, q)$
when $|q| < 1$ and $|a_i| < 1$. -/
theorem tsum_pow_div_qPochhammer_mul_genCoeffT_shift_eq_genAuxH_mul {q : ℝ} {n : ℕ}
    {a : Fin (n + 1) → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin (n + 1), |a i| < 1) (s : ℕ) :
    (∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
        genCoeffT q (Fin.init a) (s + m)) =
      genAuxH q a s *
        ∑' m : ℕ, (a (Fin.last n)) ^ m / TauCeti.qPochhammer q q m *
          genCoeffT q (Fin.init a) m := by
  rw [genAuxH_def, div_mul_cancel₀ _ (tsum_pow_div_qPochhammer_mul_genCoeffT_pos hq ha).ne']

/-- Recursion for the normalized continuous $q$-Hermite moments:
$T_j^{(n + 1)}(a, q) = \sum_{s = 0}^j \binom{j}{s}_q H_s^{(n + 1)}(a, q) \, a_n^{j - s}$ for
$|q| < 1$ and $|a_i| < 1$. -/
theorem genCoeffT_succ {q : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin (n + 1), |a i| < 1) (j : ℕ) :
    genCoeffT q a j =
      ∑ s ∈ Finset.range (j + 1),
        QAnalogue.qBinom q j s * genAuxH q a s * (a (Fin.last n)) ^ (j - s) := by
  refine mul_left_cancel₀ (genIntegralA_ne_zero hq ha) ?_
  rw [genIntegralA_mul_genCoeffT_succ_raw hq ha j, genIntegralA_succ hq ha, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tsum_pow_div_qPochhammer_mul_genCoeffT_shift_eq_genAuxH_mul hq ha s]; ring

private lemma sigma3_zero_one (a b c : ℝ) : sigma3 0 a b c 1 = a + b + c - a * b * c := by
  have hinit : Fin.init ![a, b, c] = ![a, b] := by funext i; fin_cases i <;> rfl
  have hlast : (![a, b, c] : Fin 3 → ℝ) (Fin.last 2) = c := rfl
  rw [sigma3_def, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    symQPoly_zero_deg, symQPoly_succ_vars 0 ![a, b, c] 1, hinit, hlast, Finset.sum_range_succ,
    Finset.sum_range_one, symQPoly_zero_deg, symQPoly_two_eq, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, Nat.sub_zero, Nat.sub_self,
    show Nat.choose 0 2 = 0 by decide, show Nat.choose 1 2 = 0 by decide, pow_zero, pow_one]
  ring

/-- Counterexample witnessing that the auxiliary sequence in the moment recursion for $T_j^{(3)}$
cannot be chosen independent of the last parameter $a_2$: at $q = 0$ and $(a_0, a_1) = (1/2, 1/2)$,
varying $a_2 \in \{0, 1/2\}$ changes $T_1^{(3)}(a, 0) - a_2 = a_0 + a_1 - a_0 a_1 a_2$ from $1$ to
$7/8$. -/
theorem not_exists_genCoeffT_three_indep_last :
    ¬ ∃ H : (Fin 2 → ℝ) → ℝ → ℕ → ℝ,
      ∀ (q : ℝ), |q| < 1 → ∀ (a : Fin 3 → ℝ), (∀ i : Fin 3, |a i| < 1) → ∀ j : ℕ,
        genCoeffT q a j =
          ∑ s ∈ Finset.range (j + 1),
            QAnalogue.qBinom q j s * H (Fin.init a) q s * (a (Fin.last 2)) ^ (j - s) := by
  rintro ⟨H, hH⟩
  have hq0 : |(0 : ℝ)| < 1 := by norm_num
  let a₀ : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 2, 0]
  let a₁ : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 2, 1 / 2]
  have ha₀ : ∀ i : Fin 3, |a₀ i| < 1 := fun i ↦ by fin_cases i <;> norm_num [a₀]
  have ha₁ : ∀ i : Fin 3, |a₁ i| < 1 := fun i ↦ by fin_cases i <;> norm_num [a₁]
  have hinit_eq : Fin.init a₀ = Fin.init a₁ := by funext i; fin_cases i <;> rfl
  have heq00 := hH 0 hq0 a₀ ha₀ 0
  rw [genCoeffT_zero hq0 ha₀, Finset.sum_range_one] at heq00
  simp only [QAnalogue.qBinom_zero_right, Nat.sub_zero, pow_zero, one_mul, mul_one] at heq00
  have heq01 := hH 0 hq0 a₀ ha₀ 1
  rw [genCoeffT_three hq0 ha₀ 1, sigma3_zero_one, Finset.sum_range_succ, Finset.sum_range_one]
    at heq01
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, a₀, Fin.last,
    Matrix.cons_val_zero, Matrix.cons_val_one] at heq01
  have hH1 : H (Fin.init a₀) 0 1 = 1 := by norm_num at heq01; linarith
  have heq11 := hH 0 hq0 a₁ ha₁ 1
  rw [genCoeffT_three hq0 ha₁ 1, sigma3_zero_one, Finset.sum_range_succ, Finset.sum_range_one,
    ← hinit_eq, ← heq00, hH1] at heq11
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, a₁, Fin.last,
    Matrix.cons_val_zero, Matrix.cons_val_one] at heq11
  norm_num at heq11

end RecursiveFormulas

/-! ### Part 4: Five-variable integral expansion and $q = 0$ free-case closed form -/

section FiveVariableIntegrals

/-- Five-variable series expansion of $A_5(a, q)$ in terms of $\sigma_j^{(4)}$ for $|q| < 1$ and
$|a_i| < 1$. -/
theorem genIntegralA_five {q : ℝ} {a : Fin 5 → ℝ} (hq : |q| < 1) (ha : ∀ i : Fin 5, |a i| < 1) :
    genIntegralA q a =
      (TauCeti.qPochhammerInf (a 0 * a 1 * a 2 * a 3) q /
        ∏ p ∈ Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ,
          TauCeti.qPochhammerInf (a p.1.castSucc * a p.2.castSucc) q) *
        ∑' j : ℕ, (a 4) ^ j / TauCeti.qPochhammer q q j *
          sigma4 q (a 0) (a 1) (a 2) (a 3) j := by
  have ha_init : ∀ i : Fin 4, |Fin.init a i| < 1 := fun i ↦ ha i.castSucc
  rw [genIntegralA_succ hq ha, genIntegralA_four hq ha_init]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [genCoeffT_four hq ha_init j]; rfl

/-- Five-variable series expansion of $\int_{-1}^1 g_5(x \mid a, q) \, dx$ in terms of
$\sigma_j^{(4)}$ for $|q| < 1$ and $|a_i| < 1$. -/
theorem integral_genQHermiteProd_five {q : ℝ} {a : Fin 5 → ℝ} (hq : |q| < 1)
    (ha : ∀ i : Fin 5, |a i| < 1) :
    (∫ x in (-1 : ℝ)..1, genQHermiteProd q a x) =
      (TauCeti.qPochhammerInf (a 0 * a 1 * a 2 * a 3) q /
        ∏ p ∈ Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ,
          TauCeti.qPochhammerInf (a p.1.castSucc * a p.2.castSucc) q) *
        ∑' j : ℕ, (a 4) ^ j / TauCeti.qPochhammer q q j *
          sigma4 q (a 0) (a 1) (a 2) (a 3) j := by
  rw [← genIntegralA_def]
  exact genIntegralA_five hq ha

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_mul_of_nonneg_right ha1 hs0).trans (by simpa using hs1)

/-- Counterexample at $q = 1/2$ and $a = 0$ showing that including an extra $(q; q)_\infty$ factor
in the denominator of the five-variable integral formula produces $1 / (1/2; 1/2)_\infty \ne 1 =
\int_{-1}^1 g_5(x \mid 0, 1/2) \, dx$. -/
theorem integral_genQHermiteProd_five_ne_spurious_qPochhammerInf :
    let q : ℝ := 1 / 2
    let a : Fin 5 → ℝ := 0
    (∫ x in (-1 : ℝ)..1, genQHermiteProd q a x) ≠
      (TauCeti.qPochhammerInf (a 0 * a 1 * a 2 * a 3) q /
        (TauCeti.qPochhammerInf q q *
          ∏ p ∈ Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ,
            TauCeti.qPochhammerInf (a p.1.castSucc * a p.2.castSucc) q)) *
        ∑' j : ℕ, (a 4) ^ j / TauCeti.qPochhammer q q j *
          sigma4 q (a 0) (a 1) (a 2) (a 3) j := by
  dsimp only
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hint : (∫ x in (-1 : ℝ)..1, genQHermiteProd (1 / 2) (0 : Fin 5 → ℝ) x) = 1 := by
    simp only [genQHermiteProd_zero_params]
    exact integral_qHermiteDensity hq
  have hinf0 : TauCeti.qPochhammerInf (0 : ℝ) (1 / 2) = 1 := by
    rw [TauCeti.qPochhammerInf_def]; simp
  have htsum0 :
      (∑' j : ℕ, (0 : ℝ) ^ j / TauCeti.qPochhammer (1 / 2) (1 / 2) j *
          sigma4 (1 / 2) 0 0 0 0 j) = 1 := by
    rw [tsum_eq_single 0 (fun j hj ↦ by rw [zero_pow hj, zero_div, zero_mul])]
    simp [sigma4_def]
  have hqinf_lt : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) < 1 := by
    rw [TauCeti.qPochhammerInf_def]
    have hp := (TauCeti.multipliable_one_sub_pow_mul
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) (1 / 2 : ℝ)).hasProd
    have htprod_le : (∏' n : ℕ, (1 - (1 / 2 : ℝ) ^ (n + 1) * (1 / 2))) ≤ 1 :=
      le_of_tendsto' hp fun s ↦ finset_prod_le_one_of_nonneg s
        (fun n _ ↦ by
          have hp1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith)
        (fun _ _ ↦ sub_le_self 1 (by positivity))
    nlinarith
  have hqinf_pos : 0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) :=
    qPochhammerInf_pos_of_abs_lt_one hq hq
  rw [hint]
  simp only [Pi.zero_apply, mul_zero, hinf0, Finset.prod_const_one, mul_one, htsum0]
  intro heq
  field_simp [hqinf_pos.ne'] at heq
  linarith

/-- Closed-form $q = 0$ evaluation of $A_5(a, 0)$ in terms of elementary symmetric polynomials
$\chi_1$, $\chi_4$, and $\chi_5$ when $|a_i| < 1$. -/
theorem genIntegralA_five_zero_left {a : Fin 5 → ℝ} (ha : ∀ i : Fin 5, |a i| < 1) :
    genIntegralA 0 a =
      (1 - elemSym 4 a + elemSym 5 a * elemSym 1 a - elemSym 5 a ^ 2) /
        ∏ p ∈ Finset.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2) Finset.univ,
          (1 - a p.1 * a p.2) := by
  have hinf0 : ∀ z : ℝ, TauCeti.qPochhammerInf z 0 = 1 - z := fun z ↦ by
    rw [TauCeti.qPochhammerInf_def]; simp [zero_pow (Nat.succ_ne_zero _)]
  rw [genIntegralA_five (by norm_num) ha]
  simp only [hinf0, TauCeti.qPochhammer_zero_left, div_one]
  exact five_var_zero_sum_eq_elemSym ha

/-- Closed-form $q = 0$ evaluation of $\int_{-1}^1 g_5(x \mid a, 0) \, dx$ in terms of elementary
symmetric polynomials $\chi_1$, $\chi_4$, and $\chi_5$ when $|a_i| < 1$. -/
theorem integral_genQHermiteProd_five_zero_left {a : Fin 5 → ℝ} (ha : ∀ i : Fin 5, |a i| < 1) :
    (∫ x in (-1 : ℝ)..1, genQHermiteProd 0 a x) =
      (1 - elemSym 4 a + elemSym 5 a * elemSym 1 a - elemSym 5 a ^ 2) /
        ∏ p ∈ Finset.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2) Finset.univ,
          (1 - a p.1 * a p.2) := by
  rw [← genIntegralA_def]
  exact genIntegralA_five_zero_left ha

end FiveVariableIntegrals

/-! ### Part 5: Classical $q = 1$ Gaussian and probabilists' Hermite specialization -/

section ClassicalGaussianCase

/-- Classical $q = 1$ Gaussian--Hermite kernel-product density
$g_n(x \mid a, 1) = \frac{e^{-x^2 / 2}}{\sqrt{2 \pi}} \prod_{i = 0}^{n - 1} e^{a_i x - a_i^2 / 2}$
on $\mathbb{R}$. -/
noncomputable def genGaussianHermiteProd {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : ℝ :=
  gaussianHermiteDensity x * ∏ i : Fin n, Real.exp (a i * x - (a i) ^ 2 / 2)

/-- Defining product formula for `genGaussianHermiteProd`. -/
theorem genGaussianHermiteProd_def {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    genGaussianHermiteProd a x =
      gaussianHermiteDensity x * ∏ i : Fin n, Real.exp (a i * x - (a i) ^ 2 / 2) := by
  rfl

/-- Zero-parameter specialization $g_0(x \mid a, 1) = e^{-x^2 / 2} / \sqrt{2 \pi}$. -/
@[simp, grind =]
theorem genGaussianHermiteProd_zero (a : Fin 0 → ℝ) (x : ℝ) :
    genGaussianHermiteProd a x = gaussianHermiteDensity x := by
  simp [genGaussianHermiteProd_def]

/-- Multiplicative step for `genGaussianHermiteProd`. -/
@[simp, grind =]
theorem genGaussianHermiteProd_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (x : ℝ) :
    genGaussianHermiteProd a x =
      genGaussianHermiteProd (Fin.init a) x *
        Real.exp (a (Fin.last n) * x - (a (Fin.last n)) ^ 2 / 2) := by
  rw [genGaussianHermiteProd_def, genGaussianHermiteProd_def, Fin.prod_univ_castSucc]
  change gaussianHermiteDensity x *
      ((∏ i : Fin n, Real.exp (Fin.init a i * x - (Fin.init a i) ^ 2 / 2)) *
        Real.exp (a (Fin.last n) * x - (a (Fin.last n)) ^ 2 / 2)) = _
  ring

/-- Strict positivity $0 < g_n(x \mid a, 1)$ for all $x \in \mathbb{R}$. -/
theorem genGaussianHermiteProd_pos {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    0 < genGaussianHermiteProd a x := by
  rw [genGaussianHermiteProd_def, gaussianHermiteDensity_def]
  exact mul_pos
    (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)))
    (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

/-- Full $\mathfrak{S}_n$-permutation symmetry of `genGaussianHermiteProd`. -/
theorem genGaussianHermiteProd_comp_perm {n : ℕ} (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (x : ℝ) :
    genGaussianHermiteProd (a ∘ π) x = genGaussianHermiteProd a x := by
  rw [genGaussianHermiteProd_def, genGaussianHermiteProd_def]
  congr 1
  exact Equiv.prod_comp π fun i ↦ Real.exp (a i * x - (a i) ^ 2 / 2)

private lemma sq_sum_sub_sum_sq_fin {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 - ∑ i : Fin n, (a i) ^ 2 =
      2 * ∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ, a p.1 * a p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit :
        (∑ p ∈ Finset.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2) Finset.univ,
            a p.1 * a p.2) =
          (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
              a p.1.castSucc * a p.2.castSucc) +
            (∑ i : Fin n, a i.castSucc) * a (Fin.last n) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right, Fin.sum_univ_castSucc]
      have hlast :
          (∑ j : Fin (n + 1), if j < Fin.last n then a j * a (Fin.last n) else 0) =
            (∑ i : Fin n, a i.castSucc) * a (Fin.last n) := by
        rw [Fin.sum_univ_castSucc, Finset.sum_mul]; simp [Fin.castSucc_lt_last]
      have hinit :
          (∑ i : Fin n, ∑ j : Fin (n + 1), if j < i.castSucc then a j * a i.castSucc else 0) =
            ∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
              a p.1.castSucc * a p.2.castSucc := by
        rw [Finset.sum_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_castSucc]
        simp [not_lt.mpr (Fin.le_last i.castSucc), Fin.castSucc_lt_castSucc_iff]
      rw [hinit, hlast]
    linarith [ih fun i ↦ a i.castSucc]

/-- Combined single-exponential formula for `genGaussianHermiteProd`:
$g_n(x \mid a, 1) = \exp\left(-x^2 / 2 + x \sum_i a_i - \frac{1}{2} \sum_i a_i^2\right) /
\sqrt{2 \pi}$. -/
theorem genGaussianHermiteProd_eq_exp_div_sqrt {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    genGaussianHermiteProd a x =
      Real.exp (-x ^ 2 / 2 + x * (∑ i : Fin n, a i) - (∑ i : Fin n, (a i) ^ 2) / 2) /
        Real.sqrt (2 * Real.pi) := by
  rw [genGaussianHermiteProd_def, gaussianHermiteDensity_def, ← Real.exp_sum, div_mul_eq_mul_div,
    ← Real.exp_add]
  congr 2
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]; ring

/-- Shifted Gaussian factorization of `genGaussianHermiteProd`:
$g_n(x \mid a, 1) = \exp\left(\sum_{j < k} a_j a_k\right) \,
\frac{\exp(-(x - \sum_k a_k)^2 / 2)}{\sqrt{2 \pi}}$. -/
theorem genGaussianHermiteProd_eq_exp_mul_shift {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    genGaussianHermiteProd a x =
      Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
          a p.1 * a p.2) *
        gaussianHermiteDensity (x - ∑ i : Fin n, a i) := by
  rw [genGaussianHermiteProd_eq_exp_div_sqrt, gaussianHermiteDensity_def, mul_div_assoc',
    ← Real.exp_add]
  congr 2
  linarith [sq_sum_sub_sum_sq_fin a]

/-- Pointwise probabilists' Hermite series (`HasSum` form) for `genGaussianHermiteProd` on
$\mathbb{R}$. -/
theorem hasSum_genGaussianHermiteProd {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    HasSum
      (fun j : ℕ ↦
        Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
            a p.1 * a p.2) *
          gaussianHermiteDensity x *
          ((∑ i : Fin n, a i) ^ j / (j.factorial : ℝ) *
            Polynomial.aeval x (Polynomial.hermite j)))
      (genGaussianHermiteProd a x) := by
  have hs := (hasSum_hermite_charFun (∑ i : Fin n, a i) x).mul_left
    (Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
        a p.1 * a p.2) * gaussianHermiteDensity x)
  have hrhs :
      Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
          a p.1 * a p.2) * gaussianHermiteDensity x *
        Real.exp ((∑ i : Fin n, a i) * x - (∑ i : Fin n, a i) ^ 2 / 2) =
      genGaussianHermiteProd a x := by
    rw [genGaussianHermiteProd_eq_exp_mul_shift, gaussianHermiteDensity_def,
      gaussianHermiteDensity_def]
    have hexp :
        Real.exp (-x ^ 2 / 2) *
            Real.exp ((∑ i : Fin n, a i) * x - (∑ i : Fin n, a i) ^ 2 / 2) =
          Real.exp (-(x - ∑ i : Fin n, a i) ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp _ * (Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
          Real.exp ((∑ i : Fin n, a i) * x - (∑ i : Fin n, a i) ^ 2 / 2)
          = Real.exp _ *
              ((Real.exp (-x ^ 2 / 2) *
                Real.exp ((∑ i : Fin n, a i) * x - (∑ i : Fin n, a i) ^ 2 / 2)) /
                Real.sqrt (2 * Real.pi)) := by ring
      _ = _ := by rw [hexp]
  rwa [hrhs] at hs

/-- Pointwise probabilists' Hermite series (`tsum` form) for `genGaussianHermiteProd` on
$\mathbb{R}$. -/
theorem genGaussianHermiteProd_eq_tsum {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    genGaussianHermiteProd a x =
      Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
          a p.1 * a p.2) *
        gaussianHermiteDensity x *
        ∑' j : ℕ, (∑ i : Fin n, a i) ^ j / (j.factorial : ℝ) *
          Polynomial.aeval x (Polynomial.hermite j) := by
  rw [← (hasSum_genGaussianHermiteProd a x).tsum_eq, tsum_mul_left]

private lemma map_hermite_comp_add_C (s : ℝ) (j : ℕ) :
    ((Polynomial.hermite j).map (algebraMap ℤ ℝ)).comp (Polynomial.X + Polynomial.C s) =
      ∑ k ∈ Finset.range (j + 1),
        Polynomial.C ((j.choose k : ℝ) * s ^ (j - k)) *
          (Polynomial.hermite k).map (algebraMap ℤ ℝ) := by
  let H : ℕ → Polynomial ℝ := fun m ↦ (Polynomial.hermite m).map (algebraMap ℤ ℝ)
  have hH_succ : ∀ m : ℕ, H (m + 1) = Polynomial.X * H m - Polynomial.derivative (H m) :=
    fun m ↦ by
      dsimp only [H]
      rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.derivative_map]
  change (H j).comp (Polynomial.X + Polynomial.C s) =
    ∑ k ∈ Finset.range (j + 1), Polynomial.C ((j.choose k : ℝ) * s ^ (j - k)) * H k
  induction j with
  | zero => simp [H, Polynomial.hermite_zero]
  | succ j ih =>
    let u : Polynomial ℝ := Polynomial.X + Polynomial.C s
    have hdu : Polynomial.derivative u = 1 := by simp [u]
    have hcomp : (H (j + 1)).comp u = u * (H j).comp u - Polynomial.derivative ((H j).comp u) := by
      rw [hH_succ j, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.derivative_comp (H j) u, hdu, one_mul]
    change (H (j + 1)).comp u = _
    rw [hcomp, ih]
    have hexp :
        u * (∑ k ∈ Finset.range (j + 1), Polynomial.C ((j.choose k : ℝ) * s ^ (j - k)) * H k) -
            Polynomial.derivative
              (∑ k ∈ Finset.range (j + 1), Polynomial.C ((j.choose k : ℝ) * s ^ (j - k)) * H k) =
          (∑ k ∈ Finset.range (j + 1),
              Polynomial.C ((j.choose k : ℝ) * s ^ (j - k)) * H (k + 1)) +
            ∑ k ∈ Finset.range (j + 1),
              Polynomial.C ((j.choose k : ℝ) * s ^ (j + 1 - k)) * H k := by
      rw [map_sum Polynomial.derivative, show u = Polynomial.X + Polynomial.C s from rfl,
        add_mul, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.derivative_C_mul, hH_succ k]; ring
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [← mul_assoc, ← Polynomial.C_mul, show j + 1 - k = (j - k) + 1 by omega, pow_succ s]
        congr 2; ring
    rw [hexp, Finset.sum_range_succ _ j, Finset.sum_range_succ' _ j,
      Finset.sum_range_succ _ (j + 1), Finset.sum_range_succ' _ j]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one,
      pow_zero, one_mul, mul_one]
    have hmid :
        (∑ k ∈ Finset.range j, Polynomial.C ((j.choose k : ℝ) * s ^ (j - k)) * H (k + 1)) +
          (∑ k ∈ Finset.range j,
            Polynomial.C ((j.choose (k + 1) : ℝ) * s ^ (j + 1 - (k + 1))) * H (k + 1)) =
          ∑ k ∈ Finset.range j,
            Polynomial.C (((j + 1).choose (k + 1) : ℝ) * s ^ (j + 1 - (k + 1))) * H (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, ← add_mul, ← Polynomial.C_add, Nat.choose_succ_succ,
        Nat.cast_add, add_mul]
    linear_combination hmid

private lemma integral_finset_sum_real {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ S, MeasureTheory.Integrable (F i)) :
    (∫ y : ℝ, ∑ i ∈ S, F i y) = ∑ i ∈ S, ∫ y : ℝ, F i y := by
  classical
  have hboth :
      MeasureTheory.Integrable (fun y : ℝ ↦ ∑ i ∈ S, F i y) ∧
        (∫ y : ℝ, ∑ i ∈ S, F i y) = ∑ i ∈ S, ∫ y : ℝ, F i y := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have ha_int := hF a (Finset.mem_insert_self a S)
      obtain ⟨hS_int, hS_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hS_int, by rw [MeasureTheory.integral_add ha_int hS_int, hS_eq]⟩
  exact hboth.2

private lemma integral_hermite_mul_gaussianHermiteDensity_sub (s : ℝ) (j : ℕ) :
    (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite j) * gaussianHermiteDensity (x - s)) =
      s ^ j := by
  let f : ℝ → ℝ := fun y ↦
    Polynomial.aeval (y + s) (Polynomial.hermite j) * gaussianHermiteDensity y
  have hsub :
      (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite j) * gaussianHermiteDensity (x - s)) =
        ∫ y : ℝ, f y := by
    simpa [f] using MeasureTheory.integral_sub_right_eq_self f s
  have hf_eq : ∀ y : ℝ,
      f y =
        ∑ k ∈ Finset.range (j + 1),
          ((j.choose k : ℝ) * s ^ (j - k)) *
            (Polynomial.aeval y (Polynomial.hermite k) *
              Polynomial.aeval y (Polynomial.hermite 0) * gaussianHermiteDensity y) := fun y ↦ by
    dsimp only [f]
    have haeval :
        Polynomial.aeval (y + s) (Polynomial.hermite j) =
          ∑ k ∈ Finset.range (j + 1),
            (j.choose k : ℝ) * s ^ (j - k) * Polynomial.aeval y (Polynomial.hermite k) := by
      have hc := congrArg (Polynomial.eval y) (map_hermite_comp_add_C s j)
      simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map] using hc
    rw [haeval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.hermite_zero]; ring
  rw [hsub]
  simp_rw [hf_eq]
  rw [integral_finset_sum_real]
  · simp_rw [MeasureTheory.integral_const_mul, integral_hermite_mul_gaussianHermiteDensity]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
  · intro k _
    have hint := (TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite k)).const_mul
      (((j.choose k : ℝ) * s ^ (j - k)) / Real.sqrt (2 * Real.pi))
    refine hint.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Polynomial.hermite_zero, map_one, mul_one, gaussianHermiteDensity_def, neg_div]
    ring

/-- Full-line integral evaluation of `genGaussianHermiteProd`:
$\int_{-\infty}^\infty g_n(x \mid a, 1) \, dx = \exp\left(\sum_{j < k} a_j a_k\right)$. -/
theorem integral_genGaussianHermiteProd {n : ℕ} (a : Fin n → ℝ) :
    (∫ x : ℝ, genGaussianHermiteProd a x) =
      Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
        a p.1 * a p.2) := by
  have h := integral_hermite_mul_gaussianHermiteDensity_sub (∑ i : Fin n, a i) 0
  simp only [Polynomial.hermite_zero, map_one, one_mul, pow_zero] at h
  simp_rw [genGaussianHermiteProd_eq_exp_mul_shift]
  rw [MeasureTheory.integral_const_mul, h, mul_one]

/-- Probabilists' Hermite moment evaluation against `genGaussianHermiteProd`:
$\int_{-\infty}^\infty H_j(x) \, g_n(x \mid a, 1) \, dx =
\exp\left(\sum_{r < m} a_r a_m\right) \left(\sum_{k = 0}^{n - 1} a_k\right)^j$. -/
theorem integral_hermite_mul_genGaussianHermiteProd {n : ℕ} (a : Fin n → ℝ) (j : ℕ) :
    (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite j) * genGaussianHermiteProd a x) =
      Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
          a p.1 * a p.2) *
        (∑ i : Fin n, a i) ^ j := by
  have hrew :
      (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite j) * genGaussianHermiteProd a x) =
        fun x : ℝ ↦
          Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
              a p.1 * a p.2) *
            (Polynomial.aeval x (Polynomial.hermite j) *
              gaussianHermiteDensity (x - ∑ i : Fin n, a i)) := by
    ext x; rw [genGaussianHermiteProd_eq_exp_mul_shift]; ring
  rw [hrew, MeasureTheory.integral_const_mul,
    integral_hermite_mul_gaussianHermiteDensity_sub (∑ i : Fin n, a i) j]

/-- Full-line Gaussian--Hermite integral $A_n(a \mid 1) = \int_{-\infty}^\infty g_n(x \mid a, 1) \,
dx$. -/
noncomputable def genGaussianIntegralA {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∫ x : ℝ, genGaussianHermiteProd a x

/-- Defining integral formula for `genGaussianIntegralA`. -/
theorem genGaussianIntegralA_def {n : ℕ} (a : Fin n → ℝ) :
    genGaussianIntegralA a = ∫ x : ℝ, genGaussianHermiteProd a x := by
  rfl

/-- Normalized probabilists' Hermite moment sequence
$T_j^{(n)}(a, 1) = \frac{1}{A_n(a \mid 1)} \int_{-\infty}^\infty H_j(x) \, g_n(x \mid a, 1) \, dx$.
-/
noncomputable def genGaussianCoeffT {n : ℕ} (a : Fin n → ℝ) (j : ℕ) : ℝ :=
  (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite j) * genGaussianHermiteProd a x) /
    genGaussianIntegralA a

/-- Defining normalized-moment formula for `genGaussianCoeffT`. -/
theorem genGaussianCoeffT_def {n : ℕ} (a : Fin n → ℝ) (j : ℕ) :
    genGaussianCoeffT a j =
      (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite j) * genGaussianHermiteProd a x) /
        genGaussianIntegralA a := by
  rfl

/-- Full $\mathfrak{S}_n$-permutation symmetry of `genGaussianIntegralA`. -/
theorem genGaussianIntegralA_comp_perm {n : ℕ} (a : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    genGaussianIntegralA (a ∘ π) = genGaussianIntegralA a := by
  simp only [genGaussianIntegralA_def, genGaussianHermiteProd_comp_perm]

/-- Full $\mathfrak{S}_n$-permutation symmetry of `genGaussianCoeffT`. -/
theorem genGaussianCoeffT_comp_perm {n : ℕ} (a : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (j : ℕ) :
    genGaussianCoeffT (a ∘ π) j = genGaussianCoeffT a j := by
  simp only [genGaussianCoeffT_def, genGaussianHermiteProd_comp_perm,
    genGaussianIntegralA_comp_perm]

/-- Closed-form evaluation $A_n(a \mid 1) = \exp\left(\sum_{j < k} a_j a_k\right)$ in the classical
$q = 1$ Gaussian case. -/
theorem genGaussianIntegralA_eq {n : ℕ} (a : Fin n → ℝ) :
    genGaussianIntegralA a =
      Real.exp (∑ p ∈ Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ,
        a p.1 * a p.2) := by
  rw [genGaussianIntegralA_def, integral_genGaussianHermiteProd]

/-- Closed-form evaluation $T_j^{(n)}(a, 1) = \left(\sum_{k = 0}^{n - 1} a_k\right)^j$ in the
classical $q = 1$ Gaussian case. -/
theorem genGaussianCoeffT_eq {n : ℕ} (a : Fin n → ℝ) (j : ℕ) :
    genGaussianCoeffT a j = (∑ i : Fin n, a i) ^ j := by
  rw [genGaussianCoeffT_def, integral_hermite_mul_genGaussianHermiteProd, genGaussianIntegralA_eq,
    mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

end ClassicalGaussianCase

end Papers.arxiv_1112_4830
