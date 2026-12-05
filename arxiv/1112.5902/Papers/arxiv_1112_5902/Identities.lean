module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Açikgöz, Feng Qi,
   Hassan Jolany, "A note on the modified q-Genocchi numbers and polynomials with weight
   (\alpha,\beta) and their interpolation function at negative integers", arXiv:1112.5902,
   https://arxiv.org/abs/1112.5902. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Papers.arxiv_1112_5902.GeneratingFunctions

import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.PadicIntegral

/-!
# Modified $q$-Genocchi Numbers and Polynomials with Weight $(\alpha, \beta)$: Identities

This module continues the Lean 4 formalization of Serkan Araci, Mehmet Açikgöz, Feng Qi, and
Hassan Jolany, *"A note on the modified $q$-Genocchi numbers and polynomials with weight
$(\alpha, \beta)$ and their interpolation function at negative integers"* (`arXiv:1112.5902`), in
standard Lean axioms on top of `Papers.arxiv_1112_5902.Basic` and
`Papers.arxiv_1112_5902.GeneratingFunctions`.

## Main declarations

- `Papers.arxiv_1112_5902.fermionicIntegral_pow_eq_genocchiNumber_div`,
  `Papers.arxiv_1112_5902.fermionicIntegral_exp_eq_div`,
  `Papers.arxiv_1112_5902.hasSum_genocchiNumber_div_factorial`: classical Genocchi moment bridge
  $\int_{\mathbb{Z}_p} y^n\,\mathrm{d}\mu_{-1}(y) = G_{n+1} / (n + 1)$ and $p$-adic exponential
  generating series $t \int_{\mathbb{Z}_p} \exp(t y)\,\mathrm{d}\mu_{-1}(y) = 2 t / (\exp(t) + 1)
  = \sum_{n=0}^\infty G_n t^n / n!$.
- `Papers.arxiv_1112_5902.padicModifiedQGenocchiPolyInt_add_natCast`,
  `Papers.arxiv_1112_5902.padicModifiedQGenocchiPoly_natCast_add`,
  `Papers.arxiv_1112_5902.realModifiedQGenocchiPoly_natCast_add`: repaired $n$-step alternating
  shift-sum identities (with explicit $\mathbb{Q}_3$ and $\mathbb{R}$ disproofs
  `not_thm3_paper_statement_padic`, `not_thm3_paper_statement_real`, and
  `not_thm3_paper_statement_real_sub_one` of the paper's un-swapped formulation).
- `Papers.arxiv_1112_5902.padicModifiedQGenocchiPolyInt_one_add`,
  `Papers.arxiv_1112_5902.padicModifiedQGenocchiPoly_one_add`,
  `Papers.arxiv_1112_5902.realModifiedQGenocchiPoly_one_add`: unit-shift recurrence
  $g_{n,q}^{(\alpha,\beta)}(1) + g_{n,q}^{(\alpha,\beta)} = \delta_{n,1} [2]_{q^\beta}$.
- `Papers.arxiv_1112_5902.padicModifiedQGenocchiPoly_distribution_odd`,
  `Papers.arxiv_1112_5902.realModifiedQGenocchiPoly_distribution_odd`: odd-modulus
  multiplication (distribution) theorem for all odd $d$ (including $p \mid d$), with
  $\mathbb{Q}_3$ positive witness at $d = 3$ and even-modulus counterexample at $d = 2$.
- `Papers.arxiv_1112_5902.not_summable_alternating_qInt`,
  `Papers.arxiv_1112_5902.not_summable_alternating_qInt_complex`,
  `Papers.arxiv_1112_5902.not_summable_alternating_qInt_padic`,
  `Papers.arxiv_1112_5902.not_summable_alternating_exp_qInt_complex`,
  `Papers.arxiv_1112_5902.not_eq105_without_t`: universal, complex, and $p$-adic divergence
  proofs for $\sum_{m=0}^\infty (-1)^m [m]_{q^\alpha}^n$ and
  $\sum_{m=0}^\infty (-1)^m \exp(t [m]_{q^\alpha})$, and explicit $\mathbb{Q}_3$ witness for the
  missing factor $t$ in the generating-function integral.

## Source correspondence

- Section 1, eq. (4): `fermionicIntegral_pow_eq_genocchiNumber_div`,
  `fermionicIntegral_exp_eq_div`, `hasSum_genocchiNumber_div_factorial`.
- Section 2, Theorem 3 (repaired): `padicModifiedQGenocchiPolyInt_add_natCast`,
  `padicModifiedQGenocchiPolyInt_add_natCast_of_one_le`,
  `padicModifiedQGenocchiPoly_natCast_add`, `padicModifiedQGenocchiPoly_natCast_add_of_one_le`,
  `realModifiedQGenocchiPoly_natCast_add`, `realModifiedQGenocchiPoly_natCast_add_of_one_le`.
- Section 2, Theorem 4: `padicModifiedQGenocchi_zero`, `modifiedQGenocchi_zero`,
  `padicModifiedQGenocchiPolyInt_one_add`, `padicModifiedQGenocchiPoly_one_add`,
  `realModifiedQGenocchiPoly_one_add`.
- Section 2, Theorem 5: `qInt_neg_of_odd`, `qInt_neg_ne_zero_padic`,
  `padicModifiedQGenocchiPoly_distribution_odd`, `padicModifiedQGenocchiPoly_distribution_odd_all`,
  `realModifiedQGenocchiPoly_distribution_odd`, `realModifiedQGenocchiPoly_distribution_odd_all`,
  `padicModifiedQGenocchiPoly_distribution_three_padic_three`,
  `not_padicModifiedQGenocchiPoly_distribution_even`.

## Formalization Notes

- **Swapped constant and shifted terms in Theorem 3**: the paper prints
  $g_{m+1,q}^{(\alpha,\beta)} / (m + 1) + (-1)^{n-1} g_{m+1,q}^{(\alpha,\beta)}(n) / (m + 1)$
  instead of $g_{m+1,q}^{(\alpha,\beta)}(n) / (m + 1) + (-1)^{n-1} g_{m+1,q}^{(\alpha,\beta)} /
  (m + 1)$; disproved for even $n$ ($n = 2$) in `not_thm3_paper_statement_padic` ($\mathbb{Q}_3$,
  $-5 \neq 5$), `not_thm3_paper_statement_real` ($\mathbb{R}$, $q = 2$, $-3 \neq 3$), and
  `not_thm3_paper_statement_real_sub_one` ($\mathbb{R}$, $q = 1 / 2 \in (0, 1)$,
  $-3 / 2 \neq 3 / 2$).
- **Divergent alternating $m$-series and missing factor $t$ in eq. (105)**: the series
  $\sum_{m=0}^\infty (-1)^m [m]_{q^\alpha}^n$ diverge over any normed field
  (`not_summable_alternating_qInt`), over $\mathbb{C}$ (`‖q‖ < 1`,
  `not_summable_alternating_qInt_complex`), and $p$-adically (`‖q - 1‖ < 1`,
  `not_summable_alternating_qInt_padic`), the exponential series
  $\sum_{m=0}^\infty (-1)^m \exp(t [m]_{q^\alpha})$ diverges for $\lVert q \rVert < 1$
  (`not_summable_alternating_exp_qInt_complex`), and the integral side of eq. (105) omits the
  factor $t$ (disproved at $t = 0$ in `not_eq105_without_t`, where $5/2 \neq 0$).
-/

@[expose] public section

open Filter Topology Finset
open scoped Nat

namespace Papers.arxiv_1112_5902

private lemma qInt_two_eq_one_add {A : Type*} [Ring A] (u : A) :
    QAnalogue.qInt u 2 = 1 + u := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]

private lemma two_ne_zero_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] : (2 : K) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)

private lemma natCast_succ_ne_zero_of_padic {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (m : ℕ) : (m + 1 : K) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact_mod_cast Nat.succ_ne_zero m

/-! ### 1. Classical Genocchi bridge -/

section ClassicalGenocchiBridge

/-- Rational identity relating classical Genocchi numbers and the constant term of Euler
polynomials: $G_{n+1} / (n + 1) = E_n(0)$. -/
theorem genocchiNumber_div_succ_eq_eval_euler_zero (n : ℕ) :
    genocchiNumber (n + 1) / (n + 1 : ℚ) = (Polynomial.euler n).eval 0 := by
  have he := Polynomial.aeval_euler_zero (R := ℚ) n
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    RingHom.id_apply] at he
  rw [he, genocchiNumber_eq_mul_bernoulli]
  ring

/-- Classical Genocchi moment identity for the unweighted fermionic $p$-adic integral:
for odd $p \neq 2$ and any complete ultrametric field extension $K / \mathbb{Q}_p$ with
`[Algebra ℚ K]`, $\int_{\mathbb{Z}_p} y^n\,\mathrm{d}\mu_{-1}(y) = G_{n+1} / (n + 1)$. -/
theorem fermionicIntegral_pow_eq_genocchiNumber_div {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [Algebra ℚ K] (n : ℕ) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦ (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          ((continuous_algebraMap ℚ_[p] K).comp
            PadicInt.isEmbedding_coe_ringHom.continuous).pow n⟩ =
      algebraMap ℚ K (genocchiNumber (n + 1) / (n + 1 : ℚ)) := by
  rw [PadicInt.fermionicIntegral_pow hp2 n, genocchiNumber_div_succ_eq_eval_euler_zero]

/-- Classical exponential integral evaluation for the unweighted fermionic $p$-adic integral:
$t \int_{\mathbb{Z}_p} \exp(t y)\,\mathrm{d}\mu_{-1}(y) = 2 t / (\exp(t) + 1)$. -/
theorem fermionicIntegral_exp_eq_div {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {t : K}
    (ht : ‖t‖ < Padic.expRadius p) :
    t * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ Padic.exp (t * TauCeti.padicIntAlgebraMap p K x),
          continuous_padicExp_mul zero_le_one
            ⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x,
              TauCeti.continuous_padicIntAlgebraMap⟩
            TauCeti.norm_padicIntAlgebraMap_le_one (by simpa only [mul_one] using ht)⟩ =
      2 * t / (Padic.exp t + 1) := by
  have hlin := PaperLib.PadicInt.fermionicQIntegral_padicExpLinear hp2 (q := (1 : K)) (c := t)
    (by simp) ht
  have hcongr :
      PadicInt.fermionicIntegral p hp2 (K := K)
          ⟨fun x : ℤ_[p] ↦ Padic.exp (t * TauCeti.padicIntAlgebraMap p K x),
            continuous_padicExp_mul zero_le_one
              ⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x,
                TauCeti.continuous_padicIntAlgebraMap⟩
              TauCeti.norm_padicIntAlgebraMap_le_one (by simpa only [mul_one] using ht)⟩ =
        PadicInt.fermionicQIntegral p hp2 (1 : K) (by simp)
          (PaperLib.PadicInt.padicExpLinear p t ht) := by
    rw [PadicInt.fermionicIntegral_def]
    exact congrArg (PadicInt.fermionicQIntegral p hp2 (1 : K) (by simp)) <|
      ContinuousMap.ext fun x ↦ by
        rw [ContinuousMap.coe_mk, PaperLib.PadicInt.padicExpLinear_apply, mul_comm]
  rw [hcongr, hlin, one_add_one_eq_two, one_mul, mul_div_assoc', mul_comm t 2]

/-- Convergent $p$-adic exponential generating series for classical Genocchi numbers:
for odd $p \neq 2$ and $\lVert t \rVert < r_p$,
$\sum_{n=0}^\infty G_n \frac{t^n}{n!} = \frac{2 t}{\exp(t) + 1}$. -/
theorem hasSum_genocchiNumber_div_factorial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [Algebra ℚ K] {t : K} (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ algebraMap ℚ K (genocchiNumber n) * t ^ n / (n.factorial : K))
      (2 * t / (Padic.exp t + 1)) := by
  have hq1 : ‖(1 : K) - 1‖ < 1 := by simp
  have hbase := hasSum_padicModifiedQGenocchi_div_factorial hp2 (1 : K) hq1 1 1 ht
  have hcoeff : ∀ n : ℕ,
      padicModifiedQGenocchi p hp2 (1 : K) hq1 1 1 n = algebraMap ℚ K (genocchiNumber n) := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      rw [padicModifiedQGenocchi_succ_of_pow_eq_one hp2 hq1 (pow_one 1) 1 m]
      have hm1 : (m + 1 : ℚ) ≠ 0 := by positivity
      have hdiv := congrArg (algebraMap ℚ K) (genocchiNumber_div_succ_eq_eval_euler_zero m)
      have heval : algebraMap ℚ K (genocchiNumber (m + 1) / (m + 1 : ℚ)) * (m + 1 : K) =
          algebraMap ℚ K (genocchiNumber (m + 1)) := by
        have hcast : (m + 1 : K) = algebraMap ℚ K (m + 1 : ℚ) := by push_cast; rfl
        rw [hcast, ← map_mul, div_mul_cancel₀ _ hm1]
      have htwo : (1 + (1 : K)) / 2 = 1 := by
        rw [one_add_one_eq_two, div_self (two_ne_zero_of_ne_two hp2)]
      rw [one_pow, htwo, one_mul, ← hdiv, mul_comm (m + 1 : K), heval]
  have hrhs :
      t * PadicInt.fermionicQIntegral p hp2 ((1 : K) ^ 1) (norm_pow_sub_one_lt_one hq1 1)
          ⟨fun x ↦ padicWeightNegPow p (1 : K) hq1 1 x *
              Padic.exp (t * PadicInt.padicQBracket p ((1 : K) ^ 1)
                (norm_pow_sub_one_lt_one hq1 1) x),
            (padicWeightNegPow p (1 : K) hq1 1).continuous.mul
              (continuous_padicExp_mul zero_le_one
                (PadicInt.padicQBracket p ((1 : K) ^ 1) (norm_pow_sub_one_lt_one hq1 1))
                (norm_padicQBracket_le_one _) (by simpa only [mul_one] using ht))⟩ =
        2 * t / (Padic.exp t + 1) := by
    rw [← fermionicIntegral_exp_eq_div hp2 ht]
    congr 1
    simp only [pow_one]
    rw [PadicInt.fermionicIntegral_def]
    exact congrArg (PadicInt.fermionicQIntegral p hp2 (1 : K) _) <|
      ContinuousMap.ext fun x ↦ by
        simp only [ContinuousMap.coe_mk, padicWeightNegPow_def, one_pow, inv_one,
          PadicInt.padicQPow_one_left, PadicInt.padicQBracket_one_left, one_mul]
  rw [hrhs] at hbase
  exact hbase.congr_fun fun n ↦ by rw [hcoeff n]

end ClassicalGenocchiBridge

/-! ### 2. Repaired $n$-step alternating shift-sum identity and erratum disproofs -/

section ShiftSumIdentity

private lemma neg_one_zpow_sub_sub_one_eq_neg {K : Type*} [Field K] (n l : ℕ) :
    (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) = -((-1 : K) ^ ((n : ℤ) - ((l + 1 : ℕ) : ℤ) - 1)) := by
  have hexp : (n : ℤ) - (l : ℤ) - 1 = ((n : ℤ) - ((l + 1 : ℕ) : ℤ) - 1) + 1 := by
    push_cast; omega
  rw [hexp, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_one, mul_neg_one]

private lemma aeval_euler_natCast_add {R : Type*} [Field R] [Algebra ℚ R] (m n : ℕ) :
    Polynomial.aeval (n : R) (Polynomial.euler m) +
        (-1 : R) ^ ((n : ℤ) - 1) * Polynomial.aeval (0 : R) (Polynomial.euler m) =
      2 * ∑ l ∈ Finset.range n, (-1 : R) ^ ((n : ℤ) - (l : ℤ) - 1) * (l : R) ^ m := by
  let g : ℕ → R := fun l ↦ (-1 : R) ^ ((n : ℤ) - (l : ℤ) - 1) * Polynomial.aeval (l : R)
    (Polynomial.euler m)
  have hterm : ∀ l : ℕ,
      2 * ((-1 : R) ^ ((n : ℤ) - (l : ℤ) - 1) * (l : R) ^ m) = g l - g (l + 1) := fun l ↦ by
    dsimp only [g]
    have hdiff := Polynomial.aeval_euler_add_one_add m (l : R)
    rw [← Nat.cast_add_one] at hdiff
    calc
      2 * ((-1 : R) ^ ((n : ℤ) - (l : ℤ) - 1) * (l : R) ^ m)
          = (-1 : R) ^ ((n : ℤ) - (l : ℤ) - 1) * (2 * (l : R) ^ m) := by ring
      _ = (-1 : R) ^ ((n : ℤ) - (l : ℤ) - 1) *
            (Polynomial.aeval ((l + 1 : ℕ) : R) (Polynomial.euler m) +
              Polynomial.aeval (l : R) (Polynomial.euler m)) := by rw [← hdiff]
      _ = (-1 : R) ^ ((n : ℤ) - (l : ℤ) - 1) * Polynomial.aeval (l : R) (Polynomial.euler m) -
            (-1 : R) ^ ((n : ℤ) - ((l + 1 : ℕ) : ℤ) - 1) *
              Polynomial.aeval ((l + 1 : ℕ) : R) (Polynomial.euler m) := by
          rw [neg_one_zpow_sub_sub_one_eq_neg n l]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_range_sub' g n]
  dsimp only [g]
  have hsub : (n : ℤ) - (n : ℤ) - 1 = -1 := by omega
  simp only [Nat.cast_zero, sub_zero, hsub, zpow_neg_one, inv_neg, inv_one, neg_one_mul,
    sub_neg_eq_add, add_comm]

private lemma pow_add_neg_one_zpow_eq_one_add_mul_sum {K : Type*} [Field K] (u : K) (n : ℕ) :
    u ^ n + (-1 : K) ^ ((n : ℤ) - 1) =
      (1 + u) * ∑ l ∈ Finset.range n, (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) * u ^ l := by
  let g : ℕ → K := fun l ↦ (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) * u ^ l
  have hterm : ∀ l : ℕ, (1 + u) * ((-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) * u ^ l) =
      g l - g (l + 1) := fun l ↦ by
    dsimp only [g]
    rw [neg_one_zpow_sub_sub_one_eq_neg n l, pow_succ]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_range_sub' g n]
  dsimp only [g]
  have hsub : (n : ℤ) - (n : ℤ) - 1 = -1 := by omega
  simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one, hsub, zpow_neg_one, inv_neg, inv_one,
    neg_one_mul, sub_neg_eq_add, add_comm]

/-- **Repaired $n$-step alternating shift-sum identity** for $p$-adic integer-argument modified
$q$-Genocchi polynomials: for odd $p \neq 2$, $\lVert q - 1 \rVert < 1$, and $\alpha, \beta, m,
n \in \mathbb{N}$,
`g_{m+1}(n) / (m + 1) + (-1)^{n-1} * g_{m+1} / (m + 1) = [2]_{q^\beta} * ∑ l < n, (-1)^{n-l-1}
* [l]_{q^\alpha}^m`. -/
theorem padicModifiedQGenocchiPolyInt_add_natCast {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β m n : ℕ) :
    padicModifiedQGenocchiPolyInt p hp2 q hq α β (m + 1) (n : ℤ_[p]) / (m + 1 : K) +
        (-1 : K) ^ ((n : ℤ) - 1) * padicModifiedQGenocchi p hp2 q hq α β (m + 1) / (m + 1 : K) =
      QAnalogue.qInt (q ^ β) 2 *
        ∑ l ∈ Finset.range n,
          (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) * (QAnalogue.qInt (q ^ α) l) ^ m := by
  have hqα : ‖q ^ α - 1‖ < 1 := norm_pow_sub_one_lt_one hq α
  have hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β
  let f : C(ℤ_[p], K) :=
    ⟨fun x ↦ (PadicInt.padicQBracket p (q ^ α) hqα x) ^ m,
      (PadicInt.padicQBracket p (q ^ α) hqα).continuous.pow m⟩
  have hsh := fermionicQIntegral_weight_shift_add_natCast hp2 hq β hqβ f n
  simp only [smul_eq_mul] at hsh
  have hlhs :
      padicModifiedQGenocchiPolyInt p hp2 q hq α β (m + 1) (n : ℤ_[p]) / (m + 1 : K) =
        PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
          ⟨fun x ↦ padicWeightNegPow p q hq β x * f (x + (n : ℤ_[p])),
            (padicWeightNegPow p q hq β).continuous.mul
              (f.continuous.comp (continuous_id.add continuous_const))⟩ := by
    have hm1 : (m + 1 : K) ≠ 0 := natCast_succ_ne_zero_of_padic (p := p) (K := K) m
    rw [padicModifiedQGenocchiPolyInt_succ, mul_div_cancel_left₀ _ hm1]
    exact congrArg (PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ) <|
      ContinuousMap.ext fun x ↦ by
        simp only [f, ContinuousMap.coe_mk, add_comm (n : ℤ_[p]) x]
  have hrhs0 :
      padicModifiedQGenocchi p hp2 q hq α β (m + 1) / (m + 1 : K) =
        PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
          ⟨fun x ↦ padicWeightNegPow p q hq β x * f x,
            (padicWeightNegPow p q hq β).continuous.mul f.continuous⟩ :=
    padicModifiedQGenocchi_div_succ_eq_integral hp2 q hq α β m hqα hqβ
  rw [mul_div_assoc, hlhs, hrhs0, hsh]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [f, ContinuousMap.coe_mk, PadicInt.padicQBracket_natCast]

/-- Natural-exponent form of `padicModifiedQGenocchiPolyInt_add_natCast` for $n \ge 1$. -/
theorem padicModifiedQGenocchiPolyInt_add_natCast_of_one_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    padicModifiedQGenocchiPolyInt p hp2 q hq α β (m + 1) (n : ℤ_[p]) / (m + 1 : K) +
        (-1 : K) ^ (n - 1) * padicModifiedQGenocchi p hp2 q hq α β (m + 1) / (m + 1 : K) =
      QAnalogue.qInt (q ^ β) 2 *
        ∑ l ∈ Finset.range n, (-1 : K) ^ (n - l - 1) * (QAnalogue.qInt (q ^ α) l) ^ m := by
  have h := padicModifiedQGenocchiPolyInt_add_natCast hp2 q hq α β m n
  rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l < n := Finset.mem_range.mp hl
  rw [show ((n : ℤ) - (l : ℤ) - 1) = ((n - l - 1 : ℕ) : ℤ) by omega, zpow_natCast]

/-- **Repaired $n$-step alternating shift-sum identity** for `padicModifiedQGenocchiPoly` on the
exponential convergence disc $\lVert 1 - q \rVert < r_p$. -/
theorem padicModifiedQGenocchiPoly_natCast_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) (α β m n : ℕ)
    (hn : ‖(n : K)‖ * ‖1 - q ^ α‖ < Padic.expRadius p :=
      (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one K n)).trans_lt
          (Padic.norm_one_sub_pow_lt_expRadius hq α))
    (hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq) :
    padicModifiedQGenocchiPoly p hp2 q hq α β (m + 1) (n : K) hn / (m + 1 : K) +
        (-1 : K) ^ ((n : ℤ) - 1) * padicModifiedQGenocchi p hp2 q hq' α β (m + 1) / (m + 1 : K) =
      QAnalogue.qInt (q ^ β) 2 *
        ∑ l ∈ Finset.range n,
          (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) * (QAnalogue.qInt (q ^ α) l) ^ m := by
  have heq := padicModifiedQGenocchiPolyInt_eq_padicModifiedQGenocchiPoly hp2 q hq α β (m + 1)
    (n : ℤ_[p]) hq' (by simpa only [TauCeti.padicIntAlgebraMap_apply, PadicInt.coe_natCast,
      map_natCast] using hn)
  have hpoly : padicModifiedQGenocchiPolyInt p hp2 q hq' α β (m + 1) (n : ℤ_[p]) =
      padicModifiedQGenocchiPoly p hp2 q hq α β (m + 1) (n : K) hn := by
    rw [heq]; congr 1; exact map_natCast _ n
  rw [← hpoly]
  exact padicModifiedQGenocchiPolyInt_add_natCast hp2 q hq' α β m n

/-- Natural-exponent form of `padicModifiedQGenocchiPoly_natCast_add` for $n \ge 1$. -/
theorem padicModifiedQGenocchiPoly_natCast_add_of_one_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) (α β m : ℕ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : ‖(n : K)‖ * ‖1 - q ^ α‖ < Padic.expRadius p :=
      (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one K n)).trans_lt
          (Padic.norm_one_sub_pow_lt_expRadius hq α))
    (hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq) :
    padicModifiedQGenocchiPoly p hp2 q hq α β (m + 1) (n : K) hn / (m + 1 : K) +
        (-1 : K) ^ (n - 1) * padicModifiedQGenocchi p hp2 q hq' α β (m + 1) / (m + 1 : K) =
      QAnalogue.qInt (q ^ β) 2 *
        ∑ l ∈ Finset.range n, (-1 : K) ^ (n - l - 1) * (QAnalogue.qInt (q ^ α) l) ^ m := by
  have h := padicModifiedQGenocchiPoly_natCast_add hp2 q hq α β m n hn hq'
  rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l < n := Finset.mem_range.mp hl
  rw [show ((n : ℤ) - (l : ℤ) - 1) = ((n - l - 1 : ℕ) : ℤ) by omega, zpow_natCast]

/-- **Repaired $n$-step alternating shift-sum identity** for `realModifiedQGenocchiPoly` ($q > 0$).
-/
theorem realModifiedQGenocchiPoly_natCast_add {q : ℝ} (hq : 0 < q) (α β m n : ℕ) :
    realModifiedQGenocchiPoly q α β (m + 1) (n : ℝ) / (m + 1 : ℝ) +
        (-1 : ℝ) ^ ((n : ℤ) - 1) * modifiedQGenocchi q α β (m + 1) / (m + 1 : ℝ) =
      QAnalogue.qInt (q ^ β) 2 *
        ∑ l ∈ Finset.range n,
          (-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - 1) * (QAnalogue.qInt (q ^ α) l) ^ m := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  by_cases hqα : q ^ α = 1
  · rw [realModifiedQGenocchiPoly_succ_of_pow_eq_one hqα β m (n : ℝ),
      modifiedQGenocchi_succ_of_pow_eq_one hqα β m, hqα]
    simp only [QAnalogue.qInt_one_left, qInt_two_eq_one_add]
    have h0 : algebraMap ℚ ℝ ((Polynomial.euler m).eval 0) =
        Polynomial.aeval (0 : ℝ) (Polynomial.euler m) := by
      rw [← map_zero (algebraMap ℚ ℝ), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    rw [h0]
    have hlhs :
        ((1 + q ^ β) / 2 * (m + 1 : ℝ) * Polynomial.aeval (n : ℝ) (Polynomial.euler m)) /
              (m + 1 : ℝ) +
            (-1 : ℝ) ^ ((n : ℤ) - 1) *
              ((1 + q ^ β) / 2 * (m + 1 : ℝ) * Polynomial.aeval (0 : ℝ) (Polynomial.euler m)) /
              (m + 1 : ℝ) =
          ((1 + q ^ β) / 2) * (Polynomial.aeval (n : ℝ) (Polynomial.euler m) +
            (-1 : ℝ) ^ ((n : ℤ) - 1) * Polynomial.aeval (0 : ℝ) (Polynomial.euler m)) := by
      field_simp [hm1]
    rw [hlhs, aeval_euler_natCast_add (R := ℝ) m n]
    ring
  · have h1qα : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr (Ne.symm hqα)
    rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one hqα β m (n : ℝ),
      modifiedQGenocchi_succ_of_pow_ne_one hqα β m]
    have hrhs_term : ∀ r ∈ Finset.range (m + 1),
        ((m.choose r : ℝ) * (-1 : ℝ) ^ r * q ^ (((α * r : ℕ) : ℝ) * (n : ℝ)) /
            (1 + q ^ (α * r))) +
          (-1 : ℝ) ^ ((n : ℤ) - 1) * ((m.choose r : ℝ) * (-1 : ℝ) ^ r / (1 + q ^ (α * r))) =
        (m.choose r : ℝ) * (-1 : ℝ) ^ r *
          ∑ l ∈ Finset.range n, (-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - 1) * ((q ^ α) ^ l) ^ r := by
      intro r _
      have hden : 1 + q ^ (α * r) ≠ 0 := by positivity
      have hrpow : q ^ (((α * r : ℕ) : ℝ) * (n : ℝ)) = (q ^ (α * r)) ^ n := by
        rw [← Nat.cast_mul, Real.rpow_natCast, pow_mul]
      rw [hrpow, ← mul_div_assoc, ← add_div, mul_comm ((-1 : ℝ) ^ ((n : ℤ) - 1)), ← mul_add,
        pow_add_neg_one_zpow_eq_one_add_mul_sum]
      have hcancel :
          (m.choose r : ℝ) * (-1 : ℝ) ^ r * ((1 + q ^ (α * r)) *
              ∑ l ∈ Finset.range n, (-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - 1) * (q ^ (α * r)) ^ l) /
              (1 + q ^ (α * r)) =
            (m.choose r : ℝ) * (-1 : ℝ) ^ r *
              ∑ l ∈ Finset.range n, (-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - 1) * (q ^ (α * r)) ^ l := by
        field_simp [hden]
      rw [hcancel]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, mul_comm r l]
    let S1 : ℝ := ∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℝ) * (-1 : ℝ) ^ r * q ^ (((α * r : ℕ) : ℝ) * (n : ℝ)) / (1 + q ^ (α * r))
    let S2 : ℝ := ∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℝ) * (-1 : ℝ) ^ r / (1 + q ^ (α * r))
    have hsplit :
        ((m + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m * S1) / (m + 1 : ℝ) +
          (-1 : ℝ) ^ ((n : ℤ) - 1) *
            ((m + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m * S2) / (m + 1 : ℝ) =
          QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
            ∑ r ∈ Finset.range (m + 1),
              (((m.choose r : ℝ) * (-1 : ℝ) ^ r * q ^ (((α * r : ℕ) : ℝ) * (n : ℝ)) /
                  (1 + q ^ (α * r))) +
                (-1 : ℝ) ^ ((n : ℤ) - 1) *
                  ((m.choose r : ℝ) * (-1 : ℝ) ^ r / (1 + q ^ (α * r)))) := by
      have h1 :
          ((m + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m * S1) / (m + 1 : ℝ) =
            QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m * S1 := by
        field_simp [hm1, h1qα]
      have h2' :
          (-1 : ℝ) ^ ((n : ℤ) - 1) *
              ((m + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m * S2) / (m + 1 : ℝ) =
            (-1 : ℝ) ^ ((n : ℤ) - 1) * (QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m * S2) := by
        field_simp [hm1, h1qα]
      have h2 :
          (-1 : ℝ) ^ ((n : ℤ) - 1) *
              ((m + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m * S2) / (m + 1 : ℝ) =
            QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
              ∑ r ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ ((n : ℤ) - 1) *
                  ((m.choose r : ℝ) * (-1 : ℝ) ^ r / (1 + q ^ (α * r))) := by
        rw [h2', mul_left_comm]
        dsimp only [S2]
        rw [Finset.mul_sum]
      rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
    have hswap :
        ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℝ) * (-1 : ℝ) ^ r *
              ∑ l ∈ Finset.range n, (-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - 1) * ((q ^ α) ^ l) ^ r =
          ∑ l ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℝ) * (-1 : ℝ) ^ r *
              ((-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - 1) * ((q ^ α) ^ l) ^ r) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsplit, Finset.sum_congr rfl hrhs_term, hswap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hbin : ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ) * (-1 : ℝ) ^ r * ((-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - 1) *
          ((q ^ α) ^ l) ^ r) =
        (-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - 1) * (1 - (q ^ α) ^ l) ^ m := by
      rw [show (1 - (q ^ α) ^ l) = -((q ^ α) ^ l) + 1 from sub_eq_neg_add _ _, add_pow,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul ((q ^ α) ^ l), mul_pow]
      ring
    rw [hbin, show QAnalogue.qInt (q ^ α) l = (1 - (q ^ α) ^ l) / (1 - q ^ α) from
      (eq_div_iff h1qα).mpr (by rw [mul_comm, QAnalogue.one_sub_mul_qInt]), div_pow]
    ring

/-- Natural-exponent form of `realModifiedQGenocchiPoly_natCast_add` for $n \ge 1$. -/
theorem realModifiedQGenocchiPoly_natCast_add_of_one_le {q : ℝ} (hq : 0 < q) (α β m : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    realModifiedQGenocchiPoly q α β (m + 1) (n : ℝ) / (m + 1 : ℝ) +
        (-1 : ℝ) ^ (n - 1) * modifiedQGenocchi q α β (m + 1) / (m + 1 : ℝ) =
      QAnalogue.qInt (q ^ β) 2 *
        ∑ l ∈ Finset.range n, (-1 : ℝ) ^ (n - l - 1) * (QAnalogue.qInt (q ^ α) l) ^ m := by
  have h := realModifiedQGenocchiPoly_natCast_add hq α β m n
  rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l < n := Finset.mem_range.mp hl
  rw [show ((n : ℤ) - (l : ℤ) - 1) = ((n - l - 1 : ℕ) : ℤ) by omega, zpow_natCast]

private lemma norm_one_sub_four_lt_expRadius_three : ‖(1 : ℚ_[3]) - 4‖ < Padic.expRadius 3 := by
  rw [show (1 : ℚ_[3]) - 4 = -((3 : ℕ) : ℚ_[3]) by norm_num, norm_neg, Padic.norm_p]
  exact Padic.inv_lt_expRadius (by decide)

/-- **$p$-adic counterexample to the un-swapped alternating shift-sum formula**: at $p = 3$,
$q = 4$, $\alpha = \beta = 1$, $m = 1$, $n = 2$, the un-swapped LHS
$g_{2,4}^{(1,1)} / 2 + (-1)^1 g_{2,4}^{(1,1)}(2) / 2$ evaluates to $-5 \neq 5 = \mathrm{RHS}$. -/
theorem not_thm3_paper_statement_padic :
    ∃ (hq : ‖(1 : ℚ_[3]) - 4‖ < Padic.expRadius 3)
      (hn : ‖((2 : ℕ) : ℚ_[3])‖ * ‖1 - (4 : ℚ_[3]) ^ 1‖ < Padic.expRadius 3),
      let hq' : ‖(4 : ℚ_[3]) - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq
      let lhs : ℚ_[3] :=
        padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq' 1 1 2 / 2 +
          (-1 : ℚ_[3]) ^ (2 - 1 : ℕ) *
            padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 ((2 : ℕ) : ℚ_[3]) hn /
              2
      let rhs : ℚ_[3] :=
        QAnalogue.qInt ((4 : ℚ_[3]) ^ 1) 2 *
          ∑ l ∈ Finset.range 2,
            (-1 : ℚ_[3]) ^ (2 - l - 1) * (QAnalogue.qInt ((4 : ℚ_[3]) ^ 1) l) ^ 1
      lhs = -5 ∧ rhs = 5 ∧ lhs ≠ rhs := by
  have hn : ‖((2 : ℕ) : ℚ_[3])‖ * ‖1 - (4 : ℚ_[3]) ^ 1‖ < Padic.expRadius 3 :=
    (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[3] 2)).trans_lt
      (Padic.norm_one_sub_pow_lt_expRadius norm_one_sub_four_lt_expRadius_three 1)
  let hq' := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius norm_one_sub_four_lt_expRadius_three
  obtain ⟨_, _, _, hg2, _⟩ := padicModifiedQGenocchi_three_four_one_one
  have hg2' : padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq' 1 1 2 = -1 := hg2
  have hrep := padicModifiedQGenocchiPoly_natCast_add_of_one_le (p := 3) (by decide) (4 : ℚ_[3])
    norm_one_sub_four_lt_expRadius_three 1 1 1 (n := 2) (by decide) hn hq'
  have hrhs : QAnalogue.qInt ((4 : ℚ_[3]) ^ 1) 2 *
      ∑ l ∈ Finset.range 2,
        (-1 : ℚ_[3]) ^ (2 - l - 1) * (QAnalogue.qInt ((4 : ℚ_[3]) ^ 1) l) ^ 1 = 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one, QAnalogue.qInt_zero, QAnalogue.qInt_one_right, qInt_two_eq_one_add]
    norm_num
  rw [hg2', hrhs] at hrep
  have hpoly : padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3])
      norm_one_sub_four_lt_expRadius_three 1 1 2 ((2 : ℕ) : ℚ_[3]) hn / 2 = 9 / 2 := by
    norm_num at hrep; linear_combination hrep
  refine ⟨norm_one_sub_four_lt_expRadius_three, hn, ?_, hrhs, ?_⟩
  · rw [hg2', mul_div_assoc, hpoly]; norm_num
  · rw [hg2', mul_div_assoc, hpoly, hrhs]; norm_num

/-- **Real counterexample to the un-swapped alternating shift-sum formula**: at $q = 2 > 0$,
$\alpha = \beta = 1$, $m = 1$, $n = 2$, the un-swapped LHS evaluates to $-3 \neq 3 = \mathrm{RHS}$.
-/
theorem not_thm3_paper_statement_real :
    modifiedQGenocchi (2 : ℝ) 1 1 2 / 2 +
        (-1 : ℝ) ^ (2 - 1 : ℕ) * realModifiedQGenocchiPoly (2 : ℝ) 1 1 2 (2 : ℝ) / 2 ≠
      QAnalogue.qInt ((2 : ℝ) ^ 1) 2 *
        ∑ l ∈ Finset.range 2,
          (-1 : ℝ) ^ (2 - l - 1) * (QAnalogue.qInt ((2 : ℝ) ^ 1) l) ^ 1 := by
  have hg2 : modifiedQGenocchi (2 : ℝ) 1 1 2 = -1 := by
    rw [modifiedQGenocchi_succ_of_pow_ne_one (by norm_num : (2 : ℝ) ^ 1 ≠ 1) 1 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one, qInt_two_eq_one_add]
    norm_num
  have hrep := realModifiedQGenocchiPoly_natCast_add_of_one_le (q := (2 : ℝ)) (by norm_num)
    1 1 1 (n := 2) (by decide)
  have hrhs : QAnalogue.qInt ((2 : ℝ) ^ 1) 2 *
      ∑ l ∈ Finset.range 2,
        (-1 : ℝ) ^ (2 - l - 1) * (QAnalogue.qInt ((2 : ℝ) ^ 1) l) ^ 1 = 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one, QAnalogue.qInt_zero, QAnalogue.qInt_one_right, qInt_two_eq_one_add]
    norm_num
  rw [hg2, hrhs] at hrep
  norm_num at hrep
  have hpoly : realModifiedQGenocchiPoly (2 : ℝ) 1 1 2 (2 : ℝ) / 2 = 5 / 2 := by
    linarith
  rw [hg2, mul_div_assoc, hpoly, hrhs]
  norm_num

/-- **Real counterexample in $(0, 1)$ to the un-swapped alternating shift-sum formula**: at
$q = 1 / 2 \in (0, 1)$, $\alpha = \beta = 1$, $m = 1$, $n = 2$, the un-swapped LHS evaluates to
$-3 / 2 \neq 3 / 2 = \mathrm{RHS}$. -/
theorem not_thm3_paper_statement_real_sub_one :
    let lhs : ℝ :=
      modifiedQGenocchi (1 / 2 : ℝ) 1 1 2 / 2 +
        (-1 : ℝ) ^ (2 - 1 : ℕ) * realModifiedQGenocchiPoly (1 / 2 : ℝ) 1 1 2 (2 : ℝ) / 2
    let rhs : ℝ :=
      QAnalogue.qInt ((1 / 2 : ℝ) ^ 1) 2 *
        ∑ l ∈ Finset.range 2,
          (-1 : ℝ) ^ (2 - l - 1) * (QAnalogue.qInt ((1 / 2 : ℝ) ^ 1) l) ^ 1
    lhs = -3 / 2 ∧ rhs = 3 / 2 ∧ lhs ≠ rhs := by
  have hg2 : modifiedQGenocchi (1 / 2 : ℝ) 1 1 2 = -1 := by
    rw [modifiedQGenocchi_succ_of_pow_ne_one (by norm_num : (1 / 2 : ℝ) ^ 1 ≠ 1) 1 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one, qInt_two_eq_one_add]
    norm_num
  have hrep := realModifiedQGenocchiPoly_natCast_add_of_one_le (q := (1 / 2 : ℝ)) (by norm_num)
    1 1 1 (n := 2) (by decide)
  have hrhs : QAnalogue.qInt ((1 / 2 : ℝ) ^ 1) 2 *
      ∑ l ∈ Finset.range 2,
        (-1 : ℝ) ^ (2 - l - 1) * (QAnalogue.qInt ((1 / 2 : ℝ) ^ 1) l) ^ 1 = 3 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_one, QAnalogue.qInt_zero, QAnalogue.qInt_one_right, qInt_two_eq_one_add]
    norm_num
  rw [hg2, hrhs] at hrep
  norm_num at hrep
  have hpoly : realModifiedQGenocchiPoly (1 / 2 : ℝ) 1 1 2 (2 : ℝ) / 2 = 1 := by linarith
  refine ⟨?_, hrhs, ?_⟩ <;> simp only [hg2, mul_div_assoc, hpoly, hrhs] <;> norm_num

end ShiftSumIdentity

/-! ### 3. Unit-shift recurrence $g_{n,q}^{(\alpha,\beta)}(1) + g_{n,q}^{(\alpha,\beta)}$ -/

section UnitShiftIdentity

/-- Unit-shift recurrence for $p$-adic integer-argument modified $q$-Genocchi polynomials:
$g_{n,q}^{(\alpha,\beta)}(1) + g_{n,q}^{(\alpha,\beta)} = \delta_{n,1} [2]_{q^\beta}$ for all
$n \in \mathbb{N}$ (together with `padicModifiedQGenocchi_zero` giving
$g_{0,q}^{(\alpha,\beta)} = 0$). -/
theorem padicModifiedQGenocchiPolyInt_one_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β n : ℕ) :
    padicModifiedQGenocchiPolyInt p hp2 q hq α β n 1 +
        padicModifiedQGenocchi p hp2 q hq α β n =
      if n = 1 then QAnalogue.qInt (q ^ β) 2 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hm1 : (m + 1 : K) ≠ 0 := natCast_succ_ne_zero_of_padic (p := p) (K := K) m
    have h := padicModifiedQGenocchiPolyInt_add_natCast_of_one_le hp2 q hq α β m (n := 1)
      (by decide)
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, QAnalogue.qInt_zero] at h
    have hmul := congrArg ((m + 1 : K) * ·) h
    rw [mul_add, mul_div_cancel₀ _ hm1, mul_div_cancel₀ _ hm1] at hmul
    cases m with
    | zero => simpa using hmul
    | succ r =>
      rw [zero_pow (Nat.succ_ne_zero r), mul_zero, mul_zero] at hmul
      simpa using hmul

/-- Unit-shift recurrence for `padicModifiedQGenocchiPoly` on $\lVert 1 - q \rVert < r_p$:
$g_{n,q}^{(\alpha,\beta)}(1) + g_{n,q}^{(\alpha,\beta)} = \delta_{n,1} [2]_{q^\beta}$ for all
$n \in \mathbb{N}$. -/
theorem padicModifiedQGenocchiPoly_one_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) (α β n : ℕ)
    (h1 : ‖(1 : K)‖ * ‖1 - q ^ α‖ < Padic.expRadius p := by
      simpa only [norm_one, one_mul] using Padic.norm_one_sub_pow_lt_expRadius hq α)
    (hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq) :
    padicModifiedQGenocchiPoly p hp2 q hq α β n 1 h1 +
        padicModifiedQGenocchi p hp2 q hq' α β n =
      if n = 1 then QAnalogue.qInt (q ^ β) 2 else 0 := by
  have heq := padicModifiedQGenocchiPolyInt_eq_padicModifiedQGenocchiPoly hp2 q hq α β n (1 : ℤ_[p])
    hq' (by simpa only [map_one] using h1)
  have hpoly : padicModifiedQGenocchiPolyInt p hp2 q hq' α β n 1 =
      padicModifiedQGenocchiPoly p hp2 q hq α β n 1 h1 := by
    rw [heq]; simp only [map_one]
  rw [← hpoly]
  exact padicModifiedQGenocchiPolyInt_one_add hp2 q hq' α β n

/-- Unit-shift recurrence for `realModifiedQGenocchiPoly` ($q > 0$):
$g_{n,q}^{(\alpha,\beta)}(1) + g_{n,q}^{(\alpha,\beta)} = \delta_{n,1} [2]_{q^\beta}$ for all
$n \in \mathbb{N}$. -/
theorem realModifiedQGenocchiPoly_one_add {q : ℝ} (hq : 0 < q) (α β n : ℕ) :
    realModifiedQGenocchiPoly q α β n 1 + modifiedQGenocchi q α β n =
      if n = 1 then QAnalogue.qInt (q ^ β) 2 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have h := realModifiedQGenocchiPoly_natCast_add_of_one_le hq α β m (n := 1) (by decide)
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, QAnalogue.qInt_zero] at h
    have hmul := congrArg ((m + 1 : ℝ) * ·) h
    rw [mul_add, mul_div_cancel₀ _ hm1, mul_div_cancel₀ _ hm1] at hmul
    cases m with
    | zero => simpa using hmul
    | succ r =>
      rw [zero_pow (Nat.succ_ne_zero r), mul_zero, mul_zero] at hmul
      simpa using hmul

end UnitShiftIdentity

/-! ### 4. Odd-modulus multiplication (distribution) theorem -/

section OddDistribution

/-- Closed form for alternating $q$-integers $[d]_{-u}$ for odd $d$ over a field:
$[d]_{-u} = (1 + u^d) / (1 + u)$ whenever $1 + u \neq 0$. -/
theorem qInt_neg_of_odd {K : Type*} [Field K] {u : K} (hu : 1 + u ≠ 0) {d : ℕ} (hd : Odd d) :
    QAnalogue.qInt (-u) d = (1 + u ^ d) / (1 + u) := by
  refine (eq_div_iff hu).mpr ?_
  have hmul := QAnalogue.one_sub_mul_qInt (-u) d
  rw [sub_neg_eq_add, hd.neg_pow, sub_neg_eq_add] at hmul
  rwa [mul_comm]

/-- Nonvanishing of $[d]_{-u}$ in an ultrametric extension of $\mathbb{Q}_p$ ($p \neq 2$) when
$\lVert u - 1 \rVert < 1$ and $d$ is odd. -/
theorem qInt_neg_ne_zero_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {u : K} (hu : ‖u - 1‖ < 1) {d : ℕ}
    (hd : Odd d) : QAnalogue.qInt (-u) d ≠ 0 := by
  have hu1 : 1 + u ≠ 0 := by simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hu 1
  have hud : 1 + u ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hu (d : ℤ)
  rw [qInt_neg_of_odd hu1 hd]
  exact div_ne_zero hud hu1

/-- Norm bound $\lVert d x \rVert \lVert 1 - q^\alpha \rVert < r_p$ inherited from
$\lVert x \rVert \lVert 1 - q^\alpha \rVert < r_p$. -/
theorem norm_natCast_mul_one_sub_pow_lt_expRadius {p : ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] {q : K} (α d : ℕ) {x : K}
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) :
    ‖(d : K) * x‖ * ‖1 - q ^ α‖ < Padic.expRadius p := by
  rw [norm_mul, mul_assoc]
  exact (mul_le_of_le_one_left (by positivity)
    (IsUltrametricDist.norm_natCast_le_one K d)).trans_lt hx

/-- Shifted-quotient norm bound $\lVert x + a / d \rVert \lVert 1 - (q^d)^\alpha \rVert < r_p$
valid for every $a \in \mathbb{N}$ and nonzero $d \ge 1$ (including $p \mid d$) whenever
$\lVert 1 - q \rVert < r_p$ and $\lVert x \rVert \lVert 1 - q^\alpha \rVert < r_p$. -/
theorem norm_add_div_one_sub_pow_pow_lt_expRadius {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {d : ℕ} (hd : 0 < d) (α : ℕ) {x : K}
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) (a : ℕ) :
    ‖x + (a : K) / (d : K)‖ * ‖1 - (q ^ d) ^ α‖ < Padic.expRadius p := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdn : ‖(d : K)‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
  have hqα_rad : ‖1 - q ^ α‖ < Padic.expRadius p := Padic.norm_one_sub_pow_lt_expRadius hq α
  have hqdα : ‖1 - (q ^ d) ^ α‖ = ‖(d : K)‖ * ‖1 - q ^ α‖ := by
    rw [← pow_mul, mul_comm d α, pow_mul, Padic.norm_one_sub_pow_eq hqα_rad d]
  rw [hqdα]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (by positivity)).trans_lt ?_
  rw [max_mul_of_nonneg _ _ (by positivity)]
  refine max_lt ?_ ?_
  · rw [show ‖x‖ * (‖(d : K)‖ * ‖1 - q ^ α‖) = ‖(d : K)‖ * (‖x‖ * ‖1 - q ^ α‖) by ring]
    exact (mul_le_of_le_one_left (by positivity)
      (IsUltrametricDist.norm_natCast_le_one K d)).trans_lt hx
  · rw [norm_div, ← mul_assoc, div_mul_cancel₀ _ hdn]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K a)).trans_lt hqα_rad

/-- **Odd-modulus multiplication (distribution) theorem** for $p$-adic modified $q$-Genocchi
polynomials at index $n + 1$, valid for all odd $d \in \mathbb{N}$ (including $p \mid d$). -/
theorem padicModifiedQGenocchiPoly_distribution_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {d : ℕ} (hd : Odd d) (α β n : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p)
    (hdx : ‖(d : K) * x‖ * ‖1 - q ^ α‖ < Padic.expRadius p :=
      norm_natCast_mul_one_sub_pow_lt_expRadius α d hx)
    (hqd : ‖1 - q ^ d‖ < Padic.expRadius p := Padic.norm_one_sub_pow_lt_expRadius hq d)
    (hxa : ∀ a : ℕ, ‖x + (a : K) / (d : K)‖ * ‖1 - (q ^ d) ^ α‖ < Padic.expRadius p :=
      norm_add_div_one_sub_pow_pow_lt_expRadius hq hd.pos α hx) :
    padicModifiedQGenocchiPoly p hp2 q hq α β (n + 1) ((d : K) * x) hdx =
      ((QAnalogue.qInt (q ^ α) d) ^ n / QAnalogue.qInt (-(q ^ β)) d) *
        ∑ a ∈ Finset.range d, (-1 : K) ^ a *
          padicModifiedQGenocchiPoly p hp2 (q ^ d) hqd α β (n + 1)
            (x + (a : K) / (d : K)) (hxa a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ne_two hp2
  have hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq
  have hqd' : ‖q ^ d - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hqd
  have hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq' β
  have hqdβ : ‖(q ^ d) ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hqd' β
  have hqα_rad : ‖1 - q ^ α‖ < Padic.expRadius p := Padic.norm_one_sub_pow_lt_expRadius hq α
  let F : C(ℤ_[p], K) :=
    ⟨fun t ↦ (Padic.qBracket (q ^ α) ((d : K) * x + TauCeti.padicIntAlgebraMap p K t)) ^ n,
      (continuous_qBracket_add_padicInt hq α ((d : K) * x) hdx).pow n⟩
  have hL :
      padicModifiedQGenocchiPoly p hp2 q hq α β (n + 1) ((d : K) * x) hdx =
        (n + 1 : K) * ((1 + q ^ β) / 2) * PadicInt.fermionicIntegral p hp2 (K := K) F := by
    rw [padicModifiedQGenocchiPoly_succ]
    have hcongr :
        PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq' β)
            ⟨fun t ↦ padicWeightNegPow p q hq' β t *
                (Padic.qBracket (q ^ α) ((d : K) * x + TauCeti.padicIntAlgebraMap p K t)) ^ n,
              (padicWeightNegPow p q hq' β).continuous.mul
                ((continuous_qBracket_add_padicInt hq α ((d : K) * x) hdx).pow n)⟩ =
          ((1 + q ^ β) / 2) * PadicInt.fermionicIntegral p hp2 (K := K) F :=
      fermionicQIntegral_weight_mul_eq hp2 hq' β hqβ F
    rw [hcongr, mul_assoc]
  have hdist := PadicInt.fermionicIntegral_distribution_odd hp2 (K := K) hd F
  have hstep : ∀ a : ℕ,
      PadicInt.fermionicIntegral p hp2 (K := K)
          (F.comp ⟨fun t ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * t, by fun_prop⟩) =
        (QAnalogue.qInt (q ^ α) d) ^ n *
          PadicInt.fermionicIntegral p hp2 (K := K)
            ⟨fun t ↦ (Padic.qBracket ((q ^ d) ^ α)
                ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
              (continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K)) (hxa a)).pow n⟩ :=
    fun a ↦ by
    let Ga : C(ℤ_[p], K) :=
      ⟨fun t ↦ (Padic.qBracket ((q ^ d) ^ α)
          ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
        (continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K)) (hxa a)).pow n⟩
    have hfun : F.comp ⟨fun t ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * t, by fun_prop⟩ =
        ((QAnalogue.qInt (q ^ α) d) ^ n) • Ga := by
      ext t
      simp only [F, Ga, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
        smul_eq_mul]
      have harg : (d : K) * x + TauCeti.padicIntAlgebraMap p K ((a : ℤ_[p]) + (d : ℤ_[p]) * t) =
          (d : K) * ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t) := by
        rw [map_add, map_mul, map_natCast, map_natCast]
        field_simp [hd0]; ring
      rw [harg, Padic.qBracket_natCast_mul hqα_rad d, mul_pow, ← pow_mul, mul_comm α d, pow_mul]
    rw [hfun, map_smul, smul_eq_mul]
  have hR_term : ∀ a : ℕ,
      padicModifiedQGenocchiPoly p hp2 (q ^ d) hqd α β (n + 1) (x + (a : K) / (d : K)) (hxa a) =
        (n + 1 : K) * ((1 + (q ^ β) ^ d) / 2) *
          PadicInt.fermionicIntegral p hp2 (K := K)
            ⟨fun t ↦ (Padic.qBracket ((q ^ d) ^ α)
                ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
              (continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K)) (hxa a)).pow n⟩ :=
    fun a ↦ by
    let Ga : C(ℤ_[p], K) :=
      ⟨fun t ↦ (Padic.qBracket ((q ^ d) ^ α)
          ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
        (continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K)) (hxa a)).pow n⟩
    have hcongr :
        PadicInt.fermionicQIntegral p hp2 ((q ^ d) ^ β) (norm_pow_sub_one_lt_one hqd' β)
            ⟨fun t ↦ padicWeightNegPow p (q ^ d) hqd' β t *
                (Padic.qBracket ((q ^ d) ^ α)
                  ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
              (padicWeightNegPow p (q ^ d) hqd' β).continuous.mul
                ((continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K))
                  (hxa a)).pow n)⟩ =
          ((1 + (q ^ d) ^ β) / 2) * PadicInt.fermionicIntegral p hp2 (K := K) Ga :=
      fermionicQIntegral_weight_mul_eq hp2 hqd' β hqdβ Ga
    rw [padicModifiedQGenocchiPoly_succ, hcongr, ← pow_mul, mul_comm d β, pow_mul, mul_assoc]
  rw [hL, hdist]
  simp only [smul_eq_mul, hstep, hR_term]
  have hsumL :
      ∑ a ∈ Finset.range d, (-1 : K) ^ a * ((QAnalogue.qInt (q ^ α) d) ^ n *
          PadicInt.fermionicIntegral p hp2 (K := K)
            ⟨fun t ↦ (Padic.qBracket ((q ^ d) ^ α)
                ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
              (continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K)) (hxa a)).pow n⟩) =
        (QAnalogue.qInt (q ^ α) d) ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a *
          PadicInt.fermionicIntegral p hp2 (K := K)
            ⟨fun t ↦ (Padic.qBracket ((q ^ d) ^ α)
                ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
              (continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K))
                (hxa a)).pow n⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hsumR :
      ∑ a ∈ Finset.range d, (-1 : K) ^ a * ((n + 1 : K) * ((1 + (q ^ β) ^ d) / 2) *
          PadicInt.fermionicIntegral p hp2 (K := K)
            ⟨fun t ↦ (Padic.qBracket ((q ^ d) ^ α)
                ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
              (continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K)) (hxa a)).pow n⟩) =
        ((n + 1 : K) * ((1 + (q ^ β) ^ d) / 2)) * ∑ a ∈ Finset.range d, (-1 : K) ^ a *
          PadicInt.fermionicIntegral p hp2 (K := K)
            ⟨fun t ↦ (Padic.qBracket ((q ^ d) ^ α)
                ((x + (a : K) / (d : K)) + TauCeti.padicIntAlgebraMap p K t)) ^ n,
              (continuous_qBracket_add_padicInt hqd α (x + (a : K) / (d : K))
                (hxa a)).pow n⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsumL, hsumR]
  have h1qβ : 1 + q ^ β ≠ 0 := by
    simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hqβ 1
  have h1qβd : 1 + (q ^ β) ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hqβ (d : ℤ)
  rw [qInt_neg_of_odd h1qβ hd, ← mul_assoc, ← mul_assoc]
  congr 1
  field_simp [h2, h1qβ, h1qβd]

/-- All-$n$ version of `padicModifiedQGenocchiPoly_distribution_odd` using `n - 1` as the exponent
of `[d]_{q^\alpha}`. -/
theorem padicModifiedQGenocchiPoly_distribution_odd_all {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {d : ℕ} (hd : Odd d) (α β n : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p)
    (hdx : ‖(d : K) * x‖ * ‖1 - q ^ α‖ < Padic.expRadius p :=
      norm_natCast_mul_one_sub_pow_lt_expRadius α d hx)
    (hqd : ‖1 - q ^ d‖ < Padic.expRadius p := Padic.norm_one_sub_pow_lt_expRadius hq d)
    (hxa : ∀ a : ℕ, ‖x + (a : K) / (d : K)‖ * ‖1 - (q ^ d) ^ α‖ < Padic.expRadius p :=
      norm_add_div_one_sub_pow_pow_lt_expRadius hq hd.pos α hx) :
    padicModifiedQGenocchiPoly p hp2 q hq α β n ((d : K) * x) hdx =
      ((QAnalogue.qInt (q ^ α) d) ^ (n - 1) / QAnalogue.qInt (-(q ^ β)) d) *
        ∑ a ∈ Finset.range d, (-1 : K) ^ a *
          padicModifiedQGenocchiPoly p hp2 (q ^ d) hqd α β n (x + (a : K) / (d : K)) (hxa a) := by
  cases n with
  | zero => simp
  | succ m =>
    simpa only [Nat.add_sub_cancel] using
      padicModifiedQGenocchiPoly_distribution_odd hp2 q hq hd α β m x hx hdx hqd hxa

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma euler_comp_natCast_mul_of_odd {d : ℕ} (hd : Odd d) (n : ℕ) :
    (Polynomial.euler n).comp (Polynomial.C (d : ℚ) * Polynomial.X) =
      Polynomial.C ((d : ℚ) ^ n) *
        ∑ a ∈ Finset.range d,
          Polynomial.C ((-1 : ℚ) ^ a) *
            (Polynomial.euler n).comp (Polynomial.X + Polynomial.C ((a : ℚ) / d)) := by
  let P : Polynomial ℚ := (Polynomial.euler n).comp (Polynomial.C (d : ℚ) * Polynomial.X)
  let Q : Polynomial ℚ :=
    Polynomial.C ((d : ℚ) ^ n) *
      ∑ a ∈ Finset.range d,
        Polynomial.C ((-1 : ℚ) ^ a) *
          (Polynomial.euler n).comp (Polynomial.X + Polynomial.C ((a : ℚ) / d))
  have hd3 : (d : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hval : ∀ m : ℕ, P.eval (m : ℚ) = Q.eval (m : ℚ) := fun m ↦ by
    apply FaithfulSMul.algebraMap_injective ℚ ℚ_[3]
    have hP : algebraMap ℚ ℚ_[3] (P.eval (m : ℚ)) =
        Polynomial.aeval ((d : ℚ_[3]) * (m : ℚ_[3])) (Polynomial.euler n) := by
      rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      simp [P, Polynomial.aeval_comp]
    have hQ : algebraMap ℚ ℚ_[3] (Q.eval (m : ℚ)) =
        (d : ℚ_[3]) ^ n *
          ∑ a ∈ Finset.range d,
            (-1 : ℚ_[3]) ^ a *
              Polynomial.aeval ((m : ℚ_[3]) + (a : ℚ_[3]) / (d : ℚ_[3])) (Polynomial.euler n) := by
      rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      simp [Q, Polynomial.aeval_comp, map_sum]
    rw [hP, hQ, ← PadicInt.fermionicIntegral_add_pow (p := 3) (by decide) (K := ℚ_[3])]
    let f : C(ℤ_[3], ℚ_[3]) :=
      ⟨fun y : ℤ_[3] ↦ ((d : ℚ_[3]) * (m : ℚ_[3]) + (y : ℚ_[3])) ^ n,
        (continuous_const.add PadicInt.isEmbedding_coe_ringHom.continuous).pow n⟩
    have hf : PadicInt.fermionicIntegral 3 (by decide) (K := ℚ_[3])
        ⟨fun y : ℤ_[3] ↦ ((d : ℚ_[3]) * (m : ℚ_[3]) + algebraMap ℚ_[3] ℚ_[3] (y : ℚ_[3])) ^ n,
          (continuous_const.add ((continuous_algebraMap ℚ_[3] ℚ_[3]).comp
            PadicInt.isEmbedding_coe_ringHom.continuous)).pow n⟩ =
        PadicInt.fermionicIntegral 3 (by decide) (K := ℚ_[3]) f :=
      congrArg (PadicInt.fermionicIntegral 3 (by decide)) (ContinuousMap.ext fun y ↦ rfl)
    rw [hf, PadicInt.fermionicIntegral_distribution_odd (p := 3) (by decide) (K := ℚ_[3]) hd f,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha := PadicInt.fermionicIntegral_add_pow (p := 3) (by decide) (K := ℚ_[3])
      ((m : ℚ_[3]) + (a : ℚ_[3]) / (d : ℚ_[3])) n
    rw [smul_eq_mul, mul_left_comm]
    congr 1
    rw [← ha, ← smul_eq_mul, ← map_smul]
    refine congrArg (PadicInt.fermionicIntegral 3 (by decide)) (ContinuousMap.ext fun y ↦ ?_)
    simp only [f, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    change ((d : ℚ_[3]) * (m : ℚ_[3]) + (((a : ℤ_[3]) + (d : ℤ_[3]) * y : ℤ_[3]) : ℚ_[3])) ^ n =
      (d : ℚ_[3]) ^ n * (((m : ℚ_[3]) + (a : ℚ_[3]) / (d : ℚ_[3])) + (y : ℚ_[3])) ^ n
    rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_natCast,
      show (d : ℚ_[3]) * (m : ℚ_[3]) + ((a : ℚ_[3]) + (d : ℚ_[3]) * (y : ℚ_[3])) =
        (d : ℚ_[3]) * (((m : ℚ_[3]) + (a : ℚ_[3]) / (d : ℚ_[3])) + (y : ℚ_[3])) by
        field_simp [hd3]; ring, mul_pow]
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.range ((P - Q).natDegree + 1)).image (Nat.cast : ℕ → ℚ)
  have hsub : ∀ q ∈ S, q ∈ (P - Q).roots := fun q hq ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hq
    exact (Polynomial.mem_roots hdiff).mpr (by simp [hval m])
  have hcard : S.card ≤ (P - Q).roots.card := by
    simpa only [Multiset.toFinset_card_of_nodup] using
      Finset.card_le_card (Finset.subset_iff.mpr fun q hq ↦ Multiset.mem_toFinset.mpr (hsub q hq))
      |>.trans (Multiset.toFinset_card_le _)
  have hS : S.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hdeg := Polynomial.card_roots' (P - Q)
  omega

private lemma aeval_euler_natCast_mul_of_odd {R : Type*} [CommRing R] [Algebra ℚ R] {d : ℕ}
    (hd : Odd d) (n : ℕ) (x : R) :
    Polynomial.aeval ((d : R) * x) (Polynomial.euler n) =
      (d : R) ^ n *
        ∑ a ∈ Finset.range d,
          (-1 : R) ^ a *
            Polynomial.aeval (x + algebraMap ℚ R ((a : ℚ) / d)) (Polynomial.euler n) := by
  have h := congr_arg (Polynomial.aeval x) (euler_comp_natCast_mul_of_odd hd n)
  simpa only [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, map_natCast, Polynomial.aeval_X,
    map_pow, map_sum, map_add, map_neg, map_one] using h

/-- **Odd-modulus multiplication (distribution) theorem** for real modified $q$-Genocchi
polynomials (`realModifiedQGenocchiPoly`) at index $n + 1$, for all $q > 0$ and odd
$d \in \mathbb{N}$. -/
theorem realModifiedQGenocchiPoly_distribution_odd {q : ℝ} (hq : 0 < q) {d : ℕ} (hd : Odd d)
    (α β n : ℕ) (x : ℝ) :
    realModifiedQGenocchiPoly q α β (n + 1) ((d : ℝ) * x) =
      ((QAnalogue.qInt (q ^ α) d) ^ n / QAnalogue.qInt (-(q ^ β)) d) *
        ∑ a ∈ Finset.range d, (-1 : ℝ) ^ a *
          realModifiedQGenocchiPoly (q ^ d) α β (n + 1) (x + (a : ℝ) / d) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have h1qβ : 1 + q ^ β ≠ 0 := by positivity
  have h1qβd : 1 + (q ^ β) ^ d ≠ 0 := by positivity
  rw [qInt_neg_of_odd h1qβ hd]
  by_cases hqα : q ^ α = 1
  · have hqdα : (q ^ d) ^ α = 1 := by rw [← pow_mul, mul_comm d α, pow_mul, hqα, one_pow]
    rw [realModifiedQGenocchiPoly_succ_of_pow_eq_one hqα β n ((d : ℝ) * x), hqα,
      QAnalogue.qInt_one_left]
    simp_rw [realModifiedQGenocchiPoly_succ_of_pow_eq_one hqdα β n]
    have heul := aeval_euler_natCast_mul_of_odd (R := ℝ) hd n x
    simp only [map_div₀, map_natCast] at heul
    have hqdb : (q ^ d) ^ β = (q ^ β) ^ d := by rw [← pow_mul, mul_comm d β, pow_mul]
    rw [heul, hqdb]
    have hsum : ∑ a ∈ Finset.range d, (-1 : ℝ) ^ a * ((1 + (q ^ β) ^ d) / 2 * (n + 1 : ℝ) *
          Polynomial.aeval (x + (a : ℝ) / (d : ℝ)) (Polynomial.euler n)) =
        ((1 + (q ^ β) ^ d) / 2 * (n + 1 : ℝ)) *
          ∑ a ∈ Finset.range d, (-1 : ℝ) ^ a *
            Polynomial.aeval (x + (a : ℝ) / (d : ℝ)) (Polynomial.euler n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hsum]
    field_simp [h1qβ, h1qβd]
  · have hqdα : (q ^ d) ^ α ≠ 1 := fun heq ↦ by
      rw [← pow_mul, mul_comm d α, pow_mul] at heq
      have hpos : (0 : ℝ) ≤ q ^ α := by positivity
      exact hqα ((pow_left_inj₀ hpos zero_le_one hd.pos.ne').mp (by simpa only [one_pow] using heq))
    have h1qα : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr (Ne.symm hqα)
    have h1qdα : 1 - (q ^ d) ^ α ≠ 0 := sub_ne_zero.mpr (Ne.symm hqdα)
    rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one hqα β n ((d : ℝ) * x)]
    simp_rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one hqdα β n]
    have hinner : ∀ a ∈ Finset.range d,
        (-1 : ℝ) ^ a * ((n + 1 : ℝ) * QAnalogue.qInt ((q ^ d) ^ β) 2 / (1 - (q ^ d) ^ α) ^ n *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * (-1 : ℝ) ^ l *
              (q ^ d) ^ (((α * l : ℕ) : ℝ) * (x + (a : ℝ) / d)) / (1 + (q ^ d) ^ (α * l))) =
          (n + 1 : ℝ) * QAnalogue.qInt ((q ^ d) ^ β) 2 / (1 - (q ^ d) ^ α) ^ n *
            ∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) * (-1 : ℝ) ^ l * q ^ (((α * l : ℕ) : ℝ) * ((d : ℝ) * x)) /
                (1 + (q ^ d) ^ (α * l)) * (-(q ^ (α * l))) ^ a := by
      intro a _
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hrpow : (q ^ d) ^ (((α * l : ℕ) : ℝ) * (x + (a : ℝ) / d)) =
          q ^ (((α * l : ℕ) : ℝ) * ((d : ℝ) * x)) * (q ^ (α * l)) ^ a := by
        rw [← Real.rpow_natCast q d, ← Real.rpow_mul hq.le,
          show (d : ℝ) * (((α * l : ℕ) : ℝ) * (x + (a : ℝ) / d)) =
            ((α * l : ℕ) : ℝ) * ((d : ℝ) * x) + ((α * l * a : ℕ) : ℝ) by
            push_cast; field_simp [hd0],
          Real.rpow_add hq, Real.rpow_natCast, pow_mul]
      rw [hrpow, neg_eq_neg_one_mul (q ^ (α * l)), mul_pow]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
    have hgeom : ∀ l ∈ Finset.range (n + 1),
        ∑ a ∈ Finset.range d,
          (n.choose l : ℝ) * (-1 : ℝ) ^ l * q ^ (((α * l : ℕ) : ℝ) * ((d : ℝ) * x)) /
              (1 + (q ^ d) ^ (α * l)) * (-(q ^ (α * l))) ^ a =
          (n.choose l : ℝ) * (-1 : ℝ) ^ l * q ^ (((α * l : ℕ) : ℝ) * ((d : ℝ) * x)) /
            (1 + q ^ (α * l)) := by
      intro l _
      rw [← Finset.mul_sum]
      have h1ql : 1 + q ^ (α * l) ≠ 0 := by positivity
      have h1qdl : 1 + (q ^ d) ^ (α * l) ≠ 0 := by positivity
      have hsum_neg : ∑ a ∈ Finset.range d, (-(q ^ (α * l))) ^ a =
          (1 + (q ^ d) ^ (α * l)) / (1 + q ^ (α * l)) := by
        have hqint : QAnalogue.qInt (-(q ^ (α * l))) d =
            ∑ a ∈ Finset.range d, (-(q ^ (α * l))) ^ a := QAnalogue.qInt_def _ d
        rw [← hqint, qInt_neg_of_odd h1ql hd, ← pow_mul, mul_comm (α * l) d, pow_mul]
      rw [hsum_neg]
      field_simp [h1ql, h1qdl]
    rw [Finset.sum_congr rfl hgeom]
    have hqint_α : QAnalogue.qInt (q ^ α) d = (1 - (q ^ d) ^ α) / (1 - q ^ α) := by
      refine (eq_div_iff h1qα).mpr ?_
      rw [mul_comm, QAnalogue.one_sub_mul_qInt, ← pow_mul, mul_comm α d, pow_mul]
    have hqint_β : QAnalogue.qInt ((q ^ d) ^ β) 2 = 1 + (q ^ β) ^ d := by
      rw [qInt_two_eq_one_add, ← pow_mul, mul_comm d β, pow_mul]
    rw [hqint_α, hqint_β, div_pow, qInt_two_eq_one_add, ← mul_assoc,
      show (((1 - (q ^ d) ^ α) ^ n / (1 - q ^ α) ^ n / ((1 + (q ^ β) ^ d) / (1 + q ^ β))) *
          ((n + 1 : ℝ) * (1 + (q ^ β) ^ d) / (1 - (q ^ d) ^ α) ^ n)) =
        ((n + 1 : ℝ) * (1 + q ^ β) / (1 - q ^ α) ^ n) by
        field_simp [h1qα, h1qdα, h1qβ, h1qβd]]

/-- All-$n$ version of `realModifiedQGenocchiPoly_distribution_odd` using `n - 1` as the exponent
of `[d]_{q^\alpha}`. -/
theorem realModifiedQGenocchiPoly_distribution_odd_all {q : ℝ} (hq : 0 < q) {d : ℕ} (hd : Odd d)
    (α β n : ℕ) (x : ℝ) :
    realModifiedQGenocchiPoly q α β n ((d : ℝ) * x) =
      ((QAnalogue.qInt (q ^ α) d) ^ (n - 1) / QAnalogue.qInt (-(q ^ β)) d) *
        ∑ a ∈ Finset.range d, (-1 : ℝ) ^ a *
          realModifiedQGenocchiPoly (q ^ d) α β n (x + (a : ℝ) / d) := by
  cases n with
  | zero => simp
  | succ m =>
    simpa only [Nat.add_sub_cancel] using realModifiedQGenocchiPoly_distribution_odd hq hd α β m x

/-- Positive $\mathbb{Q}_3$ witness for the odd-modulus distribution theorem at $d = 3$
(covering $p \mid d$): at $q = 4$, $\alpha = \beta = 1$, $n = 2$, $x = 0$, both sides equal
$-1 \neq 0$. -/
theorem padicModifiedQGenocchiPoly_distribution_three_padic_three :
    ∃ (hq : ‖(1 : ℚ_[3]) - 4‖ < Padic.expRadius 3)
      (hqd : ‖(1 : ℚ_[3]) - 4 ^ 3‖ < Padic.expRadius 3)
      (hdx : ‖((3 : ℕ) : ℚ_[3]) * 0‖ * ‖1 - (4 : ℚ_[3]) ^ 1‖ < Padic.expRadius 3)
      (hxa : ∀ a : ℕ, ‖(0 : ℚ_[3]) + (a : ℚ_[3]) / (3 : ℚ_[3])‖ *
        ‖1 - ((4 : ℚ_[3]) ^ 3) ^ 1‖ < Padic.expRadius 3),
      padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 ((3 : ℕ) * 0) hdx = -1 ∧
      padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 ((3 : ℕ) * 0) hdx ≠ 0 ∧
      ((QAnalogue.qInt ((4 : ℚ_[3]) ^ 1) 3) ^ 1 / QAnalogue.qInt (-((4 : ℚ_[3]) ^ 1)) 3) *
        ∑ a ∈ Finset.range 3, (-1 : ℚ_[3]) ^ a *
          padicModifiedQGenocchiPoly 3 (by decide) ((4 : ℚ_[3]) ^ 3) hqd 1 1 2
            ((0 : ℚ_[3]) + (a : ℚ_[3]) / (3 : ℚ_[3])) (hxa a) = -1 := by
  have hq := norm_one_sub_four_lt_expRadius_three
  have hx0 : ‖(0 : ℚ_[3])‖ * ‖1 - (4 : ℚ_[3]) ^ 1‖ < Padic.expRadius 3 := by
    simpa only [norm_zero, zero_mul] using Padic.expRadius_pos
  have hdx := norm_natCast_mul_one_sub_pow_lt_expRadius 1 3 hx0
  have hqd := Padic.norm_one_sub_pow_lt_expRadius hq 3
  have hxa := norm_add_div_one_sub_pow_pow_lt_expRadius hq (by decide : 0 < 3) 1 hx0
  have hdist := padicModifiedQGenocchiPoly_distribution_odd (p := 3) (by decide) (4 : ℚ_[3]) hq
    (d := 3) (by decide) 1 1 1 0 hx0 hdx hqd hxa
  obtain ⟨_, _, _, hg2, _⟩ := padicModifiedQGenocchi_three_four_one_one
  have hlhs :
      padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 ((3 : ℕ) * 0) hdx = -1 := by
    have h0 : padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 ((3 : ℕ) * 0) hdx =
        padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 0 hx0 := by
      simp only [mul_zero]
    rw [h0, padicModifiedQGenocchiPoly_zero_arg]
    exact hg2
  exact ⟨hq, hqd, hdx, hxa, hlhs, by rw [hlhs]; norm_num, hdist.symm.trans hlhs⟩

/-- Negative $\mathbb{Q}_3$ witness (sharpness of odd $d$): at $d = 2$, $q = 4$,
$\alpha = \beta = 1$, $n = 1$, $x = 0$, the distribution LHS equals $5 / 2$ while the RHS equals
$0 \neq 5 / 2$. -/
theorem not_padicModifiedQGenocchiPoly_distribution_even :
    ∃ (hq : ‖(1 : ℚ_[3]) - 4‖ < Padic.expRadius 3)
      (hqd : ‖(1 : ℚ_[3]) - 4 ^ 2‖ < Padic.expRadius 3)
      (hdx : ‖((2 : ℕ) : ℚ_[3]) * 0‖ * ‖1 - (4 : ℚ_[3]) ^ 1‖ < Padic.expRadius 3)
      (hxa : ∀ a : ℕ, ‖(0 : ℚ_[3]) + (a : ℚ_[3]) / (2 : ℚ_[3])‖ *
        ‖1 - ((4 : ℚ_[3]) ^ 2) ^ 1‖ < Padic.expRadius 3),
      padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 ((2 : ℕ) * 0) hdx = 5 / 2 ∧
      ((QAnalogue.qInt ((4 : ℚ_[3]) ^ 1) 2) ^ 0 / QAnalogue.qInt (-((4 : ℚ_[3]) ^ 1)) 2) *
        ∑ a ∈ Finset.range 2, (-1 : ℚ_[3]) ^ a *
          padicModifiedQGenocchiPoly 3 (by decide) ((4 : ℚ_[3]) ^ 2) hqd 1 1 1
            ((0 : ℚ_[3]) + (a : ℚ_[3]) / (2 : ℚ_[3])) (hxa a) = 0 ∧
      padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 ((2 : ℕ) * 0) hdx ≠
        ((QAnalogue.qInt ((4 : ℚ_[3]) ^ 1) 2) ^ 0 / QAnalogue.qInt (-((4 : ℚ_[3]) ^ 1)) 2) *
          ∑ a ∈ Finset.range 2, (-1 : ℚ_[3]) ^ a *
            padicModifiedQGenocchiPoly 3 (by decide) ((4 : ℚ_[3]) ^ 2) hqd 1 1 1
              ((0 : ℚ_[3]) + (a : ℚ_[3]) / (2 : ℚ_[3])) (hxa a) := by
  have hq := norm_one_sub_four_lt_expRadius_three
  have hqd := Padic.norm_one_sub_pow_lt_expRadius hq 2
  have hx0 : ‖(0 : ℚ_[3])‖ * ‖1 - (4 : ℚ_[3]) ^ 1‖ < Padic.expRadius 3 := by
    simpa only [norm_zero, zero_mul] using Padic.expRadius_pos
  have hdx := norm_natCast_mul_one_sub_pow_lt_expRadius 1 2 hx0
  have hxa := norm_add_div_one_sub_pow_pow_lt_expRadius hq (by decide : 0 < 2) 1 hx0
  obtain ⟨_, hg1, _, _, _⟩ := padicModifiedQGenocchi_three_four_one_one
  have hlhs :
      padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 ((2 : ℕ) * 0) hdx = 5 / 2 := by
    have h0 : padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 ((2 : ℕ) * 0) hdx =
        padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 0 hx0 := by
      simp only [mul_zero]
    rw [h0, padicModifiedQGenocchiPoly_zero_arg]
    exact hg1
  have hconst : ∀ y : ℚ_[3], ∀ hy : ‖y‖ * ‖1 - ((4 : ℚ_[3]) ^ 2) ^ 1‖ < Padic.expRadius 3,
      padicModifiedQGenocchiPoly 3 (by decide) ((4 : ℚ_[3]) ^ 2) hqd 1 1 1 y hy =
        (1 + (4 : ℚ_[3]) ^ 2) / 2 := fun y hy ↦ by
    have hdiv := padicModifiedQGenocchiPoly_succ_div_eq (p := 3) (by decide) hqd (α := 1)
      (by norm_num) 1 0 y hy
    simp only [Nat.cast_zero, zero_add, div_one, pow_zero, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, mul_one, zero_mul, Padic.qPow_zero_right,
      qInt_two_eq_one_add, pow_one] at hdiv
    rw [hdiv]; ring
  have hrhs :
      ((QAnalogue.qInt ((4 : ℚ_[3]) ^ 1) 2) ^ 0 / QAnalogue.qInt (-((4 : ℚ_[3]) ^ 1)) 2) *
        ∑ a ∈ Finset.range 2, (-1 : ℚ_[3]) ^ a *
          padicModifiedQGenocchiPoly 3 (by decide) ((4 : ℚ_[3]) ^ 2) hqd 1 1 1
            ((0 : ℚ_[3]) + (a : ℚ_[3]) / (2 : ℚ_[3])) (hxa a) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hconst, pow_zero, one_mul, pow_one, neg_one_mul, add_neg_cancel, mul_zero]
  exact ⟨hq, hqd, hdx, hxa, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end OddDistribution

/-! ### 5. Divergence of alternating $m$-series and eq. (105) missing-$t$ disproof -/

section DivergenceAndEq105Errata

private lemma tendsto_qInt_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    Tendsto (fun m : ℕ ↦ QAnalogue.qInt u m) atTop (𝓝 (1 - u)⁻¹) := by
  have h1u : 1 - u ≠ 0 := by
    intro h0; rw [(sub_eq_zero.mp h0).symm, norm_one] at hu; exact lt_irrefl 1 hu
  have hdiv : Tendsto (fun m : ℕ ↦ (1 - u ^ m) / (1 - u)) atTop (𝓝 ((1 - 0) / (1 - u))) :=
    (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu)).div_const _
  rw [sub_zero, one_div] at hdiv
  exact hdiv.congr fun m ↦ (div_eq_iff h1u).mpr (by rw [mul_comm, QAnalogue.one_sub_mul_qInt])

/-- **Universal divergence of the alternating $q$-integer series**: over any `[NormedField K]`
and for every `u : K` and `n : ℕ`, $\sum_{m=0}^\infty (-1)^m [m]_u^n$ diverges since
$[m + 1]_u - u [m]_u = 1$ prevents $[m]_u \to 0$. -/
theorem not_summable_alternating_qInt {K : Type*} [NormedField K] (u : K) (n : ℕ) :
    ¬ Summable (fun m : ℕ ↦ (-1 : K) ^ m * (QAnalogue.qInt u m) ^ n) := by
  intro hsum
  have hnorm0 : Tendsto (fun m : ℕ ↦ ‖QAnalogue.qInt u m‖ ^ n) atTop (𝓝 0) := by
    have ht := hsum.tendsto_atTop_zero.norm
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zero] at ht
    exact ht
  cases n with
  | zero =>
    have hlim1 : Tendsto (fun m : ℕ ↦ ‖QAnalogue.qInt u m‖ ^ 0) atTop (𝓝 1) := by
      simp
    exact one_ne_zero (tendsto_nhds_unique hlim1 hnorm0)
  | succ k =>
    have hq0 : Tendsto (fun m : ℕ ↦ QAnalogue.qInt u m) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendsto_nhds.mp hnorm0 (ε ^ (k + 1)) (pow_pos hε (k + 1)))
      refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
      have hlt : ‖QAnalogue.qInt u m‖ ^ (k + 1) < ε ^ (k + 1) := by
        simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact lt_of_pow_lt_pow_left₀ (k + 1) hε.le hlt
    have hdiff : Tendsto (fun m : ℕ ↦ QAnalogue.qInt u (m + 1) - u * QAnalogue.qInt u m)
        atTop (𝓝 (0 - u * 0)) :=
      (hq0.comp (tendsto_add_atTop_nat 1)).sub (hq0.const_mul u)
    have hconst : (fun m : ℕ ↦ QAnalogue.qInt u (m + 1) - u * QAnalogue.qInt u m) =
        fun _ ↦ (1 : K) := funext fun m ↦ by rw [QAnalogue.qInt_succ']; ring
    rw [hconst, mul_zero, sub_zero] at hdiff
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdiff)

/-- Complex divergence of the alternating $q$-integer series in the paper's definition of
$g_{n+1,q}^{(\alpha,\beta)} / (n + 1)$: for every $q \in \mathbb{C}$ with $\lVert q \rVert < 1$
(in particular $0 < \lVert q \rVert < 1$) and $\alpha \ge 1$,
$\sum_{m=0}^\infty (-1)^m [m]_{q^\alpha}^n$ does not converge since
$\lVert [m]_{q^\alpha} \rVert \to \lVert (1 - q^\alpha)^{-1} \rVert \neq 0$. -/
theorem not_summable_alternating_qInt_complex {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ} (hα : 1 ≤ α)
    (n : ℕ) : ¬ Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * (QAnalogue.qInt (q ^ α) m) ^ n) := by
  intro hsum
  have hnorm0 :
      Tendsto (fun m : ℕ ↦ ‖(-1 : ℂ) ^ m * (QAnalogue.qInt (q ^ α) m) ^ n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  have hqα_lt : ‖q ^ α‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have h1qα : 1 - q ^ α ≠ 0 := by
    intro h0; rw [(sub_eq_zero.mp h0).symm, norm_one] at hqα_lt; exact lt_irrefl 1 hqα_lt
  have hqint_lim := tendsto_qInt_of_norm_lt_one hqα_lt
  have hlim :
      Tendsto (fun m : ℕ ↦ ‖(-1 : ℂ) ^ m * (QAnalogue.qInt (q ^ α) m) ^ n‖) atTop
        (𝓝 (‖(1 - q ^ α)⁻¹‖ ^ n)) := by
    have hp : Tendsto (fun m : ℕ ↦ ‖QAnalogue.qInt (q ^ α) m‖ ^ n) atTop
        (𝓝 (‖(1 - q ^ α)⁻¹‖ ^ n)) := (hqint_lim.norm).pow n
    refine hp.congr fun m ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have heq0 : ‖(1 - q ^ α)⁻¹‖ ^ n = 0 := tendsto_nhds_unique hlim hnorm0
  have hpos : 0 < ‖(1 - q ^ α)⁻¹‖ ^ n := pow_pos (norm_pos_iff.mpr (inv_ne_zero h1qα)) n
  exact hpos.ne' heq0

/-- Complex divergence of the exponential alternating series: for every $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$, $\alpha \ge 1$, and $t \in \mathbb{C}$,
$\sum_{m=0}^\infty (-1)^m \exp(t [m]_{q^\alpha})$ diverges. -/
theorem not_summable_alternating_exp_qInt_complex {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ} (hα : 1 ≤ α)
    (t : ℂ) :
    ¬ Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * Complex.exp (t * QAnalogue.qInt (q ^ α) m)) := by
  intro hsum
  have hnorm0 :
      Tendsto (fun m : ℕ ↦ ‖(-1 : ℂ) ^ m * Complex.exp (t * QAnalogue.qInt (q ^ α) m)‖)
        atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  have hqα_lt : ‖q ^ α‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqint_lim := tendsto_qInt_of_norm_lt_one hqα_lt
  have hlim :
      Tendsto (fun m : ℕ ↦ ‖(-1 : ℂ) ^ m * Complex.exp (t * QAnalogue.qInt (q ^ α) m)‖)
        atTop (𝓝 ‖Complex.exp (t * (1 - q ^ α)⁻¹)‖) := by
    have hexp := (Complex.continuous_exp.continuousAt.tendsto.comp (hqint_lim.const_mul t)).norm
    refine hexp.congr fun m ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; rfl
  exact (norm_pos_iff.mpr (Complex.exp_ne_zero _)).ne' (tendsto_nhds_unique hlim hnorm0)

/-- $p$-adic divergence of the alternating $q$-integer series in the paper's definition of
$g_{n+1,q}^{(\alpha,\beta)} / (n + 1)$: for any prime $p$, ultrametric extension
$K / \mathbb{Q}_p$, and $\lVert q - 1 \rVert < 1$, $\lVert [p k + 1]_{q^\alpha} \rVert = 1$ for
every $k \in \mathbb{N}$, so the terms do not tend to $0$. -/
theorem not_summable_alternating_qInt_padic {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {q : K} (hq : ‖q - 1‖ < 1)
    (α n : ℕ) : ¬ Summable (fun m : ℕ ↦ (-1 : K) ^ m * (QAnalogue.qInt (q ^ α) m) ^ n) := by
  intro hsum
  have hnorm0 :
      Tendsto (fun m : ℕ ↦ ‖(-1 : K) ^ m * (QAnalogue.qInt (q ^ α) m) ^ n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  have hsubseq : Tendsto (fun k : ℕ ↦ p * k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right_of_le (Nat.le_mul_of_pos_left k hp.out.pos))
      tendsto_id
  have hlim0 :
      Tendsto (fun k : ℕ ↦ ‖(-1 : K) ^ (p * k + 1) * (QAnalogue.qInt (q ^ α) (p * k + 1)) ^ n‖)
        atTop (𝓝 0) :=
    hnorm0.comp hsubseq
  have hterm_one : ∀ k : ℕ,
      ‖(-1 : K) ^ (p * k + 1) * (QAnalogue.qInt (q ^ α) (p * k + 1)) ^ n‖ = 1 := fun k ↦ by
    have hm_norm : ‖((p * k + 1 : ℕ) : K)‖ = 1 := by
      have hp_lt : ‖(p : K)‖ < 1 := by
        rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap', Padic.norm_p]
        exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
      have hpk_lt : ‖(p : K) * (k : K)‖ < ‖(1 : K)‖ := by
        rw [norm_mul, norm_one]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one K k)).trans_lt hp_lt
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_comm,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hpk_lt.ne', max_eq_left hpk_lt.le,
        norm_one]
    have hdiff_lt : ‖QAnalogue.qInt (q ^ α) (p * k + 1) - ((p * k + 1 : ℕ) : K)‖ < 1 := by
      rw [QAnalogue.qInt_def,
        show ((p * k + 1 : ℕ) : K) = ∑ _ ∈ Finset.range (p * k + 1), (1 : K) by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one],
        ← Finset.sum_sub_distrib]
      refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (q - 1))
        fun i _ ↦ ?_).trans_lt hq
      rw [← pow_mul]
      simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_le hq ((α * i : ℕ) : ℤ)
    have hqint_norm : ‖QAnalogue.qInt (q ^ α) (p * k + 1)‖ = 1 := by
      have hlt : ‖QAnalogue.qInt (q ^ α) (p * k + 1) - ((p * k + 1 : ℕ) : K)‖ <
          ‖((p * k + 1 : ℕ) : K)‖ := hdiff_lt.trans_eq hm_norm.symm
      rw [show QAnalogue.qInt (q ^ α) (p * k + 1) =
          ((p * k + 1 : ℕ) : K) + (QAnalogue.qInt (q ^ α) (p * k + 1) - ((p * k + 1 : ℕ) : K))
          by abel,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hm_norm]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hqint_norm, one_pow]
  have hlim1 :
      Tendsto (fun k : ℕ ↦ ‖(-1 : K) ^ (p * k + 1) * (QAnalogue.qInt (q ^ α) (p * k + 1)) ^ n‖)
        atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k ↦ (hterm_one k).symm
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

/-- **Missing-$t$ counterexample for the unweighted exponential integral**: at $p = 3$, $q = 4$,
$\alpha = \beta = 1$, $t = 0$, the unweighted integral without the leading factor $t$ equals $5 / 2$
while the exponential generating series evaluates to $0 \neq 5 / 2$. -/
theorem not_eq105_without_t :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      let hq1 : ‖(4 : ℚ_[3]) ^ 1 - 1‖ < 1 := norm_pow_sub_one_lt_one hq 1
      let lhs : ℚ_[3] :=
        PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 1) hq1
          ⟨fun x ↦ padicWeightNegPow 3 (4 : ℚ_[3]) hq 1 x *
              Padic.exp (0 * PadicInt.padicQBracket 3 (4 : ℚ_[3]) hq1 x),
            (padicWeightNegPow 3 (4 : ℚ_[3]) hq 1).continuous.mul
              (continuous_padicExp_mul zero_le_one (PadicInt.padicQBracket 3 (4 : ℚ_[3]) hq1)
                (norm_padicQBracket_le_one hq1)
                (by simpa only [norm_zero, zero_mul] using Padic.expRadius_pos))⟩
      let rhs : ℚ_[3] :=
        ∑' n : ℕ, padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq 1 1 n *
          (0 : ℚ_[3]) ^ n / (n.factorial : ℚ_[3])
      lhs = 5 / 2 ∧ rhs = 0 ∧ lhs ≠ rhs := by
  obtain ⟨hq, _, _, _, _⟩ := padicModifiedQGenocchi_three_four_one_one
  have hq1 : ‖(4 : ℚ_[3]) ^ 1 - 1‖ < 1 := norm_pow_sub_one_lt_one hq 1
  have hlhs :
      PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 1) hq1
          ⟨fun x ↦ padicWeightNegPow 3 (4 : ℚ_[3]) hq 1 x *
              Padic.exp (0 * PadicInt.padicQBracket 3 (4 : ℚ_[3]) hq1 x),
            (padicWeightNegPow 3 (4 : ℚ_[3]) hq 1).continuous.mul
              (continuous_padicExp_mul zero_le_one (PadicInt.padicQBracket 3 (4 : ℚ_[3]) hq1)
                (norm_padicQBracket_le_one hq1)
                (by simpa only [norm_zero, zero_mul] using Padic.expRadius_pos))⟩ =
        5 / 2 := by
    have hcongr :
        (⟨fun x ↦ padicWeightNegPow 3 (4 : ℚ_[3]) hq 1 x *
            Padic.exp (0 * PadicInt.padicQBracket 3 (4 : ℚ_[3]) hq1 x),
          (padicWeightNegPow 3 (4 : ℚ_[3]) hq 1).continuous.mul
            (continuous_padicExp_mul zero_le_one (PadicInt.padicQBracket 3 (4 : ℚ_[3]) hq1)
              (norm_padicQBracket_le_one hq1)
              (by simpa only [norm_zero, zero_mul] using Padic.expRadius_pos))⟩ :
          C(ℤ_[3], ℚ_[3])) =
        ⟨fun x ↦ padicWeightNegPow 3 (4 : ℚ_[3]) hq 1 x *
            (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])) x,
          (padicWeightNegPow 3 (4 : ℚ_[3]) hq 1).continuous.mul
            (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])).continuous⟩ :=
      ContinuousMap.ext fun x ↦ by simp [Padic.exp_zero]
    rw [hcongr, fermionicQIntegral_weight_mul_eq (p := 3) (by decide) hq 1 hq1
      (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])), PadicInt.fermionicIntegral_const]
    norm_num
  have hrhs :
      (∑' n : ℕ, padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq 1 1 n *
          (0 : ℚ_[3]) ^ n / (n.factorial : ℚ_[3])) = 0 := by
    have hzero : ∀ n : ℕ, padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq 1 1 n *
        (0 : ℚ_[3]) ^ n / (n.factorial : ℚ_[3]) = 0 := fun n ↦ by
      cases n with
      | zero => simp
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    simp [hzero]
  exact ⟨hq, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end DivergenceAndEq105Errata

end Papers.arxiv_1112_5902
