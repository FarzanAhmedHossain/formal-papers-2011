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

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_1112_5902.Basic

/-!
# Modified $q$-Genocchi Numbers and Polynomials with Weight $(\alpha, \beta)$: Generating Series

This module continues the formalization of Section 2 of Serkan Araci, Mehmet Açikgöz, Feng Qi,
and Hassan Jolany, *"A note on the modified $q$-Genocchi numbers and polynomials with weight
$(\alpha, \beta)$ and their interpolation function at negative integers"* (`arXiv:1112.5902`),
developing the formal exponential generating power series and convergent $p$-adic exponential
generating series for modified $q$-Genocchi numbers and polynomials.

## Main declarations

- `Papers.arxiv_1112_5902.modifiedQGenocchiSeries`,
  `Papers.arxiv_1112_5902.modifiedQGenocchiSeries_eq_of_pow_ne_one`,
  `Papers.arxiv_1112_5902.exp_add_one_mul_modifiedQGenocchiSeries_of_pow_eq_one`: formal
  exponential generating power series in `PowerSeries K` and its closed-form factorization /
  functional equation.
- `Papers.arxiv_1112_5902.continuous_padicExp_mul`,
  `Papers.arxiv_1112_5902.hasSum_padicModifiedQGenocchi_div_factorial`,
  `Papers.arxiv_1112_5902.tsum_padicModifiedQGenocchi_div_factorial`,
  `Papers.arxiv_1112_5902.isBoundedPadic_modifiedQGenocchiSeries`,
  `Papers.arxiv_1112_5902.ultrametricEval_modifiedQGenocchiSeries`: convergent $p$-adic
  exponential generating series for $g_{n,q}^{(\alpha,\beta)}$ and ultrametric disc boundedness.
- `Papers.arxiv_1112_5902.norm_qBracket_add_padicInt_le`,
  `Papers.arxiv_1112_5902.hasSum_padicModifiedQGenocchiPoly_div_factorial`,
  `Papers.arxiv_1112_5902.hasSum_padicModifiedQGenocchiPoly_div_factorial_of_norm_le_one`:
  convergent $p$-adic exponential generating series for $g_{n,q}^{(\alpha,\beta)}(x)$.

## Source correspondence

- Section 2, Corollary 1 & eqs. (105), (108): `modifiedQGenocchiSeries`,
  `modifiedQGenocchiSeries_eq_of_pow_ne_one`,
  `exp_add_one_mul_modifiedQGenocchiSeries_of_pow_eq_one`,
  `hasSum_padicModifiedQGenocchi_div_factorial`, `tsum_padicModifiedQGenocchi_div_factorial`,
  `ultrametricEval_modifiedQGenocchiSeries`, `hasSum_padicModifiedQGenocchiPoly_div_factorial`.

## Formalization Notes

- **Missing leading factor $t$ in eq. (105) and divergent alternating $m$-series**: the integral
  side of eq. (105) omits the leading factor $t$ (repaired in
  `hasSum_padicModifiedQGenocchi_div_factorial` and `tsum_padicModifiedQGenocchi_div_factorial`),
  and the alternating infinite sums $\sum_{m=0}^\infty (-1)^m \exp(t [m]_{q^\alpha})$ diverge
  (replaced by `modifiedQGenocchiSeries_eq_of_pow_ne_one` and the convergent Witt integrals).
-/

@[expose] public section

open Filter Topology Finset
open scoped Nat PowerSeries

namespace Papers.arxiv_1112_5902

private lemma natCast_succ_ne_zero_of_padic {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (m : ℕ) : (m + 1 : K) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact_mod_cast Nat.succ_ne_zero m

private lemma qInt_two_eq_one_add {A : Type*} [Ring A] (u : A) :
    QAnalogue.qInt u 2 = 1 + u := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]

/-! ### Exponential generating series and convergent $p$-adic expansions -/

section ExponentialGeneratingFunctions

/-- Formal exponential generating power series
$\sum_{n=0}^\infty g_{n,q}^{(\alpha,\beta)} \frac{X^n}{n!}$ in `PowerSeries K`. -/
noncomputable def modifiedQGenocchiSeries {K : Type*} [Field K] [Algebra ℚ K] (q : K)
    (α β : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ modifiedQGenocchi q α β n / (n.factorial : K)

/-- Definitional unfolding of `modifiedQGenocchiSeries`. -/
theorem modifiedQGenocchiSeries_def {K : Type*} [Field K] [Algebra ℚ K] (q : K) (α β : ℕ) :
    modifiedQGenocchiSeries q α β =
      PowerSeries.mk fun n ↦ modifiedQGenocchi q α β n / (n.factorial : K) := rfl

/-- The $n$-th coefficient of `modifiedQGenocchiSeries q α β` is $g_{n,q}^{(\alpha,\beta)} / n!$.
-/
@[simp, grind =]
theorem coeff_modifiedQGenocchiSeries {K : Type*} [Field K] [Algebra ℚ K] (q : K) (α β n : ℕ) :
    PowerSeries.coeff n (modifiedQGenocchiSeries q α β) =
      modifiedQGenocchi q α β n / (n.factorial : K) :=
  PowerSeries.coeff_mk n _

/-- Constant term of `modifiedQGenocchiSeries` is zero. -/
@[simp, grind =]
theorem constantCoeff_modifiedQGenocchiSeries {K : Type*} [Field K] [Algebra ℚ K] (q : K)
    (α β : ℕ) : PowerSeries.constantCoeff (modifiedQGenocchiSeries q α β) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_modifiedQGenocchiSeries,
    modifiedQGenocchi_zero, zero_div]

/-- Formal `PowerSeries` factorization of `modifiedQGenocchiSeries` when $q^\alpha \neq 1$ and
$1 + q^{\alpha l} \neq 0$ for all $l \in \mathbb{N}$, replacing the divergent alternating $m$-sum
by the finite binomial expansion over $l$. -/
theorem modifiedQGenocchiSeries_eq_of_pow_ne_one {K : Type*} [Field K] [Algebra ℚ K] {q : K}
    {α : ℕ} (hqα : q ^ α ≠ 1) (hden : ∀ l : ℕ, 1 + q ^ (α * l) ≠ 0) (β : ℕ) :
    modifiedQGenocchiSeries q α β =
      (QAnalogue.qInt (q ^ β) 2 • (PowerSeries.X : PowerSeries K)) *
        PowerSeries.rescale (1 - q ^ α)⁻¹
          (PowerSeries.mk (fun l : ℕ ↦ (-1 : K) ^ l / ((1 + q ^ (α * l)) * (l.factorial : K))) *
            PowerSeries.exp K) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    rw [coeff_modifiedQGenocchiSeries, modifiedQGenocchi_succ_of_pow_ne_one hqα β m,
      smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_eq_mul]
    dsimp only
    have hm1 : (m + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm_fac : (m.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hq1 : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr (Ne.symm hqα)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
      show ((m + 1 : K) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
          ∑ l ∈ Finset.range (m + 1), (m.choose l : K) * (-1) ^ l / (1 + q ^ (α * l))) /
          ((m + 1 : K) * (m.factorial : K)) =
        QAnalogue.qInt (q ^ β) 2 * (((1 - q ^ α)⁻¹) ^ m *
          ∑ l ∈ Finset.range (m + 1),
            (m.choose l : K) / (m.factorial : K) * ((-1 : K) ^ l / (1 + q ^ (α * l)))) by
        rw [inv_pow, Finset.mul_sum, Finset.sum_div]
        conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hdl : 1 + q ^ (α * l) ≠ 0 := hden l
        field_simp [hm1, hq1, hdl]]
    congr 2
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hl_fac : (l.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    have hml_fac : ((m - l).factorial : K) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (m - l)
    have hch : (m.choose l : K) * (l.factorial : K) * ((m - l).factorial : K) =
        (m.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlm
    have hchoose : (m.choose l : K) / (m.factorial : K) =
        1 / ((l.factorial : K) * ((m - l).factorial : K)) := by
      rw [div_eq_div_iff hm_fac (mul_ne_zero hl_fac hml_fac), one_mul, ← mul_assoc]
      exact hch
    have hdl : 1 + q ^ (α * l) ≠ 0 := hden l
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
    rw [hchoose]
    field_simp [hl_fac, hml_fac, hdl]

/-- Formal `PowerSeries` functional equation when $q^\alpha = 1$:
$(\exp(X) + 1) G_{q}^{(\alpha,\beta)}(X) = [2]_{q^\beta} X$. -/
theorem exp_add_one_mul_modifiedQGenocchiSeries_of_pow_eq_one {K : Type*} [Field K] [Algebra ℚ K]
    {q : K} {α : ℕ} (hqα : q ^ α = 1) (β : ℕ) :
    (PowerSeries.exp K + 1) * modifiedQGenocchiSeries q α β =
      QAnalogue.qInt (q ^ β) 2 • (PowerSeries.X : PowerSeries K) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    rw [add_mul, map_add, mul_comm (PowerSeries.exp K), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    rw [Finset.sum_range_succ', coeff_modifiedQGenocchiSeries, modifiedQGenocchi_zero, zero_div,
      zero_mul, add_zero, one_mul, coeff_modifiedQGenocchiSeries,
      modifiedQGenocchi_succ_of_pow_eq_one hqα β m, PowerSeries.coeff_smul, PowerSeries.coeff_X,
      smul_eq_mul]
    have hm1 : (m + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm_fac : (m.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hsum :
        (∑ j ∈ Finset.range (m + 1),
            PowerSeries.coeff (j + 1) (modifiedQGenocchiSeries q α β) *
              PowerSeries.coeff (m + 1 - (j + 1)) (PowerSeries.exp K)) +
          ((1 + q ^ β) / 2) * (m + 1 : K) * algebraMap ℚ K ((Polynomial.euler m).eval 0) /
            ((m + 1).factorial : K) =
          (((1 + q ^ β) / 2) / (m.factorial : K)) *
            ((∑ j ∈ Finset.range (m + 1),
                (m.choose j : K) * algebraMap ℚ K ((Polynomial.euler j).eval 0)) +
              algebraMap ℚ K ((Polynomial.euler m).eval 0)) := by
      conv_rhs => rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj1 : (j + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        have hj_fac : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        have hmj_fac : ((m - j).factorial : K) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (m - j)
        have hch : (m.choose j : K) * (j.factorial : K) * ((m - j).factorial : K) =
            (m.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
        rw [Nat.add_sub_add_right, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast,
          coeff_modifiedQGenocchiSeries, modifiedQGenocchi_succ_of_pow_eq_one hqα β j,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        field_simp [hj1, hj_fac, hmj_fac, hm_fac]
        linear_combination -(1 + q ^ β) * algebraMap ℚ K ((Polynomial.euler j).eval 0) * hch
      · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; field_simp [hm1, hm_fac]
    have heulerQ : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℚ) * (Polynomial.euler j).eval 0) +
        (Polynomial.euler m).eval 0 = if m = 0 then (2 : ℚ) else 0 := by
      have happ := Polynomial.aeval_euler_add (R := ℚ) m 0 1
      have hdiff := Polynomial.aeval_euler_add_one_add (R := ℚ) m 0
      rw [zero_add] at happ hdiff
      simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
        one_pow, mul_one] at happ hdiff
      rw [← happ, hdiff]
      cases m with | zero => simp | succ r => simp [zero_pow (Nat.succ_ne_zero r)]
    have heuler :
        (∑ j ∈ Finset.range (m + 1),
            (m.choose j : K) * algebraMap ℚ K ((Polynomial.euler j).eval 0)) +
          algebraMap ℚ K ((Polynomial.euler m).eval 0) = if m = 0 then (2 : K) else 0 := by
      have hm := congrArg (algebraMap ℚ K) heulerQ
      simpa only [map_add, map_sum, map_mul, map_natCast, apply_ite (algebraMap ℚ K),
        map_ofNat, map_zero] using hm
    rw [hsum, heuler]
    cases m with | zero => simp [qInt_two_eq_one_add] | succ r => simp

private lemma norm_pow_div_factorial_le_expRadius {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (z : K) (k : ℕ) :
    ‖(k.factorial : K)⁻¹ * z ^ k‖ ≤ (‖z‖ / Padic.expRadius p) ^ k := by
  have hr : Padic.expRadius p ≠ 0 := (Padic.expRadius_pos (p := p)).ne'
  rw [norm_mul, norm_pow, div_pow,
    show ‖(k.factorial : K)⁻¹‖ * ‖z‖ ^ k =
        (‖z‖ ^ k / Padic.expRadius p ^ k) * (‖(k.factorial : K)⁻¹‖ * Padic.expRadius p ^ k) by
      field_simp [hr]]
  exact mul_le_of_le_one_right
    (div_nonneg (pow_nonneg (norm_nonneg z) k) (pow_nonneg Padic.expRadius_pos.le k))
    (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) k)

/-- Continuity of `x ↦ Padic.exp (t * g x)` on `ℤ_[p]` whenever `g : C(ℤ_[p], K)` is uniformly
bounded by `M` with `‖t‖ * M < Padic.expRadius p`. -/
theorem continuous_padicExp_mul {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {t : K} {M : ℝ}
    (hM : 0 ≤ M) (g : C(ℤ_[p], K)) (hg : ∀ x : ℤ_[p], ‖g x‖ ≤ M)
    (htM : ‖t‖ * M < Padic.expRadius p) :
    Continuous fun x : ℤ_[p] ↦ Padic.exp (t * g x) := by
  have hu : Summable fun k : ℕ ↦ (‖t‖ * M / Padic.expRadius p) ^ k :=
    summable_geometric_of_lt_one (div_nonneg (mul_nonneg (norm_nonneg t) hM)
      Padic.expRadius_pos.le) ((div_lt_one Padic.expRadius_pos).mpr htM)
  have hc : Continuous fun x : ℤ_[p] ↦ ∑' k : ℕ, ((k.factorial : K)⁻¹ * (t * g x) ^ k) := by
    refine continuous_tsum
      (fun k ↦ continuous_const.mul ((continuous_const.mul g.continuous).pow k)) hu fun k x ↦ ?_
    refine (norm_pow_div_factorial_le_expRadius (p := p) (t * g x) k).trans ?_
    refine pow_le_pow_left₀ (div_nonneg (norm_nonneg _) Padic.expRadius_pos.le) ?_ k
    refine div_le_div_of_nonneg_right ?_ Padic.expRadius_pos.le
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg x) (norm_nonneg t)
  exact hc.congr fun x ↦ (Padic.hasSum_exp (by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hg x) (norm_nonneg t)).trans_lt htM)).tsum_eq

private lemma hasSum_weighted_padicExp_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) (β : ℕ) (hqβ : ‖q ^ β - 1‖ < 1) {t : K} {M : ℝ} (hM : 0 ≤ M)
    (g : C(ℤ_[p], K)) (hg : ∀ x : ℤ_[p], ‖g x‖ ≤ M) (htM : ‖t‖ * M < Padic.expRadius p) :
    HasSum
      (fun m : ℕ ↦ PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x * g x ^ m,
          (padicWeightNegPow p q hq β).continuous.mul (g.continuous.pow m)⟩ *
        t ^ m / (m.factorial : K))
      (PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x * Padic.exp (t * g x),
          (padicWeightNegPow p q hq β).continuous.mul (continuous_padicExp_mul hM g hg htM)⟩) := by
  let fn : ℕ → C(ℤ_[p], K) := fun m ↦ (t ^ m / (m.factorial : K)) •
    ⟨fun x ↦ padicWeightNegPow p q hq β x * g x ^ m,
      (padicWeightNegPow p q hq β).continuous.mul (g.continuous.pow m)⟩
  have hsum : Summable fn := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (‖t‖ * M / Padic.expRadius p) ^ m)
      (summable_geometric_of_lt_one (div_nonneg (mul_nonneg (norm_nonneg t) hM)
        Padic.expRadius_pos.le) ((div_lt_one Padic.expRadius_pos).mpr htM)) fun m ↦ ?_
    rw [norm_smul]
    have hnorm : ‖(⟨fun x ↦ padicWeightNegPow p q hq β x * g x ^ m,
        (padicWeightNegPow p q hq β).continuous.mul (g.continuous.pow m)⟩ : C(ℤ_[p], K))‖ ≤
        M ^ m := (ContinuousMap.norm_le _ (pow_nonneg hM m)).mpr fun x ↦ by
      rw [ContinuousMap.coe_mk, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m)
        (norm_padicWeightNegPow_le_one q hq β x)).trans (pow_le_pow_left₀ (norm_nonneg _) (hg x) m)
    have ht_fac : ‖t ^ m / (m.factorial : K)‖ ≤ (‖t‖ / Padic.expRadius p) ^ m := by
      simpa only [div_eq_inv_mul, mul_comm (t ^ m)] using
        norm_pow_div_factorial_le_expRadius (p := p) t m
    exact (mul_le_mul ht_fac hnorm (norm_nonneg _)
      (pow_nonneg (div_nonneg (norm_nonneg t) Padic.expRadius_pos.le) m)).trans_eq
      (by rw [← mul_pow]; congr 1; ring)
  let F : C(ℤ_[p], K) := ⟨fun x ↦ padicWeightNegPow p q hq β x * Padic.exp (t * g x),
    (padicWeightNegPow p q hq β).continuous.mul (continuous_padicExp_mul hM g hg htM)⟩
  have hF : ∑' m : ℕ, fn m = F := by
    ext x
    have hxt : ‖t * g x‖ < Padic.expRadius p := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hg x) (norm_nonneg t)).trans_lt htM
    have hev := (Padic.hasSum_exp hxt).mul_left (padicWeightNegPow p q hq β x)
    have hev_fn : HasSum
        (fun m : ℕ ↦ padicWeightNegPow p q hq β x * ((m.factorial : K)⁻¹ * (t * g x) ^ m))
        ((∑' m : ℕ, fn m) x) :=
      ((ContinuousMap.evalCLM K x).hasSum hsum.hasSum).congr_fun fun m ↦ by
        simp only [fn, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
          ContinuousMap.coe_mk, smul_eq_mul, div_eq_mul_inv]; rw [mul_pow]; ring
    rw [← ContinuousMap.evalCLM_apply (R := K)]
    exact hev_fn.unique hev
  exact ((PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ).hasSum (hF ▸ hsum.hasSum)).congr_fun
    fun m ↦ by dsimp only [fn]; rw [map_smul, smul_eq_mul]; ring

/-- **Convergent $p$-adic exponential generating series of modified $q$-Genocchi numbers**:
for odd $p \neq 2$, $\lVert q - 1 \rVert < 1$, and $\lVert t \rVert < r_p$,
$\sum_{n=0}^\infty g_{n,q}^{(\alpha,\beta)} \frac{t^n}{n!} =
t \int_{\mathbb{Z}_p} q^{-\beta x} \exp(t [x]_{q^\alpha})\,\mathrm{d}\mu_{-q^\beta}(x)$. -/
theorem hasSum_padicModifiedQGenocchi_div_factorial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℕ) {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (hqα : ‖q ^ α - 1‖ < 1 := norm_pow_sub_one_lt_one hq α)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β) :
    HasSum (fun n : ℕ ↦ padicModifiedQGenocchi p hp2 q hq α β n * t ^ n / (n.factorial : K))
      (t * PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x *
            Padic.exp (t * PadicInt.padicQBracket p (q ^ α) hqα x),
          (padicWeightNegPow p q hq β).continuous.mul
            (continuous_padicExp_mul zero_le_one (PadicInt.padicQBracket p (q ^ α) hqα)
              (norm_padicQBracket_le_one hqα) (by simpa only [mul_one] using ht))⟩) := by
  have hmain := hasSum_weighted_padicExp_mul hp2 hq β hqβ zero_le_one
    (PadicInt.padicQBracket p (q ^ α) hqα) (norm_padicQBracket_le_one hqα)
    (by simpa only [mul_one] using ht)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, padicModifiedQGenocchi_zero, zero_mul, zero_div, sub_zero]
  refine (hmain.mul_left t).congr_fun fun m ↦ ?_
  have hm1 : (m + 1 : K) ≠ 0 := natCast_succ_ne_zero_of_padic (p := p) (K := K) m
  rw [← div_mul_cancel₀ (padicModifiedQGenocchi p hp2 q hq α β (m + 1)) hm1,
    padicModifiedQGenocchi_div_succ_eq_integral hp2 q hq α β m hqα hqβ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add_one, pow_succ']
  field_simp [hm1]

/-- `tsum` form of `hasSum_padicModifiedQGenocchi_div_factorial`. -/
theorem tsum_padicModifiedQGenocchi_div_factorial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℕ) {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (hqα : ‖q ^ α - 1‖ < 1 := norm_pow_sub_one_lt_one hq α)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β) :
    (∑' n : ℕ, padicModifiedQGenocchi p hp2 q hq α β n * t ^ n / (n.factorial : K)) =
      t * PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x *
            Padic.exp (t * PadicInt.padicQBracket p (q ^ α) hqα x),
          (padicWeightNegPow p q hq β).continuous.mul
            (continuous_padicExp_mul zero_le_one (PadicInt.padicQBracket p (q ^ α) hqα)
              (norm_padicQBracket_le_one hqα) (by simpa only [mul_one] using ht))⟩ :=
  (hasSum_padicModifiedQGenocchi_div_factorial hp2 q hq α β ht hqα hqβ).tsum_eq

/-- Boundedness of `modifiedQGenocchiSeries q α β` on the $p$-adic exponential disc
`Padic.expRadius p` when `‖q - 1‖ < 1`. -/
theorem isBoundedPadic_modifiedQGenocchiSeries {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Algebra ℚ K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℕ) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p) (modifiedQGenocchiSeries q α β) := by
  refine ⟨1, zero_le_one, fun n ↦ ?_⟩
  rw [coeff_modifiedQGenocchiSeries, ← padicModifiedQGenocchi_eq_modifiedQGenocchi hp2 q hq α β n]
  cases n with
  | zero => simp
  | succ m =>
    have hm1 : (m + 1 : K) ≠ 0 := natCast_succ_ne_zero_of_padic (p := p) (K := K) m
    have hdiv := padicModifiedQGenocchi_div_succ_eq_integral hp2 q hq α β m
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
      show padicModifiedQGenocchi p hp2 q hq α β (m + 1) / ((m + 1 : K) * (m.factorial : K)) =
        (padicModifiedQGenocchi p hp2 q hq α β (m + 1) / (m + 1 : K)) * (m.factorial : K)⁻¹ by
        field_simp [hm1],
      hdiv, norm_mul, pow_succ']
    have hint_le : ‖PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq β)
        ⟨fun x ↦ padicWeightNegPow p q hq β x *
            (PadicInt.padicQBracket p (q ^ α) (norm_pow_sub_one_lt_one hq α) x) ^ m,
          (padicWeightNegPow p q hq β).continuous.mul ((PadicInt.padicQBracket p (q ^ α)
            (norm_pow_sub_one_lt_one hq α)).continuous.pow m)⟩‖ ≤ 1 := by
      refine (PadicInt.norm_fermionicQIntegral_le hp2 _ _).trans
        ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_)
      rw [ContinuousMap.coe_mk, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m)
        (norm_padicWeightNegPow_le_one q hq β x)).trans
        (pow_le_one₀ (norm_nonneg _) (norm_padicQBracket_le_one _ x))
    have hfac_le : ‖(m.factorial : K)⁻¹‖ * Padic.expRadius p ^ m ≤ 1 :=
      Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one m
    have h1 := mul_le_mul_of_nonneg_right hint_le (mul_nonneg (norm_nonneg (m.factorial : K)⁻¹)
      (mul_nonneg (Padic.expRadius_pos (p := p)).le
        (pow_nonneg (Padic.expRadius_pos (p := p)).le m)))
    rw [one_mul] at h1
    rw [mul_assoc]
    refine h1.trans ?_
    calc
      ‖(m.factorial : K)⁻¹‖ * (Padic.expRadius p * Padic.expRadius p ^ m)
          = (‖(m.factorial : K)⁻¹‖ * Padic.expRadius p ^ m) * Padic.expRadius p := by ring
      _ ≤ 1 * 1 := mul_le_mul hfac_le (Padic.expRadius_lt_one (p := p)).le
          (Padic.expRadius_pos (p := p)).le zero_le_one
      _ = 1 := one_mul 1

/-- `ultrametricEval` of `modifiedQGenocchiSeries q α β` agrees with the convergent $p$-adic
exponential integral for `‖t‖ < Padic.expRadius p`. -/
theorem ultrametricEval_modifiedQGenocchiSeries {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Algebra ℚ K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℕ) {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (hqα : ‖q ^ α - 1‖ < 1 := norm_pow_sub_one_lt_one hq α)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β) :
    PowerSeries.ultrametricEval (modifiedQGenocchiSeries q α β) t =
      t * PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x *
            Padic.exp (t * PadicInt.padicQBracket p (q ^ α) hqα x),
          (padicWeightNegPow p q hq β).continuous.mul
            (continuous_padicExp_mul zero_le_one (PadicInt.padicQBracket p (q ^ α) hqα)
              (norm_padicQBracket_le_one hqα) (by simpa only [mul_one] using ht))⟩ := by
  have h1 := ((isBoundedPadic_modifiedQGenocchiSeries hp2 q hq α β).hasSum ht).congr_fun
    fun n ↦ by
      rw [coeff_modifiedQGenocchiSeries,
        ← padicModifiedQGenocchi_eq_modifiedQGenocchi hp2 q hq α β n, div_mul_eq_mul_div]
  exact h1.unique (hasSum_padicModifiedQGenocchi_div_factorial hp2 q hq α β ht hqα hqβ)

/-- Ultrametric norm bound on `Padic.qBracket (q ^ α) (x + y)` for `y : ℤ_[p]`. -/
theorem norm_qBracket_add_padicInt_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (α : ℕ) {x : K}
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) (y : ℤ_[p]) :
    ‖Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K y)‖ ≤ max 1 ‖x‖ := by
  have hqα_rad : ‖1 - q ^ α‖ < Padic.expRadius p := Padic.norm_one_sub_pow_lt_expRadius hq α
  have hxy_rad : ‖x + TauCeti.padicIntAlgebraMap p K y‖ * ‖1 - q ^ α‖ < Padic.expRadius p := by
    refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
      (norm_nonneg _)).trans_lt ?_
    rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact max_lt hx ((mul_le_of_le_one_left (norm_nonneg _)
      (TauCeti.norm_padicIntAlgebraMap_le_one y)).trans_lt hqα_rad)
  rw [Padic.norm_qBracket_eq hqα_rad hxy_rad]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (le_max_right _ _) ((TauCeti.norm_padicIntAlgebraMap_le_one y).trans (le_max_left _ _)))

/-- **Convergent $p$-adic exponential generating series of modified $q$-Genocchi polynomials**:
for odd $p \neq 2$, $\lVert 1 - q \rVert < r_p$, $\lVert x \rVert \lVert 1 - q^\alpha \rVert < r_p$,
and $\lVert t \rVert \max(1, \lVert x \rVert) < r_p$,
$\sum_{n=0}^\infty g_{n,q}^{(\alpha,\beta)}(x) \frac{t^n}{n!} =
t \int_{\mathbb{Z}_p} q^{-\beta y} \exp(t [x + y]_{q^\alpha})\,\mathrm{d}\mu_{-q^\beta}(y)$. -/
theorem hasSum_padicModifiedQGenocchiPoly_div_factorial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) (α β : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) {t : K}
    (htx : ‖t‖ * max 1 ‖x‖ < Padic.expRadius p)
    (hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq' β) :
    HasSum
      (fun n : ℕ ↦ padicModifiedQGenocchiPoly p hp2 q hq α β n x hx * t ^ n / (n.factorial : K))
      (t * PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun y ↦ padicWeightNegPow p q hq' β y *
            Padic.exp (t * Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K y)),
          (padicWeightNegPow p q hq' β).continuous.mul
            (continuous_padicExp_mul (le_max_of_le_left zero_le_one)
              ⟨fun y ↦ Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K y),
                continuous_qBracket_add_padicInt hq α x hx⟩
              (norm_qBracket_add_padicInt_le hq α hx) htx)⟩) := by
  let g : C(ℤ_[p], K) :=
    ⟨fun y ↦ Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K y),
      continuous_qBracket_add_padicInt hq α x hx⟩
  have hmain := hasSum_weighted_padicExp_mul hp2 hq' β hqβ (le_max_of_le_left zero_le_one)
    g (norm_qBracket_add_padicInt_le hq α hx) htx
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, padicModifiedQGenocchiPoly_zero, zero_mul, zero_div, sub_zero]
  refine (hmain.mul_left t).congr_fun fun m ↦ ?_
  have hm1 : (m + 1 : K) ≠ 0 := natCast_succ_ne_zero_of_padic (p := p) (K := K) m
  have hcongr :
      PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
          ⟨fun t_1 ↦ padicWeightNegPow p q hq' β t_1 *
              (Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t_1)) ^ m,
            (padicWeightNegPow p q hq' β).continuous.mul
              ((continuous_qBracket_add_padicInt hq α x hx).pow m)⟩ =
        PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
          ⟨fun y ↦ padicWeightNegPow p q hq' β y * g y ^ m,
            (padicWeightNegPow p q hq' β).continuous.mul (g.continuous.pow m)⟩ :=
    congrArg (PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ) (ContinuousMap.ext fun _ ↦ rfl)
  rw [← div_mul_cancel₀ (padicModifiedQGenocchiPoly p hp2 q hq α β (m + 1) x hx) hm1,
    padicModifiedQGenocchiPoly_div_succ_eq_integral hp2 q hq α β m x hx hq' hqβ, hcongr,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
  field_simp [hm1]

/-- Unit-ball specialization (`‖x‖ ≤ 1`, `‖t‖ < Padic.expRadius p`) of
`hasSum_padicModifiedQGenocchiPoly_div_factorial`. -/
theorem hasSum_padicModifiedQGenocchiPoly_div_factorial_of_norm_le_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) (α β : ℕ) {x : K}
    (hx1 : ‖x‖ ≤ 1) {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p :=
      (mul_le_of_le_one_left (norm_nonneg _) hx1).trans_lt
        (Padic.norm_one_sub_pow_lt_expRadius hq α))
    (hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq' β) :
    HasSum
      (fun n : ℕ ↦ padicModifiedQGenocchiPoly p hp2 q hq α β n x hx * t ^ n / (n.factorial : K))
      (t * PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun y ↦ padicWeightNegPow p q hq' β y *
            Padic.exp (t * Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K y)),
          (padicWeightNegPow p q hq' β).continuous.mul
            (continuous_padicExp_mul (le_max_of_le_left zero_le_one)
              ⟨fun y ↦ Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K y),
                continuous_qBracket_add_padicInt hq α x hx⟩
              (norm_qBracket_add_padicInt_le hq α hx)
              (by rwa [max_eq_left hx1, mul_one] : ‖t‖ * max 1 ‖x‖ < Padic.expRadius p))⟩) :=
  hasSum_padicModifiedQGenocchiPoly_div_factorial hp2 q hq α β x hx
    (by rwa [max_eq_left hx1, mul_one]) hq' hqβ

end ExponentialGeneratingFunctions

end Papers.arxiv_1112_5902
