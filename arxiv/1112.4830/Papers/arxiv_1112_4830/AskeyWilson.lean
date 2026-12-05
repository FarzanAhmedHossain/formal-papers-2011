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

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases

/-!
# Askey--Wilson Scheme Densities, Expansions, Moments, and Integrals

Formalization of the named Askey--Wilson hierarchy densities, orthogonal-series expansions,
moment evaluations, $\mathfrak{S}_4$-symmetry, and the Askey--Wilson integral in
Paweł J. Szabłowski, *"Askey--Wilson Integral and its Generalizations"* (`arXiv:1112.4830v3`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.alSalamChiharaDensity`,
  `Papers.arxiv_1112_4830.hasSum_alSalamChiharaDensity`,
  `Papers.arxiv_1112_4830.alSalamChiharaDensity_eq_tsum`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_alSalamChiharaDensity`,
  `Papers.arxiv_1112_4830.alSalamChiharaDensity_conj_eq_ofReal_tsum`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_alSalamChiharaDensity_conj_complex`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_alSalamChiharaDensity_conj`.
* `Papers.arxiv_1112_4830.poissonMehler_hasSum`,
  `Papers.arxiv_1112_4830.poissonMehler_eq`.
* `Papers.arxiv_1112_4830.contDualHahnDensity`,
  `Papers.arxiv_1112_4830.hasSum_contDualHahnDensity`,
  `Papers.arxiv_1112_4830.contDualHahnDensity_eq_tsum`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_contDualHahnDensity`.
* `Papers.arxiv_1112_4830.askeyWilsonDensity`,
  `Papers.arxiv_1112_4830.askeyWilsonDensity_pos`,
  `Papers.arxiv_1112_4830.hasSum_askeyWilsonDensity`,
  `Papers.arxiv_1112_4830.askeyWilsonDensity_eq_tsum`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_askeyWilsonDensity`,
  `Papers.arxiv_1112_4830.sigma4_comp_perm`,
  `Papers.arxiv_1112_4830.sigma4_comp_perm_of_abs_lt_one`,
  `Papers.arxiv_1112_4830.integral_askeyWilsonDensity`,
  `Papers.arxiv_1112_4830.askeyWilson_integral`,
  `Papers.arxiv_1112_4830.askeyWilson_integral_concrete_pos`.

## Source correspondence

Corresponds to Section 2 (lines 521--780) of `main.tex` (`arXiv:1112.4830v3`):

* Al-Salam--Chihara density $f_Q(x \mid a, b, q)$ (Eq. (2.6), Lemma 1, Eqs. (2.7)--(2.8), and
  conjugate-parameter integral after Remark 5 on lines 629--638):
  `alSalamChiharaDensity`, `hasSum_alSalamChiharaDensity`, `alSalamChiharaDensity_eq_tsum`,
  `integral_contQHermite_mul_alSalamChiharaDensity`,
  `alSalamChiharaDensity_conj_eq_ofReal_tsum`,
  `integral_contQHermite_mul_alSalamChiharaDensity_conj_complex`,
  `integral_contQHermite_mul_alSalamChiharaDensity_conj`.
* Poisson--Mehler expansion formula (Corollary 1, Eq. (2.9), lines 596--606):
  `poissonMehler_hasSum`, `poissonMehler_eq`.
* Continuous dual Hahn density $f_{CH}(x \mid a, b, c, q)$ (lines 645--650, Lemma 2 on lines
  653--666, and Corollary 2 on lines 698--704): `contDualHahnDensity`,
  `hasSum_contDualHahnDensity`, `contDualHahnDensity_eq_tsum`,
  `integral_contQHermite_mul_contDualHahnDensity`.
* Askey--Wilson density $f_{AW}(x \mid a, b, c, d, q)$, expansion, moments, $\mathfrak{S}_4$
  symmetry of $\sigma_n^{(4)}$, normalization, and Askey--Wilson integral (lines 717--723,
  Theorem 1, Eqs. (2.11)--(2.12), Corollary 3, Eq. (2.13), Remark 8, and Eq. (2.14) on lines
  728--780): `askeyWilsonDensity`, `askeyWilsonDensity_pos`, `hasSum_askeyWilsonDensity`,
  `askeyWilsonDensity_eq_tsum`, `integral_contQHermite_mul_askeyWilsonDensity`, `sigma4_comp_perm`,
  `sigma4_comp_perm_of_abs_lt_one`, `integral_askeyWilsonDensity`, `askeyWilson_integral`,
  `askeyWilson_integral_concrete_pos`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 1: Al-Salam--Chihara density $f_Q$ and Poisson--Mehler formula -/

section AlSalamChiharaAndPoissonMehler

/-- Al-Salam--Chihara orthogonalizing density
$f_Q(x \mid a, b, q) = (a b; q)_\infty f_h(x \mid q) \varphi_h(x \mid a, q)
\varphi_h(x \mid b, q)$. -/
noncomputable def alSalamChiharaDensity (q a b x : ℝ) : ℝ :=
  TauCeti.qPochhammerInf (a * b) q * qHermiteDensity q x *
    qHermiteKernel q a x * qHermiteKernel q b x

/-- Unfolding formula for `alSalamChiharaDensity`. -/
theorem alSalamChiharaDensity_def (q a b x : ℝ) :
    alSalamChiharaDensity q a b x =
      TauCeti.qPochhammerInf (a * b) q * qHermiteDensity q x *
        qHermiteKernel q a x * qHermiteKernel q b x :=
  rfl

private lemma abs_mul_lt_one {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) : |u * v| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu.le).trans_lt hv

private lemma norm_coeff_div_qPochhammer_mul_contQHermite_le {q : ℝ} (hq : |q| < 1) (c : ℕ → ℝ)
    (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖c j / TauCeti.qPochhammer q q j * contQHermite q x j‖ ≤
      |c j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
  have hpoch := qPochhammer_self_pos_of_abs_lt_one hq j
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hpoch]
  exact mul_le_mul_of_nonneg_left (abs_contQHermite_le_rogersSzego_one hq (abs_le.mpr hx) j)
    (by positivity)

private lemma summable_abs_symQPoly_two_mul_rogersSzego_one {q : ℝ} (hq : |q| < 1) {a b : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) :
    Summable fun j : ℕ ↦
      |symQPoly q ![a, b] j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  let r : ℝ := max |a| |b|
  have hr_nn : 0 ≤ r := (abs_nonneg a).trans (le_max_left _ _)
  have hr_lt : r < 1 := max_lt ha hb
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
  have hrr_lt : r * r < 1 := (mul_le_of_le_one_left hr_nn hr_lt.le).trans_lt hr_lt
  have hrr : ‖r * r‖ < 1 := by rwa [Real.norm_of_nonneg (mul_nonneg hr_nn hr_nn)]
  have hinf_pos : 0 < TauCeti.qPochhammerInf (r * r) q :=
    qPochhammerInf_pos_of_abs_lt_one hq (by rwa [abs_of_nonneg (mul_nonneg hr_nn hr_nn)])
  have hbil := hasSum_contQHermite_bilinear_real hq (by norm_num : |(1 : ℝ)| ≤ 1)
    ((hasSum_rogersSzego_one hqr hr').summable.congr fun k ↦ by rw [abs_pow, abs_of_nonneg hr_nn])
    ((hasSum_rogersSzego_one hqr hr').summable.congr fun k ↦ by rw [abs_pow, abs_of_nonneg hr_nn])
  have hones : (fun _ : Fin 2 ↦ (1 : ℝ)) = ![1, 1] := by funext i; fin_cases i <;> rfl
  have hbin : ∀ j : ℕ,
      contQHermiteBilinearCoeff q (r ^ ·) (r ^ ·) j =
        (1 / TauCeti.qPochhammerInf (r * r) q) * (r ^ j * symQPoly q (fun _ : Fin 2 ↦ 1) j) :=
    fun j ↦ by
      rw [contQHermiteBilinearCoeff_def, hones, symQPoly_two_eq, Finset.mul_sum]
      have hsum_m : ∀ m ∈ Finset.range (j + 1),
          QAnalogue.qBinom q j m *
              ∑' k : ℕ, 1 / TauCeti.qPochhammer q q k * r ^ (m + k) * r ^ (j - m + k) =
            (1 / TauCeti.qPochhammerInf (r * r) q) *
              (QAnalogue.qBinom q j m * 1 ^ m * 1 ^ (j - m) * r ^ j) := by
        intro m hm
        have hmj : m ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hts :
            (∑' k : ℕ, 1 / TauCeti.qPochhammer q q k * r ^ (m + k) * r ^ (j - m + k)) =
              r ^ j * (1 / TauCeti.qPochhammerInf (r * r) q) := by
          rw [← QCalculus.tsum_inv_qPochhammer_mul_pow hqr hrr, ← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [pow_add r m k, pow_add r (j - m) k, mul_pow]
          have hpow_j : r ^ m * r ^ (j - m) = r ^ j := by
            rw [← pow_add r m (j - m), Nat.add_sub_of_le hmj]
          rw [← hpow_j]
          ring
        rw [hts, one_pow, one_pow, mul_one, mul_one]
        ring
      rw [Finset.sum_congr rfl hsum_m, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsym_r : Summable fun j : ℕ ↦
      (r ^ j * symQPoly q (fun _ : Fin 2 ↦ 1) j) / TauCeti.qPochhammer q q j *
        rogersSzego q 1 j := by
    have hsum_div : Summable fun j : ℕ ↦
        (1 / TauCeti.qPochhammerInf (r * r) q) *
          (r ^ j * symQPoly q (fun _ : Fin 2 ↦ 1) j / TauCeti.qPochhammer q q j *
            rogersSzego q 1 j) := by
      refine hbil.summable.congr fun j ↦ ?_
      rw [hbin j, contQHermite_one_right]
      ring
    refine (hsum_div.mul_left (TauCeti.qPochhammerInf (r * r) q)).congr fun j ↦ ?_
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ hinf_pos.ne', one_mul]
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg
      (div_nonneg (abs_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq j).le)
      (rogersSzego_one_pos_of_abs_lt_one hq j).le)
    (fun j ↦ ?_) hsym_r
  have hne2 : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  have hbd := abs_symQPoly_le_sup' hq hne2 ![a, b] j
  have hsup : (Finset.univ.sup' hne2 fun i : Fin 2 ↦ |![a, b] i|) = r := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le
        (Finset.le_sup' (fun i : Fin 2 ↦ |![a, b] i|) (Finset.mem_univ 0))
        (Finset.le_sup' (fun i : Fin 2 ↦ |![a, b] i|) (Finset.mem_univ 1))
  rw [hsup] at hbd
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hbd (qPochhammer_self_pos_of_abs_lt_one hq j).le)
    (rogersSzego_one_pos_of_abs_lt_one hq j).le

/-- Orthogonal-series expansion (`HasSum` form) of the Al-Salam--Chihara density:
$\sum_{j = 0}^\infty \frac{S_j^{(2)}(a, b \mid q)}{(q; q)_j} h_j(x \mid q) f_h(x \mid q) =
f_Q(x \mid a, b, q)$ for $|q| < 1$, $|a|, |b| < 1$, and $|x| \le 1$. -/
theorem hasSum_alSalamChiharaDensity {q a b x : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hx : |x| ≤ 1) :
    HasSum
      (fun j : ℕ ↦ symQPoly q ![a, b] j / TauCeti.qPochhammer q q j * contQHermite q x j *
        qHermiteDensity q x)
      (alSalamChiharaDensity q a b x) := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hab : ‖a * b‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one ha hb
  have hinf_ne : TauCeti.qPochhammerInf (a * b) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hab
  have hprod := tsum_contQHermite_mul_two_real hq hx ha hb
  have hsum : Summable fun j : ℕ ↦
      symQPoly q ![a, b] j / TauCeti.qPochhammer q q j * contQHermite q x j := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
      (summable_abs_symQPoly_two_mul_rogersSzego_one hq ha hb))
    simpa only [Real.norm_eq_abs] using
      norm_coeff_div_qPochhammer_mul_contQHermite_le hq (symQPoly q ![a, b]) j (abs_le.mp hx)
  have heq :
      alSalamChiharaDensity q a b x =
        (∑' j : ℕ, symQPoly q ![a, b] j / TauCeti.qPochhammer q q j * contQHermite q x j) *
          qHermiteDensity q x := by
    rw [alSalamChiharaDensity_def, qHermiteKernel_def, qHermiteKernel_def]
    linear_combination
      qHermiteDensity q x * TauCeti.qPochhammerInf (a * b) q * hprod +
        (∑' j : ℕ, symQPoly q ![a, b] j / TauCeti.qPochhammer q q j * contQHermite q x j) *
          qHermiteDensity q x * mul_one_div_cancel hinf_ne
  rw [heq]
  exact hsum.hasSum.mul_right (qHermiteDensity q x)

/-- Orthogonal-series expansion (`tsum` form) of the Al-Salam--Chihara density:
$f_Q(x \mid a, b, q) = f_h(x \mid q) \sum_{j = 0}^\infty
\frac{S_j^{(2)}(a, b \mid q)}{(q; q)_j} h_j(x \mid q)$ for $|q| < 1$, $|a|, |b| < 1$, and
$|x| \le 1$. -/
theorem alSalamChiharaDensity_eq_tsum {q a b x : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hx : |x| ≤ 1) :
    alSalamChiharaDensity q a b x =
      qHermiteDensity q x *
        ∑' j : ℕ, symQPoly q ![a, b] j / TauCeti.qPochhammer q q j * contQHermite q x j := by
  rw [← (hasSum_alSalamChiharaDensity hq ha hb hx).tsum_eq, tsum_mul_right, mul_comm]

/-- Continuous $q$-Hermite moment evaluation against `alSalamChiharaDensity`:
$\int_{-1}^1 h_n(x \mid q) f_Q(x \mid a, b, q) \, dx = S_n^{(2)}(a, b \mid q)$ for $|q| < 1$ and
$|a|, |b| < 1$. -/
theorem integral_contQHermite_mul_alSalamChiharaDensity {q a b : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (hb : |b| < 1) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, contQHermite q x n * alSalamChiharaDensity q a b x) =
      symQPoly q ![a, b] n := by
  have hmaj := summable_abs_symQPoly_two_mul_rogersSzego_one hq ha hb
  have hmom := integral_contQHermite_mul_qHermiteDensity_tsum hq (symQPoly q ![a, b]) hmaj
    (fun j _ hx ↦ norm_coeff_div_qPochhammer_mul_contQHermite_le hq (symQPoly q ![a, b]) j hx) n
  refine Eq.trans ?_ hmom
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  rw [alSalamChiharaDensity_eq_tsum hq ha hb (abs_le.mpr hx)]
  ring

/-- Pointwise real-valued orthogonal-series expansion in $\mathbb{C}$ of the conjugate-parameter
Al-Salam--Chihara density on $[-1, 1]$: for $|q| < 1$, $|\rho| < 1$, $\eta \in \mathbb{R}$, and
$|x| \le 1$,
$(\rho^2; q)_\infty f_h(x \mid q) \varphi_h(x \mid \rho e^{i \eta}, q)
\varphi_h(x \mid \rho e^{-i \eta}, q) = f_h(x \mid q) \sum_{j = 0}^\infty
\frac{\rho^j h_j(\cos \eta \mid q)}{(q; q)_j} h_j(x \mid q)$ (so in particular its imaginary part
vanishes on $[-1, 1]$). -/
theorem alSalamChiharaDensity_conj_eq_ofReal_tsum {q ρ η x : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1)
    (hx : |x| ≤ 1) :
    TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) * (qHermiteDensity q x : ℂ) *
        qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
        qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (-(η * Complex.I))) =
      (((qHermiteDensity q x *
          ∑' j : ℕ, (ρ ^ j * contQHermite q (Real.cos η) j) /
            TauCeti.qPochhammer q q j * contQHermite q x j) : ℝ) : ℂ) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hρc : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hρ
  have hnorm_u : ‖Complex.exp (η * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I η
  have hnorm_v : ‖Complex.exp (-(η * Complex.I))‖ = 1 := by
    rw [show -(η * Complex.I) = ((-η : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-η)
  have ha : ‖(ρ : ℂ) * Complex.exp (η * Complex.I)‖ < 1 := by
    rw [norm_mul, hnorm_u, mul_one]; exact hρc
  have hb : ‖(ρ : ℂ) * Complex.exp (-(η * Complex.I))‖ < 1 := by
    rw [norm_mul, hnorm_v, mul_one]; exact hρc
  have hab : ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
      ((ρ : ℂ) * Complex.exp (-(η * Complex.I))) = ((ρ ^ 2 : ℝ) : ℂ) := by
    have huv : Complex.exp (η * Complex.I) * Complex.exp (-(η * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      ((ρ : ℂ) * Complex.exp (η * Complex.I)) * ((ρ : ℂ) * Complex.exp (-(η * Complex.I)))
          = (ρ : ℂ) ^ 2 * (Complex.exp (η * Complex.I) * Complex.exp (-(η * Complex.I))) := by
            ring
      _ = ((ρ ^ 2 : ℝ) : ℂ) := by rw [huv, mul_one]; push_cast; rfl
  have hρ2 : ‖((ρ ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [← hab, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.le).trans_lt hb
  have hinf_ne : TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc hρ2
  let cseq : ℕ → ℝ := fun j ↦ ρ ^ j * contQHermite q (Real.cos η) j
  have hprod := tsum_contQHermite_mul_two_complex hq hx ha hb
  rw [hab] at hprod
  have hsum_c :
      (∑' j : ℕ, ((cseq j : ℝ) : ℂ) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) =
        TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) *
          (qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
            qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (-(η * Complex.I)))) := by
    rw [qHermiteKernelC_def, qHermiteKernelC_def, hprod, ← mul_assoc,
      mul_one_div_cancel hinf_ne, one_mul]
    refine tsum_congr fun j ↦ ?_
    rw [symQPoly_two_conj_exp_eq]
  have hcast_tsum :
      ((∑' j : ℕ, cseq j / TauCeti.qPochhammer q q j * contQHermite q x j : ℝ) : ℂ) =
        ∑' j : ℕ, ((cseq j : ℝ) : ℂ) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j ↦ ?_
    have hpoch : ((TauCeti.qPochhammer q q j : ℝ) : ℂ) =
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) j :=
      TauCeti.map_qPochhammer Complex.ofRealHom q q j
    have hq_map : ((contQHermite q x j : ℝ) : ℂ) = contQHermite (q : ℂ) (x : ℂ) j :=
      map_contQHermite Complex.ofRealHom q x j
    rw [← hpoch, ← hq_map]
    push_cast
    rfl
  rw [Complex.ofReal_mul, hcast_tsum, hsum_c]
  ring

/-- Conjugate-parameter continuous $q$-Hermite moment identity in $\mathbb{C}$: for $|q| < 1$,
$|\rho| < 1$, and $\eta \in \mathbb{R}$,
$\int_{-1}^1 h_n(x \mid q) (\rho^2; q)_\infty f_h(x \mid q)
\varphi_h(x \mid \rho e^{i \eta}, q) \varphi_h(x \mid \rho e^{-i \eta}, q) \, dx =
\rho^n h_n(\cos \eta \mid q)$. -/
theorem integral_contQHermite_mul_alSalamChiharaDensity_conj_complex {q ρ : ℝ} (hq : |q| < 1)
    (hρ : |ρ| < 1) (η : ℝ) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1,
        ((contQHermite q x n : ℝ) : ℂ) *
          (TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) *
            (qHermiteDensity q x : ℂ) *
            qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
            qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (-(η * Complex.I))))) =
      ((ρ ^ n * contQHermite q (Real.cos η) n : ℝ) : ℂ) := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hρr : ‖|ρ|‖ < 1 := by rwa [Real.norm_of_nonneg (abs_nonneg ρ)]
  let cseq : ℕ → ℝ := fun j ↦ ρ ^ j * contQHermite q (Real.cos η) j
  have hmaj : Summable fun j : ℕ ↦
      |cseq j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg
        (div_nonneg (abs_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq j).le)
        (rogersSzego_one_pos_of_abs_lt_one hq j).le)
      (fun j ↦ ?_) (hasSum_rogersSzego_one_sq hqr hρr).summable
    have hpoch := qPochhammer_self_pos_of_abs_lt_one hq j
    have hcos_le := abs_contQHermite_le_rogersSzego_one hq (Real.abs_cos_le_one η) j
    have hsq : |contQHermite q (Real.cos η) j| * rogersSzego q 1 j ≤ rogersSzego q 1 j ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hcos_le (rogersSzego_one_pos_of_abs_lt_one hq j).le
    dsimp only [cseq]
    rw [abs_mul, abs_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (pow_nonneg (abs_nonneg ρ) j))
      hpoch.le
  have hbd : ∀ j : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖cseq j / TauCeti.qPochhammer q q j * contQHermite q x j‖ ≤
        |cseq j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j :=
    fun j _ hx ↦ norm_coeff_div_qPochhammer_mul_contQHermite_le hq cseq j hx
  have hmom := integral_contQHermite_mul_qHermiteDensity_tsum hq cseq hmaj hbd n
  let g : ℝ → ℝ := fun x ↦
    contQHermite q x n *
      (qHermiteDensity q x * ∑' j : ℕ, cseq j / TauCeti.qPochhammer q q j * contQHermite q x j)
  have hcongr :
      (∫ x in (-1 : ℝ)..1,
          ((contQHermite q x n : ℝ) : ℂ) *
            (TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) *
              (qHermiteDensity q x : ℂ) *
              qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
              qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (-(η * Complex.I))))) =
        ∫ x in (-1 : ℝ)..1, Complex.ofRealLI (g x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [alSalamChiharaDensity_conj_eq_ofReal_tsum hq hρ (abs_le.mpr hx), Complex.ofRealLI_apply,
      ← Complex.ofReal_mul]
  rw [hcongr, LinearIsometry.intervalIntegral_comp_comm Complex.ofRealLI g,
    Complex.ofRealLI_apply]
  change ((∫ x in (-1 : ℝ)..1, g x : ℝ) : ℂ) = ((cseq n : ℝ) : ℂ)
  rw [← hmom]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [g]; ring

/-- Conjugate-parameter continuous $q$-Hermite moment identity over $\mathbb{R}$: for $|q| < 1$,
$|\rho| < 1$, and $\eta \in \mathbb{R}$,
$\int_{-1}^1 h_n(x \mid q) \, \mathrm{Re}\!\left((\rho^2; q)_\infty f_h(x \mid q)
\varphi_h(x \mid \rho e^{i \eta}, q) \varphi_h(x \mid \rho e^{-i \eta}, q)\right) dx =
\rho^n h_n(\cos \eta \mid q)$. -/
theorem integral_contQHermite_mul_alSalamChiharaDensity_conj {q ρ η : ℝ} (hq : |q| < 1)
    (hρ : |ρ| < 1) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1,
        contQHermite q x n *
          Complex.re
            (TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) *
              (qHermiteDensity q x : ℂ) *
              qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
              qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (-(η * Complex.I))))) =
      ρ ^ n * contQHermite q (Real.cos η) n := by
  have hc :=
    congrArg Complex.re (integral_contQHermite_mul_alSalamChiharaDensity_conj_complex hq hρ η n)
  rw [Complex.ofReal_re] at hc
  let f : ℝ → ℂ := fun x ↦
    ((contQHermite q x n : ℝ) : ℂ) *
      (TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) *
        (qHermiteDensity q x : ℂ) *
        qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
        qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (-(η * Complex.I))))
  let gr : ℝ → ℝ := fun x ↦
    contQHermite q x n *
      (qHermiteDensity q x *
        ∑' j : ℕ, (ρ ^ j * contQHermite q (Real.cos η) j) /
          TauCeti.qPochhammer q q j * contQHermite q x j)
  have hf_eq : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, f x = Complex.ofRealLI (gr x) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp only [f, gr]
    rw [alSalamChiharaDensity_conj_eq_ofReal_tsum hq hρ (abs_le.mpr hx), Complex.ofRealLI_apply,
      ← Complex.ofReal_mul]
  have hre_int :
      (∫ x in (-1 : ℝ)..1,
          contQHermite q x n *
            Complex.re
              (TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) *
                (qHermiteDensity q x : ℂ) *
                qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (η * Complex.I)) *
                qHermiteKernelC q x ((ρ : ℂ) * Complex.exp (-(η * Complex.I))))) =
        Complex.re (∫ x in (-1 : ℝ)..1, f x) := by
    have h1 : (∫ x in (-1 : ℝ)..1, f x) = Complex.ofRealLI (∫ x in (-1 : ℝ)..1, gr x) := by
      rw [intervalIntegral.integral_congr hf_eq,
        LinearIsometry.intervalIntegral_comp_comm Complex.ofRealLI gr]
    rw [h1, Complex.ofRealLI_apply, Complex.ofReal_re]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hfx := congrArg Complex.re (hf_eq x hx)
    dsimp only [f, gr] at hfx
    rw [Complex.ofRealLI_apply, Complex.ofReal_re, Complex.re_ofReal_mul] at hfx
    exact hfx
  exact hre_int.trans hc

/-- Poisson--Mehler generating series (`HasSum` form) for continuous $q$-Hermite polynomials:
for $|q| < 1$, $|x| < 1$, $|y| < 1$, and $|\rho| < 1$,
$\sum_{j = 0}^\infty \frac{\rho^j}{(q; q)_j} h_j(x \mid q) h_j(y \mid q) =
\frac{(\rho^2; q)_\infty}{\prod_{k = 0}^\infty
\left((1 - \rho^2 q^{2 k})^2 - 4 x y \rho q^k (1 + \rho^2 q^{2 k}) +
4 \rho^2 q^{2 k} (x^2 + y^2)\right)}$. -/
theorem poissonMehler_hasSum {q ρ x y : ℝ} (hq : |q| < 1) (hx : |x| < 1) (hy : |y| < 1)
    (hρ : |ρ| < 1) :
    HasSum (fun j : ℕ ↦ ρ ^ j / TauCeti.qPochhammer q q j * contQHermite q x j * contQHermite q y j)
      (TauCeti.qPochhammerInf (ρ ^ 2) q /
        ∏' k : ℕ,
          ((1 - ρ ^ 2 * q ^ (2 * k)) ^ 2 -
            4 * x * y * ρ * q ^ k * (1 + ρ ^ 2 * q ^ (2 * k)) +
            4 * ρ ^ 2 * q ^ (2 * k) * (x ^ 2 + y ^ 2))) := by
  have hp := hasSum_contQHermite_poisson hq hρ hx.le hy.le
  simp_rw [contQHermitePoissonFactor_eq_szablowski] at hp
  exact hp

/-- Poisson--Mehler generating series (`tsum` form) for continuous $q$-Hermite polynomials:
$\frac{(\rho^2; q)_\infty}{\prod_{k = 0}^\infty
\left((1 - \rho^2 q^{2 k})^2 - 4 x y \rho q^k (1 + \rho^2 q^{2 k}) +
4 \rho^2 q^{2 k} (x^2 + y^2)\right)} =
\sum_{j = 0}^\infty \frac{\rho^j}{(q; q)_j} h_j(x \mid q) h_j(y \mid q)$ for $|q| < 1$,
$|x| < 1$, $|y| < 1$, and $|\rho| < 1$. -/
theorem poissonMehler_eq {q ρ x y : ℝ} (hq : |q| < 1) (hx : |x| < 1) (hy : |y| < 1)
    (hρ : |ρ| < 1) :
    TauCeti.qPochhammerInf (ρ ^ 2) q /
        ∏' k : ℕ,
          ((1 - ρ ^ 2 * q ^ (2 * k)) ^ 2 -
            4 * x * y * ρ * q ^ k * (1 + ρ ^ 2 * q ^ (2 * k)) +
            4 * ρ ^ 2 * q ^ (2 * k) * (x ^ 2 + y ^ 2)) =
      ∑' j : ℕ, ρ ^ j / TauCeti.qPochhammer q q j * contQHermite q x j * contQHermite q y j :=
  (poissonMehler_hasSum hq hx hy hρ).tsum_eq.symm

end AlSalamChiharaAndPoissonMehler

/-! ### Part 2: Continuous dual Hahn density $f_{CH}$ -/

section ContinuousDualHahn

/-- Continuous dual Hahn orthogonalizing density
$f_{CH}(x \mid a, b, c, q) = (a b; q)_\infty (a c; q)_\infty (b c; q)_\infty f_h(x \mid q)
\varphi_h(x \mid a, q) \varphi_h(x \mid b, q) \varphi_h(x \mid c, q)$. -/
noncomputable def contDualHahnDensity (q a b c x : ℝ) : ℝ :=
  TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
    TauCeti.qPochhammerInf (b * c) q * qHermiteDensity q x *
    qHermiteKernel q a x * qHermiteKernel q b x * qHermiteKernel q c x

/-- Unfolding formula for `contDualHahnDensity`. -/
theorem contDualHahnDensity_def (q a b c x : ℝ) :
    contDualHahnDensity q a b c x =
      TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
        TauCeti.qPochhammerInf (b * c) q * qHermiteDensity q x *
        qHermiteKernel q a x * qHermiteKernel q b x * qHermiteKernel q c x :=
  rfl

/-- Orthogonal-series expansion (`HasSum` form) of the continuous dual Hahn density:
$\sum_{n = 0}^\infty \frac{\sigma_n^{(3)}(a, b, c \mid q)}{(q; q)_n} h_n(x \mid q) f_h(x \mid q) =
f_{CH}(x \mid a, b, c, q)$ for $|q| < 1$, $|a|, |b|, |c| < 1$, and $|x| \le 1$. -/
theorem hasSum_contDualHahnDensity {q a b c x : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hc : |c| < 1) (hx : |x| ≤ 1) :
    HasSum
      (fun n : ℕ ↦ sigma3 q a b c n / TauCeti.qPochhammer q q n * contQHermite q x n *
        qHermiteDensity q x)
      (contDualHahnDensity q a b c x) := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hab : ‖a * b‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one ha hb
  have hac : ‖a * c‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one ha hc
  have hbc : ‖b * c‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one hb hc
  have hne : TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
      TauCeti.qPochhammerInf (b * c) q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hab)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hac))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hbc)
  have hprod := tsum_contQHermite_mul_three hq hx ha hb hc
  have hsum : Summable fun n : ℕ ↦
      sigma3 q a b c n / TauCeti.qPochhammer q q n * contQHermite q x n := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (summable_abs_sigma3_mul_rogersSzego_one hq ha hb hc))
    simpa only [Real.norm_eq_abs] using
      norm_coeff_div_qPochhammer_mul_contQHermite_le hq (sigma3 q a b c) n (abs_le.mp hx)
  have heq :
      contDualHahnDensity q a b c x =
        (∑' n : ℕ, sigma3 q a b c n / TauCeti.qPochhammer q q n * contQHermite q x n) *
          qHermiteDensity q x := by
    rw [contDualHahnDensity_def, qHermiteKernel_def, qHermiteKernel_def, qHermiteKernel_def]
    linear_combination
      qHermiteDensity q x *
          (TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
            TauCeti.qPochhammerInf (b * c) q) *
          hprod +
        (∑' n : ℕ, sigma3 q a b c n / TauCeti.qPochhammer q q n * contQHermite q x n) *
          qHermiteDensity q x * mul_one_div_cancel hne
  rw [heq]
  exact hsum.hasSum.mul_right (qHermiteDensity q x)

/-- Orthogonal-series expansion (`tsum` form) of the continuous dual Hahn density:
$f_{CH}(x \mid a, b, c, q) = f_h(x \mid q) \sum_{n = 0}^\infty
\frac{\sigma_n^{(3)}(a, b, c \mid q)}{(q; q)_n} h_n(x \mid q)$ for $|q| < 1$,
$|a|, |b|, |c| < 1$, and $|x| \le 1$. -/
theorem contDualHahnDensity_eq_tsum {q a b c x : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hc : |c| < 1) (hx : |x| ≤ 1) :
    contDualHahnDensity q a b c x =
      qHermiteDensity q x *
        ∑' n : ℕ, sigma3 q a b c n / TauCeti.qPochhammer q q n * contQHermite q x n := by
  rw [← (hasSum_contDualHahnDensity hq ha hb hc hx).tsum_eq, tsum_mul_right, mul_comm]

/-- Continuous $q$-Hermite moment evaluation against `contDualHahnDensity`:
$\int_{-1}^1 h_n(x \mid q) f_{CH}(x \mid a, b, c, q) \, dx = \sigma_n^{(3)}(a, b, c \mid q)$ for
$|q| < 1$ and $|a|, |b|, |c| < 1$. -/
theorem integral_contQHermite_mul_contDualHahnDensity {q a b c : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (hb : |b| < 1) (hc : |c| < 1) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, contQHermite q x n * contDualHahnDensity q a b c x) =
      sigma3 q a b c n := by
  have hmaj := summable_abs_sigma3_mul_rogersSzego_one hq ha hb hc
  have hmom := integral_contQHermite_mul_qHermiteDensity_tsum hq (sigma3 q a b c) hmaj
    (fun j _ hx ↦ norm_coeff_div_qPochhammer_mul_contQHermite_le hq (sigma3 q a b c) j hx) n
  refine Eq.trans ?_ hmom
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  rw [contDualHahnDensity_eq_tsum hq ha hb hc (abs_le.mpr hx)]
  ring

end ContinuousDualHahn

/-! ### Part 3: Askey--Wilson density $f_{AW}$, moments, $\mathfrak{S}_4$-symmetry, and integral -/

section AskeyWilson

/-- Askey--Wilson orthogonalizing density
$f_{AW}(x \mid a, b, c, d, q) =
\frac{(a b, a c, a d, b c, b d, c d; q)_\infty}{(a b c d; q)_\infty} f_h(x \mid q)
\varphi_h(x \mid a, q) \varphi_h(x \mid b, q) \varphi_h(x \mid c, q) \varphi_h(x \mid d, q)$. -/
noncomputable def askeyWilsonDensity (q a b c d x : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
      TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
      TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q /
      TauCeti.qPochhammerInf (a * b * c * d) q) *
    qHermiteDensity q x *
    qHermiteKernel q a x * qHermiteKernel q b x * qHermiteKernel q c x * qHermiteKernel q d x

/-- Unfolding formula for `askeyWilsonDensity`. -/
theorem askeyWilsonDensity_def (q a b c d x : ℝ) :
    askeyWilsonDensity q a b c d x =
      (TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
          TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
          TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q /
          TauCeti.qPochhammerInf (a * b * c * d) q) *
        qHermiteDensity q x *
        qHermiteKernel q a x * qHermiteKernel q b x * qHermiteKernel q c x *
        qHermiteKernel q d x :=
  rfl

/-- Strict positivity $0 < f_{AW}(x \mid a, b, c, d, q)$ on $(-1, 1)$ whenever $|q| < 1$ and
$|a|, |b|, |c|, |d| < 1$. -/
theorem askeyWilsonDensity_pos {q a b c d x : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hc : |c| < 1) (hd : |d| < 1) (hx : |x| < 1) :
    0 < askeyWilsonDensity q a b c d x := by
  have hab := abs_mul_lt_one ha hb
  have hac := abs_mul_lt_one ha hc
  have had := abs_mul_lt_one ha hd
  have hbc := abs_mul_lt_one hb hc
  have hbd := abs_mul_lt_one hb hd
  have hcd := abs_mul_lt_one hc hd
  have habcd : |a * b * c * d| < 1 := by
    rw [show a * b * c * d = (a * b) * (c * d) by ring]
    exact abs_mul_lt_one hab hcd
  have hnum_pos :
      0 < TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
          TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
          TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (qPochhammerInf_pos_of_abs_lt_one hq hab)
      (qPochhammerInf_pos_of_abs_lt_one hq hac))
      (qPochhammerInf_pos_of_abs_lt_one hq had))
      (qPochhammerInf_pos_of_abs_lt_one hq hbc))
      (qPochhammerInf_pos_of_abs_lt_one hq hbd))
      (qPochhammerInf_pos_of_abs_lt_one hq hcd)
  rw [askeyWilsonDensity_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (div_pos hnum_pos (qPochhammerInf_pos_of_abs_lt_one hq habcd))
    (qHermiteDensity_pos hq hx))
    (qHermiteKernel_pos hq ha hx.le))
    (qHermiteKernel_pos hq hb hx.le))
    (qHermiteKernel_pos hq hc hx.le))
    (qHermiteKernel_pos hq hd hx.le)

/-- Orthogonal-series expansion (`HasSum` form) of the Askey--Wilson density:
$\sum_{n = 0}^\infty \frac{\sigma_n^{(4)}(a, b, c, d \mid q)}{(q; q)_n} h_n(x \mid q)
f_h(x \mid q) = f_{AW}(x \mid a, b, c, d, q)$ for $|q| < 1$, $|a|, |b|, |c|, |d| < 1$, and
$|x| \le 1$. -/
theorem hasSum_askeyWilsonDensity {q a b c d x : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hc : |c| < 1) (hd : |d| < 1) (hx : |x| ≤ 1) :
    HasSum
      (fun n : ℕ ↦ sigma4 q a b c d n / TauCeti.qPochhammer q q n * contQHermite q x n *
        qHermiteDensity q x)
      (askeyWilsonDensity q a b c d x) := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hab : ‖a * b‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one ha hb
  have hac : ‖a * c‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one ha hc
  have had : ‖a * d‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one ha hd
  have hbc : ‖b * c‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one hb hc
  have hbd : ‖b * d‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one hb hd
  have hcd : ‖c * d‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_lt_one hc hd
  have habcd : ‖a * b * c * d‖ < 1 := by
    rw [show a * b * c * d = (a * b) * (c * d) by ring, Real.norm_eq_abs]
    exact abs_mul_lt_one (abs_mul_lt_one ha hb) (abs_mul_lt_one hc hd)
  have hnum_ne :
      TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
          TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
          TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hab)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hac))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr had))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hbc))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hbd))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hcd)
  have hden_ne : TauCeti.qPochhammerInf (a * b * c * d) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr habcd
  have hprod := tsum_contQHermite_mul_four hq hx ha hb hc hd
  have hsum : Summable fun n : ℕ ↦
      sigma4 q a b c d n / TauCeti.qPochhammer q q n * contQHermite q x n := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (summable_abs_sigma4_mul_rogersSzego_one hq ha hb hc hd))
    simpa only [Real.norm_eq_abs] using
      norm_coeff_div_qPochhammer_mul_contQHermite_le hq (sigma4 q a b c d) n (abs_le.mp hx)
  have hcancel :
      (TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
          TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
          TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q /
          TauCeti.qPochhammerInf (a * b * c * d) q) *
        (TauCeti.qPochhammerInf (a * b * c * d) q /
          (TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
            TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
            TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q)) = 1 := by
    field_simp [hnum_ne, hden_ne]
    exact div_self hnum_ne
  have heq :
      askeyWilsonDensity q a b c d x =
        (∑' n : ℕ, sigma4 q a b c d n / TauCeti.qPochhammer q q n * contQHermite q x n) *
          qHermiteDensity q x := by
    rw [askeyWilsonDensity_def, qHermiteKernel_def, qHermiteKernel_def, qHermiteKernel_def,
      qHermiteKernel_def]
    linear_combination
      qHermiteDensity q x *
          (TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
            TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
            TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q /
            TauCeti.qPochhammerInf (a * b * c * d) q) *
          hprod +
        (∑' n : ℕ, sigma4 q a b c d n / TauCeti.qPochhammer q q n * contQHermite q x n) *
          qHermiteDensity q x * hcancel
  rw [heq]
  exact hsum.hasSum.mul_right (qHermiteDensity q x)

/-- Orthogonal-series expansion (`tsum` form) of the Askey--Wilson density:
$f_{AW}(x \mid a, b, c, d, q) = f_h(x \mid q) \sum_{n = 0}^\infty
\frac{\sigma_n^{(4)}(a, b, c, d \mid q)}{(q; q)_n} h_n(x \mid q)$ for $|q| < 1$,
$|a|, |b|, |c|, |d| < 1$, and $|x| \le 1$. -/
theorem askeyWilsonDensity_eq_tsum {q a b c d x : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hc : |c| < 1) (hd : |d| < 1) (hx : |x| ≤ 1) :
    askeyWilsonDensity q a b c d x =
      qHermiteDensity q x *
        ∑' n : ℕ, sigma4 q a b c d n / TauCeti.qPochhammer q q n * contQHermite q x n := by
  rw [← (hasSum_askeyWilsonDensity hq ha hb hc hd hx).tsum_eq, tsum_mul_right, mul_comm]

/-- Continuous $q$-Hermite moment evaluation against `askeyWilsonDensity`:
$\int_{-1}^1 h_n(x \mid q) f_{AW}(x \mid a, b, c, d, q) \, dx = \sigma_n^{(4)}(a, b, c, d \mid q)$
for $|q| < 1$ and $|a|, |b|, |c|, |d| < 1$. -/
theorem integral_contQHermite_mul_askeyWilsonDensity {q a b c d : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (hb : |b| < 1) (hc : |c| < 1) (hd : |d| < 1) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, contQHermite q x n * askeyWilsonDensity q a b c d x) =
      sigma4 q a b c d n := by
  have hmaj := summable_abs_sigma4_mul_rogersSzego_one hq ha hb hc hd
  have hmom := integral_contQHermite_mul_qHermiteDensity_tsum hq (sigma4 q a b c d) hmaj
    (fun j _ hx ↦ norm_coeff_div_qPochhammer_mul_contQHermite_le hq (sigma4 q a b c d) j hx) n
  refine Eq.trans ?_ hmom
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  rw [askeyWilsonDensity_eq_tsum hq ha hb hc hd (abs_le.mpr hx)]
  ring

private lemma askeyWilsonDensity_comp_perm {q : ℝ} (v : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4))
    (x : ℝ) :
    askeyWilsonDensity q (v (π 0)) (v (π 1)) (v (π 2)) (v (π 3)) x =
      askeyWilsonDensity q (v 0) (v 1) (v 2) (v 3) x := by
  let pairSet : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2
  have hbij :
      (∏ s ∈ pairSet, TauCeti.qPochhammerInf (∏ i ∈ s, v (π i)) q) =
        ∏ s ∈ pairSet, TauCeti.qPochhammerInf (∏ i ∈ s, v i) q := by
    refine Finset.prod_bij (fun s _ ↦ s.map π.toEmbedding)
      (fun s hs ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hs).2⟩)
      (fun s₁ _ s₂ _ h ↦ Finset.map_injective π.toEmbedding h)
      (fun t ht ↦
        ⟨t.map π.symm.toEmbedding,
          Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp ht).2⟩,
          by ext i; simp⟩)
      (fun s _ ↦ by rw [Finset.prod_map]; rfl)
  have hpow : pairSet = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have hprod_eval : ∀ w : Fin 4 → ℝ,
      (∏ s ∈ pairSet, TauCeti.qPochhammerInf (∏ i ∈ s, w i) q) =
        TauCeti.qPochhammerInf (w 0 * w 1) q * TauCeti.qPochhammerInf (w 0 * w 2) q *
          TauCeti.qPochhammerInf (w 0 * w 3) q * TauCeti.qPochhammerInf (w 1 * w 2) q *
          TauCeti.qPochhammerInf (w 1 * w 3) q * TauCeti.qPochhammerInf (w 2 * w 3) q := by
    intro w
    let F : Finset (Fin 4) → ℝ := fun s ↦ TauCeti.qPochhammerInf (∏ i ∈ s, w i) q
    change ∏ s ∈ pairSet, F s = _
    rw [hpow, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [F]
    rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
    ring
  have h6 :
      TauCeti.qPochhammerInf (v (π 0) * v (π 1)) q * TauCeti.qPochhammerInf (v (π 0) * v (π 2)) q *
          TauCeti.qPochhammerInf (v (π 0) * v (π 3)) q *
          TauCeti.qPochhammerInf (v (π 1) * v (π 2)) q *
          TauCeti.qPochhammerInf (v (π 1) * v (π 3)) q *
          TauCeti.qPochhammerInf (v (π 2) * v (π 3)) q =
        TauCeti.qPochhammerInf (v 0 * v 1) q * TauCeti.qPochhammerInf (v 0 * v 2) q *
          TauCeti.qPochhammerInf (v 0 * v 3) q * TauCeti.qPochhammerInf (v 1 * v 2) q *
          TauCeti.qPochhammerInf (v 1 * v 3) q * TauCeti.qPochhammerInf (v 2 * v 3) q :=
    (hprod_eval (fun i ↦ v (π i))).symm.trans (hbij.trans (hprod_eval v))
  have h4v : v (π 0) * v (π 1) * v (π 2) * v (π 3) = v 0 * v 1 * v 2 * v 3 := by
    simpa only [Fin.prod_univ_four, mul_assoc] using Equiv.prod_comp π v
  have h4k :
      qHermiteKernel q (v (π 0)) x * qHermiteKernel q (v (π 1)) x *
          qHermiteKernel q (v (π 2)) x * qHermiteKernel q (v (π 3)) x =
        qHermiteKernel q (v 0) x * qHermiteKernel q (v 1) x *
          qHermiteKernel q (v 2) x * qHermiteKernel q (v 3) x := by
    simpa only [Fin.prod_univ_four, mul_assoc] using
      Equiv.prod_comp π (fun i ↦ qHermiteKernel q (v i) x)
  rw [askeyWilsonDensity_def, askeyWilsonDensity_def, h6, h4v]
  let C : ℝ :=
    (TauCeti.qPochhammerInf (v 0 * v 1) q * TauCeti.qPochhammerInf (v 0 * v 2) q *
        TauCeti.qPochhammerInf (v 0 * v 3) q * TauCeti.qPochhammerInf (v 1 * v 2) q *
        TauCeti.qPochhammerInf (v 1 * v 3) q * TauCeti.qPochhammerInf (v 2 * v 3) q /
        TauCeti.qPochhammerInf (v 0 * v 1 * v 2 * v 3) q) *
      qHermiteDensity q x
  change C * qHermiteKernel q (v (π 0)) x * qHermiteKernel q (v (π 1)) x *
      qHermiteKernel q (v (π 2)) x * qHermiteKernel q (v (π 3)) x =
    C * qHermiteKernel q (v 0) x * qHermiteKernel q (v 1) x *
      qHermiteKernel q (v 2) x * qHermiteKernel q (v 3) x
  linear_combination C * h4k

private lemma sigma4_comp_perm_real {q : ℝ} (hq : |q| < 1) (v : Fin 4 → ℝ)
    (hv : ∀ i : Fin 4, |v i| < 1) (π : Equiv.Perm (Fin 4)) (n : ℕ) :
    sigma4 q (v (π 0)) (v (π 1)) (v (π 2)) (v (π 3)) n =
      sigma4 q (v 0) (v 1) (v 2) (v 3) n := by
  rw [← integral_contQHermite_mul_askeyWilsonDensity hq (hv (π 0)) (hv (π 1)) (hv (π 2))
      (hv (π 3)) n,
    ← integral_contQHermite_mul_askeyWilsonDensity hq (hv 0) (hv 1) (hv 2) (hv 3) n]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [askeyWilsonDensity_comp_perm]

private lemma mvPolynomial_real_eq_zero_of_eval_Ioo :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ),
      (∀ x : Fin k → ℝ, (∀ i : Fin k, x i ∈ Set.Ioo (0 : ℝ) 1) →
        MvPolynomial.eval x p = 0) →
      p = 0
  | 0, p, h => by
    have hp0 : MvPolynomial.eval (fun i : Fin 0 ↦ Fin.elim0 i) p = 0 :=
      h (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eval_C] at hp0
    rw [MvPolynomial.eq_C_of_isEmpty p, hp0, map_zero]
  | k + 1, p, h => by
    have hcoeff : ∀ i : ℕ, (MvPolynomial.finSuccEquiv ℝ k p).coeff i = 0 := by
      have hsub : ∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Ioo (0 : ℝ) 1) →
          Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv ℝ k p) = 0 := by
        intro x hx
        refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
        refine (Set.Ioo_infinite (zero_lt_one' ℝ)).mono fun y hy ↦ ?_
        change Polynomial.eval y (Polynomial.map (MvPolynomial.eval x)
          (MvPolynomial.finSuccEquiv ℝ k p)) = 0
        rw [← MvPolynomial.eval_eq_eval_mv_eval']
        exact h (Fin.cons y x) (Fin.cases hy hx)
      intro i
      refine mvPolynomial_real_eq_zero_of_eval_Ioo _ ?_
      intro x hx
      rw [← MvPolynomial.coeff_eval_eq_eval_coeff, hsub x hx, Polynomial.coeff_zero]
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by
      rw [map_zero]
      exact AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext hcoeff))

private lemma mvPolynomial_eq_zero_of_eval_Ioo {R : Type*} [CommRing R]
    (f : R →+* ℝ) (hf : Function.Injective f) {k : ℕ} (p : MvPolynomial (Fin k) R)
    (h : ∀ x : Fin k → ℝ, (∀ i : Fin k, x i ∈ Set.Ioo (0 : ℝ) 1) →
      MvPolynomial.eval x (MvPolynomial.map f p) = 0) :
    p = 0 :=
  MvPolynomial.map_injective f hf
    ((mvPolynomial_real_eq_zero_of_eval_Ioo (MvPolynomial.map f p) h).trans
      (map_zero (MvPolynomial.map f)).symm)

private noncomputable def sigma4Cleared {R : Type*} [CommRing R] (q a b c d : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n j * TauCeti.qPochhammer (b * d) q j *
      TauCeti.qPochhammer (a * b * c * d * q ^ j) q (n - j) *
      symQPoly q ![b, d] (n - j) *
      ∑ k ∈ Finset.range (j + 1),
        QAnalogue.qBinom q j k * TauCeti.qPochhammer (c * b) q k * a ^ k *
          TauCeti.qPochhammer (a * d) q (j - k) * c ^ (j - k)

private lemma map_sigma4Cleared {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q a b c d : R) (n : ℕ) :
    f (sigma4Cleared q a b c d n) = sigma4Cleared (f q) (f a) (f b) (f c) (f d) n := by
  have hvec : f ∘ ![b, d] = ![f b, f d] := by funext i; fin_cases i <;> rfl
  simp [sigma4Cleared, QAnalogue.map_qBinom, TauCeti.map_qPochhammer, map_symQPoly, hvec]

private lemma sigma4Cleared_eq_qPochhammer_mul_sigma4 {K : Type*} [Field K] (q a b c d : K)
    {n : ℕ} (hden : TauCeti.qPochhammer (a * b * c * d) q n ≠ 0) :
    sigma4Cleared q a b c d n = TauCeti.qPochhammer (a * b * c * d) q n * sigma4 q a b c d n := by
  rw [sigma4Cleared, sigma4_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsplit : TauCeti.qPochhammer (a * b * c * d) q n =
      TauCeti.qPochhammer (a * b * c * d) q j *
        TauCeti.qPochhammer (a * b * c * d * q ^ j) q (n - j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hjn]
    exact TauCeti.qPochhammer_add (a * b * c * d) q j (n - j)
  have hjne : TauCeti.qPochhammer (a * b * c * d) q j ≠ 0 :=
    left_ne_zero_of_mul (hsplit ▸ hden)
  have hcancel : TauCeti.qPochhammer (a * b * c * d) q j *
      (TauCeti.qPochhammer (b * d) q j / TauCeti.qPochhammer (a * b * c * d) q j) =
      TauCeti.qPochhammer (b * d) q j :=
    mul_div_cancel₀ _ hjne
  rw [hsplit]
  conv_lhs => rw [← hcancel]
  ring

/-- Full $\mathfrak{S}_4$-permutation symmetry of $\sigma_n^{(4)}(a, b, c, d \mid q)$ in any
commutative field `K` whenever the finite $q$-Pochhammer denominator $(a b c d; q)_n \ne 0$. -/
theorem sigma4_comp_perm {K : Type*} [Field K] (q : K) (v : Fin 4 → K) (π : Equiv.Perm (Fin 4))
    {n : ℕ} (hden : TauCeti.qPochhammer (v 0 * v 1 * v 2 * v 3) q n ≠ 0) :
    sigma4 q (v (π 0)) (v (π 1)) (v (π 2)) (v (π 3)) n = sigma4 q (v 0) (v 1) (v 2) (v 3) n := by
  let P : MvPolynomial (Fin 5) ℤ :=
    sigma4Cleared (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
        (MvPolynomial.X 4) n -
      sigma4Cleared (MvPolynomial.X 0)
        (MvPolynomial.X (π 0).succ) (MvPolynomial.X (π 1).succ) (MvPolynomial.X (π 2).succ)
        (MvPolynomial.X (π 3).succ) n
  have hP0 : P = 0 := by
    refine mvPolynomial_eq_zero_of_eval_Ioo (Int.castRingHom ℝ) Int.cast_injective P ?_
    intro x hx
    have hq : |x 0| < 1 := abs_lt.mpr ⟨by linarith [(hx 0).1], (hx 0).2⟩
    let w : Fin 4 → ℝ := fun i ↦ x i.succ
    have hw : ∀ i : Fin 4, |w i| < 1 := fun i ↦
      abs_lt.mpr ⟨by linarith [(hx i.succ).1], (hx i.succ).2⟩
    have hdenR : TauCeti.qPochhammer (w 0 * w 1 * w 2 * w 3) (x 0) n ≠ 0 := by
      have hw4 : |w 0 * w 1 * w 2 * w 3| < 1 := by
        rw [show w 0 * w 1 * w 2 * w 3 = (w 0 * w 1) * (w 2 * w 3) by ring]
        exact abs_mul_lt_one (abs_mul_lt_one (hw 0) (hw 1)) (abs_mul_lt_one (hw 2) (hw 3))
      exact (qPochhammer_pos_of_abs_lt_one hq hw4 n).ne'
    have hprod_w : w (π 0) * w (π 1) * w (π 2) * w (π 3) = w 0 * w 1 * w 2 * w 3 := by
      simpa only [Fin.prod_univ_four, mul_assoc] using Equiv.prod_comp π w
    have hP_eval :
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P) =
          sigma4Cleared (x 0) (w 0) (w 1) (w 2) (w 3) n -
            sigma4Cleared (x 0) (w (π 0)) (w (π 1)) (w (π 2)) (w (π 3)) n := by
      dsimp only [P]
      simp only [map_sub, map_sigma4Cleared, MvPolynomial.map_X, MvPolynomial.eval_X]
      rfl
    rw [hP_eval, sigma4Cleared_eq_qPochhammer_mul_sigma4 _ _ _ _ _ hdenR,
      sigma4Cleared_eq_qPochhammer_mul_sigma4 _ _ _ _ _ (hprod_w ▸ hdenR), hprod_w,
      sigma4_comp_perm_real hq w hw π n, sub_self]
  let φ : MvPolynomial (Fin 5) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons q v)
  have hval0 : φ P = 0 := by
    rw [hP0, map_zero]
  have heval_eq :
      φ P =
        sigma4Cleared q (v 0) (v 1) (v 2) (v 3) n -
          sigma4Cleared q (v (π 0)) (v (π 1)) (v (π 2)) (v (π 3)) n := by
    dsimp only [P, φ]
    simp only [map_sub, map_sigma4Cleared, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    rfl
  have hcl :
      sigma4Cleared q (v (π 0)) (v (π 1)) (v (π 2)) (v (π 3)) n =
        sigma4Cleared q (v 0) (v 1) (v 2) (v 3) n := by
    rw [heval_eq] at hval0
    exact (sub_eq_zero.mp hval0).symm
  have hprod_v : v (π 0) * v (π 1) * v (π 2) * v (π 3) = v 0 * v 1 * v 2 * v 3 := by
    simpa only [Fin.prod_univ_four, mul_assoc] using Equiv.prod_comp π v
  rw [sigma4Cleared_eq_qPochhammer_mul_sigma4 _ _ _ _ _ (hprod_v ▸ hden),
    sigma4Cleared_eq_qPochhammer_mul_sigma4 _ _ _ _ _ hden, hprod_v] at hcl
  exact mul_left_cancel₀ hden hcl

/-- Full $\mathfrak{S}_4$-permutation symmetry of $\sigma_n^{(4)}(a, b, c, d \mid q)$ over
$\mathbb{R}$ when $|q| < 1$ and $|v_i| < 1$ (without an explicit denominator nonvanishing
hypothesis). -/
theorem sigma4_comp_perm_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (v : Fin 4 → ℝ)
    (hv : ∀ i : Fin 4, |v i| < 1) (π : Equiv.Perm (Fin 4)) (n : ℕ) :
    sigma4 q (v (π 0)) (v (π 1)) (v (π 2)) (v (π 3)) n = sigma4 q (v 0) (v 1) (v 2) (v 3) n :=
  sigma4_comp_perm_real hq v hv π n

/-- Total integral normalization of the Askey--Wilson density:
$\int_{-1}^1 f_{AW}(x \mid a, b, c, d, q) \, dx = 1$ for $|q| < 1$ and $|a|, |b|, |c|, |d| < 1$. -/
theorem integral_askeyWilsonDensity {q a b c d : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hc : |c| < 1) (hd : |d| < 1) :
    (∫ x in (-1 : ℝ)..1, askeyWilsonDensity q a b c d x) = 1 := by
  have h0 := integral_contQHermite_mul_askeyWilsonDensity hq ha hb hc hd 0
  simpa using h0

/-- Evaluation of the Askey--Wilson integral: for $|q| < 1$ and $|a|, |b|, |c|, |d| < 1$,
$\frac{1}{2 \pi} \int_{-1}^1 \frac{1}{\sqrt{1 - x^2}} \prod_{k = 0}^\infty
\frac{l(x \mid q^k)}{v(x \mid a q^k) v(x \mid b q^k) v(x \mid c q^k) v(x \mid d q^k)} \, dx =
\frac{(a b c d; q)_\infty}{(q, a b, a c, a d, b c, b d, c d; q)_\infty}$. -/
theorem askeyWilson_integral {q a b c d : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1)
    (hc : |c| < 1) (hd : |d| < 1) :
    (1 / (2 * Real.pi)) *
        ∫ x in (-1 : ℝ)..1,
          (1 / Real.sqrt (1 - x ^ 2)) *
            ∏' k : ℕ,
              lFactor x (q ^ k) /
                (vFactor x (a * q ^ k) * vFactor x (b * q ^ k) * vFactor x (c * q ^ k) *
                  vFactor x (d * q ^ k)) =
      TauCeti.qPochhammerInf (a * b * c * d) q /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a * b) q *
          TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (a * d) q *
          TauCeti.qPochhammerInf (b * c) q * TauCeti.qPochhammerInf (b * d) q *
          TauCeti.qPochhammerInf (c * d) q) := by
  have hab := abs_mul_lt_one ha hb
  have hac := abs_mul_lt_one ha hc
  have had := abs_mul_lt_one ha hd
  have hbc := abs_mul_lt_one hb hc
  have hbd := abs_mul_lt_one hb hd
  have hcd := abs_mul_lt_one hc hd
  have habcd : |a * b * c * d| < 1 := by
    rw [show a * b * c * d = (a * b) * (c * d) by ring]
    exact abs_mul_lt_one hab hcd
  have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    (qPochhammerInf_pos_of_abs_lt_one hq hq).ne'
  have hab_ne : TauCeti.qPochhammerInf (a * b) q ≠ 0 :=
    (qPochhammerInf_pos_of_abs_lt_one hq hab).ne'
  have hac_ne : TauCeti.qPochhammerInf (a * c) q ≠ 0 :=
    (qPochhammerInf_pos_of_abs_lt_one hq hac).ne'
  have had_ne : TauCeti.qPochhammerInf (a * d) q ≠ 0 :=
    (qPochhammerInf_pos_of_abs_lt_one hq had).ne'
  have hbc_ne : TauCeti.qPochhammerInf (b * c) q ≠ 0 :=
    (qPochhammerInf_pos_of_abs_lt_one hq hbc).ne'
  have hbd_ne : TauCeti.qPochhammerInf (b * d) q ≠ 0 :=
    (qPochhammerInf_pos_of_abs_lt_one hq hbd).ne'
  have hcd_ne : TauCeti.qPochhammerInf (c * d) q ≠ 0 :=
    (qPochhammerInf_pos_of_abs_lt_one hq hcd).ne'
  have habcd_ne : TauCeti.qPochhammerInf (a * b * c * d) q ≠ 0 :=
    (qPochhammerInf_pos_of_abs_lt_one hq habcd).ne'
  let P : ℝ :=
    TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
        TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
        TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q /
      TauCeti.qPochhammerInf (a * b * c * d) q
  have hP_ne : P ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hab_ne hac_ne) had_ne)
        hbc_ne) hbd_ne) hcd_ne) habcd_ne
  let gAW : ℝ → ℝ := fun x ↦
    (1 / (2 * Real.pi * Real.sqrt (1 - x ^ 2))) *
      ∏' k : ℕ,
        lFactor x (q ^ k) /
          (vFactor x (a * q ^ k) * vFactor x (b * q ^ k) * vFactor x (c * q ^ k) *
            vFactor x (d * q ^ k))
  have hpoint : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      askeyWilsonDensity q a b c d x = P * TauCeti.qPochhammerInf q q * gAW x := by
    intro x hx
    have hxabs : |x| < 1 := abs_lt.mpr hx
    have hml : Multipliable fun k : ℕ ↦ lFactor x (q ^ k) :=
      (HasProd.prod_range_mul (f := fun k : ℕ ↦ lFactor x (q ^ k)) (k := 1)
        (hasProd_lFactor_succ hq hxabs.le)).multipliable
    have hma : Multipliable fun k : ℕ ↦ vFactor x (a * q ^ k) :=
      (hasProd_vFactor (t := a) hq hxabs.le).multipliable
    have hmb : Multipliable fun k : ℕ ↦ vFactor x (b * q ^ k) :=
      (hasProd_vFactor (t := b) hq hxabs.le).multipliable
    have hmc : Multipliable fun k : ℕ ↦ vFactor x (c * q ^ k) :=
      (hasProd_vFactor (t := c) hq hxabs.le).multipliable
    have hmd : Multipliable fun k : ℕ ↦ vFactor x (d * q ^ k) :=
      (hasProd_vFactor (t := d) hq hxabs.le).multipliable
    have hp_ne : ∀ {t : ℝ}, |t| < 1 → (∏' k : ℕ, vFactor x (t * q ^ k)) ≠ 0 := fun {t} ht ↦ by
      have harg : ‖(t : ℂ) * Complex.exp (Real.arccos x * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact ht
      rw [(hasProd_vFactor (t := t) hq hxabs.le).tprod_eq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
        (by rwa [Complex.norm_real, Real.norm_eq_abs]) harg))
    have hm_abcd : Multipliable fun k : ℕ ↦
        vFactor x (a * q ^ k) * vFactor x (b * q ^ k) * vFactor x (c * q ^ k) *
          vFactor x (d * q ^ k) :=
      ((hma.mul hmb).mul hmc).mul hmd
    have hp_abcd :
        (∏' k : ℕ, vFactor x (a * q ^ k) * vFactor x (b * q ^ k) *
            vFactor x (c * q ^ k) * vFactor x (d * q ^ k)) =
          (∏' k : ℕ, vFactor x (a * q ^ k)) * (∏' k : ℕ, vFactor x (b * q ^ k)) *
            (∏' k : ℕ, vFactor x (c * q ^ k)) * (∏' k : ℕ, vFactor x (d * q ^ k)) := by
      rw [((hma.mul hmb).mul hmc).tprod_mul hmd, (hma.mul hmb).tprod_mul hmc, hma.tprod_mul hmb]
    have hp_abcd_ne :
        (∏' k : ℕ, vFactor x (a * q ^ k) * vFactor x (b * q ^ k) *
            vFactor x (c * q ^ k) * vFactor x (d * q ^ k)) ≠ 0 := by
      rw [hp_abcd]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hp_ne ha) (hp_ne hb)) (hp_ne hc)) (hp_ne hd)
    have hdiv_tprod :
        (∏' k : ℕ, lFactor x (q ^ k) /
            (vFactor x (a * q ^ k) * vFactor x (b * q ^ k) * vFactor x (c * q ^ k) *
              vFactor x (d * q ^ k))) =
          (∏' k : ℕ, lFactor x (q ^ k)) /
            ((∏' k : ℕ, vFactor x (a * q ^ k)) * (∏' k : ℕ, vFactor x (b * q ^ k)) *
              (∏' k : ℕ, vFactor x (c * q ^ k)) * (∏' k : ℕ, vFactor x (d * q ^ k))) := by
      rw [hml.tprod_div₀ hm_abcd hp_abcd_ne, hp_abcd]
    dsimp only [gAW]
    rw [hdiv_tprod, askeyWilsonDensity_def, qHermiteDensity_eq_div_sqrt_mul_tprod hq hxabs,
      qHermiteKernel_eq_inv_tprod hq ha hxabs.le, qHermiteKernel_eq_inv_tprod hq hb hxabs.le,
      qHermiteKernel_eq_inv_tprod hq hc hxabs.le, qHermiteKernel_eq_inv_tprod hq hd hxabs.le]
    dsimp only [P]
    ring
  have hint_eq :
      (∫ x in (-1 : ℝ)..1, askeyWilsonDensity q a b c d x) =
        ∫ x in (-1 : ℝ)..1, P * TauCeti.qPochhammerInf q q * gAW x := by
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : (-1 : ℝ) ≤ 1 := by norm_num
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_)
      (MeasureTheory.measure_union_null (MeasureTheory.measure_singleton (-1 : ℝ))
        (MeasureTheory.measure_singleton (1 : ℝ)))
    simp only [Set.mem_ofPred_eq, not_imp] at hx
    rcases hx with ⟨hxu, hne⟩
    rw [Set.uIoc_of_le h1] at hxu
    rcases eq_or_lt_of_le hxu.2 with rfl | hx1
    · exact Or.inr rfl
    · exfalso
      exact hne (hpoint x ⟨hxu.1, hx1⟩)
  have hint_factor :
      (∫ x in (-1 : ℝ)..1, gAW x) =
        (1 / (2 * Real.pi)) *
          ∫ x in (-1 : ℝ)..1,
            (1 / Real.sqrt (1 - x ^ 2)) *
              ∏' k : ℕ,
                lFactor x (q ^ k) /
                  (vFactor x (a * q ^ k) * vFactor x (b * q ^ k) * vFactor x (c * q ^ k) *
                    vFactor x (d * q ^ k)) := by
    have hpt : ∀ x : ℝ, gAW x = (1 / (2 * Real.pi)) *
        ((1 / Real.sqrt (1 - x ^ 2)) *
          ∏' k : ℕ,
            lFactor x (q ^ k) /
              (vFactor x (a * q ^ k) * vFactor x (b * q ^ k) * vFactor x (c * q ^ k) *
                vFactor x (d * q ^ k))) := fun x ↦ by
      dsimp only [gAW]
      ring
    simp_rw [hpt]
    exact intervalIntegral.integral_const_mul _ _
  have htot := integral_askeyWilsonDensity hq ha hb hc hd
  rw [hint_eq, intervalIntegral.integral_const_mul, hint_factor] at htot
  have hmul_eq :
      1 = P * TauCeti.qPochhammerInf q q *
        ((1 / (2 * Real.pi)) *
          ∫ x in (-1 : ℝ)..1,
            (1 / Real.sqrt (1 - x ^ 2)) *
              ∏' k : ℕ,
                lFactor x (q ^ k) /
                  (vFactor x (a * q ^ k) * vFactor x (b * q ^ k) * vFactor x (c * q ^ k) *
                    vFactor x (d * q ^ k))) :=
    htot.symm
  have hdiv :
      (1 / (2 * Real.pi)) *
          ∫ x in (-1 : ℝ)..1,
            (1 / Real.sqrt (1 - x ^ 2)) *
              ∏' k : ℕ,
                lFactor x (q ^ k) /
                  (vFactor x (a * q ^ k) * vFactor x (b * q ^ k) * vFactor x (c * q ^ k) *
                    vFactor x (d * q ^ k)) =
        (P * TauCeti.qPochhammerInf q q)⁻¹ := by
    refine mul_left_cancel₀ (mul_ne_zero hP_ne hqinf) ?_
    rw [mul_inv_cancel₀ (mul_ne_zero hP_ne hqinf), ← hmul_eq]
  rw [hdiv]
  dsimp only [P]
  field_simp [hqinf, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne, habcd_ne]

/-- Concrete non-degenerate joint evaluation and strict-positivity check for the Askey--Wilson
density expansion, the Askey--Wilson integral, and $\mathfrak{S}_4$-reversal symmetry of
$\sigma_2^{(4)}$ at $(q, a, b, c, d, x) = (1/3, 1/2, -1/3, 1/4, -1/5, 1/2)$. -/
theorem askeyWilson_integral_concrete_pos :
    0 < askeyWilsonDensity (1 / 3) (1 / 2) (-1 / 3) (1 / 4) (-1 / 5) (1 / 2) ∧
      HasSum
        (fun n : ℕ ↦
          sigma4 (1 / 3 : ℝ) (1 / 2) (-1 / 3) (1 / 4) (-1 / 5) n /
            TauCeti.qPochhammer (1 / 3) (1 / 3) n *
            contQHermite (1 / 3) (1 / 2) n *
            qHermiteDensity (1 / 3) (1 / 2))
        (askeyWilsonDensity (1 / 3) (1 / 2) (-1 / 3) (1 / 4) (-1 / 5) (1 / 2)) ∧
      0 < (1 / (2 * Real.pi)) *
        ∫ x in (-1 : ℝ)..1,
          (1 / Real.sqrt (1 - x ^ 2)) *
            ∏' k : ℕ,
              lFactor x ((1 / 3 : ℝ) ^ k) /
                (vFactor x ((1 / 2 : ℝ) * (1 / 3) ^ k) *
                  vFactor x ((-1 / 3 : ℝ) * (1 / 3) ^ k) *
                  vFactor x ((1 / 4 : ℝ) * (1 / 3) ^ k) *
                  vFactor x ((-1 / 5 : ℝ) * (1 / 3) ^ k)) ∧
      sigma4 (1 / 3 : ℝ) (-1 / 5) (1 / 4) (-1 / 3) (1 / 2) 2 =
        sigma4 (1 / 3 : ℝ) (1 / 2) (-1 / 3) (1 / 4) (-1 / 5) 2 := by
  have hq : |(1 / 3 : ℝ)| < 1 := by norm_num
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hb : |(-1 / 3 : ℝ)| < 1 := by norm_num
  have hc : |(1 / 4 : ℝ)| < 1 := by norm_num
  have hd : |(-1 / 5 : ℝ)| < 1 := by norm_num
  have hx : |(1 / 2 : ℝ)| < 1 := by norm_num
  refine ⟨askeyWilsonDensity_pos hq ha hb hc hd hx,
    hasSum_askeyWilsonDensity hq ha hb hc hd hx.le, ?_, ?_⟩
  · rw [askeyWilson_integral hq ha hb hc hd]
    exact div_pos
      (qPochhammerInf_pos_of_abs_lt_one hq (by norm_num))
      (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        (qPochhammerInf_pos_of_abs_lt_one hq hq)
        (qPochhammerInf_pos_of_abs_lt_one hq (by norm_num)))
        (qPochhammerInf_pos_of_abs_lt_one hq (by norm_num)))
        (qPochhammerInf_pos_of_abs_lt_one hq (by norm_num)))
        (qPochhammerInf_pos_of_abs_lt_one hq (by norm_num)))
        (qPochhammerInf_pos_of_abs_lt_one hq (by norm_num)))
        (qPochhammerInf_pos_of_abs_lt_one hq (by norm_num)))
  · let v : Fin 4 → ℝ := ![1 / 2, -1 / 3, 1 / 4, -1 / 5]
    have hv : ∀ i : Fin 4, |v i| < 1 := fun i ↦ by
      fin_cases i <;> dsimp [v] <;> norm_num
    let π : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    have hπ0 : π 0 = 3 := by decide
    have hπ1 : π 1 = 2 := by decide
    have hπ2 : π 2 = 1 := by decide
    have hπ3 : π 3 = 0 := by decide
    have hsym := sigma4_comp_perm_of_abs_lt_one hq v hv π 2
    rw [hπ0, hπ1, hπ2, hπ3] at hsym
    exact hsym

end AskeyWilson

end Papers.arxiv_1112_4830
