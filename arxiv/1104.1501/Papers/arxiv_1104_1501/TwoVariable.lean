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

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Analytic Apostol–Genocchi Series, Quadratic Numbers, and Two-Variable Polynomials

This module formalizes the complex analytic generating series of higher-order Apostol–Genocchi
polynomials, the quadratic-exponential Apostol–Genocchi numbers and their two-parameter extension
from Section 1, and the two-variable Hermite–Apostol–Genocchi polynomials and odd multiplication
identities from Section 4 of Hassan Jolany and Hesam Sharifi, *"Some results for the
Apostol-Genocchi polynomials of higher order"* (`arXiv:1104.1501v1`), building on
`PaperLib.NumberTheory.BernoulliPolynomial`.

## Main declarations

- `exists_pos_hasSum_apostolGenocchi`, `exists_pos_hasSum_apostolGenocchiNumber`,
  `hasSum_apostolGenocchi_one`, `Complex.exp_pi_mul_I_add_one_and_norm_lt_two_pi`,
  `not_summable_apostolGenocchi_one_of_pi_lt_norm`: complex generating series and disk sharpness
- `quadApostolGenocchiNumber`, `PowerSeries.quadApostolGenocchiSeries`,
  `PowerSeries.mul_quadApostolGenocchiSeries`, `quadApostolGenocchiParam`,
  `PowerSeries.quadApostolGenocchiParamSeries`, `PowerSeries.mul_quadApostolGenocchiParamSeries`,
  `quadApostolGenocchiNumber_one_three`: quadratic-exponential Apostol–Genocchi numbers and EGFs
- `PowerSeries.hermiteApostolGenocchiSeries`, `PowerSeries.mul_hermiteApostolGenocchiSeries`,
  `PowerSeries.mul_hermiteApostolGenocchiSeries_of_odd`, `hermiteApostolGenocchiPoly`,
  `hermiteApostolGenocchiPoly_zero_right`, `hermiteApostolGenocchiPoly_eq_sum`
- `unnormalizedHermiteGenocchi`, `hermiteApostolGenocchiPoly_eq_factorial_mul_unnormalized`,
  `counterexample_thm41_unnormalized`, `hermiteApostolGenocchiPoly_mul_of_odd`,
  `hermiteApostolGenocchiPoly_mul_of_odd_unnormalized`, `hermiteApostolGenocchiPoly_mul_of_odd_Ioi`,
  `hermiteApostolGenocchiPoly_mul_sq_of_odd`, `unnormalizedHermiteGenocchi_mul_sq_of_odd`,
  `hermiteApostolGenocchiPoly_one_three_one_two`, `hermiteApostolGenocchiPoly_one_three_three_two`

## Source correspondence

- `arXiv:1104.1501v1`, Section 1 (`main.tex:232-276`, pp. 3–4):
  `exists_pos_hasSum_apostolGenocchi`, `exists_pos_hasSum_apostolGenocchiNumber`,
  `hasSum_apostolGenocchi_one`, `Complex.exp_pi_mul_I_add_one_and_norm_lt_two_pi`,
  `not_summable_apostolGenocchi_one_of_pi_lt_norm`, `quadApostolGenocchiNumber`,
  `PowerSeries.quadApostolGenocchiSeries`, `PowerSeries.mul_quadApostolGenocchiSeries`,
  `quadApostolGenocchiParam`, `quadApostolGenocchiParam_one_one`,
  `PowerSeries.quadApostolGenocchiParamSeries`, `PowerSeries.mul_quadApostolGenocchiParamSeries`,
  `quadApostolGenocchiNumber_one_three`
- `arXiv:1104.1501v1`, Section 4 (`main.tex:662-702`, pp. 10–11):
  - Two-variable definitions (`main.tex:677,693`): `PowerSeries.hermiteApostolGenocchiSeries`,
    `PowerSeries.mul_hermiteApostolGenocchiSeries`,
    `PowerSeries.mul_hermiteApostolGenocchiSeries_of_odd`, `hermiteApostolGenocchiPoly`,
    `hermiteApostolGenocchiPoly_zero_right`, `hermiteApostolGenocchiPoly_eq_sum`,
    `unnormalizedHermiteGenocchi`, `hermiteApostolGenocchiPoly_eq_factorial_mul_unnormalized`
  - Theorem 4.1 (`main.tex:671-674`): `counterexample_thm41_unnormalized`,
    `hermiteApostolGenocchiPoly_mul_of_odd`, `hermiteApostolGenocchiPoly_mul_of_odd_unnormalized`,
    `hermiteApostolGenocchiPoly_mul_of_odd_Ioi`, `hermiteApostolGenocchiPoly_one_three_one_two`,
    `hermiteApostolGenocchiPoly_one_three_three_two`
  - Remark 4.2 (`main.tex:699-702`): `hermiteApostolGenocchiPoly_mul_sq_of_odd`,
    `unnormalizedHermiteGenocchi_mul_sq_of_odd`

## Formalization notes

- Section 1 (p. 3) parenthetically writes $|z| < 2\pi$ when $\lambda = 1$ for
  $\frac{2 z e^{x z}}{\lambda e^z + 1} = \sum_{n=0}^\infty G_n(x; \lambda)\frac{z^n}{n!}$; since
  $e^{\pi i} + 1 = 0$ with $\|\pi i\| = \pi < 2\pi$, the sharp open disk at $\lambda = 1$ is
  $\|z\| < \pi$ (`hasSum_apostolGenocchi_one`, `Complex.exp_pi_mul_I_add_one_and_norm_lt_two_pi`,
  `not_summable_apostolGenocchi_one_of_pi_lt_norm`).
- Section 4 (pp. 10–11, Theorem 4.1) defines $G_n(x, y, \lambda)$ via
  $\sum_{n=0}^\infty G_n(x, y, \lambda)\frac{t^n}{n!} = \frac{2 t e^{x t + y t^2}}{\lambda e^t + 1}$
  (`hermiteApostolGenocchiPoly`), whose sum carries $n!$ (`hermiteApostolGenocchiPoly_eq_sum`),
  while ${}_{H}G_n(x, y, \lambda)$ omits $n!$ (`unnormalizedHermiteGenocchi`); at $x = y = 1$,
  $m = p = \lambda = 1$, $n = 2$, the un-normalized right-hand side is $1/2 \neq 1$
  (`counterexample_thm41_unnormalized`). Retaining $n!$ gives Theorem 4.1
  (`hermiteApostolGenocchiPoly_mul_of_odd`, `hermiteApostolGenocchiPoly_mul_of_odd_unnormalized`),
  and Remark 4.2 ($p = m^2$) holds verbatim under both (`hermiteApostolGenocchiPoly_mul_sq_of_odd`,
  `unnormalizedHermiteGenocchi_mul_sq_of_odd`).
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_1104_1501

/-! ### 1. Formal quadratic-substitution helpers -/

section PowerSeriesSubstSqHelpers
open PowerSeries

private lemma coeff_subst_C_mul_X_sq {R : Type*} [CommRing R] (f : R⟦X⟧) (c : R) (m : ℕ) :
    coeff m (f.subst (C c * X ^ 2)) = if m % 2 = 0 then c ^ (m / 2) * coeff (m / 2) f else 0 := by
  rw [coeff_subst_eq_sum_range f (by simp) m]
  have hterm : ∀ s : ℕ, coeff s f • coeff m ((C c * X ^ 2) ^ s) =
      if m = 2 * s then c ^ s * coeff s f else 0 := fun s ↦ by
    rw [smul_eq_mul, mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with h <;> ring
  simp_rw [hterm]; split_ifs with heven
  · rw [sum_eq_single (m / 2)]
    · exact ite_eq_left (by omega)
    · exact fun _ _ _ ↦ ite_eq_right (by omega)
    · exact fun hmem ↦ absurd (mem_range.mpr (by omega)) hmem
  · exact sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)

private lemma coeff_mul_subst_C_mul_X_sq {R : Type*} [CommRing R] (g f : R⟦X⟧) (c : R) (n : ℕ) :
    coeff n (g * f.subst (C c * X ^ 2)) =
      ∑ s ∈ range (n / 2 + 1), coeff (n - 2 * s) g * (c ^ s * coeff s f) := by
  rw [coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [Prod.snd_swap, Prod.fst_swap, coeff_subst_C_mul_X_sq, mul_ite, mul_zero, ← sum_filter]
  refine sum_nbij' (fun m ↦ m / 2) (fun s ↦ 2 * s) ?_ ?_ ?_ (fun _ _ ↦ by omega) ?_
  · intro m hm; rw [mem_filter, mem_range] at hm; exact mem_range.mpr (by omega)
  · intro s hs; rw [mem_range] at hs; exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  · intro m hm; rw [mem_filter] at hm; omega
  · intro m hm; rw [mem_filter] at hm; rw [show 2 * (m / 2) = m by omega]

private lemma rescale_subst_C_mul_X_sq {R : Type*} [CommRing R] (a c : R) (f : R⟦X⟧) :
    rescale a (f.subst (C c * X ^ 2)) = f.subst (C (a ^ 2 * c) * X ^ 2) := by
  ext m; rw [coeff_rescale, coeff_subst_C_mul_X_sq, coeff_subst_C_mul_X_sq]; split_ifs with hm
  · rw [show a ^ m = (a ^ 2) ^ (m / 2) by rw [← pow_mul, show 2 * (m / 2) = m by omega],
      mul_pow, mul_assoc]
  · rw [mul_zero]

end PowerSeriesSubstSqHelpers

/-! ### 2. Analytic complex generating series of higher-order Apostol–Genocchi polynomials -/

section AnalyticApostolGenocchi
open Complex Filter Finset Topology
open scoped NNReal ENNReal PowerSeries

private noncomputable def taylorZero (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)

private lemma taylorZero_congr {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 0] f₂) :
    taylorZero f₁ = taylorZero f₂ := by
  ext n; simp only [taylorZero, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]

private lemma taylorZero_const (c : ℂ) : taylorZero (fun _ ↦ c) = PowerSeries.C c := by
  ext (_ | n) <;> simp [taylorZero, PowerSeries.coeff_succ_C, iteratedDeriv_const]

private lemma taylorZero_id : taylorZero (fun z ↦ z) = PowerSeries.X := by
  ext (_ | _ | n) <;>
    simp [taylorZero, PowerSeries.coeff_X, iteratedDeriv_succ', deriv_id'', iteratedDeriv_const]

private lemma taylorZero_exp_mul (a : ℂ) :
    taylorZero (fun z ↦ Complex.exp (a * z)) = PowerSeries.rescale a (PowerSeries.exp ℂ) := by
  ext n; rw [taylorZero, PowerSeries.coeff_mk, iteratedDeriv_cexp_const_mul]; dsimp only
  rw [mul_zero, Complex.exp_zero, mul_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_eq_smul_one, one_div, Rat.smul_one_eq_cast, Rat.cast_inv, Rat.cast_natCast,
    div_eq_mul_inv]

private lemma taylorZero_add {f₁ f₂ : ℂ → ℂ} (hf₁ : AnalyticAt ℂ f₁ 0)
    (hf₂ : AnalyticAt ℂ f₂ 0) :
    taylorZero (fun z ↦ f₁ z + f₂ z) = taylorZero f₁ + taylorZero f₂ := by
  ext n
  have h1 : ContDiffAt ℂ (n : WithTop ℕ∞) f₁ 0 := hf₁.contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ (n : WithTop ℕ∞) f₂ 0 := hf₂.contDiffAt.of_le le_top
  have hadd := iteratedDeriv_add h1 h2; rw [Pi.add_def] at hadd
  simp only [taylorZero, map_add, PowerSeries.coeff_mk, hadd, add_div]

private lemma taylorZero_mul {f₁ f₂ : ℂ → ℂ} (hf₁ : AnalyticAt ℂ f₁ 0)
    (hf₂ : AnalyticAt ℂ f₂ 0) :
    taylorZero (fun z ↦ f₁ z * f₂ z) = taylorZero f₁ * taylorZero f₂ := by
  ext n
  have h1 : ContDiffAt ℂ (n : WithTop ℕ∞) f₁ 0 := hf₁.contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ (n : WithTop ℕ∞) f₂ 0 := hf₂.contDiffAt.of_le le_top
  have hmul := iteratedDeriv_mul h1 h2; rw [Pi.mul_def] at hmul
  rw [taylorZero, PowerSeries.coeff_mk, hmul, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range_succ_iff] at hi; simp only [taylorZero, PowerSeries.coeff_mk]
  have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = (n.factorial : ℂ) :=
    mod_cast Nat.choose_mul_factorial_mul_factorial hi
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))]
  linear_combination iteratedDeriv i f₁ 0 * iteratedDeriv (n - i) f₂ 0 * hch

private lemma taylorZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (l : ℕ) :
    taylorZero (fun z ↦ f z ^ l) = taylorZero f ^ l := by
  induction l with
  | zero => simpa using taylorZero_const 1
  | succ l ih =>
    have hf_pow : AnalyticAt ℂ (fun z ↦ f z ^ l) 0 := hf.pow l
    rw [show (fun z ↦ f z ^ (l + 1)) = fun z ↦ (fun w ↦ f w ^ l) z * f z from
      funext fun _ ↦ pow_succ _ _, taylorZero_mul hf_pow hf, ih, pow_succ]

private lemma taylorZero_apostolKernel {lam : ℂ} (hlam : lam ≠ -1) :
    taylorZero (fun z ↦ 2 * z / (lam * Complex.exp z + 1)) =
      PowerSeries.apostolGenocchiKernel lam := by
  have h0 : lam * Complex.exp 0 + 1 ≠ 0 := by
    rw [Complex.exp_zero, mul_one]; exact fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  let κ : ℂ → ℂ := fun z ↦ 2 * z / (lam * Complex.exp z + 1)
  have hopen : IsOpen {z : ℂ | lam * Complex.exp z + 1 ≠ 0} :=
    isOpen_ne_fun ((Complex.continuous_exp.const_mul lam).add continuous_const) continuous_const
  have hd : DifferentiableOn ℂ κ {z : ℂ | lam * Complex.exp z + 1 ≠ 0} := fun z hz ↦
    ((differentiableAt_id.const_mul 2).div
      ((Complex.differentiableAt_exp.const_mul lam).add_const 1) hz).differentiableWithinAt
  have hκ_an : AnalyticAt ℂ κ 0 := (hd.analyticOnNhd hopen) 0 h0
  have hexp_an : AnalyticAt ℂ Complex.exp 0 := Complex.differentiable_exp.analyticAt 0
  have hlam_exp_an : AnalyticAt ℂ (fun z ↦ lam * Complex.exp z) 0 := analyticAt_const.mul hexp_an
  have ht := taylorZero_congr (Filter.eventually_of_mem (hopen.mem_nhds h0) fun z hz ↦
    mul_div_cancel₀ (2 * z) hz)
  have hexp_t : taylorZero Complex.exp = PowerSeries.exp ℂ := by
    simpa [one_mul, PowerSeries.rescale_one] using taylorZero_exp_mul 1
  have hden_t : taylorZero (fun z ↦ lam * Complex.exp z + 1) =
      PowerSeries.C lam * PowerSeries.exp ℂ + 1 := by
    rw [show (fun z ↦ lam * Complex.exp z + 1) = fun z ↦ (fun w ↦ lam * Complex.exp w) z + 1 from
      rfl, taylorZero_add hlam_exp_an analyticAt_const,
      taylorZero_mul (f₁ := fun _ ↦ lam) (f₂ := Complex.exp) analyticAt_const hexp_an,
      taylorZero_const, taylorZero_const, map_one, hexp_t]
  have hrhs_t : taylorZero (fun z ↦ 2 * z) = 2 * PowerSeries.X := by
    rw [taylorZero_mul (f₁ := fun _ ↦ (2 : ℂ)) (f₂ := fun z ↦ z) analyticAt_const analyticAt_id,
      taylorZero_const, map_ofNat, taylorZero_id]
  apply PowerSeries.eq_apostolGenocchiKernel_of_mul_eq
  rwa [taylorZero_mul (f₁ := fun z ↦ lam * Complex.exp z + 1) (f₂ := κ)
    (hlam_exp_an.add analyticAt_const) hκ_an, hden_t, hrhs_t] at ht

private lemma hasSum_of_differentiableOn_ball {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g {w : ℂ | ‖w‖ < R}) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ iteratedDeriv n g 0 * z ^ n / (n.factorial : ℂ)) (g z) := by
  let r : ℝ := (‖z‖ + R) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hzr : ‖z‖ < r := by dsimp only [r]; linarith
  have hdr : DifferentiableOn ℂ g (Metric.closedBall 0 r) :=
    hd.mono fun w hw ↦ lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ r)
      (by dsimp only [r]; linarith)
  let rnn : ℝ≥0 := ⟨r, hr0.le⟩
  have hfps := hdr.hasFPowerSeriesOnBall (by exact_mod_cast hr0 : (0 : ℝ≥0) < rnn)
  have hmem : z ∈ Metric.eball (0 : ℂ) rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hzr
  have hsum := hfps.hasSum hmem; rw [zero_add] at hsum; refine hsum.congr_fun fun n ↦ ?_
  have hfac := hfps.factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, prod_const_one, one_smul,
    nsmul_eq_mul] at hfac
  have hw : cauchyPowerSeries g 0 r n (fun _ ↦ z) =
      z ^ n * cauchyPowerSeries g 0 r n (fun _ ↦ (1 : ℂ)) := by
    conv_lhs => rw [show (fun _ : Fin n ↦ z) = fun _ ↦ z • (1 : ℂ) by ext; simp]
    rw [(cauchyPowerSeries g 0 r n).map_smul_univ]; simp
  rw [show (rnn : ℝ) = r from rfl] at hfac ⊢
  rw [hw]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  linear_combination z ^ n * hfac.symm

private lemma hasSum_apostolGenocchi_of_forall_ne_zero {lam : ℂ} {R : ℝ} (hR : 0 < R)
    (hne : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w + 1 ≠ 0) (l : ℕ) (x : ℂ) {z : ℂ}
    (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦
        Polynomial.aeval x (Polynomial.apostolGenocchi l lam n) * z ^ n / (n.factorial : ℂ))
      ((2 * z / (lam * Complex.exp z + 1)) ^ l * Complex.exp (x * z)) := by
  have hlam : lam ≠ -1 := fun h ↦ hne 0 (by simpa using hR) (by simp [h])
  let κ : ℂ → ℂ := fun w ↦ 2 * w / (lam * Complex.exp w + 1)
  have hdκ : DifferentiableOn ℂ κ {w : ℂ | ‖w‖ < R} := fun w hw ↦
    ((differentiableAt_id.const_mul 2).div
      ((Complex.differentiableAt_exp.const_mul lam).add_const 1) (hne w hw)).differentiableWithinAt
  have hκ_an : AnalyticAt ℂ κ 0 :=
    (hdκ.analyticOnNhd (isOpen_lt continuous_norm continuous_const)) 0 (by simpa using hR)
  let g : ℂ → ℂ := fun w ↦ κ w ^ l * Complex.exp (x * w)
  have hdg : DifferentiableOn ℂ g {w : ℂ | ‖w‖ < R} := fun w hw ↦
    ((hdκ w hw).pow l).mul ((differentiableAt_id.const_mul x).cexp.differentiableWithinAt)
  have htg : taylorZero g = PowerSeries.apostolGenocchiPoly l lam x := by
    rw [taylorZero_mul (f₁ := fun w ↦ κ w ^ l) (f₂ := fun w ↦ Complex.exp (x * w))
        (hκ_an.pow l) ((analyticAt_const.mul analyticAt_id).cexp),
      taylorZero_pow hκ_an l, taylorZero_apostolKernel hlam, taylorZero_exp_mul,
      PowerSeries.apostolGenocchiPoly_def]
  refine (hasSum_of_differentiableOn_ball hR hdg hz).congr_fun fun n ↦ ?_
  have hcn := congrArg (PowerSeries.coeff n) htg
  rw [taylorZero, PowerSeries.coeff_mk, PowerSeries.coeff_apostolGenocchiPoly] at hcn
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hideriv : iteratedDeriv n g 0 =
      Polynomial.aeval x (Polynomial.apostolGenocchi l lam n) := by
    field_simp [hfn] at hcn; linear_combination hcn
  rw [hideriv]

/-- For every $\lambda \neq -1$, $l \in \mathbb{N}$, and $x \in \mathbb{C}$, there exists $r > 0$
such that on $\|z\| < r$, $\lambda e^z + 1 \neq 0$ and the exponential generating series of
`Polynomial.apostolGenocchi l lam n` converges to
$\left(\frac{2z}{\lambda e^z + 1}\right)^l e^{xz}$. -/
theorem exists_pos_hasSum_apostolGenocchi {lam : ℂ} (hlam : lam ≠ -1) (l : ℕ) (x : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → lam * Complex.exp z + 1 ≠ 0 ∧
      HasSum (fun n : ℕ ↦
          Polynomial.aeval x (Polynomial.apostolGenocchi l lam n) * z ^ n / (n.factorial : ℂ))
        ((2 * z / (lam * Complex.exp z + 1)) ^ l * Complex.exp (x * z)) := by
  have h0 : lam * Complex.exp 0 + 1 ≠ 0 := by
    rw [Complex.exp_zero, mul_one]; exact fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_ne_fun
    ((Complex.continuous_exp.const_mul lam).add continuous_const) continuous_const).mem_nhds h0)
  have hne : ∀ w : ℂ, ‖w‖ < r → lam * Complex.exp w + 1 ≠ 0 := fun w hw ↦
    hball (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  exact ⟨r, hr, fun z hz ↦ ⟨hne z hz, hasSum_apostolGenocchi_of_forall_ne_zero hr hne l x hz⟩⟩

/-- For every $\lambda \neq -1$ and $l \in \mathbb{N}$, there exists $r > 0$ such that on
$\|z\| < r$, $\lambda e^z + 1 \neq 0$ and the exponential generating series of
`apostolGenocchiNumber l lam n` converges to $\left(\frac{2z}{\lambda e^z + 1}\right)^l$. -/
theorem exists_pos_hasSum_apostolGenocchiNumber {lam : ℂ} (hlam : lam ≠ -1) (l : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → lam * Complex.exp z + 1 ≠ 0 ∧
      HasSum (fun n : ℕ ↦ apostolGenocchiNumber l lam n * z ^ n / (n.factorial : ℂ))
        ((2 * z / (lam * Complex.exp z + 1)) ^ l) := by
  obtain ⟨r, hr, h⟩ := exists_pos_hasSum_apostolGenocchi hlam l 0
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  obtain ⟨hne, hsum⟩ := h z hz; rw [zero_mul, Complex.exp_zero, mul_one] at hsum
  exact ⟨hne, hsum.congr_fun fun n ↦ by rw [Polynomial.aeval_apostolGenocchi_zero]⟩

/-- Convergent complex exponential generating series of higher-order Genocchi polynomials
($\lambda = 1$) on the sharp disk $\|z\| < \pi$:
$\sum_{n=0}^\infty G_n^{(l)}(x; 1) \frac{z^n}{n!} = \left(\frac{2z}{e^z + 1}\right)^l e^{xz}$. -/
theorem hasSum_apostolGenocchi_one (l : ℕ) (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦
        Polynomial.aeval x (Polynomial.apostolGenocchi l (1 : ℂ) n) * z ^ n / (n.factorial : ℂ))
      ((2 * z / (Complex.exp z + 1)) ^ l * Complex.exp (x * z)) := by
  simpa only [one_mul] using hasSum_apostolGenocchi_of_forall_ne_zero (lam := 1) Real.pi_pos
    (fun _ hw ↦ by simpa only [one_mul] using Complex.exp_add_one_ne_zero_of_norm_lt_pi hw) l x hz

/-- Sharpness witness for the $\lambda = 1$ generating disk: at $z = \pi i$, $e^z + 1 = 0$ while
$\|\pi i\| = \pi < 2\pi$. -/
theorem Complex.exp_pi_mul_I_add_one_and_norm_lt_two_pi :
    Complex.exp ((Real.pi : ℂ) * Complex.I) + 1 = 0 ∧
      ‖(Real.pi : ℂ) * Complex.I‖ < 2 * Real.pi := by
  refine ⟨by rw [Complex.exp_pi_mul_I, neg_add_cancel], ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I]
  linarith [Real.pi_pos]

/-- Outside $\|z\| \le \pi$, the order-$1$ generating series at $\lambda = 1$ diverges: for every
$x, z \in \mathbb{C}$ with $\pi < \|z\|$, $\sum_{n=0}^\infty G_n^{(1)}(x; 1) \frac{z^n}{n!}$ is not
summable. -/
theorem not_summable_apostolGenocchi_one_of_pi_lt_norm (x : ℂ) {z : ℂ} (hz : Real.pi < ‖z‖) :
    ¬ Summable (fun n : ℕ ↦
        Polynomial.aeval x (Polynomial.apostolGenocchi 1 (1 : ℂ) n) * z ^ n /
          (n.factorial : ℂ)) := by
  intro hs
  let a : ℕ → ℂ := fun n ↦
    Polynomial.aeval x (Polynomial.apostolGenocchi 1 (1 : ℂ) n) / (n.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let rnn : ℝ≥0 := ⟨‖z‖, norm_nonneg z⟩
  have hrad : (rnn : ℝ≥0∞) ≤ p.radius := by
    have hnorm := hs.tendsto_atTop_zero.norm; rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (r := rnn) (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p, a]
    rw [FormalMultilinearSeries.ofScalars_norm, show (rnn : ℝ) = ‖z‖ from rfl, ← norm_pow,
      ← norm_mul, mul_div_right_comm]
  let w₀ : ℂ := (Real.pi : ℂ) * Complex.I
  have hw₀_norm : ‖w₀‖ = Real.pi := by
    dsimp only [w₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one]
  have hw₀_mem : w₀ ∈ Metric.eball (0 : ℂ) p.radius := Metric.eball_subset_eball hrad (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hw₀_norm.trans_lt hz)
  have hp_fps := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast Real.pi_pos.trans hz)
    hrad)
  have hp_cont : ContinuousAt p.sum w₀ :=
    hp_fps.continuousOn.continuousAt (Metric.isOpen_eball.mem_nhds hw₀_mem)
  have hw_tendsto : Tendsto (fun t : ℝ ↦ (t : ℂ) * w₀) (𝓝[<] (1 : ℝ)) (𝓝 w₀) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * w₀) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    simpa only [Complex.ofReal_one, one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlhs_tendsto : Tendsto
      (fun t : ℝ ↦ (Complex.exp ((t : ℂ) * w₀) + 1) * p.sum ((t : ℂ) * w₀)) (𝓝[<] 1) (𝓝 0) := by
    have hexp_t : Tendsto (fun t : ℝ ↦ Complex.exp ((t : ℂ) * w₀) + 1) (𝓝[<] 1) (𝓝 0) := by
      rw [← Complex.exp_pi_mul_I_add_one_and_norm_lt_two_pi.1]
      exact ((Complex.continuous_exp.comp continuous_id).add
        continuous_const).continuousAt.tendsto.comp hw_tendsto
    simpa only [Function.comp_def, zero_mul] using hexp_t.mul (hp_cont.tendsto.comp hw_tendsto)
  have hrhs_tendsto : Tendsto (fun t : ℝ ↦ 2 * ((t : ℂ) * w₀) * Complex.exp (x * ((t : ℂ) * w₀)))
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * w₀ * Complex.exp (x * w₀))) :=
    (((continuous_const.mul continuous_id).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto).comp
      hw_tendsto
  have hev_eq : (fun t : ℝ ↦ (Complex.exp ((t : ℂ) * w₀) + 1) * p.sum ((t : ℂ) * w₀)) =ᶠ[𝓝[<] 1]
      fun t : ℝ ↦ 2 * ((t : ℂ) * w₀) * Complex.exp (x * ((t : ℂ) * w₀)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have htw_lt : ‖(t : ℂ) * w₀‖ < Real.pi := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, hw₀_norm]
      nlinarith [Real.pi_pos, ht.2]
    have htw_mem : (t : ℂ) * w₀ ∈ Metric.eball (0 : ℂ) p.radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast htw_lt.trans hz)
    have hs1 := hp_fps.hasSum htw_mem; rw [zero_add] at hs1
    have hs2 := hasSum_apostolGenocchi_one 1 x htw_lt; rw [pow_one] at hs2
    have hpeq : p.sum ((t : ℂ) * w₀) = 2 * ((t : ℂ) * w₀) / (Complex.exp ((t : ℂ) * w₀) + 1) *
        Complex.exp (x * ((t : ℂ) * w₀)) := (hs1.congr_fun fun n ↦ by
      dsimp only [p, a]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring
      ).unique hs2
    rw [hpeq, ← mul_assoc, mul_div_cancel₀ _ (Complex.exp_add_one_ne_zero_of_norm_lt_pi htw_lt)]
  have hw₀_ne : w₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero hw₀_ne) (Complex.exp_ne_zero _)
    (tendsto_nhds_unique hrhs_tendsto (hlhs_tendsto.congr' hev_eq))

end AnalyticApostolGenocchi

/-! ### 3. Quadratic-exponential Apostol–Genocchi numbers and two-parameter generalization -/

section QuadraticApostolGenocchi
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

/-- Quadratic-exponential Apostol–Genocchi numbers
${}_{H}G_n(\lambda) = \sum_{s=0}^{\lfloor n / 2 \rfloor}
\frac{n!\, G_{n - 2s}^{(1)}(\lambda)\, G_s^{(1)}(\lambda)}{s!\,(n - 2s)!} \in K$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadApostolGenocchiNumber (lam : K) (n : ℕ) : K :=
  ∑ s ∈ range (n / 2 + 1), (n.factorial : K) * apostolGenocchiNumber 1 lam (n - 2 * s) *
    apostolGenocchiNumber 1 lam s / ((s.factorial : K) * ((n - 2 * s).factorial : K))

theorem quadApostolGenocchiNumber_def (lam : K) (n : ℕ) :
    quadApostolGenocchiNumber lam n = ∑ s ∈ range (n / 2 + 1),
      (n.factorial : K) * apostolGenocchiNumber 1 lam (n - 2 * s) * apostolGenocchiNumber 1 lam s /
        ((s.factorial : K) * ((n - 2 * s).factorial : K)) := rfl

/-- Two-parameter quadratic-exponential Apostol–Genocchi numbers
${}_{H}G_n(a, b; \lambda) = (ab)^{-1} \sum_{s=0}^{\lfloor n / 2 \rfloor}
\frac{n!\, a^{n - 2s} b^s G_{n - 2s}^{(1)}(\lambda)\, G_s^{(1)}(\lambda)}{s!\,(n - 2s)!} \in K$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadApostolGenocchiParam (a b lam : K) (n : ℕ) : K :=
  (a * b)⁻¹ * ∑ s ∈ range (n / 2 + 1),
    (n.factorial : K) * a ^ (n - 2 * s) * b ^ s * apostolGenocchiNumber 1 lam (n - 2 * s) *
      apostolGenocchiNumber 1 lam s / ((s.factorial : K) * ((n - 2 * s).factorial : K))

theorem quadApostolGenocchiParam_def (a b lam : K) (n : ℕ) :
    quadApostolGenocchiParam a b lam n = (a * b)⁻¹ * ∑ s ∈ range (n / 2 + 1),
      (n.factorial : K) * a ^ (n - 2 * s) * b ^ s * apostolGenocchiNumber 1 lam (n - 2 * s) *
        apostolGenocchiNumber 1 lam s / ((s.factorial : K) * ((n - 2 * s).factorial : K)) := rfl

/-- At $a = 1$ and $b = 1$, `quadApostolGenocchiParam 1 1 lam n` recovers
`quadApostolGenocchiNumber lam n`. -/
@[simp, grind =]
theorem quadApostolGenocchiParam_one_one (lam : K) (n : ℕ) :
    quadApostolGenocchiParam 1 1 lam n = quadApostolGenocchiNumber lam n := by
  simp [quadApostolGenocchiParam_def, quadApostolGenocchiNumber_def]

namespace PowerSeries

/-- Formal exponential generating series
$\sum_{n=0}^\infty {}_{H}G_n(\lambda) \frac{X^n}{n!} \in K\llbracket X \rrbracket$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadApostolGenocchiSeries (lam : K) : K⟦X⟧ :=
  mk fun n ↦ quadApostolGenocchiNumber lam n / (n.factorial : K)

theorem quadApostolGenocchiSeries_def (lam : K) :
    quadApostolGenocchiSeries lam =
      mk fun n ↦ quadApostolGenocchiNumber lam n / (n.factorial : K) := rfl

@[simp, grind =]
theorem coeff_quadApostolGenocchiSeries (lam : K) (n : ℕ) :
    coeff n (quadApostolGenocchiSeries lam) = quadApostolGenocchiNumber lam n / (n.factorial : K) :=
  coeff_mk n _

/-- Formal exponential generating series
$\sum_{n=0}^\infty {}_{H}G_n(a, b; \lambda) \frac{X^n}{n!} \in K\llbracket X \rrbracket$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadApostolGenocchiParamSeries (a b lam : K) : K⟦X⟧ :=
  mk fun n ↦ quadApostolGenocchiParam a b lam n / (n.factorial : K)

theorem quadApostolGenocchiParamSeries_def (a b lam : K) :
    quadApostolGenocchiParamSeries a b lam =
      mk fun n ↦ quadApostolGenocchiParam a b lam n / (n.factorial : K) := rfl

@[simp, grind =]
theorem coeff_quadApostolGenocchiParamSeries (a b lam : K) (n : ℕ) :
    coeff n (quadApostolGenocchiParamSeries a b lam) =
      quadApostolGenocchiParam a b lam n / (n.factorial : K) := coeff_mk n _

@[simp, grind =]
theorem quadApostolGenocchiParamSeries_one_one (lam : K) :
    quadApostolGenocchiParamSeries 1 1 lam = quadApostolGenocchiSeries lam := by ext n; simp

private lemma quadApostolGenocchiParamSeries_eq_mul_subst (a b lam : K) :
    quadApostolGenocchiParamSeries a b lam = C (a * b)⁻¹ * (rescale a (apostolGenocchiKernel lam) *
      (apostolGenocchiKernel lam).subst (C b * X ^ 2)) := by
  ext n; rw [coeff_quadApostolGenocchiParamSeries, quadApostolGenocchiParam_def, coeff_C_mul,
    coeff_mul_subst_C_mul_X_sq, mul_div_assoc, sum_div]
  congr 1; refine sum_congr rfl fun s _ ↦ ?_
  rw [coeff_rescale]
  have h1 := apostolGenocchiNumber_def 1 lam (n - 2 * s)
  have h2 := apostolGenocchiNumber_def 1 lam s
  rw [pow_one] at h1 h2; rw [h1, h2]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * s))]

/-- Formal exponential generating function equation for `quadApostolGenocchiParam` ($a, b \neq 0$):
$(\lambda \exp(a X) + 1)(\lambda \exp(b X^2) + 1) \sum_{n=0}^\infty {}_{H}G_n(a, b; \lambda)
\frac{X^n}{n!} = 4 X^3$. -/
theorem mul_quadApostolGenocchiParamSeries {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (lam : K) :
    (C lam * rescale a (exp K) + 1) * (C lam * (exp K).subst (C b * X ^ 2) + 1) *
        quadApostolGenocchiParamSeries a b lam = 4 * X ^ 3 := by
  rw [quadApostolGenocchiParamSeries_eq_mul_subst]
  have h1 := congrArg (rescale a) (mul_apostolGenocchiKernel lam)
  simp only [map_mul, map_add, rescale_C, map_one, map_ofNat, rescale_X] at h1
  have hs : HasSubst (C b * X ^ 2) := .of_constantCoeff_zero' (by simp)
  have hC : substAlgHom hs (C lam) = C lam := (substAlgHom hs).commutes lam
  have h2 := congrArg (substAlgHom hs) (mul_apostolGenocchiKernel lam)
  rw [map_mul, map_add, map_mul, map_one, map_mul, map_ofNat, hC, coe_substAlgHom,
    subst_X hs] at h2
  have hab : C (a * b)⁻¹ * C a * C b = 1 := by
    rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha hb), map_one]
  linear_combination
    C (a * b)⁻¹ * ((C lam * (exp K).subst (C b * X ^ 2) + 1) *
      (apostolGenocchiKernel lam).subst (C b * X ^ 2)) * h1 +
    C (a * b)⁻¹ * (2 * (C a * X)) * h2 + 4 * X ^ 3 * hab

/-- Formal exponential generating function equation for `quadApostolGenocchiNumber`:
$(\lambda \exp(X) + 1)(\lambda \exp(X^2) + 1) \sum_{n=0}^\infty {}_{H}G_n(\lambda) \frac{X^n}{n!}
= 4 X^3$. -/
theorem mul_quadApostolGenocchiSeries (lam : K) :
    (C lam * exp K + 1) * (C lam * (exp K).subst (X ^ 2) + 1) *
        quadApostolGenocchiSeries lam = 4 * X ^ 3 := by
  simpa only [rescale_one, RingHom.id_apply, map_one, one_mul,
    quadApostolGenocchiParamSeries_one_one] using
    mul_quadApostolGenocchiParamSeries (one_ne_zero : (1 : K) ≠ 0) (one_ne_zero : (1 : K) ≠ 0) lam

end PowerSeries

/-- Non-degenerate benchmark evaluation ${}_{H}G_3(1) = 6$ in $\mathbb{Q}$. -/
theorem quadApostolGenocchiNumber_one_three : quadApostolGenocchiNumber (1 : ℚ) 3 = 6 := by
  rw [quadApostolGenocchiNumber_def]; simp [sum_range_succ, Nat.factorial]

end QuadraticApostolGenocchi

/-! ### 4. Two-variable Hermite–Apostol–Genocchi polynomials and odd multiplication theorem -/

section TwoVariableHermiteGenocchi
open Polynomial

section FieldIdentities
variable {K : Type*} [Field K] [CharZero K]

namespace PowerSeries

/-- Formal exponential generating series
$\mathcal{G}_H(x, y, X; \lambda) = K_G(\lambda, X) \exp(x X) \exp(y X^2)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hermiteApostolGenocchiSeries (lam x y : K) : K⟦X⟧ :=
  _root_.PowerSeries.apostolGenocchiKernel lam *
    _root_.PowerSeries.rescale x (_root_.PowerSeries.exp K) *
    (_root_.PowerSeries.exp K).subst (_root_.PowerSeries.C y * _root_.PowerSeries.X ^ 2)

theorem hermiteApostolGenocchiSeries_def (lam x y : K) :
    hermiteApostolGenocchiSeries lam x y =
      _root_.PowerSeries.apostolGenocchiKernel lam *
        _root_.PowerSeries.rescale x (_root_.PowerSeries.exp K) *
        (_root_.PowerSeries.exp K).subst (_root_.PowerSeries.C y * _root_.PowerSeries.X ^ 2) := rfl

/-- Universal defining kernel equation
$(\lambda \exp(X) + 1)\,\mathcal{G}_H(x, y, X; \lambda) = 2 X \exp(x X) \exp(y X^2)$. -/
@[simp] theorem mul_hermiteApostolGenocchiSeries (lam x y : K) :
    (_root_.PowerSeries.C lam * _root_.PowerSeries.exp K + 1) *
        hermiteApostolGenocchiSeries lam x y =
      2 * _root_.PowerSeries.X * _root_.PowerSeries.rescale x (_root_.PowerSeries.exp K) *
        (_root_.PowerSeries.exp K).subst (_root_.PowerSeries.C y * _root_.PowerSeries.X ^ 2) := by
  rw [hermiteApostolGenocchiSeries_def,
    ← mul_assoc (_root_.PowerSeries.C lam * _root_.PowerSeries.exp K + 1),
    ← mul_assoc (_root_.PowerSeries.C lam * _root_.PowerSeries.exp K + 1),
    _root_.PowerSeries.mul_apostolGenocchiKernel]

/-- Formal generating-series multiplication identity for odd $m \ge 1$:
$m\,\mathcal{G}_H(m x, p y, X; \lambda) = \sum_{k=0}^{m-1} \lambda^k (-1)^k
\mathcal{G}_H\bigl(x + \frac{k}{m}, \frac{p y}{m^2}, m X; \lambda^m\bigr)$. -/
theorem mul_hermiteApostolGenocchiSeries_of_odd {m : ℕ} (hm : Odd m) (x y p lam : K) :
    (m : K) • hermiteApostolGenocchiSeries lam ((m : K) * x) (p * y) =
      ∑ k ∈ range m, _root_.PowerSeries.C (lam ^ k * (-1 : K) ^ k) *
        _root_.PowerSeries.rescale (m : K) (hermiteApostolGenocchiSeries (lam ^ m)
          (x + (k : K) / (m : K)) (p * y / (m : K) ^ 2)) := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  rw [hermiteApostolGenocchiSeries_def, ← smul_mul_assoc, ← smul_mul_assoc,
    _root_.PowerSeries.mul_apostolGenocchiKernel_of_odd hm lam, mul_assoc,
    mul_assoc (_root_.PowerSeries.rescale (m : K) _), sum_mul, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hexp_x : _root_.PowerSeries.rescale (k : K) (_root_.PowerSeries.exp K) *
      _root_.PowerSeries.rescale ((m : K) * x) (_root_.PowerSeries.exp K) =
      _root_.PowerSeries.rescale (m : K)
        (_root_.PowerSeries.rescale (x + (k : K) / (m : K)) (_root_.PowerSeries.exp K)) := by
    rw [_root_.PowerSeries.exp_mul_exp_eq_exp_add, show (k : K) + (m : K) * x =
      (x + (k : K) / (m : K)) * (m : K) by field_simp [hmK]; ring,
      ← _root_.PowerSeries.rescale_rescale]
  have hexp_y : (_root_.PowerSeries.exp K).subst (_root_.PowerSeries.C (p * y) *
      _root_.PowerSeries.X ^ 2) =
      _root_.PowerSeries.rescale (m : K) ((_root_.PowerSeries.exp K).subst
        (_root_.PowerSeries.C (p * y / (m : K) ^ 2) * _root_.PowerSeries.X ^ 2)) := by
    rw [rescale_subst_C_mul_X_sq, mul_div_cancel₀ _ (pow_ne_zero 2 hmK)]
  have hsign : (-lam) ^ k = lam ^ k * (-1 : K) ^ k := by rw [← mul_pow]; congr 1; ring
  rw [hermiteApostolGenocchiSeries_def, map_mul (_root_.PowerSeries.rescale (m : K)),
    map_mul (_root_.PowerSeries.rescale (m : K)), ← hexp_x, ← hexp_y, hsign]; ring

end PowerSeries

open Papers.arxiv_1104_1501.PowerSeries

/-- The $n$-th two-variable Hermite–Apostol–Genocchi polynomial $G_n(x, y, \lambda) \in K$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hermiteApostolGenocchiPoly (lam : K) (n : ℕ) (x y : K) : K :=
  (n.factorial : K) * PowerSeries.coeff n (PowerSeries.hermiteApostolGenocchiSeries lam x y)

theorem hermiteApostolGenocchiPoly_def (lam : K) (n : ℕ) (x y : K) :
    hermiteApostolGenocchiPoly lam n x y =
      (n.factorial : K) * PowerSeries.coeff n (PowerSeries.hermiteApostolGenocchiSeries lam x y) :=
  rfl

/-- Extracting $[X^n]\mathcal{G}_H(x, y, X; \lambda)$ yields $(n!)^{-1} G_n(x, y, \lambda)$. -/
@[simp, grind =] theorem PowerSeries.coeff_hermiteApostolGenocchiSeries (lam x y : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.hermiteApostolGenocchiSeries lam x y) =
      (n.factorial : K)⁻¹ * hermiteApostolGenocchiPoly lam n x y := by
  rw [hermiteApostolGenocchiPoly_def,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At $y = 0$, `hermiteApostolGenocchiPoly` reduces to $G_n^{(1)}(x; \lambda)$. -/
@[simp, grind =] theorem hermiteApostolGenocchiPoly_zero_right (lam : K) (n : ℕ) (x : K) :
    hermiteApostolGenocchiPoly lam n x 0 = aeval x (apostolGenocchi 1 lam n) := by
  have hsub : (PowerSeries.exp K).subst (PowerSeries.C (0 : K) * PowerSeries.X ^ 2) = 1 := by
    ext m; rw [coeff_subst_C_mul_X_sq, PowerSeries.coeff_one]; rcases eq_or_ne m 0 with rfl | hm
    · simp
    · split_ifs with hev
      · simp [show m / 2 ≠ 0 by omega]
      · simp
  rw [hermiteApostolGenocchiPoly_def, PowerSeries.hermiteApostolGenocchiSeries_def, hsub, mul_one,
    ← pow_one (PowerSeries.apostolGenocchiKernel lam), ← PowerSeries.apostolGenocchiPoly_def,
    PowerSeries.coeff_apostolGenocchiPoly,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Explicit finite-sum formula: $G_n(x, y, \lambda) = n! \sum_{s=0}^{\lfloor n / 2 \rfloor}
\frac{y^s G_{n - 2s}^{(1)}(x; \lambda)}{s!\,(n - 2s)!}$. -/
theorem hermiteApostolGenocchiPoly_eq_sum (lam : K) (n : ℕ) (x y : K) :
    hermiteApostolGenocchiPoly lam n x y = (n.factorial : K) * ∑ s ∈ range (n / 2 + 1),
      y ^ s * aeval x (apostolGenocchi 1 lam (n - 2 * s)) /
        ((s.factorial : K) * ((n - 2 * s).factorial : K)) := by
  rw [hermiteApostolGenocchiPoly_def, PowerSeries.hermiteApostolGenocchiSeries_def,
    ← pow_one (PowerSeries.apostolGenocchiKernel lam), ← PowerSeries.apostolGenocchiPoly_def,
    coeff_mul_subst_C_mul_X_sq]
  congr 1; refine sum_congr rfl fun s _ ↦ ?_
  rw [PowerSeries.coeff_apostolGenocchiPoly, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * s))]

/-- Un-normalized two-variable Hermite–Apostol–Genocchi sum
$\sum_{s=0}^{\lfloor n / 2 \rfloor} \frac{y^s G_{n - 2s}^{(1)}(x; \lambda)}{s!\,(n - 2s)!}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unnormalizedHermiteGenocchi (lam : K) (n : ℕ) (x y : K) : K :=
  ∑ s ∈ range (n / 2 + 1), y ^ s * aeval x (apostolGenocchi 1 lam (n - 2 * s)) /
    ((s.factorial : K) * ((n - 2 * s).factorial : K))

theorem unnormalizedHermiteGenocchi_def (lam : K) (n : ℕ) (x y : K) :
    unnormalizedHermiteGenocchi lam n x y = ∑ s ∈ range (n / 2 + 1),
      y ^ s * aeval x (apostolGenocchi 1 lam (n - 2 * s)) /
        ((s.factorial : K) * ((n - 2 * s).factorial : K)) := rfl

/-- `hermiteApostolGenocchiPoly` equals $n!$ times `unnormalizedHermiteGenocchi`. -/
theorem hermiteApostolGenocchiPoly_eq_factorial_mul_unnormalized (lam : K) (n : ℕ) (x y : K) :
    hermiteApostolGenocchiPoly lam n x y =
      (n.factorial : K) * unnormalizedHermiteGenocchi lam n x y :=
  hermiteApostolGenocchiPoly_eq_sum lam n x y

/-- Odd multiplication formula for two-variable Hermite–Apostol–Genocchi polynomials
(Theorem 4.1, `main.tex:671-674`): for odd $m \ge 1$,
$G_n(m x, p y, \lambda) = m^{n - 1} \sum_{k=0}^{m-1} \lambda^k (-1)^k
G_n\bigl(x + \frac{k}{m}, \frac{p y}{m^2}, \lambda^m\bigr)$. -/
theorem hermiteApostolGenocchiPoly_mul_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) (x y p lam : K) :
    hermiteApostolGenocchiPoly lam n ((m : K) * x) (p * y) =
      (m : K) ^ ((n : ℤ) - 1) * ∑ k ∈ range m, lam ^ k * (-1 : K) ^ k *
        hermiteApostolGenocchiPoly (lam ^ m) n (x + (k : K) / (m : K)) (p * y / (m : K) ^ 2) := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc := congrArg (fun f ↦ (n.factorial : K) * PowerSeries.coeff n f)
    (PowerSeries.mul_hermiteApostolGenocchiSeries_of_odd hm x y p lam)
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_hermiteApostolGenocchiSeries, mul_left_comm,
    mul_inv_cancel_left₀ hn_ne, map_sum, mul_sum] at hc
  have hrhs : (∑ k ∈ range m, (n.factorial : K) * PowerSeries.coeff n
        (PowerSeries.C (lam ^ k * (-1 : K) ^ k) * PowerSeries.rescale (m : K)
          (PowerSeries.hermiteApostolGenocchiSeries (lam ^ m) (x + (k : K) / (m : K))
            (p * y / (m : K) ^ 2)))) =
      (m : K) ^ n * ∑ k ∈ range m, lam ^ k * (-1 : K) ^ k *
        hermiteApostolGenocchiPoly (lam ^ m) n (x + (k : K) / (m : K)) (p * y / (m : K) ^ 2) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_hermiteApostolGenocchiSeries]; field_simp [hn_ne]
  rw [hrhs] at hc; apply mul_left_cancel₀ hmK
  rw [hc, zpow_sub₀ hmK, zpow_natCast, zpow_one]; field_simp [hmK]

/-- Odd multiplication formula for `hermiteApostolGenocchiPoly` in terms of
`unnormalizedHermiteGenocchi` with the explicit $n!$ prefactor (Theorem 4.1, `main.tex:671-674`).
-/
theorem hermiteApostolGenocchiPoly_mul_of_odd_unnormalized {m : ℕ} (hm : Odd m) (n : ℕ)
    (x y p lam : K) :
    hermiteApostolGenocchiPoly lam n ((m : K) * x) (p * y) =
      (n.factorial : K) * (m : K) ^ ((n : ℤ) - 1) * ∑ k ∈ range m, lam ^ k * (-1 : K) ^ k *
        unnormalizedHermiteGenocchi (lam ^ m) n (x + (k : K) / (m : K)) (p * y / (m : K) ^ 2) := by
  have hsum : (∑ k ∈ range m, lam ^ k * (-1 : K) ^ k *
      hermiteApostolGenocchiPoly (lam ^ m) n (x + (k : K) / (m : K)) (p * y / (m : K) ^ 2)) =
      (n.factorial : K) * ∑ k ∈ range m, lam ^ k * (-1 : K) ^ k *
        unnormalizedHermiteGenocchi (lam ^ m) n (x + (k : K) / (m : K)) (p * y / (m : K) ^ 2) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by
      rw [hermiteApostolGenocchiPoly_eq_factorial_mul_unnormalized]; ring
  rw [hermiteApostolGenocchiPoly_mul_of_odd hm n x y p lam, hsum]; ring

/-- Quadratic-scaling odd multiplication formula ($p = m^2$) for `hermiteApostolGenocchiPoly`
(Remark 4.2, `main.tex:699-702`):
$G_n(m x, m^2 y, \lambda) = m^{n - 1} \sum_{l=0}^{m-1} (-1)^l \lambda^l
G_n\bigl(x + \frac{l}{m}, y, \lambda^m\bigr)$. -/
theorem hermiteApostolGenocchiPoly_mul_sq_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) (x y lam : K) :
    hermiteApostolGenocchiPoly lam n ((m : K) * x) ((m : K) ^ 2 * y) =
      (m : K) ^ ((n : ℤ) - 1) * ∑ l ∈ range m, (-1 : K) ^ l * lam ^ l *
        hermiteApostolGenocchiPoly (lam ^ m) n (x + (l : K) / (m : K)) y := by
  have hm2 : (m : K) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.pos.ne')
  rw [hermiteApostolGenocchiPoly_mul_of_odd hm n x y ((m : K) ^ 2) lam]
  exact congrArg ((m : K) ^ ((n : ℤ) - 1) * ·) (sum_congr rfl fun l _ ↦ by
    rw [mul_div_cancel_left₀ y hm2, mul_comm (lam ^ l)])

/-- Quadratic-scaling odd multiplication formula ($p = m^2$) for `unnormalizedHermiteGenocchi`
(Remark 4.2, `main.tex:699-702`). -/
theorem unnormalizedHermiteGenocchi_mul_sq_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) (x y lam : K) :
    unnormalizedHermiteGenocchi lam n ((m : K) * x) ((m : K) ^ 2 * y) =
      (m : K) ^ ((n : ℤ) - 1) * ∑ l ∈ range m, (-1 : K) ^ l * lam ^ l *
        unnormalizedHermiteGenocchi (lam ^ m) n (x + (l : K) / (m : K)) y := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : K) ≠ 0)
  have hsum : (∑ l ∈ range m, (-1 : K) ^ l * lam ^ l *
      hermiteApostolGenocchiPoly (lam ^ m) n (x + (l : K) / (m : K)) y) =
      (n.factorial : K) * ∑ l ∈ range m, (-1 : K) ^ l * lam ^ l *
        unnormalizedHermiteGenocchi (lam ^ m) n (x + (l : K) / (m : K)) y := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by
      rw [hermiteApostolGenocchiPoly_eq_factorial_mul_unnormalized]; ring
  linear_combination hermiteApostolGenocchiPoly_mul_sq_of_odd hm n x y lam -
    hermiteApostolGenocchiPoly_eq_factorial_mul_unnormalized lam n ((m : K) * x) ((m : K) ^ 2 * y) +
    (m : K) ^ ((n : ℤ) - 1) * hsum

end FieldIdentities

section ComplexSpecializationAndBenchmarks

/-- Positive-real/complex specialization of `hermiteApostolGenocchiPoly_mul_of_odd` for
$x, y \in (0, \infty)$ (`Set.Ioi (0 : ℝ)`), odd $m \ge 1$, and $p, \lambda \in \mathbb{C}$
(Theorem 4.1, `main.tex:671-674`). -/
theorem hermiteApostolGenocchiPoly_mul_of_odd_Ioi {m : ℕ} (hm : Odd m) (n : ℕ)
    (x y : Set.Ioi (0 : ℝ)) (p lam : ℂ) :
    hermiteApostolGenocchiPoly lam n ((m : ℂ) * ((x : ℝ) : ℂ)) (p * ((y : ℝ) : ℂ)) =
      (m : ℂ) ^ ((n : ℤ) - 1) * ∑ k ∈ range m, lam ^ k * (-1 : ℂ) ^ k *
        hermiteApostolGenocchiPoly (lam ^ m) n (((x : ℝ) : ℂ) + (k : ℂ) / (m : ℂ))
          (p * ((y : ℝ) : ℂ) / (m : ℂ) ^ 2) :=
  hermiteApostolGenocchiPoly_mul_of_odd hm n ((x : ℝ) : ℂ) ((y : ℝ) : ℂ) p lam

/-- Counterexample showing that omitting $n!$ on the right-hand side of Theorem 4.1
(`main.tex:671-697`) fails on positive real inputs ($x = y = 1$, $m = p = \lambda = 1$, $n = 2$:
$1 \neq 1 / 2$). -/
theorem counterexample_thm41_unnormalized :
    let x : ℝ := 1; let y : ℝ := 1
    0 < x ∧ 0 < y ∧ Odd 1 ∧
      hermiteApostolGenocchiPoly (1 : ℂ) 2 (((1 : ℕ) : ℂ) * (x : ℂ)) (1 * (y : ℂ)) ≠
        ((1 : ℕ) : ℂ) ^ ((2 : ℤ) - 1) * ∑ k ∈ range 1, (1 : ℂ) ^ k * (-1 : ℂ) ^ k *
          unnormalizedHermiteGenocchi ((1 : ℂ) ^ 1) 2 ((x : ℂ) + (k : ℂ) / ((1 : ℕ) : ℂ))
            (1 * (y : ℂ) / ((1 : ℕ) : ℂ) ^ 2) := by
  refine ⟨zero_lt_one, zero_lt_one, odd_one, ?_⟩
  rw [hermiteApostolGenocchiPoly_eq_sum, sum_range_one]
  norm_num [unnormalizedHermiteGenocchi_def, sum_range_succ, Polynomial.apostolGenocchi_one_one,
    Polynomial.genocchi_two, Polynomial.genocchi_zero, map_ofNat, Nat.factorial]

/-- Non-degenerate benchmark evaluation $G_3(1, 2, 1) = 12$ in $\mathbb{Q}$. -/
theorem hermiteApostolGenocchiPoly_one_three_one_two :
    hermiteApostolGenocchiPoly (1 : ℚ) 3 1 2 = 12 := by
  rw [hermiteApostolGenocchiPoly_eq_sum, show (3 : ℕ) / 2 + 1 = 2 by decide]
  norm_num [sum_range_succ, Polynomial.apostolGenocchi_one_one, coe_aeval_eq_eval,
    Polynomial.eval_genocchi, Nat.factorial, Nat.choose]

/-- Non-degenerate $m = 3$ verification $G_3(3, 2, 1) = 30$ and explicit $3$-term sum check. -/
theorem hermiteApostolGenocchiPoly_one_three_three_two :
    hermiteApostolGenocchiPoly (1 : ℚ) 3 3 2 = 30 ∧
      (3 : ℚ) ^ ((3 : ℤ) - 1) * (∑ k ∈ range 3, (1 : ℚ) ^ k * (-1 : ℚ) ^ k *
        hermiteApostolGenocchiPoly ((1 : ℚ) ^ 3) 3 (1 + (k : ℚ) / 3) (2 / (3 : ℚ) ^ 2)) = 30 := by
  have hlhs : hermiteApostolGenocchiPoly (1 : ℚ) 3 3 2 = 30 := by
    rw [hermiteApostolGenocchiPoly_eq_sum, show (3 : ℕ) / 2 + 1 = 2 by decide]
    norm_num [sum_range_succ, Polynomial.apostolGenocchi_one_one, coe_aeval_eq_eval,
      Polynomial.eval_genocchi, Nat.factorial, Nat.choose]
  refine ⟨hlhs, ?_⟩
  have hmul := hermiteApostolGenocchiPoly_mul_of_odd (m := 3) ⟨1, by ring⟩ 3 (1 : ℚ) 2 1 1
  norm_num only [Nat.cast_ofNat, mul_one, one_mul] at hmul; exact hmul.symm.trans hlhs

end ComplexSpecializationAndBenchmarks
end TwoVariableHermiteGenocchi

end Papers.arxiv_1104_1501
