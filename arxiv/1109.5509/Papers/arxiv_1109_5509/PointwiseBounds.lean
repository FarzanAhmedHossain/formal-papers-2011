module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqing Xie, Li-Lian Wang, Xiaodan Zhao, "On
   Exponential Convergence of Gegenbauer Interpolation and Spectral Differentiation",
   arXiv:1109.5509, https://arxiv.org/abs/1109.5509. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1109_5509.EllipseAsymptotics

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Papers.arxiv_1109_5509.HermiteContour

/-!
# Parity, Midpoint Evaluations, and Unconditional Sonin Bound

Formalizes the parity identity `(2.5)` (`ExpConv-arXiv-Sept2011.tex:259`), exact midpoint
evaluations at `x = 0`, and an unconditional Sonin proof of the Nevai–Erdélyi–Magnus weighted
bound `(2.8)` (`ExpConv-arXiv-Sept2011.tex:279`) of Xie, Wang, and Zhao (`arXiv:1109.5509`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.eval_neg_gegenbauerPoly`: parity identity `(2.5)`
  (`ExpConv-arXiv-Sept2011.tex:259`).
* `Papers.arxiv_1109_5509.eval_zero_gegenbauerPoly_even`,
  `Papers.arxiv_1109_5509.eval_zero_gegenbauerPoly_odd`,
  `Papers.arxiv_1109_5509.eval_zero_derivative_gegenbauerPoly_even`,
  `Papers.arxiv_1109_5509.eval_zero_derivative_gegenbauerPoly_odd`: exact evaluations of
  `C_n^λ(0)` and `(C_n^λ)'(0)`.
* `Papers.arxiv_1109_5509.weighted_gegenbauerPoly_sq_le`: Nevai–Erdélyi–Magnus bound `(2.8)`
  (`ExpConv-arXiv-Sept2011.tex:279`) proved unconditionally via the Sonin method.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Eq. `(2.5)` (`ExpConv-arXiv-Sept2011.tex:259`): `eval_neg_gegenbauerPoly`.
  - Eq. `(2.8)` (`ExpConv-arXiv-Sept2011.tex:279`): `weighted_gegenbauerPoly_sq_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Polynomial Set Topology
open scoped Nat

namespace Papers.arxiv_1109_5509

section ParityAndMidpoint

/-- Parity identity `(2.5)` (`ExpConv-arXiv-Sept2011.tex:259`): `C_n^λ(-x) = (-1)^n * C_n^λ(x)` for
all `λ, x : ℝ`
and `n : ℕ`, proved by strong induction from the three-term recurrence. -/
theorem eval_neg_gegenbauerPoly (lam : ℝ) (n : ℕ) (x : ℝ) :
    (gegenbauerPoly ℝ lam n).eval (-x) = (-1 : ℝ) ^ n * (gegenbauerPoly ℝ lam n).eval x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hrec_neg := eval_gegenbauerPoly_recurrence ℝ lam m (-x)
      have hrec_pos := eval_gegenbauerPoly_recurrence ℝ lam m x
      rw [ih (m + 1) (by omega), ih m (by omega)] at hrec_neg
      apply mul_left_cancel₀ hm2
      rw [pow_succ] at hrec_neg
      rw [pow_succ, pow_succ]
      linear_combination -hrec_neg + (-1 : ℝ) ^ m * hrec_pos

private lemma ascPochhammer_eval_div_factorial_eq_gegenbauerCoeff (lam : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval lam / (k ! : ℝ) = gegenbauerCoeff lam k := by
  have h1 : (k ! : ℝ) * gegenbauerCoeff lam k = (ascPochhammer ℝ k).eval lam := by
    have h : (k ! : ℝ) * Ring.multichoose lam k = (ascPochhammer ℕ k).smeval lam := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer lam k
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm, ← gegenbauerCoeff_def] at h
  exact (div_eq_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mpr (by linear_combination h1.symm)

/-- Exact midpoint evaluation of even-degree Gegenbauer polynomials at `x = 0`:
`C_{2k}^λ(0) = (-1)^k * g_k^λ`. -/
theorem eval_zero_gegenbauerPoly_even (lam : ℝ) (k : ℕ) :
    (gegenbauerPoly ℝ lam (2 * k)).eval 0 = (-1 : ℝ) ^ k * gegenbauerCoeff lam k := by
  rw [Polynomial.gegenbauerPoly_eq_sum_monomial, eval_finsetSum, show (2 * k) / 2 = k by omega]
  have hsum :
      ∑ j ∈ range (k + 1),
        (C ((-1 : ℝ) ^ j * (ascPochhammer ℝ (2 * k - j)).eval lam /
            ((j ! : ℝ) * ((2 * k - 2 * j)! : ℝ))) *
          (C 2 * X) ^ (2 * k - 2 * j)).eval 0 =
      ∑ j ∈ range (k + 1),
        if j = k then (-1 : ℝ) ^ k * ((ascPochhammer ℝ k).eval lam / (k ! : ℝ)) else 0 := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_zero]
    rcases eq_or_ne j k with rfl | hne
    · have h2sub : 2 * j - 2 * j = 0 := by omega
      have h1sub : 2 * j - j = j := by omega
      simp only [h2sub, h1sub, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, ↓reduceIte]
      ring
    · have hpow : 2 * k - 2 * j ≠ 0 := by omega
      simp [hne, zero_pow hpow]
  rw [hsum]
  simp only [sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ↓reduceIte,
    ascPochhammer_eval_div_factorial_eq_gegenbauerCoeff]

/-- Exact midpoint evaluation of odd-degree Gegenbauer polynomials at `x = 0`:
`C_{2k+1}^λ(0) = 0`. -/
theorem eval_zero_gegenbauerPoly_odd (lam : ℝ) (k : ℕ) :
    (gegenbauerPoly ℝ lam (2 * k + 1)).eval 0 = 0 := by
  have h := eval_neg_gegenbauerPoly lam (2 * k + 1) 0
  rw [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at h
  linarith

/-- Exact midpoint derivative evaluation of even-degree Gegenbauer polynomials at `x = 0`:
`(C_{2k}^λ)'(0) = 0`. -/
theorem eval_zero_derivative_gegenbauerPoly_even (lam : ℝ) (k : ℕ) :
    (gegenbauerPoly ℝ lam (2 * k)).derivative.eval 0 = 0 := by
  rcases k with _ | k
  · simp
  · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, derivative_gegenbauerPoly, eval_mul, eval_C,
      eval_zero_gegenbauerPoly_odd, mul_zero]

/-- Exact midpoint derivative evaluation of odd-degree Gegenbauer polynomials at `x = 0`:
`(C_{2k+1}^λ)'(0) = 2 * λ * (-1)^k * g_k^{λ+1}`. -/
theorem eval_zero_derivative_gegenbauerPoly_odd (lam : ℝ) (k : ℕ) :
    (gegenbauerPoly ℝ lam (2 * k + 1)).derivative.eval 0 =
      2 * lam * (-1 : ℝ) ^ k * gegenbauerCoeff (lam + 1) k := by
  rw [derivative_gegenbauerPoly, eval_mul, eval_C, eval_zero_gegenbauerPoly_even]
  ring

end ParityAndMidpoint

section SoninODEAndBounds

private noncomputable def soninFn (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (Real.sin θ) ^ lam * (gegenbauerPoly ℝ lam n).eval (Real.cos θ)

private noncomputable def soninDeriv (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  lam * (Real.sin θ) ^ (lam - 1) * Real.cos θ * (gegenbauerPoly ℝ lam n).eval (Real.cos θ) -
    (Real.sin θ) ^ (lam + 1) * (gegenbauerPoly ℝ lam n).derivative.eval (Real.cos θ)

private noncomputable def soninQ (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + lam) ^ 2 + lam * (1 - lam) / (Real.sin θ) ^ 2

private noncomputable def soninQDeriv (lam θ : ℝ) : ℝ :=
  2 * lam * (lam - 1) * Real.cos θ / (Real.sin θ) ^ 3

private noncomputable def soninEnergy (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  soninFn lam n θ ^ 2 + soninDeriv lam n θ ^ 2 / soninQ lam n θ

private noncomputable def soninM (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  soninQ lam n θ * soninFn lam n θ ^ 2 + soninDeriv lam n θ ^ 2

private lemma hasDerivAt_soninFn (lam : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (soninFn lam n) (soninDeriv lam n θ) θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hs1 : HasDerivAt (fun t : ℝ ↦ (Real.sin t) ^ lam)
      (lam * (Real.sin θ) ^ (lam - 1) * Real.cos θ) θ :=
    ((Real.hasDerivAt_sin θ).rpow_const (Or.inl hsin.ne')).congr_deriv (by ring)
  have hp : HasDerivAt (fun t : ℝ ↦ (gegenbauerPoly ℝ lam n).eval (Real.cos t))
      ((gegenbauerPoly ℝ lam n).derivative.eval (Real.cos θ) * (-Real.sin θ)) θ := by
    simpa [Function.comp_def] using
      ((gegenbauerPoly ℝ lam n).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  refine (hs1.mul hp).congr_deriv ?_
  have hadd : (Real.sin θ) ^ lam * Real.sin θ = (Real.sin θ) ^ (lam + 1) := by
    rw [Real.rpow_add_one hsin.ne']
  dsimp [soninDeriv]
  linear_combination -(gegenbauerPoly ℝ lam n).derivative.eval (Real.cos θ) * hadd

private lemma hasDerivAt_soninDeriv (lam : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (soninDeriv lam n) (-soninQ lam n θ * soninFn lam n θ) θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  set s := Real.sin θ
  set c := Real.cos θ
  set P := gegenbauerPoly ℝ lam n
  set p := P.eval c
  set p' := P.derivative.eval c
  set p'' := P.derivative.derivative.eval c
  have hs1 : HasDerivAt (fun t : ℝ ↦ (Real.sin t) ^ (lam - 1))
      ((lam - 1) * s ^ (lam - 2) * c) θ := by
    refine ((Real.hasDerivAt_sin θ).rpow_const (p := lam - 1) (Or.inl hsin.ne')).congr_deriv ?_
    rw [show (lam - 1) - 1 = lam - 2 by ring]; ring
  have hp : HasDerivAt (fun t : ℝ ↦ P.eval (Real.cos t)) (p' * (-s)) θ := by
    simpa [Function.comp_def] using (P.hasDerivAt c).comp θ (Real.hasDerivAt_cos θ)
  have hcp : HasDerivAt (fun t : ℝ ↦ Real.cos t * P.eval (Real.cos t))
      ((-s) * p + c * (p' * (-s))) θ :=
    (Real.hasDerivAt_cos θ).mul hp
  have ht1 : HasDerivAt (fun t : ℝ ↦ lam * (Real.sin t) ^ (lam - 1) *
        (Real.cos t * P.eval (Real.cos t)))
      (lam * ((lam - 1) * s ^ (lam - 2) * c) * (c * p) +
        lam * s ^ (lam - 1) * ((-s) * p + c * (p' * (-s)))) θ :=
    (hs1.const_mul lam).mul hcp
  have hs2 : HasDerivAt (fun t : ℝ ↦ (Real.sin t) ^ (lam + 1))
      ((lam + 1) * s ^ lam * c) θ := by
    refine ((Real.hasDerivAt_sin θ).rpow_const (p := lam + 1) (Or.inl hsin.ne')).congr_deriv ?_
    rw [add_sub_cancel_right]; ring
  have hp' : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (Real.cos t)) (p'' * (-s)) θ := by
    simpa [Function.comp_def] using (P.derivative.hasDerivAt c).comp θ (Real.hasDerivAt_cos θ)
  have ht2 := hs2.mul hp'
  have hdiff : HasDerivAt (soninDeriv lam n)
      ((lam * ((lam - 1) * s ^ (lam - 2) * c) * (c * p) +
          lam * s ^ (lam - 1) * ((-s) * p + c * (p' * (-s)))) -
        ((lam + 1) * s ^ lam * c * p' + s ^ (lam + 1) * (p'' * (-s)))) θ := by
    have hsub := ht1.sub ht2
    convert hsub using 1
    ext t
    dsimp [soninDeriv]
    ring
  refine hdiff.congr_deriv ?_
  have hr2 : s ^ (lam - 2) = s ^ lam / s ^ 2 := by
    rw [show lam - 2 = lam - ((2 : ℕ) : ℝ) by norm_num, Real.rpow_sub hsin, Real.rpow_natCast]
  have hr1 : s ^ (lam - 1) * s = s ^ lam := by
    rw [← Real.rpow_add_one hsin.ne', sub_add_cancel]
  have hr3 : s ^ (lam + 1) * s = s ^ lam * s ^ 2 := by
    rw [Real.rpow_add_one hsin.ne']; ring
  have hode := congrArg (eval c) (gegenbauerPoly_ode ℝ lam n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hpow_comb :
      (lam * ((lam - 1) * s ^ (lam - 2) * c) * (c * p) +
          lam * s ^ (lam - 1) * ((-s) * p + c * (p' * (-s)))) -
        ((lam + 1) * s ^ lam * c * p' + s ^ (lam + 1) * (p'' * (-s))) =
      s ^ lam * (lam * (lam - 1) * c ^ 2 / s ^ 2 * p - lam * p -
        (2 * lam + 1) * c * p' + s ^ 2 * p'') := by
    rw [hr2]
    linear_combination -(lam * p + lam * c * p') * hr1 + p'' * hr3
  rw [hpow_comb]
  dsimp [soninQ, soninFn]
  change s ^ lam * _ = -(((n : ℝ) + lam) ^ 2 + lam * (1 - lam) / s ^ 2) * (s ^ lam * p)
  have hs_ne : s ≠ 0 := hsin.ne'
  have halg : lam * (lam - 1) * c ^ 2 / s ^ 2 * p - lam * p -
      (2 * lam + 1) * c * p' + s ^ 2 * p'' =
      -(((n : ℝ) + lam) ^ 2 + lam * (1 - lam) / s ^ 2) * p := by
    have hode' : s ^ 2 * p'' - (2 * lam + 1) * c * p' =
        -(n : ℝ) * ((n : ℝ) + 2 * lam) * p := by
      linear_combination hode + p'' * hsc
    field_simp [hs_ne]
    linear_combination s ^ 2 * hode' + lam * (lam - 1) * p * hsc
  rw [halg]; ring

private lemma hasDerivAt_soninQ (lam : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (soninQ lam n) (soninQDeriv lam θ) θ := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hs2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
    ((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by ring)
  refine ((hasDerivAt_const θ (((n : ℝ) + lam) ^ 2)).add
    ((hasDerivAt_const θ (lam * (1 - lam))).div hs2 (pow_ne_zero 2 hsin.ne'))).congr_deriv ?_
  dsimp [soninQDeriv]; field_simp [hsin.ne']; ring

private lemma hasDerivAt_soninEnergy (lam : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hq : soninQ lam n θ ≠ 0) :
    HasDerivAt (soninEnergy lam n)
      (-(soninDeriv lam n θ) ^ 2 * soninQDeriv lam θ / (soninQ lam n θ) ^ 2) θ := by
  refine (((hasDerivAt_soninFn lam n hθ).pow 2).add
    (((hasDerivAt_soninDeriv lam n hθ).pow 2).div
      (hasDerivAt_soninQ lam n hθ) hq)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]; field_simp [hq]; ring

private lemma hasDerivAt_soninM (lam : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (soninM lam n) (soninQDeriv lam θ * soninFn lam n θ ^ 2) θ := by
  refine (((hasDerivAt_soninQ lam n hθ).mul ((hasDerivAt_soninFn lam n hθ).pow 2)).add
    ((hasDerivAt_soninDeriv lam n hθ).pow 2)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]; ring

private lemma hasDerivAt_soninProd (lam : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun t : ℝ ↦ soninFn lam n t * soninDeriv lam n t)
      (soninDeriv lam n θ ^ 2 - soninQ lam n θ * soninFn lam n θ ^ 2) θ :=
  ((hasDerivAt_soninFn lam n hθ).mul (hasDerivAt_soninDeriv lam n hθ)).congr_deriv (by ring)

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous (fun t : ℝ ↦ P.eval t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (P.hasDerivAt t).continuousAt

private lemma continuous_soninFn {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Continuous (soninFn lam n) :=
  (Real.continuous_sin.rpow_const fun _ ↦ Or.inr hlam.le).mul
    ((continuous_poly_eval _).comp Real.continuous_cos)

private lemma continuousOn_soninDeriv (lam : ℝ) (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (soninDeriv lam n) (Icc a b) := fun _ hθ ↦
  (hasDerivAt_soninDeriv lam n ⟨ha.trans_le hθ.1, hθ.2.trans_lt hb⟩).continuousAt.continuousWithinAt

private lemma soninFn_sq_arccos (lam : ℝ) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 - x ^ 2) ^ lam * ((gegenbauerPoly ℝ lam n).eval x) ^ 2 =
      soninFn lam n (Real.arccos x) ^ 2 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hsn : 0 ≤ Real.sin (Real.arccos x) := by rw [Real.sin_arccos]; positivity
  dsimp [soninFn]
  rw [Real.cos_arccos (by linarith) hx1.le, mul_pow, ← Real.rpow_natCast (_ ^ lam) 2,
    ← Real.rpow_mul hsn, show lam * ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * lam by ring,
    Real.rpow_mul hsn, Real.rpow_natCast, Real.sin_arccos, Real.sq_sqrt h1x]

private lemma mono_Ioc {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ t ∈ Set.Ioc a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ioo a b, 0 ≤ f' t) : MonotoneOn f (Set.Ioc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioc] at ht; exact (hd t (Set.Ioo_subset_Ioc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ioc] at ht; exact hnn t ht)

private lemma anti_Ioc {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ t ∈ Set.Ioc a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Ioo a b, f' t ≤ 0) : AntitoneOn f (Set.Ioc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioc] at ht; exact (hd t (Set.Ioo_subset_Ioc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ioc] at ht; exact hnp t ht)

private lemma mono_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ioo a b, 0 ≤ f' t) : MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hd t ht).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hnn t ht)

private lemma anti_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Ioo a b, f' t ≤ 0) : AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hd t ht).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hnp t ht)

private lemma soninQDeriv_nonneg {lam θ : ℝ} (hlam : 1 ≤ lam) (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 ≤ soninQDeriv lam θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_lt (by linarith [Real.pi_pos]))
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hlam)) hc) (by positivity)

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma gautschi_half_sq {u : ℝ} (hu : 0 < u) :
    Real.Gamma (u + 1 / 2) ^ 2 ≤ Real.Gamma u * Real.Gamma (u + 1) := by
  have hgu := Real.Gamma_pos_of_pos hu
  have hgu1 := Real.Gamma_pos_of_pos (by linarith : 0 < u + 1)
  have hgm := Real.Gamma_pos_of_pos (by linarith : 0 < u + 1 / 2)
  have hc := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr hu) (mem_Ioi.mpr (by linarith : 0 < u + 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * (u + 1) = u + 1 / 2 by ring] at hc
  exact (Real.log_le_log_iff (sq_pos_of_pos hgm) (mul_pos hgu hgu1)).mp
    (by rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul hgu.ne' hgu1.ne']; linarith)

private lemma gamma_add_half_div_add_one_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) / Real.Gamma (a + 1) ≤ 1 / Real.sqrt a := by
  have hg1 := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)
  rw [div_le_div_iff₀ hg1 (Real.sqrt_pos.mpr ha), one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero hg1.le ?_
  rw [mul_pow, Real.sq_sqrt ha.le]
  calc Real.Gamma (a + 1 / 2) ^ 2 * a ≤ Real.Gamma a * Real.Gamma (a + 1) * a := by
        gcongr; exact gautschi_half_sq ha
    _ = Real.Gamma (a + 1) ^ 2 := by
        linear_combination -Real.Gamma (a + 1) * Real.Gamma_add_one ha.ne'

private lemma gamma_add_one_div_add_half_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1) / Real.Gamma (a + 1 / 2) ≤ Real.sqrt (a + 1 / 2) := by
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2)
  rw [div_le_iff₀ hg]; refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by linarith), show a + 1 = (a + 1 / 2) + 1 / 2 by ring]
  calc Real.Gamma ((a + 1 / 2) + 1 / 2) ^ 2
        ≤ Real.Gamma (a + 1 / 2) * Real.Gamma ((a + 1 / 2) + 1) := gautschi_half_sq (by linarith)
    _ = (a + 1 / 2) * Real.Gamma (a + 1 / 2) ^ 2 := by rw [Real.Gamma_add_one (by linarith)]; ring

private lemma gamma_dup_div (u : ℝ) :
    2 ^ (1 - 2 * u) * Real.Gamma (2 * u) =
      Real.Gamma u * Real.Gamma (u + 1 / 2) / Real.sqrt Real.pi := by
  rw [eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne']
  linear_combination -(Real.Gamma_mul_Gamma_add_half u)

private lemma even_factorial_eq (k : ℕ) :
    (((2 * k)! : ℕ) : ℝ) =
      Real.Gamma ((k : ℝ) + 1 / 2) * (2 : ℝ) ^ (2 * k) * (k ! : ℝ) / Real.sqrt Real.pi := by
  rw [Real.Gamma_nat_add_half_eq_factorial k, show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma sqrt_pi_mul_sqrt_add_half_le {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt Real.pi * Real.sqrt (lam + 1 / 2) ≤ 2 + Real.sqrt 2 * lam := by
  have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [← Real.sqrt_mul Real.pi_pos.le]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.pi_lt_four, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul_of_nonneg_right hs2 hlam.le]

private lemma soninQ_pi_div_two (lam : ℝ) (n : ℕ) :
    soninQ lam n (Real.pi / 2) = (n : ℝ) ^ 2 + 2 * (n : ℝ) * lam + lam := by
  simp [soninQ, Real.sin_pi_div_two]; ring

private lemma soninQ_pi_div_two_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < soninQ lam n (Real.pi / 2) := by rw [soninQ_pi_div_two]; positivity

private lemma soninEnergy_pi_div_two_eq_div_Q {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    soninEnergy lam n (Real.pi / 2) = soninM lam n (Real.pi / 2) / soninQ lam n (Real.pi / 2) := by
  dsimp [soninEnergy, soninM]; field_simp [(soninQ_pi_div_two_pos hlam n).ne']

private lemma weighted_sq_le_zero {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) ^ lam * ((gegenbauerPoly ℝ lam 0).eval x) ^ 2 ≤
      2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi * gegenbauerNormConst lam 0 := by
  have hlhs : (1 - x ^ 2) ^ lam * ((gegenbauerPoly ℝ lam 0).eval x) ^ 2 ≤ 1 := by
    simpa [gegenbauerPoly_zero] using
      Real.rpow_le_one (by nlinarith [hx.1, hx.2]) (by nlinarith [sq_nonneg x]) hlam.le
  have hnorm0 : gegenbauerNormConst lam 0 =
      Real.sqrt Real.pi * Real.Gamma (lam + 1 / 2) / Real.Gamma (lam + 1) := by
    rw [gegenbauerNormConst_def, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
      one_mul, mul_assoc Real.pi, gamma_dup_div lam, Real.Gamma_add_one hlam.ne']
    field_simp [hlam.ne', (Real.Gamma_pos_of_pos hlam).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]; ring
  have hnorm : Real.sqrt Real.pi / Real.sqrt (lam + 1 / 2) ≤ gegenbauerNormConst lam 0 := by
    rw [hnorm0, div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))]
    have hrat := gamma_add_one_div_add_half_le hlam
    rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))] at hrat
    nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
  have h1 : 1 ≤ (2 + Real.sqrt 2 * lam) / Real.pi * gegenbauerNormConst lam 0 := by
    have hpi : Real.pi * Real.sqrt (lam + 1 / 2) ≤ Real.sqrt Real.pi * (2 + Real.sqrt 2 * lam) := by
      calc Real.pi * Real.sqrt (lam + 1 / 2) =
            Real.sqrt Real.pi * (Real.sqrt Real.pi * Real.sqrt (lam + 1 / 2)) := by
              rw [← mul_assoc, ← sq, Real.sq_sqrt Real.pi_pos.le]
        _ ≤ Real.sqrt Real.pi * (2 + Real.sqrt 2 * lam) := by
              gcongr; exact sqrt_pi_mul_sqrt_add_half_le hlam
    calc 1 ≤ (2 + Real.sqrt 2 * lam) / Real.pi * (Real.sqrt Real.pi / Real.sqrt (lam + 1 / 2)) := by
          rw [div_mul_div_comm, one_le_div (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by linarith)))]
          linarith
      _ ≤ _ := by gcongr
  have hexp : 1 ≤ 2 * Real.exp 1 := by linarith [Real.exp_one_gt_two]
  exact hlhs.trans (h1.trans ((le_mul_of_one_le_left (by positivity) hexp).trans_eq (by ring)))

private lemma soninEnergy_pi_div_two_div_normConst_even {lam : ℝ} (hlam : 0 < lam) {k : ℕ}
    (hk : 1 ≤ k) :
    soninEnergy lam (2 * k) (Real.pi / 2) / gegenbauerNormConst lam (2 * k) ≤
      (2 * (k : ℝ) + lam) / (Real.pi * Real.sqrt k * Real.sqrt ((k : ℝ) + lam - 1 / 2)) := by
  have he : soninEnergy lam (2 * k) (Real.pi / 2) = gegenbauerCoeff lam k ^ 2 := by
    simp [soninEnergy, soninFn, soninDeriv, Real.sin_pi_div_two, Real.cos_pi_div_two,
      eval_zero_gegenbauerPoly_even, eval_zero_derivative_gegenbauerPoly_even, mul_pow,
      neg_one_pow_sq]
  have h2 : (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma (2 * (k : ℝ) + 2 * lam) =
      (2 : ℝ) ^ (2 * k) * (Real.Gamma ((k : ℝ) + lam) * Real.Gamma ((k : ℝ) + lam + 1 / 2) /
        Real.sqrt Real.pi) := by
    rw [← gamma_dup_div ((k : ℝ) + lam),
      show (2 : ℝ) * ((k : ℝ) + lam) = 2 * (k : ℝ) + 2 * lam by ring,
      ← mul_assoc, ← Real.rpow_natCast (2 : ℝ) (2 * k), ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  have heq : soninEnergy lam (2 * k) (Real.pi / 2) / gegenbauerNormConst lam (2 * k) =
      ((2 * (k : ℝ) + lam) / Real.pi) *
        (Real.Gamma ((k : ℝ) + lam) / Real.Gamma ((k : ℝ) + lam + 1 / 2)) *
        (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 1)) := by
    rw [he, gegenbauerNormConst_def, gegenbauerCoeff_eq_gamma (by linarith) hlam.ne' k,
      even_factorial_eq k, Real.Gamma_nat_eq_factorial k]
    push_cast; rw [mul_assoc Real.pi, h2]
    field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero), (by positivity : (2 : ℝ) ^ (2 * k) ≠ 0),
      (Real.Gamma_pos_of_pos hlam).ne', (Real.Gamma_pos_of_pos (by positivity)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + lam + 1 / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + 1 / 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_pos.ne']
  rw [heq]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 := gamma_add_half_div_add_one_le (show 0 < (k : ℝ) + lam - 1 / 2 by linarith)
  rw [show (k : ℝ) + lam - 1 / 2 + 1 / 2 = (k : ℝ) + lam by ring,
    show (k : ℝ) + lam - 1 / 2 + 1 = (k : ℝ) + lam + 1 / 2 by ring] at h1
  have h2' := gamma_add_half_div_add_one_le (by positivity : (0 : ℝ) < k)
  have hg1 : 0 ≤ Real.Gamma ((k : ℝ) + lam) / Real.Gamma ((k : ℝ) + lam + 1 / 2) := by positivity
  calc _ ≤ ((2 * (k : ℝ) + lam) / Real.pi) * (1 / Real.sqrt ((k : ℝ) + lam - 1 / 2)) *
          (1 / Real.sqrt k) := by gcongr
    _ = _ := by ring

private lemma soninM_pi_div_two_div_normConst_odd {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    soninM lam (2 * k + 1) (Real.pi / 2) / gegenbauerNormConst lam (2 * k + 1) =
      (2 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1 + lam) / Real.pi) *
        (Real.Gamma ((k : ℝ) + lam + 1) / Real.Gamma ((k : ℝ) + lam + 1 / 2)) *
        (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 1)) := by
  have hm : soninM lam (2 * k + 1) (Real.pi / 2) =
      4 * lam ^ 2 * gegenbauerCoeff (lam + 1) k ^ 2 := by
    simp only [soninM, soninFn, soninDeriv, Real.sin_pi_div_two, Real.cos_pi_div_two,
      eval_zero_gegenbauerPoly_odd, eval_zero_derivative_gegenbauerPoly_odd,
      mul_zero, zero_pow two_ne_zero, zero_add, Real.one_rpow, one_mul, mul_one, zero_sub]
    rw [neg_sq, mul_pow, mul_pow, mul_pow, neg_one_pow_sq]; ring
  have h2 : (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma (2 * (k : ℝ) + 1 + 2 * lam) =
      (2 : ℝ) ^ (2 * k + 1) * (Real.Gamma ((k : ℝ) + lam + 1 / 2) *
        Real.Gamma ((k : ℝ) + lam + 1) / Real.sqrt Real.pi) := by
    rw [show (k : ℝ) + lam + 1 = ((k : ℝ) + lam + 1 / 2) + 1 / 2 by ring,
      ← gamma_dup_div ((k : ℝ) + lam + 1 / 2),
      show (2 : ℝ) * ((k : ℝ) + lam + 1 / 2) = 2 * (k : ℝ) + 1 + 2 * lam by ring,
      ← mul_assoc, ← Real.rpow_natCast (2 : ℝ) (2 * k + 1), ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  rw [hm, gegenbauerNormConst_def, gegenbauerCoeff_eq_gamma (by linarith) (by linarith) k,
    Real.Gamma_add_one hlam.ne', Nat.factorial_succ, Nat.cast_mul, even_factorial_eq k,
    Real.Gamma_nat_eq_factorial k]
  push_cast; rw [mul_assoc Real.pi, h2, pow_succ]
  field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero), (by positivity : (2 : ℝ) ^ (2 * k) ≠ 0),
    hlam.ne', (Real.Gamma_pos_of_pos hlam).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + lam + 1)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + lam + 1 / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + 1 / 2)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_pos.ne']
  rw [add_assoc (k : ℝ) lam 1]; ring

private lemma soninM_one_div_normConst_le {lam : ℝ} (hlam : 0 < lam) :
    soninM lam 1 (Real.pi / 2) / gegenbauerNormConst lam 1 ≤
      2 * (1 + lam) * Real.sqrt (lam + 1 / 2) / Real.sqrt Real.pi := by
  have hm := soninM_pi_div_two_div_normConst_odd hlam 0
  simp only [mul_zero, zero_add, Nat.cast_zero, Real.Gamma_one, div_one,
    Real.Gamma_one_half_eq] at hm
  have h1 := gamma_add_one_div_add_half_le hlam; rw [hm]
  have hpi_rt : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc _ ≤ (2 * 1 * (1 + lam) / Real.pi) * Real.sqrt (lam + 1 / 2) * Real.sqrt Real.pi := by gcongr
    _ = _ := by
        nth_rw 1 [← hpi_rt]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma soninM_odd_succ_div_normConst_le {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 1 ≤ m) :
    soninM lam (2 * m + 1) (Real.pi / 2) / gegenbauerNormConst lam (2 * m + 1) ≤
      2 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1 + lam) * Real.sqrt ((m : ℝ) + lam + 1 / 2) /
        (Real.pi * Real.sqrt m) := by
  have h1 := gamma_add_one_div_add_half_le (show 0 < (m : ℝ) + lam by positivity)
  have h2 := gamma_add_half_div_add_one_le (by positivity : (0 : ℝ) < m)
  rw [soninM_pi_div_two_div_normConst_odd hlam m]
  have hg1 : 0 ≤ Real.Gamma ((m : ℝ) + lam + 1) / Real.Gamma ((m : ℝ) + lam + 1 / 2) := by
    positivity
  calc _ ≤ (2 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1 + lam) / Real.pi) *
          Real.sqrt ((m : ℝ) + lam + 1 / 2) * (1 / Real.sqrt m) := by gcongr
    _ = _ := by ring

private lemma soninEnergy_pi_div_two_le {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    (if lam ≤ 1 then 1 else 2) * soninEnergy lam n (Real.pi / 2) ≤
      2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi * gegenbauerNormConst lam n := by
  have hn_pos := gegenbauerNormConst_pos hlam n
  have hq2_pos := soninQ_pi_div_two_pos hlam n
  have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hE_nn : 0 ≤ soninEnergy lam n (Real.pi / 2) / gegenbauerNormConst lam n := by
    rw [soninEnergy_pi_div_two_eq_div_Q hlam]; dsimp [soninM]; positivity
  have hfin : ∀ E : ℝ, 0 ≤ E → E ≤ 2 * (2 + Real.sqrt 2 * lam) / Real.pi →
      (if lam ≤ 1 then (1 : ℝ) else 2) * E ≤
        2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi := by
    intro E hE0 hE
    have hmul : (if lam ≤ 1 then (1 : ℝ) else 2) ≤ Real.exp 1 := by
      split_ifs <;> linarith [Real.exp_one_gt_two]
    exact (mul_le_mul hmul hE hE0 (Real.exp_pos 1).le).trans_eq (by ring)
  rw [← div_le_iff₀ hn_pos, mul_div_assoc]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    refine hfin _ hE_nn ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1_nn : 0 ≤ (k : ℝ) * ((k : ℝ) + lam - 1 / 2) := by nlinarith
    have hrat : (2 * (k : ℝ) + lam) / (Real.sqrt k * Real.sqrt ((k : ℝ) + lam - 1 / 2)) ≤
        2 * Real.sqrt 2 * Real.sqrt (1 + lam) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg k), div_le_iff₀ (Real.sqrt_pos.mpr (by nlinarith))]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1_nn, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      linarith [mul_nonneg hk_nn (sub_nonneg.mpr hk1),
        mul_nonneg (sq_nonneg (k : ℝ)) hlam.le,
        mul_nonneg hk_nn (sq_nonneg lam),
        mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg lam)]
    have hrt : 2 * Real.sqrt 2 * Real.sqrt (1 + lam) ≤ 2 * (2 + Real.sqrt 2 * lam) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_le_mul_of_nonneg_right hs2 hlam.le]
    calc _ ≤ ((2 * (k : ℝ) + lam) / (Real.sqrt k * Real.sqrt ((k : ℝ) + lam - 1 / 2))) /
            Real.pi := (soninEnergy_pi_div_two_div_normConst_even hlam hk).trans_eq (by ring)
      _ ≤ 2 * (2 + Real.sqrt 2 * lam) / Real.pi := by gcongr; exact hrat.trans hrt
  · rcases k with _ | k
    · simp only [mul_zero, zero_add] at hq2_pos hn_pos ⊢
      have hq_val : soninQ lam 1 (Real.pi / 2) = 1 + 3 * lam := by
        rw [soninQ_pi_div_two]; push_cast; ring
      have hc_le : (if lam ≤ 1 then (1 : ℝ) else 2) * (1 + lam) ≤ soninQ lam 1 (Real.pi / 2) := by
        rw [hq_val]; split_ifs <;> linarith
      have hratio : (if lam ≤ 1 then (1 : ℝ) else 2) *
          ((1 + lam) / soninQ lam 1 (Real.pi / 2)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hq2_pos]; exact hc_le
      have hpi_rt : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      rw [soninEnergy_pi_div_two_eq_div_Q hlam 1, div_div, mul_comm (soninQ lam 1 _), ← div_div]
      calc _ ≤ ((if lam ≤ 1 then (1 : ℝ) else 2) * ((1 + lam) / soninQ lam 1 (Real.pi / 2))) *
              (2 * Real.sqrt (lam + 1 / 2) / Real.sqrt Real.pi) := by
            have hle := div_le_div_of_nonneg_right (soninM_one_div_normConst_le hlam) hq2_pos.le
            have hif : 0 ≤ (if lam ≤ 1 then (1 : ℝ) else 2) := by split_ifs <;> norm_num
            exact (mul_le_mul_of_nonneg_left hle hif).trans_eq (by ring)
        _ ≤ 1 * (2 * Real.sqrt (lam + 1 / 2) / Real.sqrt Real.pi) := by gcongr
        _ = 2 * (Real.sqrt Real.pi * Real.sqrt (lam + 1 / 2)) / Real.pi := by
            rw [one_mul, div_eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne' Real.pi_pos.ne']
            calc 2 * Real.sqrt (lam + 1 / 2) * Real.pi
                = 2 * Real.sqrt (lam + 1 / 2) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
                  rw [hpi_rt]
              _ = _ := by ring
        _ ≤ 2 * (2 + Real.sqrt 2 * lam) / Real.pi := by
            gcongr; exact sqrt_pi_mul_sqrt_add_half_le hlam
        _ ≤ 2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi := by
            have he1 : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
            calc 2 * (2 + Real.sqrt 2 * lam) / Real.pi
                  ≤ Real.exp 1 * (2 * (2 + Real.sqrt 2 * lam) / Real.pi) :=
                    le_mul_of_one_le_left (by positivity) he1
                _ = _ := by ring
    · set m := k + 1
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      refine hfin _ hE_nn ?_
      have hprod_le : (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1 + lam) ≤
          soninQ lam (2 * m + 1) (Real.pi / 2) := by
        rw [soninQ_pi_div_two]; push_cast; nlinarith
      have hk_rt : Real.sqrt ((m : ℝ) + lam + 1 / 2) / Real.sqrt m ≤ 2 + Real.sqrt 2 * lam := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
        have hsq2 : 3 / 2 + lam ≤ (2 + Real.sqrt 2 * lam) ^ 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            mul_le_mul_of_nonneg_right hs2 hlam.le]
        exact (show (m : ℝ) + lam + 1 / 2 ≤ (3 / 2 + lam) * (m : ℝ) by nlinarith).trans
          (mul_le_mul_of_nonneg_right hsq2 (by linarith))
      rw [soninEnergy_pi_div_two_eq_div_Q hlam, div_div, mul_comm (soninQ lam (2 * m + 1) _),
        ← div_div]
      calc _ ≤ (2 * ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1 + lam)) *
              Real.sqrt ((m : ℝ) + lam + 1 / 2) / (Real.pi * Real.sqrt m)) /
              soninQ lam (2 * m + 1) (Real.pi / 2) := by
            have hs_bd := soninM_odd_succ_div_normConst_le hlam (show 1 ≤ m by omega)
            rw [mul_assoc (2 : ℝ) (2 * (m : ℝ) + 1)] at hs_bd
            exact div_le_div_of_nonneg_right hs_bd hq2_pos.le
        _ ≤ (2 * soninQ lam (2 * m + 1) (Real.pi / 2) * Real.sqrt ((m : ℝ) + lam + 1 / 2) /
              (Real.pi * Real.sqrt m)) / soninQ lam (2 * m + 1) (Real.pi / 2) := by gcongr
        _ = 2 * (Real.sqrt ((m : ℝ) + lam + 1 / 2) / Real.sqrt m) / Real.pi := by
            field_simp [hq2_pos.ne', (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < m)).ne',
              Real.pi_pos.ne']
        _ ≤ 2 * (2 + Real.sqrt 2 * lam) / Real.pi := by gcongr

private lemma caseB_midpoint_bound {lam q1 : ℝ} (hlam : 1 < lam) {n : ℕ} (hn : 1 ≤ n)
    (hq1 : 0 < q1)
    (hqr : soninQ lam n (Real.pi / 2) / q1 ≤
      Real.sqrt (2 * Real.pi / (1 + 1 / Real.sqrt 2)) *
        (Real.sqrt (soninQ lam n (Real.pi / 2)) / ((n : ℝ) + lam)) *
        Real.sqrt (lam * (lam - 1))) :
    soninM lam n (Real.pi / 2) / q1 ≤
      2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi * gegenbauerNormConst lam n := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hn_pos := gegenbauerNormConst_pos hlam0 n
  have hq2_pos := soninQ_pi_div_two_pos hlam0 n
  have hq2_rt : Real.sqrt (soninQ lam n (Real.pi / 2)) * Real.sqrt (soninQ lam n (Real.pi / 2)) =
      soninQ lam n (Real.pi / 2) := Real.mul_self_sqrt hq2_pos.le
  have hratio : soninM lam n (Real.pi / 2) /
      (gegenbauerNormConst lam n * ((n : ℝ) + lam) * Real.sqrt (soninQ lam n (Real.pi / 2))) ≤
      Real.sqrt 6 / Real.pi := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hrt6 : Real.sqrt (soninQ lam (2 * k) (Real.pi / 2)) /
          (Real.sqrt k * Real.sqrt ((k : ℝ) + lam - 1 / 2)) ≤ Real.sqrt 6 := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg k), ← Real.sqrt_div hq2_pos.le]
        refine Real.sqrt_le_sqrt ((div_le_iff₀ (by nlinarith)).mpr ?_)
        rw [soninQ_pi_div_two]; push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hk1),
          mul_nonneg (sub_nonneg.mpr hk1) hlam0.le]
      have hE := soninEnergy_pi_div_two_div_normConst_even hlam0 hk
      have heq : soninM lam (2 * k) (Real.pi / 2) /
            (gegenbauerNormConst lam (2 * k) * (((2 * k : ℕ) : ℝ) + lam) *
              Real.sqrt (soninQ lam (2 * k) (Real.pi / 2))) =
          (soninEnergy lam (2 * k) (Real.pi / 2) / gegenbauerNormConst lam (2 * k)) *
            Real.sqrt (soninQ lam (2 * k) (Real.pi / 2)) / (2 * (k : ℝ) + lam) := by
        rw [soninEnergy_pi_div_two_eq_div_Q hlam0]
        have hcast : (((2 * k : ℕ) : ℝ)) = 2 * (k : ℝ) := by push_cast; ring
        rw [hcast]
        nth_rw 2 [← hq2_rt]
        field_simp [(Real.sqrt_pos.mpr hq2_pos).ne', hn_pos.ne',
          (by positivity : 2 * (k : ℝ) + lam ≠ 0)]
      rw [heq]
      calc _ ≤ ((2 * (k : ℝ) + lam) / (Real.pi * Real.sqrt k * Real.sqrt ((k : ℝ) + lam - 1 / 2))) *
              Real.sqrt (soninQ lam (2 * k) (Real.pi / 2)) / (2 * (k : ℝ) + lam) := by gcongr
        _ = (Real.sqrt (soninQ lam (2 * k) (Real.pi / 2)) /
              (Real.sqrt k * Real.sqrt ((k : ℝ) + lam - 1 / 2))) / Real.pi := by
            field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < k)).ne',
              (Real.sqrt_pos.mpr (by linarith : 0 < (k : ℝ) + lam - 1 / 2)).ne',
              (by positivity : 2 * (k : ℝ) + lam ≠ 0)]
        _ ≤ Real.sqrt 6 / Real.pi := by gcongr
    · rcases k with _ | k
      · simp only [mul_zero, zero_add] at hq2_pos hn_pos ⊢
        have hq_val : soninQ lam 1 (Real.pi / 2) = 1 + 3 * lam := by
          rw [soninQ_pi_div_two]; push_cast; ring
        have h3pi : 2 * Real.sqrt (lam + 1 / 2) /
            (Real.sqrt Real.pi * Real.sqrt (soninQ lam 1 (Real.pi / 2))) ≤
            Real.sqrt 6 / Real.pi := by
          rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr hq2_pos))
            Real.pi_pos]
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
            Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hq2_pos.le, Real.sq_sqrt (by norm_num)]
          have h_bd : 4 * (lam + 1 / 2) ≤ 3 / 2 * soninQ lam 1 (Real.pi / 2) := by
            rw [hq_val]; linarith
          calc 2 ^ 2 * (lam + 1 / 2) * Real.pi ^ 2
              ≤ (3 / 2 * soninQ lam 1 (Real.pi / 2)) * Real.pi ^ 2 := by
                nlinarith [sq_nonneg Real.pi]
            _ ≤ (3 / 2 * soninQ lam 1 (Real.pi / 2)) * (4 * Real.pi) := by
                gcongr; nlinarith [Real.pi_lt_four, Real.pi_pos]
            _ = 6 * (Real.pi * soninQ lam 1 (Real.pi / 2)) := by ring
        calc _ = (soninM lam 1 (Real.pi / 2) / gegenbauerNormConst lam 1) /
                ((1 + lam) * Real.sqrt (soninQ lam 1 (Real.pi / 2))) := by
              rw [Nat.cast_one, div_div]; ring
          _ ≤ (2 * (1 + lam) * Real.sqrt (lam + 1 / 2) / Real.sqrt Real.pi) /
                ((1 + lam) * Real.sqrt (soninQ lam 1 (Real.pi / 2))) :=
              div_le_div_of_nonneg_right (soninM_one_div_normConst_le hlam0) (by positivity)
          _ = 2 * Real.sqrt (lam + 1 / 2) /
                (Real.sqrt Real.pi * Real.sqrt (soninQ lam 1 (Real.pi / 2))) := by
              field_simp [(by positivity : 1 + lam ≠ 0), (Real.sqrt_pos.mpr Real.pi_pos).ne',
                (Real.sqrt_pos.mpr hq2_pos).ne']
          _ ≤ Real.sqrt 6 / Real.pi := h3pi
      · set m := k + 1
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hrt6 : 2 * (2 * (m : ℝ) + 1) * Real.sqrt ((m : ℝ) + lam + 1 / 2) /
            (Real.sqrt m * Real.sqrt (soninQ lam (2 * m + 1) (Real.pi / 2))) ≤ Real.sqrt 6 := by
          rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hq2_pos))]
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by linarith), Real.sq_sqrt hq2_pos.le, Real.sq_sqrt (by norm_num)]
          rw [soninQ_pi_div_two]; push_cast
          nlinarith [mul_nonneg (sub_nonneg.mpr hm1) hlam0.le,
            mul_nonneg (sub_nonneg.mpr hm1) (sq_nonneg (2 * (m : ℝ) + 1))]
        have hcast : (((2 * m + 1 : ℕ) : ℝ)) = 2 * (m : ℝ) + 1 := by push_cast; ring
        calc _ = (soninM lam (2 * m + 1) (Real.pi / 2) / gegenbauerNormConst lam (2 * m + 1)) /
                (((2 * (m : ℝ) + 1) + lam) * Real.sqrt (soninQ lam (2 * m + 1) (Real.pi / 2))) := by
              rw [div_div, hcast]; ring
          _ ≤ (2 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1 + lam) * Real.sqrt ((m : ℝ) + lam + 1 / 2) /
                (Real.pi * Real.sqrt m)) /
                ((2 * (m : ℝ) + 1 + lam) * Real.sqrt (soninQ lam (2 * m + 1) (Real.pi / 2))) :=
              div_le_div_of_nonneg_right (soninM_odd_succ_div_normConst_le hlam0 (by omega))
                (by positivity)
          _ = (2 * (2 * (m : ℝ) + 1) * Real.sqrt ((m : ℝ) + lam + 1 / 2) /
                (Real.sqrt m * Real.sqrt (soninQ lam (2 * m + 1) (Real.pi / 2)))) / Real.pi := by
              field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < m)).ne',
                (Real.sqrt_pos.mpr hq2_pos).ne', (by positivity : 2 * (m : ℝ) + 1 + lam ≠ 0)]
          _ ≤ Real.sqrt 6 / Real.pi := by gcongr
  have hlam_rt : Real.sqrt (lam * (lam - 1)) ≤ lam := by
    conv_rhs => rw [← Real.sqrt_sq hlam0.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1s2 : (5 / 3 : ℝ) < 1 + 1 / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    have : 2 / 3 < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
    linarith
  have h12pi : Real.sqrt (12 * Real.pi / (1 + 1 / Real.sqrt 2)) ≤ 4 * Real.sqrt 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hdiv := div_le_div₀ (by positivity : (0 : ℝ) ≤ 12 * 4)
      (by linarith [Real.pi_lt_four] : 12 * Real.pi ≤ 12 * 4)
      (by norm_num : (0 : ℝ) < 5 / 3) h1s2.le
    linarith
  have hq_nn : 0 ≤ soninQ lam n (Real.pi / 2) / q1 := div_nonneg hq2_pos.le hq1.le
  rw [← div_le_iff₀ hn_pos]
  have heq_main : soninM lam n (Real.pi / 2) / q1 / gegenbauerNormConst lam n =
      (soninM lam n (Real.pi / 2) /
        (gegenbauerNormConst lam n * ((n : ℝ) + lam) * Real.sqrt (soninQ lam n (Real.pi / 2)))) *
        (soninQ lam n (Real.pi / 2) / q1) *
        (((n : ℝ) + lam) / Real.sqrt (soninQ lam n (Real.pi / 2))) := by
    nth_rw 2 [← hq2_rt]
    field_simp [hq1.ne', hn_pos.ne', (Real.sqrt_pos.mpr hq2_pos).ne',
      (by positivity : (n : ℝ) + lam ≠ 0)]
  rw [heq_main]
  have hN_nn : 0 ≤ ((n : ℝ) + lam) / Real.sqrt (soninQ lam n (Real.pi / 2)) := by positivity
  calc _ ≤ (Real.sqrt 6 / Real.pi) * (Real.sqrt (2 * Real.pi / (1 + 1 / Real.sqrt 2)) *
          (Real.sqrt (soninQ lam n (Real.pi / 2)) / ((n : ℝ) + lam)) * lam) *
          (((n : ℝ) + lam) / Real.sqrt (soninQ lam n (Real.pi / 2))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hratio ?_ hq_nn (by positivity)) hN_nn
        exact hqr.trans (by gcongr)
    _ = (Real.sqrt 6 * Real.sqrt (2 * Real.pi / (1 + 1 / Real.sqrt 2))) * lam / Real.pi := by
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hq2_pos).ne',
          (by positivity : (n : ℝ) + lam ≠ 0)]
    _ = Real.sqrt (12 * Real.pi / (1 + 1 / Real.sqrt 2)) * lam / Real.pi := by
        rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * (2 * Real.pi / (1 + 1 / Real.sqrt 2)) =
          12 * Real.pi / (1 + 1 / Real.sqrt 2) by ring]
    _ ≤ 4 * Real.sqrt 2 * lam / Real.pi := by gcongr
    _ ≤ 2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi := by
        refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
        have h4e : (4 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.exp_one_gt_two]
        have hnn : 0 ≤ Real.sqrt 2 * lam := by positivity
        nlinarith

private lemma sin_sub_sin_ge_half_mul_cos {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ Real.pi / 2) :
    (1 / 2 : ℝ) * (t - a) * Real.cos a ≤ Real.sin t - Real.sin a := by
  rcases eq_or_lt_of_le (hat.trans ht) with ha_eq | ha_lt
  · have : t = a := by linarith
    subst this; simp
  set d : ℝ := Real.pi / 2 - a
  have hd0 : 0 < d := sub_pos.mpr ha_lt
  have htan := Real.le_tan (by linarith : 0 ≤ d / 2)
    (by dsimp [d]; linarith [Real.pi_pos] : d / 2 < Real.pi / 2)
  have hcos_half : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [d]; linarith [Real.pi_pos]⟩
  have hsin_half : 0 ≤ Real.sin (d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by dsimp [d]; linarith [Real.pi_pos])
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_half] at htan
  have hend : (1 / 2 : ℝ) * d * Real.cos a ≤ 1 - Real.sin a := by
    have h1 : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
      have hs := Real.sin_sq_eq_half_sub (d / 2); rw [show 2 * (d / 2) = d by ring] at hs; linarith
    have h2 : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
      simpa [show 2 * (d / 2) = d by ring] using Real.sin_two_mul (d / 2)
    rw [← (by simp [d, Real.cos_pi_div_two_sub] : Real.cos d = Real.sin a),
      ← (by simp [d, Real.sin_pi_div_two_sub] : Real.sin d = Real.cos a), h1, h2]
    nlinarith
  let α : ℝ := (t - a) / d
  have hα_nonneg : 0 ≤ α := div_nonneg (sub_nonneg.mpr hat) hd0.le
  have h1α_nonneg : 0 ≤ 1 - α :=
    sub_nonneg.mpr ((div_le_one hd0).mpr (show t - a ≤ d by dsimp [d]; linarith))
  have ha_mem : a ∈ Icc 0 Real.pi := ⟨ha0, ha_lt.le.trans (by linarith [Real.pi_pos])⟩
  have hpi_mem : Real.pi / 2 ∈ Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 ha_mem hpi_mem h1α_nonneg hα_nonneg (by ring)
  simp only [smul_eq_mul, Real.sin_pi_div_two, mul_one] at hconc
  have hpi2 : Real.pi / 2 = a + d := by dsimp [d]; ring
  rw [show (1 - α) * a + α * (Real.pi / 2) = t by
    rw [hpi2]; dsimp [α]; field_simp [hd0.ne']; ring] at hconc
  calc (1 / 2 : ℝ) * (t - a) * Real.cos a = α * ((1 / 2 : ℝ) * d * Real.cos a) := by
        dsimp [α]; field_simp [hd0.ne']
    _ ≤ α * (1 - Real.sin a) := by gcongr
    _ ≤ Real.sin t - Real.sin a := by linarith

private lemma sonin_pos_on_Ioc_tc {lam : ℝ} (hlam : 1 < lam) {n : ℕ} (hn : 1 ≤ n) :
    let θc := Real.arcsin (Real.sqrt (lam * (lam - 1)) / ((n : ℝ) + lam))
    θc ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ (∀ t ∈ Ioo (0 : ℝ) θc, soninQ lam n t < 0) ∧
      (∀ t ∈ Ioc θc (Real.pi / 2), 0 < soninQ lam n t) ∧
      (∀ t ∈ Ioc (0 : ℝ) θc, 0 < soninFn lam n t ∧ 0 < soninDeriv lam n t) := by
  intro θc
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  set N : ℝ := (n : ℝ) + lam
  have hN : 0 < N := by positivity
  set sc : ℝ := Real.sqrt (lam * (lam - 1)) / N
  have hsc_pos : 0 < sc := div_pos (Real.sqrt_pos.mpr (by nlinarith)) hN
  have hsc_lt : sc < 1 := by
    rw [div_lt_one hN]; refine (Real.sqrt_lt (by nlinarith) hN.le).mpr ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [N]; nlinarith
  have hθc0 : 0 < θc := Real.arcsin_pos.mpr hsc_pos
  have hθc_pi2 : θc < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hsc_lt
  have hsin_θc : Real.sin θc = sc := Real.sin_arcsin (by linarith) hsc_lt.le
  have hQ_sign : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      soninQ lam n t = N ^ 2 * (Real.sin t ^ 2 - sc ^ 2) / Real.sin t ^ 2 := by
    intro t ht
    have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    have hsc_sq : sc ^ 2 = lam * (lam - 1) / N ^ 2 := by
      dsimp [sc]; rw [div_pow, Real.sq_sqrt (by nlinarith)]
    dsimp [soninQ]; rw [hsc_sq]; field_simp [hs, hN.ne']; ring
  have hQ_neg : ∀ t ∈ Ioo (0 : ℝ) θc, soninQ lam n t < 0 := by
    intro t ht
    have ht_pi : t ∈ Ioo (0 : ℝ) Real.pi := ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos, hθc_pi2])⟩
    rw [hQ_sign t ht_pi]
    have hst : Real.sin t < sc := hsin_θc ▸ Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, ht.1], ht.2.le.trans hθc_pi2.le⟩
      ⟨by linarith [Real.pi_pos, hθc0], hθc_pi2.le⟩ ht.2
    have hst0 := Real.sin_pos_of_pos_of_lt_pi ht_pi.1 ht_pi.2
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hN) (by nlinarith))
      (sq_pos_of_pos hst0)
  have hQ_pos : ∀ t ∈ Ioc θc (Real.pi / 2), 0 < soninQ lam n t := by
    intro t ht
    have ht_pi : t ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨hθc0.trans ht.1, ht.2.trans_lt (by linarith [Real.pi_pos])⟩
    rw [hQ_sign t ht_pi]
    have hst : sc < Real.sin t := hsin_θc ▸ Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, hθc0], hθc_pi2.le⟩ ⟨by linarith [Real.pi_pos, ht_pi.1], ht.2⟩ ht.1
    exact div_pos (mul_pos (sq_pos_of_pos hN) (by nlinarith))
      (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht_pi.1 ht_pi.2))
  have hloc : ∃ δ ∈ Ioo (0 : ℝ) θc,
      ∀ t ∈ Ioo (0 : ℝ) δ, 0 < soninFn lam n t ∧ 0 < soninDeriv lam n t := by
    let P := gegenbauerPoly ℝ lam n
    let g1 : ℝ → ℝ := fun t ↦ P.eval (Real.cos t)
    let g2 : ℝ → ℝ := fun t ↦ lam * Real.cos t * P.eval (Real.cos t) -
      Real.sin t ^ 2 * P.derivative.eval (Real.cos t)
    have hg1_c : Continuous g1 := (continuous_poly_eval P).comp Real.continuous_cos
    have hg2_c : Continuous g2 := ((continuous_const.mul Real.continuous_cos).mul hg1_c).sub
      ((Real.continuous_sin.pow 2).mul
        ((continuous_poly_eval P.derivative).comp Real.continuous_cos))
    have hg1_0 : 0 < g1 0 := by
      dsimp [g1, P]; rw [Real.cos_zero]; exact eval_one_gegenbauerPoly_pos hlam0 n
    have hg2_0 : 0 < g2 0 := by
      dsimp [g2, P]; rw [Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, zero_mul, sub_zero,
        mul_one]
      exact mul_pos hlam0 (eval_one_gegenbauerPoly_pos hlam0 n)
    obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp
      ((hg1_c.continuousAt.eventually (Ioi_mem_nhds hg1_0)).and
        (hg2_c.continuousAt.eventually (Ioi_mem_nhds hg2_0)))
    refine ⟨min ε (θc / 2), ⟨lt_min hε (half_pos hθc0),
      (min_le_right _ _).trans_lt (half_lt_self hθc0)⟩, fun t ht ↦ ?_⟩
    obtain ⟨hg1_t, hg2_t⟩ := hmem (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _))
    have hsin_t := Real.sin_pos_of_pos_of_lt_pi ht.1
      ((ht.2.trans_le (min_le_right _ _)).trans (by linarith [Real.pi_pos, hθc_pi2]))
    have hder : soninDeriv lam n t = Real.sin t ^ (lam - 1) * g2 t := by
      have hpow : Real.sin t ^ (lam - 1) * Real.sin t ^ 2 = Real.sin t ^ (lam + 1) := by
        rw [← Real.rpow_natCast (Real.sin t) 2, ← Real.rpow_add hsin_t]; congr 1; push_cast; ring
      dsimp [soninDeriv, g2, P]
      rw [← hpow]; ring
    exact ⟨mul_pos (Real.rpow_pos_of_pos hsin_t _) hg1_t,
      hder ▸ mul_pos (Real.rpow_pos_of_pos hsin_t _) hg2_t⟩
  obtain ⟨δ, hδ, hpos_δ⟩ := hloc
  refine ⟨⟨hθc0, hθc_pi2⟩, hQ_neg, hQ_pos, fun t ht ↦ ?_⟩
  let t0 : ℝ := min (δ / 2) (t / 2)
  have ht0_pos : 0 < t0 := lt_min (by linarith [hδ.1]) (by linarith [ht.1])
  have ht0_lt_t : t0 < t := (min_le_right _ _).trans_lt (by linarith [ht.1])
  obtain ⟨hf0, hd0⟩ := hpos_δ t0 ⟨ht0_pos, (min_le_left _ _).trans_lt (by linarith [hδ.1])⟩
  have hprod_mono : MonotoneOn (fun θ : ℝ ↦ soninFn lam n θ * soninDeriv lam n θ) (Icc t0 θc) :=
    mono_Icc ((continuous_soninFn hlam0 n).continuousOn.mul
      (continuousOn_soninDeriv lam n ht0_pos (by linarith [Real.pi_pos, hθc_pi2])))
      (fun θ hθ ↦ hasDerivAt_soninProd lam n
        ⟨ht0_pos.trans hθ.1, hθ.2.trans (by linarith [Real.pi_pos, hθc_pi2])⟩)
      (fun θ hθ ↦ sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg
        (hQ_neg θ ⟨ht0_pos.trans hθ.1, hθ.2⟩).le (sq_nonneg _)) (sq_nonneg _)))
  have hprod_pos : ∀ θ ∈ Icc t0 θc, 0 < soninFn lam n θ * soninDeriv lam n θ := fun θ hθ ↦
    lt_of_lt_of_le (mul_pos hf0 hd0) (hprod_mono ⟨le_rfl, ht0_lt_t.le.trans ht.2⟩ hθ hθ.1)
  have hft_pos : 0 < soninFn lam n t := by
    by_contra hle; push Not at hle
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' ht0_lt_t.le
      (continuous_soninFn hlam0 n).continuousOn ⟨hle, hf0.le⟩
    have hξp := hprod_pos ξ ⟨hξ.1, hξ.2.trans ht.2⟩
    rw [hξ0, zero_mul] at hξp; exact lt_irrefl 0 hξp
  exact ⟨hft_pos, pos_of_mul_pos_right (hprod_pos t ⟨ht0_lt_t.le, ht.2⟩) hft_pos.le⟩

private lemma sonin_theta1_spec {lam : ℝ} (hlam : 1 < lam) {n : ℕ} (hn : 1 ≤ n) :
    let θc := Real.arcsin (Real.sqrt (lam * (lam - 1)) / ((n : ℝ) + lam))
    ∃ θ₁ ∈ Ioc θc (Real.pi / 2), soninDeriv lam n θ₁ = 0 ∧
      (∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2), soninFn lam n θ ^ 2 ≤ soninFn lam n θ₁ ^ 2) ∧
      soninQ lam n θ₁ * soninFn lam n θ₁ ^ 2 ≤ soninM lam n (Real.pi / 2) ∧
      1 ≤ θ₁ * (θ₁ - θc) * soninQ lam n θ₁ := by
  intro θc
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨hθc, hQ_neg, hQ_pos_Ioc, hpos_tc⟩ := sonin_pos_on_Ioc_tc hlam hn
  have hθc_pi : θc ∈ Ioo (0 : ℝ) Real.pi := ⟨hθc.1, hθc.2.trans (by linarith [Real.pi_pos])⟩
  obtain ⟨hfc_pos, hdc_pos⟩ := hpos_tc θc ⟨hθc.1, le_rfl⟩
  have hcont_d := continuousOn_soninDeriv lam n (b := Real.pi / 2) hθc.1 (by linarith [Real.pi_pos])
  let S : Set ℝ := {θ ∈ Icc θc (Real.pi / 2) | soninDeriv lam n θ = 0}
  have hS_bdd : BddBelow S := ⟨θc, fun _ h ↦ h.1.1⟩
  have hS_ne : S.Nonempty := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨Real.pi / 2, ⟨hθc.2.le, le_rfl⟩, ?_⟩
      simp [soninDeriv, Real.sin_pi_div_two, Real.cos_pi_div_two,
        eval_zero_derivative_gegenbauerPoly_even]
    · have hf_pi2 : soninFn lam (2 * k + 1) (Real.pi / 2) = 0 := by
        simp [soninFn, Real.sin_pi_div_two, Real.cos_pi_div_two, eval_zero_gegenbauerPoly_odd]
      obtain ⟨θm, hθm_mem, hθm_max⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr hθc.2.le) (continuous_soninFn hlam0 (2 * k + 1)).continuousOn
      have hθm_ne_c : θm ≠ θc := by
        intro h_eq
        have hslope := (hasDerivAt_soninFn lam (2 * k + 1) hθc_pi).tendsto_slope_zero_right
        obtain ⟨h, hh_pos, hh_mem⟩ := ((hslope.eventually (Ioi_mem_nhds hdc_pos)).and
          (Ioo_mem_nhdsGT (sub_pos.mpr hθc.2))).exists
        have hle : soninFn lam (2 * k + 1) (θc + h) ≤ soninFn lam (2 * k + 1) θm :=
          hθm_max ⟨by linarith [hh_mem.1], by linarith [hh_mem.2]⟩
        rw [h_eq] at hle
        simp only [smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hh_mem.1)] at hh_pos
        linarith
      have hθm_ne_pi2 : θm ≠ Real.pi / 2 := by
        intro h_eq
        have hle : soninFn lam (2 * k + 1) θc ≤ soninFn lam (2 * k + 1) θm :=
          hθm_max (left_mem_Icc.mpr hθc.2.le)
        rw [h_eq, hf_pi2] at hle; linarith
      have hθm_Ioo : θm ∈ Ioo θc (Real.pi / 2) :=
        ⟨lt_of_le_of_ne hθm_mem.1 hθm_ne_c.symm, lt_of_le_of_ne hθm_mem.2 hθm_ne_pi2⟩
      exact ⟨θm, hθm_mem, (hθm_max.isLocalMax (Icc_mem_nhds hθm_Ioo.1 hθm_Ioo.2)).hasDerivAt_eq_zero
        (hasDerivAt_soninFn lam (2 * k + 1) ⟨hθc.1.trans hθm_Ioo.1,
          hθm_Ioo.2.trans (by linarith [Real.pi_pos])⟩)⟩
  let θ₁ : ℝ := sInf S
  have hθ₁_mem : θ₁ ∈ S :=
    (hcont_d.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem hS_ne hS_bdd
  have hθ₁_ne : θ₁ ≠ θc := fun h ↦ by have h0 := hθ₁_mem.2; rw [h] at h0; linarith
  have hθ₁_Ioc : θ₁ ∈ Ioc θc (Real.pi / 2) := ⟨lt_of_le_of_ne hθ₁_mem.1.1 hθ₁_ne.symm, hθ₁_mem.1.2⟩
  have hd_pos_θ1 : ∀ θ ∈ Ico θc θ₁, 0 < soninDeriv lam n θ := by
    intro θ hθ
    by_contra hle; push Not at hle
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hθ.1
      (hcont_d.mono (Icc_subset_Icc_right (hθ.2.le.trans hθ₁_Ioc.2))) ⟨hle, hdc_pos.le⟩
    exact (csInf_le hS_bdd ⟨⟨hξ.1, (hξ.2.trans_lt hθ.2).le.trans hθ₁_Ioc.2⟩, hξ0⟩).not_gt
      (hξ.2.trans_lt hθ.2)
  have hf_mono : MonotoneOn (soninFn lam n) (Icc 0 θ₁) :=
    mono_Icc (continuous_soninFn hlam0 n).continuousOn
      (fun θ hθ ↦ hasDerivAt_soninFn lam n
        ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos, hθ₁_Ioc.2])⟩)
      fun θ hθ ↦ by
        rcases le_or_gt θ θc with hle | hgt
        · exact (hpos_tc θ ⟨hθ.1, hle⟩).2.le
        · exact (hd_pos_θ1 θ ⟨hgt.le, hθ.2⟩).le
  have hf_pos_θ1 : ∀ θ ∈ Ioc 0 θ₁, 0 < soninFn lam n θ := fun θ hθ ↦ by
    rcases le_or_gt θ θc with hle | hgt
    · exact (hpos_tc θ ⟨hθ.1, hle⟩).1
    · exact hfc_pos.trans_le (hf_mono ⟨hθc.1.le, hθ₁_Ioc.1.le⟩ ⟨hθ.1.le, hθ.2⟩ hgt.le)
  have hQ_mono : MonotoneOn (soninQ lam n) (Ioc 0 (Real.pi / 2)) := mono_Ioc
    (fun θ hθ ↦ hasDerivAt_soninQ lam n ⟨hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩)
    (fun θ hθ ↦ soninQDeriv_nonneg hlam.le ⟨hθ.1, hθ.2.le⟩)
  have hE_anti : AntitoneOn (soninEnergy lam n) (Ioc θc (Real.pi / 2)) := anti_Ioc
    (fun θ hθ ↦ hasDerivAt_soninEnergy lam n
      ⟨hθc.1.trans hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩
      (hQ_pos_Ioc θ hθ).ne')
    fun θ hθ ↦ by
      rw [neg_mul]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (mul_nonneg (sq_nonneg _)
          (soninQDeriv_nonneg hlam.le ⟨hθc.1.trans hθ.1, hθ.2.le⟩)))
        (sq_nonneg _)
  have hmax_all : ∀ θ ∈ Ioc 0 (Real.pi / 2), soninFn lam n θ ^ 2 ≤ soninFn lam n θ₁ ^ 2 := by
    intro θ hθ
    rcases le_or_gt θ θ₁ with hle | hgt
    · exact pow_le_pow_left₀ (hf_pos_θ1 θ ⟨hθ.1, hle⟩).le
        (hf_mono ⟨hθ.1.le, hle⟩ ⟨hθc.1.le.trans hθ₁_Ioc.1.le, le_rfl⟩ hle) 2
    · have hE := hE_anti hθ₁_Ioc ⟨hθ₁_Ioc.1.trans hgt, hθ.2⟩ hgt.le
      have hq1 : soninEnergy lam n θ₁ = soninFn lam n θ₁ ^ 2 := by
        dsimp [soninEnergy]; rw [hθ₁_mem.2]; ring
      exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
        (hQ_pos_Ioc θ ⟨hθ₁_Ioc.1.trans hgt, hθ.2⟩).le)).trans (hE.trans_eq hq1)
  have hM_mono : MonotoneOn (soninM lam n) (Ioc 0 (Real.pi / 2)) := mono_Ioc
    (fun θ hθ ↦ hasDerivAt_soninM lam n ⟨hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩)
    (fun θ hθ ↦ mul_nonneg (soninQDeriv_nonneg hlam.le ⟨hθ.1, hθ.2.le⟩) (sq_nonneg _))
  have hM_le : soninQ lam n θ₁ * soninFn lam n θ₁ ^ 2 ≤ soninM lam n (Real.pi / 2) := by
    simpa [soninM, hθ₁_mem.2] using
      hM_mono ⟨hθc.1.trans hθ₁_Ioc.1, hθ₁_Ioc.2⟩ ⟨by positivity, le_rfl⟩ hθ₁_Ioc.2
  have hθ₁_pos : 0 < θ₁ := hθc.1.trans hθ₁_Ioc.1
  have h01 : soninFn lam n θ₁ ≤ θ₁ * soninDeriv lam n θc := by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (soninFn lam n) (soninDeriv lam n)
      hθ₁_pos (continuous_soninFn hlam0 n).continuousOn fun θ hθ ↦
        hasDerivAt_soninFn lam n ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos, hθ₁_Ioc.2])⟩
    have hf0 : soninFn lam n 0 = 0 := by simp [soninFn, Real.zero_rpow hlam0.ne']
    rw [hf0, sub_zero, sub_zero, eq_div_iff hθ₁_pos.ne'] at hξ_eq
    have hd_le : soninDeriv lam n ξ ≤ soninDeriv lam n θc := by
      rcases le_or_gt ξ θc with hle | hgt
      · refine (mono_Ioc (fun θ hθ ↦ hasDerivAt_soninDeriv lam n
            ⟨hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos, hθc.2])⟩)
          fun θ hθ ↦ by
            rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
              (hQ_neg θ hθ).le (hpos_tc θ ⟨hθ.1, hθ.2.le⟩).1.le)) ⟨hξ.1, hle⟩ ⟨hθc.1, le_rfl⟩ hle
      · refine (anti_Icc (hcont_d.mono (Icc_subset_Icc_right hθ₁_Ioc.2))
          (fun θ hθ ↦ hasDerivAt_soninDeriv lam n
            ⟨hθc.1.trans hθ.1, hθ.2.trans (by linarith [Real.pi_pos, hθ₁_Ioc.2])⟩)
          fun θ hθ ↦ by
            rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg
              (hQ_pos_Ioc θ ⟨hθ.1, hθ.2.le.trans hθ₁_Ioc.2⟩).le
              (hf_pos_θ1 θ ⟨hθc.1.trans hθ.1, hθ.2.le⟩).le))
          ⟨le_rfl, hθ₁_Ioc.1.le⟩ ⟨hgt.le, hξ.2.le⟩ hgt.le
    calc soninFn lam n θ₁ = θ₁ * soninDeriv lam n ξ := by linarith
      _ ≤ θ₁ * soninDeriv lam n θc := by gcongr
  have h1c : soninDeriv lam n θc ≤ (θ₁ - θc) * soninQ lam n θ₁ * soninFn lam n θ₁ := by
    obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope (soninDeriv lam n)
      (fun θ ↦ -soninQ lam n θ * soninFn lam n θ) hθ₁_Ioc.1
      (hcont_d.mono (Icc_subset_Icc_right hθ₁_Ioc.2)) fun θ hθ ↦ hasDerivAt_soninDeriv lam n
        ⟨hθc.1.trans hθ.1, hθ.2.trans (by linarith [Real.pi_pos, hθ₁_Ioc.2])⟩
    rw [hθ₁_mem.2, zero_sub, eq_div_iff (sub_pos.mpr hθ₁_Ioc.1).ne'] at hη_eq
    have hq_η := hQ_mono ⟨hθc.1.trans hη.1, hη.2.le.trans hθ₁_Ioc.2⟩ ⟨hθ₁_pos, hθ₁_Ioc.2⟩ hη.2.le
    have hf_η := hf_mono ⟨(hθc.1.trans hη.1).le, hη.2.le⟩ ⟨hθ₁_pos.le, le_rfl⟩ hη.2.le
    have hqn_η := (hQ_pos_Ioc η ⟨hη.1, hη.2.le.trans hθ₁_Ioc.2⟩).le
    have hfn_η := (hf_pos_θ1 η ⟨hθc.1.trans hη.1, hη.2.le⟩).le
    have hsub_nn : 0 ≤ θ₁ - θc := sub_nonneg.mpr hθ₁_Ioc.1.le
    have hq1_nn : 0 ≤ soninQ lam n θ₁ := (hQ_pos_Ioc θ₁ hθ₁_Ioc).le
    calc soninDeriv lam n θc = (θ₁ - θc) * (soninQ lam n η * soninFn lam n η) := by linarith
      _ ≤ (θ₁ - θc) * (soninQ lam n θ₁ * soninFn lam n θ₁) := by gcongr
      _ = (θ₁ - θc) * soninQ lam n θ₁ * soninFn lam n θ₁ := by ring
  have hfθ₁_pos := hf_pos_θ1 θ₁ ⟨hθ₁_pos, le_rfl⟩
  have h1_le : 1 ≤ θ₁ * (θ₁ - θc) * soninQ lam n θ₁ :=
    (le_mul_iff_one_le_left hfθ₁_pos).mp
      ((h01.trans (mul_le_mul_of_nonneg_left h1c hθ₁_pos.le)).trans_eq (by ring))
  exact ⟨θ₁, hθ₁_Ioc, hθ₁_mem.2, hmax_all, hM_le, h1_le⟩

private lemma weighted_sq_le_of_one_lt {lam : ℝ} (hlam : 1 < lam) {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    soninFn lam n θ ^ 2 ≤
      2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi * gegenbauerNormConst lam n := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  set θc : ℝ := Real.arcsin (Real.sqrt (lam * (lam - 1)) / ((n : ℝ) + lam))
  obtain ⟨θ₁, hθ₁, _, hmax, hM_le, h1_le⟩ := sonin_theta1_spec hlam hn
  have hθc_pos : 0 < θc := (sonin_pos_on_Ioc_tc hlam hn).1.1
  have hθc_pi2 : θc < Real.pi / 2 := (sonin_pos_on_Ioc_tc hlam hn).1.2
  have hQ1_pos : 0 < soninQ lam n θ₁ := (sonin_pos_on_Ioc_tc hlam hn).2.2.1 θ₁ hθ₁
  have hstep : soninFn lam n θ ^ 2 ≤ soninM lam n (Real.pi / 2) / soninQ lam n θ₁ :=
    (hmax θ hθ).trans ((le_div_iff₀ hQ1_pos).mpr (by linarith [hM_le]))
  refine hstep.trans ?_
  set N : ℝ := (n : ℝ) + lam
  have hN : 0 < N := by positivity
  set sc : ℝ := Real.sqrt (lam * (lam - 1)) / N
  have hsc_lt : sc < 1 := by
    rw [div_lt_one hN]; refine (Real.sqrt_lt (by nlinarith) hN.le).mpr ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [N]; nlinarith
  have hsin_θc : Real.sin θc = sc :=
    Real.sin_arcsin (by linarith [div_nonneg (Real.sqrt_nonneg (lam * (lam - 1))) hN.le]) hsc_lt.le
  have hsc_sq : sc ^ 2 * N ^ 2 = lam * (lam - 1) := by
    dsimp [sc]
    rw [div_pow, Real.sq_sqrt (mul_nonneg hlam0.le (sub_nonneg.mpr hlam.le))]
    field_simp [hN.ne']
  have hs1_pos := Real.sin_pos_of_pos_of_lt_pi (hθc_pos.trans hθ₁.1)
    (hθ₁.2.trans_lt (by linarith [Real.pi_pos]))
  by_cases hA : 2 * Real.sin θc ^ 2 ≤ Real.sin θ₁ ^ 2
  · have hq1_ge : N ^ 2 / 2 ≤ soninQ lam n θ₁ := by
      have hdiv : lam * (lam - 1) / Real.sin θ₁ ^ 2 ≤ N ^ 2 / 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hs1_pos) two_pos, ← hsc_sq, ← hsin_θc]
        nlinarith [sq_nonneg N]
      have hsub : lam * (1 - lam) / Real.sin θ₁ ^ 2 = -(lam * (lam - 1) / Real.sin θ₁ ^ 2) := by
        ring
      dsimp [soninQ, N]; rw [hsub]; linarith
    have hq2_le : soninQ lam n (Real.pi / 2) ≤ N ^ 2 := by
      rw [soninQ_pi_div_two]; dsimp [N]; nlinarith
    have hq2_pos := soninQ_pi_div_two_pos hlam0 n
    have hm_nn : 0 ≤ soninM lam n (Real.pi / 2) := by dsimp [soninM]; positivity
    have hM_le2 : soninM lam n (Real.pi / 2) / soninQ lam n θ₁ ≤
        2 * soninEnergy lam n (Real.pi / 2) := by
      calc soninM lam n (Real.pi / 2) / soninQ lam n θ₁ =
            (soninM lam n (Real.pi / 2) / soninQ lam n (Real.pi / 2)) *
              (soninQ lam n (Real.pi / 2) / soninQ lam n θ₁) := by
            field_simp [hq2_pos.ne', hQ1_pos.ne']
        _ ≤ (soninM lam n (Real.pi / 2) / soninQ lam n (Real.pi / 2)) * 2 := by
            gcongr; rw [div_le_iff₀ hQ1_pos]; linarith
        _ = 2 * soninEnergy lam n (Real.pi / 2) := by
            rw [soninEnergy_pi_div_two_eq_div_Q hlam0 n]; ring
    exact hM_le2.trans (by
      simpa [ite_eq_right_iff.mpr (fun h ↦ absurd h hlam.not_ge)] using
        soninEnergy_pi_div_two_le hlam0 hn)
  · push Not at hA
    have hc_pos : 0 < Real.cos θc := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθc_pi2⟩
    have hc_sq : Real.cos θc ^ 2 = soninQ lam n (Real.pi / 2) / N ^ 2 := by
      rw [Real.cos_sq', hsin_θc, soninQ_pi_div_two]
      have hsc_sq' : sc ^ 2 = lam * (lam - 1) / N ^ 2 := by
        dsimp [sc]; rw [div_pow, Real.sq_sqrt (mul_nonneg hlam0.le (sub_nonneg.mpr hlam.le))]
      rw [hsc_sq']; dsimp [N]; field_simp [hN.ne']; ring
    have hc_eq : Real.cos θc = Real.sqrt (soninQ lam n (Real.pi / 2)) / N := by
      rw [← Real.sqrt_sq hc_pos.le, hc_sq,
        Real.sqrt_div (soninQ_pi_div_two_pos hlam0 n).le, Real.sqrt_sq hN.le]
    set r : ℝ := soninQ lam n θ₁ / N ^ 2
    have hr_pos : 0 < r := div_pos hQ1_pos (sq_pos_of_pos hN)
    have hr_eq : Real.sin θ₁ ^ 2 - Real.sin θc ^ 2 = r * Real.sin θ₁ ^ 2 := by
      have hlam_sq : lam * (1 - lam) = -(sc ^ 2 * N ^ 2) := by linarith
      dsimp [r, soninQ, N]; rw [hlam_sq, ← hsin_θc]; field_simp [hs1_pos.ne', hN.ne']; ring
    have hsc_nn : 0 ≤ Real.sin θc :=
      hsin_θc ▸ div_nonneg (Real.sqrt_nonneg (lam * (lam - 1))) hN.le
    have hs_sum : Real.sin θ₁ * (1 + 1 / Real.sqrt 2) ≤ Real.sin θ₁ + Real.sin θc := by
      have hs_lt : Real.sin θ₁ < Real.sqrt 2 * Real.sin θc := by
        refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg 2) hsc_nn) ?_
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hA
      have hdiv : Real.sin θ₁ / Real.sqrt 2 < Real.sin θc :=
        (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
      linarith [show Real.sin θ₁ * (1 + 1 / Real.sqrt 2) =
        Real.sin θ₁ + Real.sin θ₁ / Real.sqrt 2 by ring]
    have hconc := sin_sub_sin_ge_half_mul_cos hθc_pos.le hθ₁.1.le hθ₁.2
    have hsin_diff_nn : 0 ≤ Real.sin θ₁ - Real.sin θc :=
      le_trans (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hθ₁.1.le)) hc_pos.le) hconc
    have hdiff_le : (1 / 2 : ℝ) * (θ₁ - θc) * Real.cos θc * (1 + 1 / Real.sqrt 2) ≤
        r * Real.sin θ₁ := by
      have hmul : (1 / 2 : ℝ) * (θ₁ - θc) * Real.cos θc * (Real.sin θ₁ * (1 + 1 / Real.sqrt 2)) ≤
          r * Real.sin θ₁ ^ 2 := by
        calc _ ≤ (Real.sin θ₁ - Real.sin θc) * (Real.sin θ₁ + Real.sin θc) :=
              mul_le_mul hconc hs_sum (by positivity) hsin_diff_nn
          _ = Real.sin θ₁ ^ 2 - Real.sin θc ^ 2 := by ring
          _ = r * Real.sin θ₁ ^ 2 := hr_eq
      nlinarith
    have hjor : θ₁ ≤ (Real.pi / 2) * Real.sin θ₁ := by
      have hj := Real.mul_le_sin (hθc_pos.trans hθ₁.1).le hθ₁.2
      rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < Real.pi / 2)] at hj
      have hcancel : Real.pi / 2 * (2 / Real.pi * θ₁) = θ₁ := by field_simp [Real.pi_pos.ne']
      linarith
    have hprod_le : 1 ≤ (Real.pi / ((1 + 1 / Real.sqrt 2) * Real.cos θc)) * r ^ 2 *
        (Real.sin θ₁ ^ 2 * N ^ 2) := by
      have hsub_le : θ₁ - θc ≤ 2 * r * Real.sin θ₁ / ((1 + 1 / Real.sqrt 2) * Real.cos θc) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hq1_eq : soninQ lam n θ₁ = r * N ^ 2 := by dsimp [r]; field_simp [hN.ne']
      calc 1 ≤ θ₁ * (θ₁ - θc) * soninQ lam n θ₁ := h1_le
        _ ≤ ((Real.pi / 2) * Real.sin θ₁) *
              (2 * r * Real.sin θ₁ / ((1 + 1 / Real.sqrt 2) * Real.cos θc)) * (r * N ^ 2) := by
            rw [← hq1_eq]; gcongr; exact sub_nonneg.mpr hθ₁.1.le
        _ = _ := by ring
    have hsN_le : Real.sin θ₁ ^ 2 * N ^ 2 ≤ 2 * lam * (lam - 1) := by
      rw [show 2 * lam * (lam - 1) = 2 * (sc ^ 2 * N ^ 2) by linarith, ← hsin_θc]
      nlinarith [sq_nonneg N]
    have hcos_div : Real.cos θc / r ≤ Real.sqrt (2 * Real.pi / (1 + 1 / Real.sqrt 2)) *
        Real.sqrt (lam * (lam - 1)) := by
      have h1 : 1 ≤ (2 * Real.pi * (lam * (lam - 1)) / ((1 + 1 / Real.sqrt 2) * Real.cos θc)) *
          r ^ 2 :=
        hprod_le.trans ((mul_le_mul_of_nonneg_left hsN_le (by positivity)).trans_eq (by ring))
      have h2 : Real.cos θc / r ^ 2 ≤ 2 * Real.pi * (lam * (lam - 1)) / (1 + 1 / Real.sqrt 2) := by
        rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
        calc Real.cos θc = 1 * Real.cos θc := (one_mul _).symm
          _ ≤ ((2 * Real.pi * (lam * (lam - 1)) / ((1 + 1 / Real.sqrt 2) * Real.cos θc)) *
                r ^ 2) * Real.cos θc := mul_le_mul_of_nonneg_right h1 hc_pos.le
          _ = 2 * Real.pi * (lam * (lam - 1)) / (1 + 1 / Real.sqrt 2) * r ^ 2 := by
              field_simp [hc_pos.ne']
      have hsq : Real.cos θc ^ 2 / r ^ 2 ≤
          2 * Real.pi * (lam * (lam - 1)) / (1 + 1 / Real.sqrt 2) := by
        calc Real.cos θc ^ 2 / r ^ 2 = Real.cos θc * (Real.cos θc / r ^ 2) := by ring
          _ ≤ 1 * (2 * Real.pi * (lam * (lam - 1)) / (1 + 1 / Real.sqrt 2)) :=
              mul_le_mul (Real.cos_le_one θc) h2 (by positivity) (by positivity)
          _ = _ := one_mul _
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (mul_nonneg hlam0.le (sub_nonneg.mpr hlam.le))]
      exact hsq.trans_eq (by ring)
    have hqr : soninQ lam n (Real.pi / 2) / soninQ lam n θ₁ ≤
        Real.sqrt (2 * Real.pi / (1 + 1 / Real.sqrt 2)) *
          (Real.sqrt (soninQ lam n (Real.pi / 2)) / N) * Real.sqrt (lam * (lam - 1)) := by
      have hq2_eq : soninQ lam n (Real.pi / 2) = Real.cos θc ^ 2 * N ^ 2 := by
        rw [hc_sq]; field_simp [hN.ne']
      have hrew : soninQ lam n (Real.pi / 2) / soninQ lam n θ₁ =
          (Real.cos θc / r) * Real.cos θc := by
        rw [hq2_eq]; dsimp [r]; field_simp [hN.ne', hQ1_pos.ne']
      rw [hrew, ← hc_eq]
      exact (mul_le_mul_of_nonneg_right hcos_div hc_pos.le).trans_eq (by ring)
    exact caseB_midpoint_bound hlam hn hQ1_pos hqr

end SoninODEAndBounds

/-- Unconditional **Nevai–Erdélyi–Magnus weighted bound** `(2.8)`
(`ExpConv-arXiv-Sept2011.tex:279`):
for every `0 < λ`, `n : ℕ`, and `x ∈ [-1, 1]`,
`(1 - x^2)^λ (C_n^λ(x))^2 ≤ (2 e (2 + √2 λ) / π) h_n^λ`. -/
theorem weighted_gegenbauerPoly_sq_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) ^ lam * ((gegenbauerPoly ℝ lam n).eval x) ^ 2 ≤
      2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi * gegenbauerNormConst lam n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact weighted_sq_le_zero hlam hx
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  suffices hnonneg : ∀ y ∈ Icc (0 : ℝ) 1,
      (1 - y ^ 2) ^ lam * ((gegenbauerPoly ℝ lam n).eval y) ^ 2 ≤
        2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi * gegenbauerNormConst lam n by
    rcases le_total 0 x with hx0 | hx0
    · exact hnonneg x ⟨hx0, hx.2⟩
    · have hy := hnonneg (-x) ⟨neg_nonneg.mpr hx0, neg_le.mpr hx.1⟩
      rwa [neg_sq, eval_neg_gegenbauerPoly, mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
        neg_one_sq, one_pow, one_mul] at hy
  intro y hy
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [one_pow, sub_self, Real.zero_rpow hlam.ne', zero_mul]
    exact mul_nonneg (by positivity) (gegenbauerNormConst_pos hlam n).le
  let θ := Real.arccos y
  have hθ : θ ∈ Ioc (0 : ℝ) (Real.pi / 2) := by
    have h0 : 0 < θ := by
      dsimp [θ]; rw [← Real.arccos_one]
      exact Real.strictAntiOn_arccos ⟨by linarith [hy.1], hy1.le⟩ (by norm_num) hy1
    have hpi2 : θ ≤ Real.pi / 2 := by
      dsimp [θ]; rw [← Real.arccos_zero]; exact Real.arccos_le_arccos hy.1
    exact ⟨h0, hpi2⟩
  rw [soninFn_sq_arccos lam n hy.1 hy1]
  rcases le_or_gt lam 1 with hlam1 | hlam1
  · have hq_pos : ∀ t ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 < soninQ lam n t := fun t ht ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [soninQ]
      exact add_pos_of_pos_of_nonneg (by positivity)
        (div_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hlam1)) (sq_nonneg _))
    have hE_mono : MonotoneOn (soninEnergy lam n) (Ioc (0 : ℝ) (Real.pi / 2)) := mono_Ioc
      (fun t ht ↦ hasDerivAt_soninEnergy lam n ⟨ht.1, ht.2.trans_lt (by linarith [Real.pi_pos])⟩
        (hq_pos t ht).ne')
      fun t ht ↦ by
        have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
        have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2.le⟩
        have hqd : soninQDeriv lam t ≤ 0 := by
          dsimp [soninQDeriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hlam1)) hc)
            (pow_nonneg hs.le 3)
        rw [neg_mul]
        exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hqd))
          (sq_nonneg _)
    have hf_le_E : soninFn lam n θ ^ 2 ≤ soninEnergy lam n θ := by
      dsimp [soninEnergy]; exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hq_pos θ hθ).le)
    exact (hf_le_E.trans (hE_mono hθ ⟨by positivity, le_rfl⟩ hθ.2)).trans
      (by simpa [ite_eq_left_iff.mpr (fun h ↦ absurd hlam1 h)] using
        soninEnergy_pi_div_two_le hlam hn)
  · exact weighted_sq_le_of_one_lt hlam1 hn hθ

end Papers.arxiv_1109_5509
