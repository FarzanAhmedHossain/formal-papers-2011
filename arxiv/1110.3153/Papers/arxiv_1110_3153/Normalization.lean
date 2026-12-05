module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer M. Ikhdair, "Approximated l-states
   of the Manning-Rosen potential by Nikiforov-Uvarov method", arXiv:1110.3153 (v1),
   https://arxiv.org/abs/1110.3153v1, DOI: https://doi.org/10.5402/2012/201525. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Papers.arxiv_1110_3153.Defs

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_1110_3153.NikiforovUvarovSolve
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Normalization of Manning–Rosen Radial Wavefunctions

Proves the $L^2((0, \infty))$ integrability, exponential change of variables, Jacobi polynomial
expansions, Euler–Gauss hypergeometric Beta integral evaluations, repaired double-sum formula,
closed-form normalization integral, strict positivity, and unit normalization of
`radialWavefunction`.

## Main declarations

* Change of variables: `integrableOn_radialWavefunction_sq`, `integral_radialWavefunction_sq_eq`.
* Jacobi expansions: `jacobiPoly_eq_gamma_sum_binomial`, `jacobiPoly_eq_gamma_sum_sub_one`,
  `jacobiPoly_one_sub_two_mul_eq_gamma_sum_one`, `jacobiPoly_one_sub_two_mul_eq_gamma_sum_two`.
* Hypergeometric & Beta evaluations: `ordinaryHypergeometric_one_eq_gamma`,
  `ordinaryHypergeometric_one_mul_gamma_div_eq_integral`,
  `ordinaryHypergeometric_one_div_eq_beta_integral`, `normBetaIntegral_beta_neg`,
  `normBetaIntegral_eq`, `normBetaIntegral_eq_gamma`.
* Double-sum, closed form & unit normalization: `normIntegralCore_eq_normIntegralSum`,
  `normIntegralCore_closed_form`, `normIntegralSum_pos`, `normConst_pos`,
  `integral_radialWavefunction_sq_normalized`, `normIntegralSumLit_counterexample`,
  `radialWavefunction_normIntegralSumLit_ne_one`.

## Source correspondence

* `mr-rev.tex` (`arXiv:1110.3153v1`), Section 3, Eqs. (32)–(46).

## Formalization notes

See `Papers/arxiv_1110_3153/README.md` (`## Formalization Notes`, items 4–5):

* Formalization Note 4 (Eq. (42)): $\mathrm{Re}(\gamma_0) > \mathrm{Re}(\beta_0) > 0$ is both
  unnecessary for Gauss's theorem and violated by $\beta_0 = -p - 2\Lambda - 2 < 0$
  (`normBetaIntegral_beta_neg`).
* Formalization Note 5 (Eq. (46)): canceling $\Gamma(n+2\varepsilon+r-p+1) / (n+2\varepsilon+r-p)$
  drops $(n+2\varepsilon+r-p)$ in `normIntegralSumLit`, yielding `1 / 6` against `1 / 12`
  (`normIntegralSumLit_counterexample`, `radialWavefunction_normIntegralSumLit_ne_one`).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Nat

namespace Papers.arxiv_1110_3153

/-- Strict positivity of `nuEnergyParam α A n l` above `criticalCoupling α n l`. -/
theorem nuEnergyParam_pos {α A : ℝ} {n l : ℕ} (hA : criticalCoupling α n l < A) :
    0 < nuEnergyParam α A n l := by
  rw [nuEnergyParam_eq_sub_criticalCoupling]
  have hlam := nuLambda_ge_neg_half α l
  exact div_pos (sub_pos.mpr hA) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Square-integrability on `(0, ∞)` of `radialWavefunction N b α A n l` for `0 < b` and
`criticalCoupling α n l < A`. -/
theorem integrableOn_radialWavefunction_sq {N b α A : ℝ} {n l : ℕ}
    (hb : 0 < b) (hA : criticalCoupling α n l < A) :
    IntegrableOn (fun r ↦ (radialWavefunction N b α A n l r) ^ 2) (Ioi 0) volume := by
  have hq : 0 ≤ nuLambda α l + 1 := by linarith [nuLambda_ge_neg_half α l]
  have hmem := NikiforovUvarov.memLp_radialCanonicalSol n zero_lt_one le_rfl
    (inv_pos.mpr hb) (nuEnergyParam_pos hA) (Or.inl hq)
  have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [IntegrableOn]
  simpa [radialWavefunction_def, mul_pow, Real.norm_eq_abs, sq_abs] using hsq.const_mul (N ^ 2)

/-- Exponential change of variables `r = -b * log z` establishing `L²((0, ∞))` integrability
and relating the squared norm integral of `radialWavefunction` to `normIntegralCore`. -/
theorem integral_radialWavefunction_sq_eq {N b α A : ℝ} {n l : ℕ}
    (hb : 0 < b) (hA : criticalCoupling α n l < A) :
    IntegrableOn (fun r ↦ (radialWavefunction N b α A n l r) ^ 2) (Ioi 0) volume ∧
      ∫ r in Ioi (0 : ℝ), (radialWavefunction N b α A n l r) ^ 2 =
        N ^ 2 * normIntegralCore b (nuEnergyParam α A n l) (nuLambda α l) n := by
  refine ⟨integrableOn_radialWavefunction_sq hb hA, ?_⟩
  set ε := nuEnergyParam α A n l; set lam := nuLambda α l
  let f : ℝ → ℝ := fun r ↦ Real.exp (-b⁻¹ * r)
  let g : ℝ → ℝ := fun z ↦ z ^ (2 * ε - 1) * (1 - z) ^ (2 * lam + 2) *
    ((Polynomial.jacobiPoly ℝ (2 * ε) (2 * lam + 1) n).eval (1 - 2 * z)) ^ 2
  have him : f '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hb)) hr)⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨-b * Real.log z,
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hb) (Real.log_neg hz0 hz1), ?_⟩
      dsimp only [f]
      rw [show -b⁻¹ * (-b * Real.log z) = Real.log z by field_simp [hb.ne'], Real.exp_log hz0]
  have hf' : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-b⁻¹ * f r) (Ioi (0 : ℝ)) r := fun r _ ↦
    (((Real.hasDerivAt_exp (-b⁻¹ * r)).comp r
      ((hasDerivAt_id r).const_mul (-b⁻¹))).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn f (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦
    mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hb.ne')) (Real.exp_injective h)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj g
  rw [him] at hcov
  have hLHS : ∫ r in Ioi (0 : ℝ), (radialWavefunction N b α A n l r) ^ 2 = N ^ 2 *
      ∫ r in Ioi (0 : ℝ), (NikiforovUvarov.radialCanonicalSol 1 b⁻¹ ε (lam + 1) n r) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      rw [radialWavefunction_def, mul_pow]
  have hRHS : normIntegralCore b ε lam n =
      ∫ r in Ioi (0 : ℝ), (NikiforovUvarov.radialCanonicalSol 1 b⁻¹ ε (lam + 1) n r) ^ 2 := by
    rw [normIntegralCore_def, hcov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hz0 : 0 < f r := Real.exp_pos _
    have h1z : 0 < 1 - f r := sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hb)) hr))
    have habs : |-b⁻¹ * f r| = b⁻¹ * f r := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hb), abs_of_pos hz0]
    have hzpow : f r * (f r) ^ (2 * ε - 1) = ((f r) ^ ε) ^ 2 := by
      nth_rw 1 [← Real.rpow_one (f r)]
      rw [← Real.rpow_add hz0, show 1 + (2 * ε - 1) = ε * 2 by ring,
        Real.rpow_mul hz0.le, Real.rpow_two]
    have h1zpow : (1 - f r) ^ (2 * lam + 2) = ((1 - f r) ^ (lam + 1)) ^ 2 := by
      rw [show 2 * lam + 2 = (lam + 1) * 2 by ring, Real.rpow_mul h1z.le, Real.rpow_two]
    rw [habs, smul_eq_mul, NikiforovUvarov.radialCanonicalSol_def,
      NikiforovUvarov.canonicalSol_def, NikiforovUvarov.expCoord_def, one_mul,
      show 2 * (lam + 1) - 1 = 2 * lam + 1 by ring]
    dsimp only [f, g] at hzpow h1zpow ⊢
    calc b * (b⁻¹ * f r * (f r ^ (2 * ε - 1) * (1 - f r) ^ (2 * lam + 2) *
            ((Polynomial.jacobiPoly ℝ (2 * ε) (2 * lam + 1) n).eval (1 - 2 * f r)) ^ 2))
        = (b * b⁻¹) * (f r * f r ^ (2 * ε - 1)) * (1 - f r) ^ (2 * lam + 2) *
            ((Polynomial.jacobiPoly ℝ (2 * ε) (2 * lam + 1) n).eval (1 - 2 * f r)) ^ 2 := by
          dsimp only [f]; ring
      _ = _ := by rw [mul_inv_cancel₀ hb.ne', hzpow, h1zpow]; dsimp only [f]; ring
  rw [hLHS, hRHS]

private lemma ring_choose_eq_gamma_div {r s : ℝ} {m : ℕ} (hrs : r = s + m - 1)
    (hs : ∀ k : ℕ, s ≠ -(k : ℝ)) :
    Ring.choose r m = Real.Gamma (s + m) / ((m ! : ℝ) * Real.Gamma s) := by
  have hmc : (m ! : ℝ) * Ring.multichoose s m = (ascPochhammer ℝ m).eval s := by
    simpa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer s m
  rw [Ring.multichoose_eq, ← hrs] at hmc
  have hG := Real.Gamma_add_nat_div_Gamma_eq s hs (n := m)
  rw [← hmc] at hG
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero, Real.Gamma_ne_zero hs] at hG ⊢
  linear_combination -hG

private lemma ring_choose_eq_gammaChoose {a : ℝ} {k n : ℕ} (hkn : k ≤ n) (ha : -1 < a - n) :
    Ring.choose a k = Real.gammaChoose a k := by
  have hs_pos : 0 < a - k + 1 := by linarith [show (k : ℝ) ≤ n from Nat.cast_le.mpr hkn]
  have hrc := ring_choose_eq_gamma_div (r := a) (s := a - k + 1) (m := k) (by ring)
    (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [show a - k + 1 + k = a + 1 by ring] at hrc
  rw [hrc, Real.gammaChoose_def, Real.Gamma_nat_eq_factorial]

/-- Binomial Gamma expansion of `(jacobiPoly ℝ ρ ν n).eval ξ` for `-1 < ρ` and `-1 < ν`. -/
theorem jacobiPoly_eq_gamma_sum_binomial {ρ ν : ℝ} (n : ℕ) (ξ : ℝ)
    (hρ : -1 < ρ) (hν : -1 < ν) :
    (Polynomial.jacobiPoly ℝ ρ ν n).eval ξ =
      (2 : ℝ)⁻¹ ^ n * ∑ p ∈ range (n + 1),
        (-1 : ℝ) ^ (n - p) * Real.gammaChoose (n + ρ) p *
          Real.gammaChoose (n + ν) (n - p) * (1 - ξ) ^ (n - p) * (1 + ξ) ^ p := by
  rw [Polynomial.jacobiPoly_def, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
  have h1 : Ring.choose (ρ + n) p = Real.gammaChoose (n + ρ) p := by
    rw [add_comm ρ n]; exact ring_choose_eq_gammaChoose (a := (n : ℝ) + ρ) hpn (by linarith)
  have h2 : Ring.choose (ν + n) (n - p) = Real.gammaChoose (n + ν) ((n : ℝ) - p) := by
    rw [add_comm ν n, ← Nat.cast_sub hpn]
    exact ring_choose_eq_gammaChoose (a := (n : ℝ) + ν) (Nat.sub_le n p) (by linarith)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  rw [h1, h2, show ξ - 1 = -(1 - ξ) by ring, mul_neg, neg_pow, mul_pow, mul_pow]
  have hpow : (2 : ℝ)⁻¹ ^ (n - p) * (2 : ℝ)⁻¹ ^ p = (2 : ℝ)⁻¹ ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hpn]
  linear_combination ((-1 : ℝ) ^ (n - p) * Real.gammaChoose (n + ρ) p *
    Real.gammaChoose (n + ν) (n - p) * (1 - ξ) ^ (n - p) * (1 + ξ) ^ p) * hpow

/-- Hypergeometric-style expansion of `(jacobiPoly ℝ ρ ν n).eval ξ` in powers of `(ξ - 1) / 2` for
`-1 < ρ`, `-1 < ν`, and `n ≠ 0 ∨ ρ + ν + 1 ≠ 0`. -/
theorem jacobiPoly_eq_gamma_sum_sub_one {ρ ν : ℝ} (n : ℕ) (ξ : ℝ)
    (hρ : -1 < ρ) (hν : -1 < ν) (hn : n ≠ 0 ∨ ρ + ν + 1 ≠ 0) :
    (Polynomial.jacobiPoly ℝ ρ ν n).eval ξ =
      (Real.Gamma (n + ρ + 1) / ((n ! : ℝ) * Real.Gamma (n + ρ + ν + 1))) *
        ∑ r ∈ range (n + 1), (n.choose r : ℝ) *
          (Real.Gamma (n + ρ + ν + r + 1) / Real.Gamma (r + ρ + 1)) * ((ξ - 1) / 2) ^ r := by
  have hs2_ne : ∀ k : ℕ, (n : ℝ) + ρ + ν + 1 ≠ -(k : ℝ) := fun k hk ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · cases k with
      | zero => exact (hn.resolve_left (by simp)) (by simpa using hk)
      | succ k' =>
        linarith [show (1 : ℝ) ≤ (k' + 1 : ℕ) from Nat.one_le_cast.mpr (Nat.succ_pos k')]
    · linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0),
        Nat.cast_nonneg (α := ℝ) k]
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hs1_ne : ∀ k : ℕ, (r : ℝ) + ρ + 1 ≠ -(k : ℝ) := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
  have h1 := ring_choose_eq_gamma_div (r := ρ + n) (s := (r : ℝ) + ρ + 1) (m := n - r)
    (by rw [Nat.cast_sub hrn]; ring) hs1_ne
  rw [show (r : ℝ) + ρ + 1 + ((n - r : ℕ) : ℝ) = n + ρ + 1 by
    rw [Nat.cast_sub hrn]; ring] at h1
  have h2 := ring_choose_eq_gamma_div (r := n + ρ + ν + r) (s := (n : ℝ) + ρ + ν + 1)
    (m := r) (by ring) hs2_ne
  rw [show (n : ℝ) + ρ + ν + 1 + r = n + ρ + ν + r + 1 by ring] at h2
  have hch : (n.choose r : ℝ) * (r ! : ℝ) * ((n - r)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrn
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [h1, h2, show (2 : ℝ)⁻¹ * (ξ - 1) = (ξ - 1) / 2 by ring]
  field_simp [Real.Gamma_ne_zero hs1_ne, Real.Gamma_ne_zero hs2_ne,
    Nat.cast_ne_zero.mpr n.factorial_ne_zero, Nat.cast_ne_zero.mpr r.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - r).factorial_ne_zero]
  rw [← hch]; ring

/-- Binomial Gamma expansion of `jacobiPoly ℝ (2 * ε) (2 * lam + 1) n` at `1 - 2 * z`. -/
theorem jacobiPoly_one_sub_two_mul_eq_gamma_sum_one {ε lam : ℝ} (n : ℕ) (z : ℝ)
    (hε : 0 < ε) (hlam : -1 < lam) :
    (Polynomial.jacobiPoly ℝ (2 * ε) (2 * lam + 1) n).eval (1 - 2 * z) =
      (-1 : ℝ) ^ n * Real.Gamma (n + 2 * ε + 1) * Real.Gamma (n + 2 * lam + 2) *
        ∑ p ∈ range (n + 1), (-1 : ℝ) ^ p / ((p ! : ℝ) * ((n - p)! : ℝ) *
          Real.Gamma (p + 2 * lam + 2) * Real.Gamma ((n : ℝ) + 2 * ε - p + 1)) *
          z ^ (n - p) * (1 - z) ^ p := by
  rw [jacobiPoly_eq_gamma_sum_binomial n (1 - 2 * z) (by linarith) (by linarith),
    mul_sum, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
  have hsign : (-1 : ℝ) ^ (n - p) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ p := by
    rw [← pow_add, show n + p = (n - p) + 2 * p by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  have hGp : Real.Gamma ((p : ℝ) + 2 * lam + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) p])).ne'
  have hGnp : Real.Gamma ((n : ℝ) + 2 * ε - p + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [show (p : ℝ) ≤ n from Nat.cast_le.mpr hpn])).ne'
  rw [Real.gammaChoose_def, Real.gammaChoose_def,
    show (n : ℝ) + (2 * lam + 1) + 1 = n + 2 * lam + 2 by ring,
    show (n : ℝ) + (2 * lam + 1) - ((n : ℝ) - p) + 1 = (p : ℝ) + 2 * lam + 2 by ring,
    ← Nat.cast_sub hpn, Real.Gamma_nat_eq_factorial p, Real.Gamma_nat_eq_factorial (n - p),
    hsign, show 1 - (1 - 2 * z) = 2 * z by ring, show 1 + (1 - 2 * z) = 2 * (1 - z) by ring,
    mul_pow, mul_pow]
  have h2pow : (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ (n - p) * (2 : ℝ) ^ p) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hpn, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  trans ((2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ (n - p) * (2 : ℝ) ^ p)) *
      ((-1 : ℝ) ^ n * Real.Gamma (n + 2 * ε + 1) * Real.Gamma (n + 2 * lam + 2) *
        ((-1 : ℝ) ^ p / ((p ! : ℝ) * ((n - p)! : ℝ) * Real.Gamma (p + 2 * lam + 2) *
          Real.Gamma ((n : ℝ) + 2 * ε - p + 1)) * z ^ (n - p) * (1 - z) ^ p))
  · field_simp [Nat.cast_ne_zero.mpr p.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (n - p).factorial_ne_zero, hGp, hGnp]
  · rw [h2pow, one_mul]

/-- Power-series expansion in `z` of `jacobiPoly ℝ (2 * ε) (2 * lam + 1) n` at `1 - 2 * z`. -/
theorem jacobiPoly_one_sub_two_mul_eq_gamma_sum_two {ε lam : ℝ} (n : ℕ) (z : ℝ)
    (hε : 0 < ε) (hlam : -1 < lam) :
    (Polynomial.jacobiPoly ℝ (2 * ε) (2 * lam + 1) n).eval (1 - 2 * z) =
      (Real.Gamma (n + 2 * ε + 1) / Real.Gamma (n + 2 * ε + 2 * lam + 2)) *
        ∑ r ∈ range (n + 1), (-1 : ℝ) ^ r * Real.Gamma (n + 2 * ε + 2 * lam + r + 2) /
          ((r ! : ℝ) * ((n - r)! : ℝ) * Real.Gamma (2 * ε + r + 1)) * z ^ r := by
  rw [jacobiPoly_eq_gamma_sum_sub_one n (1 - 2 * z) (by linarith) (by linarith)
    (Or.inr (by linarith)), mul_sum, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hch : (n.choose r : ℝ) * (r ! : ℝ) * ((n - r)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrn
  have hGden : Real.Gamma ((n : ℝ) + 2 * ε + 2 * lam + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hGr : Real.Gamma (2 * ε + r + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
  rw [show (1 - 2 * z - 1) / 2 = -z by ring, neg_pow,
    show (n : ℝ) + 2 * ε + (2 * lam + 1) + 1 = n + 2 * ε + 2 * lam + 2 by ring,
    show (n : ℝ) + 2 * ε + (2 * lam + 1) + r + 1 = n + 2 * ε + 2 * lam + r + 2 by ring,
    show (r : ℝ) + 2 * ε + 1 = 2 * ε + r + 1 by ring]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, Nat.cast_ne_zero.mpr r.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - r).factorial_ne_zero, hGden, hGr]
  rw [← hch]; ring

/-- Gauss's summation theorem at `z = 1` for `ordinaryHypergeometric a b c (1 : ℝ)`. -/
theorem ordinaryHypergeometric_one_eq_gamma {a b c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hcab : 0 < c - a - b) :
    ordinaryHypergeometric a b c (1 : ℝ) =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  simpa [ordinaryHypergeometricCoefficient, one_pow, smul_eq_mul] using
    (Real.hasSum_ordinaryHypergeometricCoefficient hc hcab).tsum_eq

/-- Euler Beta-integral form of Gauss's summation theorem at `z = 1` for `0 < a < c` and
`0 < c - a - b`. -/
theorem ordinaryHypergeometric_one_mul_gamma_div_eq_integral {a b c : ℝ}
    (ha : 0 < a) (hac : a < c) (hcab : 0 < c - a - b) :
    ordinaryHypergeometric a b c (1 : ℝ) * (Real.Gamma a * Real.Gamma (c - a) / Real.Gamma c) =
      ∫ z in Ioo (0 : ℝ) 1, z ^ (a - 1) * (1 - z) ^ (c - a - b - 1) := by
  have hc : 0 < c := ha.trans hac
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hGca : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hac)).ne'
  have hGcb : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [ordinaryHypergeometric_one_eq_gamma (fun k ↦ by positivity) hcab,
    Real.betaIntegral_eq_gamma_div ha hcab, show a + (c - a - b) = c - b by ring]
  field_simp [hGc, hGca, hGcb]

/-- Specialization of Euler's Beta-integral identity at `c = a + 1` for `0 < a` and
`0 < 1 - b`. -/
theorem ordinaryHypergeometric_one_div_eq_beta_integral {a b : ℝ}
    (ha : 0 < a) (hb : 0 < 1 - b) :
    ordinaryHypergeometric a b (a + 1) (1 : ℝ) / a =
      ∫ z in Ioo (0 : ℝ) 1, z ^ (a - 1) * (1 - z) ^ (-b) := by
  have h := ordinaryHypergeometric_one_mul_gamma_div_eq_integral ha (lt_add_one a)
    (by linarith : 0 < (a + 1) - a - b)
  rw [add_sub_cancel_left, Real.Gamma_one, Real.Gamma_add_one ha.ne',
    show (1 : ℝ) - b - 1 = -b by ring] at h
  rw [← h]; field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne']

/-- Witness that the second hypergeometric parameter `-p - 2 * lam - 2` in the Beta evaluation is
strictly negative for all `-1 < lam` and `p : ℕ`. -/
theorem normBetaIntegral_beta_neg {lam : ℝ} (p : ℕ) (hlam : -1 < lam) :
    -(p : ℝ) - 2 * lam - 2 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) p]

/-- Exact evaluation of the normalization Beta integral via `₂F₁` and Gamma quotients for
`0 < ε`, `-1 < lam`, and `p ≤ n`. -/
theorem normBetaIntegral_eq {ε lam : ℝ} {n p r : ℕ}
    (hε : 0 < ε) (hlam : -1 < lam) (hpn : p ≤ n) :
    let α₀ : ℝ := (n : ℝ) + 2 * ε + r - p
    let β₀ : ℝ := -(p : ℝ) - 2 * lam - 2
    (∫ z in Ioo (0 : ℝ) 1, z ^ (α₀ - 1) * (1 - z) ^ ((p : ℝ) + 2 * lam + 2) =
        ordinaryHypergeometric α₀ β₀ (α₀ + 1) (1 : ℝ) / α₀) ∧
      (ordinaryHypergeometric α₀ β₀ (α₀ + 1) (1 : ℝ) / α₀ =
        Real.Gamma (α₀ + 1) * Real.Gamma ((p : ℝ) + 2 * lam + 3) /
          (α₀ * Real.Gamma ((n : ℝ) + 2 * ε + r + 2 * lam + 3))) ∧
      (Real.Gamma (α₀ + 1) * Real.Gamma ((p : ℝ) + 2 * lam + 3) /
          (α₀ * Real.Gamma ((n : ℝ) + 2 * ε + r + 2 * lam + 3)) =
        Real.Gamma α₀ * Real.Gamma ((p : ℝ) + 2 * lam + 3) /
          Real.Gamma ((n : ℝ) + 2 * ε + r + 2 * lam + 3)) := by
  intro α₀ β₀
  have hα₀ : 0 < α₀ := by
    dsimp only [α₀]
    linarith [show (p : ℝ) ≤ n from Nat.cast_le.mpr hpn, Nat.cast_nonneg (α := ℝ) r]
  have h1β₀ : 0 < 1 - β₀ := by dsimp only [β₀]; linarith [Nat.cast_nonneg (α := ℝ) p]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (p : ℝ) + 2 * lam + 2 = -β₀ by dsimp only [β₀]; ring]
    exact (ordinaryHypergeometric_one_div_eq_beta_integral hα₀ h1β₀).symm
  · rw [ordinaryHypergeometric_one_eq_gamma (fun k ↦ by positivity) (by linarith),
      add_sub_cancel_left, Real.Gamma_one, one_mul,
      show 1 - β₀ = (p : ℝ) + 2 * lam + 3 by dsimp only [β₀]; ring,
      show α₀ + 1 - β₀ = (n : ℝ) + 2 * ε + r + 2 * lam + 3 by dsimp only [α₀, β₀]; ring,
      div_div, mul_comm _ α₀]
  · rw [Real.Gamma_add_one hα₀.ne']
    have hGden : Real.Gamma ((n : ℝ) + 2 * ε + r + 2 * lam + 3) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) r])).ne'
    field_simp [hα₀.ne', hGden]

/-- Simplified Gamma-quotient evaluation of the normalization Beta integral. -/
theorem normBetaIntegral_eq_gamma {ε lam : ℝ} {n p r : ℕ}
    (hε : 0 < ε) (hlam : -1 < lam) (hpn : p ≤ n) :
    ∫ z in Ioo (0 : ℝ) 1,
        z ^ ((n : ℝ) + 2 * ε + r - p - 1) * (1 - z) ^ ((p : ℝ) + 2 * lam + 2) =
      Real.Gamma ((n : ℝ) + 2 * ε + r - p) * Real.Gamma ((p : ℝ) + 2 * lam + 3) /
        Real.Gamma ((n : ℝ) + 2 * ε + r + 2 * lam + 3) := by
  obtain ⟨h1, h2, h3⟩ := normBetaIntegral_eq (r := r) hε hlam hpn; exact h1.trans (h2.trans h3)

private lemma choose_succ_mul_eq {K : Type*} [Field K] [CharZero K] (A : K) (m : ℕ) :
    ((m : K) + 1) * Ring.choose A (m + 1) = (A - m) * Ring.choose A m := by
  have hadd := Ring.choose_add_smul_choose A m 1
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at hadd
  push_cast at hadd; rw [Ring.choose_succ_succ, mul_add] at hadd
  linear_combination hadd

private lemma sub_mul_choose_succ_eq {K : Type*} [Field K] [CharZero K] (A : K) (m : ℕ) :
    (A + 1 - ((m : K) + 1)) * Ring.choose (A + 1) (m + 1) = (A + 1) * Ring.choose A (m + 1) := by
  have hm1 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h1 := Ring.choose_add_smul_choose A m 1
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at h1
  push_cast at h1
  have h2 := choose_succ_mul_eq A m
  refine mul_left_cancel₀ hm1 ?_
  linear_combination (A - m) * h1 - (A + 1) * h2

private lemma jacobiPoly_sub_jacobiPoly_eq_sub_one_left {K : Type*} [Field K] [CharZero K]
    (α β : K) (n : ℕ) :
    C ((n : K) + 1 + α + β) * Polynomial.jacobiPoly K α β (n + 1) -
        C ((n : K) + 1 + β) * Polynomial.jacobiPoly K α β n =
      C (2 * ((n : K) + 1) + α + β) * Polynomial.jacobiPoly K (α - 1) β (n + 1) := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.jacobiPoly_eq_sum_sub_one,
    Polynomial.jacobiPoly_eq_sum_sub_one, mul_sum, mul_sum, mul_sum, sum_range_succ,
    sum_range_succ (f := fun j ↦ C (2 * ((n : K) + 1) + α + β) *
      (C (Ring.choose (α - 1 + ↑(n + 1)) (n + 1 - j) *
        Ring.choose (↑(n + 1) + (α - 1) + β + j) j) * A ^ j))]
  have htop : C ((n : K) + 1 + α + β) * (C (Ring.choose (α + ↑(n + 1)) (n + 1 - (n + 1)) *
        Ring.choose (↑(n + 1) + α + β + ↑(n + 1)) (n + 1)) * A ^ (n + 1)) =
      C (2 * ((n : K) + 1) + α + β) * (C (Ring.choose (α - 1 + ↑(n + 1)) (n + 1 - (n + 1)) *
        Ring.choose (↑(n + 1) + (α - 1) + β + ↑(n + 1)) (n + 1)) * A ^ (n + 1)) := by
    have hch := sub_mul_choose_succ_eq (2 * ((n : K) + 1) + α + β - 1) n
    rw [show 2 * ((n : K) + 1) + α + β - 1 + 1 = 2 * ((n : K) + 1) + α + β by ring,
      show 2 * ((n : K) + 1) + α + β - ((n : K) + 1) = (n : K) + 1 + α + β by ring] at hch
    simp only [Nat.sub_self, Ring.choose_zero_right, one_mul, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      show (n : K) + 1 + α + β + ((n : K) + 1) = 2 * ((n : K) + 1) + α + β by ring,
      show (n : K) + 1 + (α - 1) + β + ((n : K) + 1) = 2 * ((n : K) + 1) + α + β - 1 by ring, hch]
  rw [show ∀ a b c : K[X], a + b - c = (a - c) + b from fun _ _ _ ↦ by ring,
    ← sum_sub_distrib, htop]
  congr 1; refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hch1 : Ring.choose (α + ↑(n + 1)) (n + 1 - j) =
      Ring.choose (α + n) (n - j) + Ring.choose (α + n) (n + 1 - j) := by
    rw [show (n + 1 : ℕ) - j = (n - j) + 1 by omega,
      show α + ↑(n + 1) = (α + n) + 1 by push_cast; ring]
    exact Ring.choose_succ_succ (α + n) (n - j)
  have hch2 : ((n + 1 - j : ℕ) : K) * Ring.choose (α + n) (n + 1 - j) =
      (α + j) * Ring.choose (α + n) (n - j) := by
    rw [show n + 1 - j = (n - j) + 1 by omega]
    have h := choose_succ_mul_eq (α + n) (n - j)
    rw [show α + n - ((n - j : ℕ) : K) = α + j by rw [Nat.cast_sub hjn]; ring] at h
    push_cast; exact h
  have hch3 : ((n : K) + 1 + α + β) * Ring.choose (↑(n + 1) + α + β + j) j =
      ((n : K) + 1 + α + β + j) * Ring.choose (n + α + β + j) j := by
    cases j with
    | zero => simp
    | succ m =>
      have h := sub_mul_choose_succ_eq ((n : K) + α + β + ((m : K) + 1)) m
      push_cast at h ⊢
      rwa [show (n : K) + α + β + ((m : K) + 1) + 1 =
            (n : K) + 1 + α + β + ((m : K) + 1) by ring,
        show (n : K) + 1 + α + β + ((m : K) + 1) - ((m : K) + 1) =
            (n : K) + 1 + α + β by ring] at h
  have hcast : ((n + 1 - j : ℕ) : K) = (n : K) + 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [show α - 1 + ↑(n + 1) = α + n by push_cast; ring,
    show (↑(n + 1) : K) + (α - 1) + β + j = n + α + β + j by push_cast; ring,
    hch1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
    ← sub_mul, ← map_sub]
  congr 1; congr 1
  linear_combination (Ring.choose (α + n) (n - j) + Ring.choose (α + n) (n + 1 - j)) * hch3 -
    Ring.choose (n + α + β + j) j * (hch2 - Ring.choose (α + n) (n + 1 - j) * hcast)

private lemma integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_continuous {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntegrableOn (fun z : ℝ ↦ z ^ (a - 1) * (1 - z) ^ (b - 1) * f z) (Ioo 0 1) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hw := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
  refine (hw.const_mul C).mono' (hw.aestronglyMeasurable.mul
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hwnn : 0 ≤ z ^ (a - 1) * (1 - z) ^ (b - 1) :=
    mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hz.2.le) _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwnn, mul_comm C]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using hC z (Ioo_subset_Icc_self hz)) hwnn

private lemma integral_Ioo_one_sub_two_mul_eq_two_rpow_mul {α β : ℝ} {f : ℝ → ℝ} :
    2 ^ (α + β + 1) * ∫ z in Ioo (0 : ℝ) 1, z ^ α * (1 - z) ^ β * f (1 - 2 * z) =
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * f x := by
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * f x) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  have href : ∫ t in (0 : ℝ)..1, (1 - (2 * t - 1)) ^ α * (1 + (2 * t - 1)) ^ β * f (2 * t - 1) =
      ∫ z in (0 : ℝ)..1, (1 - (1 - 2 * z)) ^ α * (1 + (1 - 2 * z)) ^ β * f (1 - 2 * z) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun t ↦ (1 - (2 * t - 1)) ^ α * (1 + (2 * t - 1)) ^ β * f (2 * t - 1)) 1
      (a := (0 : ℝ)) (b := 1)
    rw [sub_zero, sub_self] at hcomp
    simpa [show ∀ z : ℝ, 2 * (1 - z) - 1 = 1 - 2 * z by intro z; ring] using hcomp.symm
  rw [← hsub, href, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  rw [show 1 - (1 - 2 * z) = 2 * z by ring, show 1 + (1 - 2 * z) = 2 * (1 - z) by ring,
    Real.mul_rpow two_pos.le hz.1.le, Real.mul_rpow two_pos.le (sub_pos.mpr hz.2).le,
    show α + β + 1 = 1 + α + β by ring, Real.rpow_add two_pos, Real.rpow_add two_pos,
    Real.rpow_one]
  ring

private lemma integral_Ioo_rpow_mul_one_sub_rpow_mul_jacobiPoly {α β : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ z in Ioo (0 : ℝ) 1,
        z ^ (α - 1) * (1 - z) ^ β * (Polynomial.jacobiPoly ℝ α β n).eval (1 - 2 * z) =
      Real.Gamma α * Real.Gamma (n + β + 1) / Real.Gamma (n + α + β + 1) := by
  induction n with
  | zero =>
    have h0 := Real.betaIntegral_eq_gamma_div hα (by linarith : 0 < β + 1)
    rw [add_sub_cancel_right, ← add_assoc] at h0
    simpa [Polynomial.jacobiPoly_zero] using h0
  | succ n ih =>
    have hcont (m : ℕ) : ContinuousOn
        (fun z : ℝ ↦ (Polynomial.jacobiPoly ℝ α β m).eval (1 - 2 * z)) (Icc 0 1) :=
      ((Polynomial.jacobiPoly ℝ α β m).continuous.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    have hint (m : ℕ) : IntegrableOn (fun z : ℝ ↦ z ^ (α - 1) * (1 - z) ^ β *
        (Polynomial.jacobiPoly ℝ α β m).eval (1 - 2 * z)) (Ioo 0 1) volume := by
      have h := integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_continuous hα (by linarith : 0 < β + 1)
        (hcont m)
      rwa [add_sub_cancel_right] at h
    have hvan : ∫ z in Ioo (0 : ℝ) 1, z ^ (α - 1) * (1 - z) ^ β *
        (Polynomial.jacobiPoly ℝ (α - 1) β (n + 1)).eval (1 - 2 * z) = 0 := by
      have hcov := integral_Ioo_one_sub_two_mul_eq_two_rpow_mul (α := α - 1) (β := β)
        (f := fun x ↦ (Polynomial.jacobiPoly ℝ (α - 1) β (n + 1)).eval x)
      have hort := Polynomial.integral_jacobiWeight_mul_poly_eq_zero
        (by linarith : -1 < α - 1) hβ (n + 1) (Q := 1)
        (by rw [degree_one]; exact WithBot.coe_lt_coe.mpr (Nat.succ_pos n))
      simp only [eval_one, mul_one] at hort; rw [hort] at hcov
      exact (mul_eq_zero.mp hcov).resolve_left (Real.rpow_pos_of_pos two_pos _).ne'
    set I₁ := ∫ z in Ioo (0 : ℝ) 1,
      z ^ (α - 1) * (1 - z) ^ β * (Polynomial.jacobiPoly ℝ α β (n + 1)).eval (1 - 2 * z)
    set I₀ := ∫ z in Ioo (0 : ℝ) 1,
      z ^ (α - 1) * (1 - z) ^ β * (Polynomial.jacobiPoly ℝ α β n).eval (1 - 2 * z)
    have hrel : ((n : ℝ) + 1 + α + β) * I₁ - ((n : ℝ) + 1 + β) * I₀ = 0 := by
      have hid (z : ℝ) :
          ((n : ℝ) + 1 + α + β) * (Polynomial.jacobiPoly ℝ α β (n + 1)).eval (1 - 2 * z) -
            ((n : ℝ) + 1 + β) * (Polynomial.jacobiPoly ℝ α β n).eval (1 - 2 * z) =
          (2 * ((n : ℝ) + 1) + α + β) *
            (Polynomial.jacobiPoly ℝ (α - 1) β (n + 1)).eval (1 - 2 * z) := by
        simpa [eval_sub, eval_mul, eval_C] using
          congrArg (eval (1 - 2 * z)) (jacobiPoly_sub_jacobiPoly_eq_sub_one_left α β n)
      have hsub := integral_sub ((hint (n + 1)).const_mul ((n : ℝ) + 1 + α + β))
        ((hint n).const_mul ((n : ℝ) + 1 + β))
      rw [integral_const_mul, integral_const_mul] at hsub
      change _ = ((n : ℝ) + 1 + α + β) * I₁ - ((n : ℝ) + 1 + β) * I₀ at hsub
      rw [← hsub]
      trans ∫ z in Ioo (0 : ℝ) 1, (2 * ((n : ℝ) + 1) + α + β) * (z ^ (α - 1) * (1 - z) ^ β *
          (Polynomial.jacobiPoly ℝ (α - 1) β (n + 1)).eval (1 - 2 * z))
      · exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by
          linear_combination z ^ (α - 1) * (1 - z) ^ β * hid z
      · rw [integral_const_mul, hvan, mul_zero]
    have hden1 : (n : ℝ) + 1 + α + β ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hβ_pos : 0 < (n : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hαβ_pos : 0 < (n : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep : I₁ = ((n : ℝ) + 1 + β) / ((n : ℝ) + 1 + α + β) * I₀ := by
      rw [div_mul_eq_mul_div, eq_div_iff hden1]; linear_combination hrel
    change I₁ = _
    rw [hstep, ih, Nat.cast_succ, show (n : ℝ) + 1 + β + 1 = ((n : ℝ) + β + 1) + 1 by ring,
      show (n : ℝ) + 1 + α + β + 1 = ((n : ℝ) + α + β + 1) + 1 by ring,
      Real.Gamma_add_one hβ_pos.ne', Real.Gamma_add_one hαβ_pos.ne']
    field_simp [hden1, (Real.Gamma_pos_of_pos hαβ_pos).ne']; ring

/-- Double-sum formula `normIntegralSum b ε lam n` equals `normIntegralCore b ε lam n` for
`0 < ε` and `-1 < lam`. -/
theorem normIntegralCore_eq_normIntegralSum {b ε lam : ℝ} (n : ℕ)
    (hε : 0 < ε) (hlam : -1 < lam) :
    normIntegralCore b ε lam n = normIntegralSum b ε lam n := by
  let P := Polynomial.jacobiPoly ℝ (2 * ε) (2 * lam + 1) n
  let a₁ : ℕ → ℝ := fun p ↦ (-1 : ℝ) ^ p / ((p ! : ℝ) * ((n - p)! : ℝ) *
    Real.Gamma (p + 2 * lam + 2) * Real.Gamma ((n : ℝ) + 2 * ε - p + 1))
  let a₂ : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * Real.Gamma (n + 2 * ε + 2 * lam + r + 2) /
    ((r ! : ℝ) * ((n - r)! : ℝ) * Real.Gamma (2 * ε + r + 1))
  let C₁ : ℝ := (-1 : ℝ) ^ n * Real.Gamma (n + 2 * ε + 1) * Real.Gamma (n + 2 * lam + 2)
  let C₂ : ℝ := Real.Gamma (n + 2 * ε + 1) / Real.Gamma (n + 2 * ε + 2 * lam + 2)
  have hexp : ∀ z ∈ Ioo (0 : ℝ) 1,
      z ^ (2 * ε - 1) * (1 - z) ^ (2 * lam + 2) * (P.eval (1 - 2 * z)) ^ 2 =
        (C₁ * C₂) * ∑ p ∈ range (n + 1), ∑ r ∈ range (n + 1), (a₁ p * a₂ r) *
          (z ^ ((n : ℝ) + 2 * ε + r - p - 1) * (1 - z) ^ ((p : ℝ) + 2 * lam + 2)) := by
    intro z hz
    have hP1 : P.eval (1 - 2 * z) = C₁ * ∑ p ∈ range (n + 1), a₁ p * z ^ (n - p) * (1 - z) ^ p :=
      jacobiPoly_one_sub_two_mul_eq_gamma_sum_one n z hε hlam
    have hP2 : P.eval (1 - 2 * z) = C₂ * ∑ r ∈ range (n + 1), a₂ r * z ^ r :=
      jacobiPoly_one_sub_two_mul_eq_gamma_sum_two n z hε hlam
    have hmul : (∑ p ∈ range (n + 1), a₁ p * z ^ (n - p) * (1 - z) ^ p) *
          (∑ r ∈ range (n + 1), a₂ r * z ^ r) * (z ^ (2 * ε - 1) * (1 - z) ^ (2 * lam + 2)) =
        ∑ p ∈ range (n + 1), ∑ r ∈ range (n + 1), (a₁ p * a₂ r) *
          (z ^ ((n : ℝ) + 2 * ε + r - p - 1) * (1 - z) ^ ((p : ℝ) + 2 * lam + 2)) := by
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun p hp ↦ ?_
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun r _ ↦ ?_
      trans (a₁ p * a₂ r) * ((z ^ (2 * ε - 1) * z ^ (n - p) * z ^ r) *
          ((1 - z) ^ (2 * lam + 2) * (1 - z) ^ p))
      · ring
      · rw [← Real.rpow_natCast z (n - p), ← Real.rpow_natCast z r, ← Real.rpow_add hz.1,
          ← Real.rpow_add hz.1, Nat.cast_sub hpn, ← Real.rpow_natCast (1 - z) p,
          ← Real.rpow_add (sub_pos.mpr hz.2),
          show 2 * ε - 1 + ((n : ℝ) - p) + r = (n : ℝ) + 2 * ε + r - p - 1 by ring,
          show 2 * lam + 2 + p = (p : ℝ) + 2 * lam + 2 by ring]
    rw [sq]; nth_rw 1 [hP1]; nth_rw 1 [hP2]
    trans (C₁ * C₂) * ((∑ p ∈ range (n + 1), a₁ p * z ^ (n - p) * (1 - z) ^ p) *
        (∑ r ∈ range (n + 1), a₂ r * z ^ r) * (z ^ (2 * ε - 1) * (1 - z) ^ (2 * lam + 2)))
    · ring
    · exact congrArg ((C₁ * C₂) * ·) hmul
  have hint : ∀ p ∈ range (n + 1), ∀ r ∈ range (n + 1),
      Integrable (fun z : ℝ ↦ (a₁ p * a₂ r) *
        (z ^ ((n : ℝ) + 2 * ε + r - p - 1) * (1 - z) ^ ((p : ℝ) + 2 * lam + 2)))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro p hp r _
    have hα : 0 < (n : ℝ) + 2 * ε + r - p := by
      linarith [show (p : ℝ) ≤ n from Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hp)),
        Nat.cast_nonneg (α := ℝ) r]
    have hb' := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨hα, (by linarith [Nat.cast_nonneg (α := ℝ) p] : 0 < (p : ℝ) + 2 * lam + 3)⟩
    rw [show (p : ℝ) + 2 * lam + 3 - 1 = (p : ℝ) + 2 * lam + 2 by ring] at hb'
    exact hb'.const_mul (a₁ p * a₂ r)
  rw [normIntegralCore_def, normIntegralSum_def,
    setIntegral_congr_fun measurableSet_Ioo hexp, integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun p hp ↦
      MeasureTheory.integrable_finsetSum _ fun r hr ↦ hint p hp r hr]
  have hsum :
      ∑ p ∈ range (n + 1),
          ∫ z in Ioo (0 : ℝ) 1, ∑ r ∈ range (n + 1), (a₁ p * a₂ r) *
            (z ^ ((n : ℝ) + 2 * ε + r - p - 1) * (1 - z) ^ ((p : ℝ) + 2 * lam + 2)) =
        ∑ p ∈ range (n + 1), ∑ r ∈ range (n + 1),
          (-1 : ℝ) ^ (p + r) * Real.Gamma ((n : ℝ) + 2 * ε + r - p) * ((p : ℝ) + 2 * lam + 2) /
            ((p ! : ℝ) * (r ! : ℝ) * ((n - p)! : ℝ) * ((n - r)! : ℝ) *
              Real.Gamma ((n : ℝ) + 2 * ε - p + 1) * Real.Gamma (2 * ε + r + 1) *
              ((n : ℝ) + 2 * ε + r + 2 * lam + 2)) := by
    refine sum_congr rfl fun p hp ↦ ?_
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [MeasureTheory.integral_finsetSum _ fun r hr ↦ hint p hp r hr]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, normBetaIntegral_eq_gamma (r := r) hε hlam hpn]
    have hGp_pos : 0 < (p : ℝ) + 2 * lam + 2 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have hGsum_pos : 0 < (n : ℝ) + 2 * ε + r + 2 * lam + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) r]
    have hGnp_ne : Real.Gamma ((n : ℝ) + 2 * ε - p + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [show (p : ℝ) ≤ n from Nat.cast_le.mpr hpn])).ne'
    have hGr_ne : Real.Gamma (2 * ε + r + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
    dsimp only [a₁, a₂]
    rw [show (p : ℝ) + 2 * lam + 3 = ((p : ℝ) + 2 * lam + 2) + 1 by ring,
      Real.Gamma_add_one hGp_pos.ne',
      show (n : ℝ) + 2 * ε + r + 2 * lam + 3 = ((n : ℝ) + 2 * ε + r + 2 * lam + 2) + 1 by ring,
      Real.Gamma_add_one hGsum_pos.ne',
      show (n : ℝ) + 2 * ε + 2 * lam + r + 2 = (n : ℝ) + 2 * ε + r + 2 * lam + 2 by ring,
      ← mul_assoc, pow_add]
    field_simp [(Real.Gamma_pos_of_pos hGp_pos).ne', (Real.Gamma_pos_of_pos hGsum_pos).ne',
      Nat.cast_ne_zero.mpr p.factorial_ne_zero, Nat.cast_ne_zero.mpr r.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (n - p).factorial_ne_zero,
      Nat.cast_ne_zero.mpr (n - r).factorial_ne_zero, hGnp_ne, hGr_ne, hGp_pos.ne', hGsum_pos.ne']
  rw [hsum]; dsimp only [C₁, C₂]; ring

/-- Closed-form evaluation of `normIntegralCore b ε lam n` for `0 < ε` and `-1 < lam`. -/
theorem normIntegralCore_closed_form {b ε lam : ℝ} (n : ℕ)
    (hε : 0 < ε) (hlam : -1 < lam) :
    normIntegralCore b ε lam n =
      b * (((n : ℝ) + lam + 1) * Real.Gamma (n + 2 * ε + 1) * Real.Gamma (n + 2 * lam + 2)) /
        ((n ! : ℝ) * 2 * ε * ((n : ℝ) + ε + lam + 1) * Real.Gamma (n + 2 * ε + 2 * lam + 2)) := by
  let α : ℝ := 2 * ε; let β : ℝ := 2 * lam + 1
  let J := Polynomial.jacobiPoly ℝ α β n
  let P : ℝ[X] := J.comp (1 - C 2 * X)
  let Q : ℝ[X] := P.divX.comp (C (2 : ℝ)⁻¹ * (1 - X))
  have hQ_deg : Q.degree < (n : WithBot ℕ) := by
    by_cases hP0 : P.divX = 0
    · simp [Q, hP0]
    · have hPdeg : P.degree ≤ (n : WithBot ℕ) := by
        calc P.degree ≤ (P.natDegree : WithBot ℕ) := degree_le_natDegree
          _ ≤ ((J.natDegree * (1 - C 2 * X : ℝ[X]).natDegree : ℕ) : WithBot ℕ) :=
            WithBot.coe_le_coe.mpr natDegree_comp_le
          _ ≤ (J.natDegree * 1 : ℕ) := by gcongr; exact (natDegree_sub_le _ _).trans (by simp)
          _ ≤ (n : WithBot ℕ) := by
            simpa using WithBot.coe_le_coe.mpr (Polynomial.natDegree_jacobiPoly_le ℝ α β n)
      have hdiv_deg : P.divX.degree < (n : WithBot ℕ) := by
        by_cases hPz : P = 0
        · simp [hPz]
        · exact lt_of_lt_of_le (Polynomial.degree_divX_lt hPz) hPdeg
      rw [degree_eq_natDegree hP0] at hdiv_deg
      have hQnat : Q.natDegree < n := by
        calc Q.natDegree ≤ P.divX.natDegree * (C (2 : ℝ)⁻¹ * (1 - X)).natDegree :=
            natDegree_comp_le
          _ ≤ P.divX.natDegree * 1 := by
            gcongr; exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
          _ < n := by simpa using WithBot.coe_lt_coe.mp hdiv_deg
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hQnat)
  have hJ_split : ∀ z : ℝ, J.eval (1 - 2 * z) = J.eval 1 + z * Q.eval (1 - 2 * z) := fun z ↦ by
    have hx := congrArg (eval z) (Polynomial.X_mul_divX_add P)
    have hPe : ∀ t : ℝ, P.eval t = J.eval (1 - 2 * t) := fun t ↦ by simp [P, eval_comp]
    rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero, hPe, hPe,
      show 1 - 2 * (0 : ℝ) = 1 by norm_num] at hx
    have hQz : Q.eval (1 - 2 * z) = P.divX.eval z := by
      simp only [Q, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]; congr 1; ring
    rw [hQz]; linear_combination -hx
  have hα : 0 < α := by dsimp only [α]; linarith
  have hβ : -1 < β := by dsimp only [β]; linarith
  have hcont_lin : Continuous (fun z : ℝ ↦ 1 - 2 * z) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hint_prod {a' : ℝ} (ha' : 0 < a') (R₁ R₂ : ℝ[X]) :
      IntegrableOn (fun z : ℝ ↦ z ^ (a' - 1) * (1 - z) ^ β *
        (R₁.eval (1 - 2 * z) * R₂.eval (1 - 2 * z))) (Ioo 0 1) volume := by
    have h := integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_continuous ha' (by linarith : 0 < β + 1)
      ((R₁.continuous.comp hcont_lin).mul (R₂.continuous.comp hcont_lin)).continuousOn
    rwa [add_sub_cancel_right] at h
  have hint_A : IntegrableOn (fun z : ℝ ↦ z ^ (α - 1) * (1 - z) ^ β * (J.eval (1 - 2 * z)) ^ 2)
      (Ioo 0 1) volume := by simpa [sq] using hint_prod hα J J
  have hint_B : IntegrableOn (fun z : ℝ ↦ z ^ α * (1 - z) ^ β * (J.eval (1 - 2 * z)) ^ 2)
      (Ioo 0 1) volume := by simpa [sq] using hint_prod (by linarith : 0 < α + 1) J J
  have hint_J1 : IntegrableOn
      (fun z : ℝ ↦ z ^ (α - 1) * (1 - z) ^ β * (J.eval 1 * J.eval (1 - 2 * z)))
      (Ioo 0 1) volume := by simpa [eval_C] using hint_prod hα (C (J.eval 1)) J
  have hint_Q : IntegrableOn
      (fun z : ℝ ↦ z ^ α * (1 - z) ^ β * (Q.eval (1 - 2 * z) * J.eval (1 - 2 * z)))
      (Ioo 0 1) volume := by simpa using hint_prod (by linarith : 0 < α + 1) Q J
  have hzpow : ∀ z ∈ Ioo (0 : ℝ) 1, z ^ (α - 1) * z = z ^ α := fun z hz ↦ by
    nth_rw 2 [← Real.rpow_one z]; rw [← Real.rpow_add hz.1, sub_add_cancel]
  have hQ_zero : ∫ z in Ioo (0 : ℝ) 1,
      z ^ α * (1 - z) ^ β * (Q.eval (1 - 2 * z) * J.eval (1 - 2 * z)) = 0 := by
    have hcov := integral_Ioo_one_sub_two_mul_eq_two_rpow_mul (α := α) (β := β)
      (f := fun x ↦ Q.eval x * J.eval x)
    have hort := Polynomial.integral_jacobiWeight_mul_poly_eq_zero
      (by linarith : -1 < α) hβ n hQ_deg
    simp only [mul_assoc] at hcov hort; rw [hort] at hcov
    simpa only [mul_assoc] using
      (mul_eq_zero.mp hcov).resolve_left (Real.rpow_pos_of_pos two_pos _).ne'
  have hI1 : ∫ z in Ioo (0 : ℝ) 1, z ^ (α - 1) * (1 - z) ^ β * (J.eval (1 - 2 * z)) ^ 2 =
      Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
        ((n ! : ℝ) * α * Real.Gamma (n + α + β + 1)) := by
    have hsplit_fun : ∀ z ∈ Ioo (0 : ℝ) 1,
        z ^ (α - 1) * (1 - z) ^ β * (J.eval (1 - 2 * z)) ^ 2 =
          z ^ (α - 1) * (1 - z) ^ β * (J.eval 1 * J.eval (1 - 2 * z)) +
            z ^ α * (1 - z) ^ β * (Q.eval (1 - 2 * z) * J.eval (1 - 2 * z)) := fun z hz ↦ by
      rw [sq]; nth_rw 1 [hJ_split z]; rw [add_mul, mul_add]
      linear_combination (1 - z) ^ β * (Q.eval (1 - 2 * z) * J.eval (1 - 2 * z)) * hzpow z hz
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit_fun, integral_add hint_J1 hint_Q,
      hQ_zero, add_zero]
    have hpull : ∫ z in Ioo (0 : ℝ) 1,
        z ^ (α - 1) * (1 - z) ^ β * (J.eval 1 * J.eval (1 - 2 * z)) =
        J.eval 1 * ∫ z in Ioo (0 : ℝ) 1, z ^ (α - 1) * (1 - z) ^ β * J.eval (1 - 2 * z) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hpull, integral_Ioo_rpow_mul_one_sub_rpow_mul_jacobiPoly hα hβ n,
      Polynomial.eval_one_jacobiPoly ℝ α β n]
    have hch := ring_choose_eq_gamma_div (r := α + n) (s := α + 1) (m := n) (by ring)
      (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [show α + 1 + n = n + α + 1 by ring, Real.Gamma_add_one hα.ne'] at hch
    rw [hch]
    have hGn : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    field_simp [(Real.Gamma_pos_of_pos hα).ne', hα.ne', hGn,
      Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  have hI2 : ∫ z in Ioo (0 : ℝ) 1, z ^ α * (1 - z) ^ β * (J.eval (1 - 2 * z)) ^ 2 =
      Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
        ((2 * n + α + β + 1) * Real.Gamma (n + α + β + 1) * (n ! : ℝ)) := by
    have hcov := integral_Ioo_one_sub_two_mul_eq_two_rpow_mul (α := α) (β := β)
      (f := fun x ↦ (J.eval x) ^ 2)
    rw [Polynomial.integral_jacobiPoly_sq (by linarith : -1 < α) hβ n
      (Or.inr (by linarith : α + β + 1 ≠ 0))] at hcov
    have h2pos : (2 : ℝ) ^ (α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hcov' := congrArg ((2 ^ (α + β + 1))⁻¹ * ·) hcov
    rw [← mul_assoc, inv_mul_cancel₀ h2pos, one_mul] at hcov'
    rw [hcov']
    have hlin : (2 : ℝ) * n + α + β + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hGn : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    field_simp [h2pos, hlin, Nat.cast_ne_zero.mpr n.factorial_ne_zero, hGn]
  have hcore_split : ∀ z ∈ Ioo (0 : ℝ) 1,
      z ^ (2 * ε - 1) * (1 - z) ^ (2 * lam + 2) * (J.eval (1 - 2 * z)) ^ 2 =
        z ^ (α - 1) * (1 - z) ^ β * (J.eval (1 - 2 * z)) ^ 2 -
          z ^ α * (1 - z) ^ β * (J.eval (1 - 2 * z)) ^ 2 := fun z hz ↦ by
    have h1z_pow : (1 - z) ^ (2 * lam + 2) = (1 - z) * (1 - z) ^ β := by
      rw [show (2 : ℝ) * lam + 2 = 1 + β by dsimp only [β]; ring,
        Real.rpow_add (sub_pos.mpr hz.2), Real.rpow_one]
    rw [show 2 * ε - 1 = α - 1 by rfl, h1z_pow]
    linear_combination -((1 - z) ^ β * (J.eval (1 - 2 * z)) ^ 2) * hzpow z hz
  rw [normIntegralCore_def, setIntegral_congr_fun measurableSet_Ioo hcore_split,
    integral_sub hint_A hint_B, hI1, hI2]
  dsimp only [α, β]
  have hlin : (2 : ℝ) * n + 2 * ε + 2 * lam + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGn : Real.Gamma ((n : ℝ) + 2 * ε + 2 * lam + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hden : (n : ℝ) + ε + lam + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show (n : ℝ) + 2 * ε + (2 * lam + 1) + 1 = n + 2 * ε + 2 * lam + 2 by ring,
    show (n : ℝ) + (2 * lam + 1) + 1 = n + 2 * lam + 2 by ring,
    show (2 : ℝ) * n + 2 * ε + (2 * lam + 1) + 1 = 2 * n + 2 * ε + 2 * lam + 2 by ring]
  field_simp [hε.ne', hlin, Nat.cast_ne_zero.mpr n.factorial_ne_zero, hGn, hden]; ring

/-- Strict positivity of `normIntegralSum b ε lam n` for `0 < b`, `0 < ε`, and `-1 < lam`. -/
theorem normIntegralSum_pos {b ε lam : ℝ} (n : ℕ)
    (hb : 0 < b) (hε : 0 < ε) (hlam : -1 < lam) :
    0 < normIntegralSum b ε lam n := by
  rw [← normIntegralCore_eq_normIntegralSum n hε hlam,
    normIntegralCore_closed_form n hε hlam]
  have h1 : 0 < (n : ℝ) + lam + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 0 < Real.Gamma ((n : ℝ) + 2 * ε + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h3 : 0 < Real.Gamma ((n : ℝ) + 2 * lam + 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h4 : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h5 : 0 < (n : ℝ) + ε + lam + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h6 : 0 < Real.Gamma ((n : ℝ) + 2 * ε + 2 * lam + 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  positivity

/-- Strict positivity of `normConst b ε lam n` for `0 < b`, `0 < ε`, and `-1 < lam`. -/
theorem normConst_pos {b ε lam : ℝ} (n : ℕ)
    (hb : 0 < b) (hε : 0 < ε) (hlam : -1 < lam) :
    0 < normConst b ε lam n := by
  rw [normConst_def, inv_pos, Real.sqrt_pos]; exact normIntegralSum_pos n hb hε hlam

/-- Unit `L²((0, ∞))` normalization of `radialWavefunction` at `N = normConst b ε Λ n` for
`0 < b` and `criticalCoupling α n l < A`. -/
theorem integral_radialWavefunction_sq_normalized {b α A : ℝ} {n l : ℕ}
    (hb : 0 < b) (hA : criticalCoupling α n l < A) :
    ∫ r in Ioi (0 : ℝ),
      (radialWavefunction (normConst b (nuEnergyParam α A n l) (nuLambda α l) n)
        b α A n l r) ^ 2 = 1 := by
  set ε := nuEnergyParam α A n l; set lam := nuLambda α l
  have hε := nuEnergyParam_pos hA
  have hlam : -1 < lam := by linarith [nuLambda_ge_neg_half α l]
  have hs := normIntegralSum_pos n hb hε hlam
  rw [(integral_radialWavefunction_sq_eq hb hA).2, normConst_def,
    normIntegralCore_eq_normIntegralSum n hε hlam, inv_pow, Real.sq_sqrt hs.le,
    inv_mul_cancel₀ hs.ne']

/-- Counterexample showing the literal double-sum formula `normIntegralSumLit` misses the factor
`(n + 2ε + r - p)` in the denominator and yields `1 / 2 ≠ 1` as the squared norm at
`b = 1, ε = 1, lam = 0, n = 0`. -/
theorem normIntegralSumLit_counterexample :
    normIntegralSumLit 1 1 0 0 = 1 / 6 ∧
      normIntegralCore 1 1 0 0 = 1 / 12 ∧
      (Real.sqrt (normIntegralSumLit 1 1 0 0))⁻¹ ^ 2 * normIntegralCore 1 1 0 0 = 1 / 2 ∧
      (Real.sqrt (normIntegralSumLit 1 1 0 0))⁻¹ ^ 2 * normIntegralCore 1 1 0 0 ≠ 1 := by
  have hlit : normIntegralSumLit 1 1 0 0 = 1 / 6 := by
    rw [normIntegralSumLit_def]; norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]
  have hcore : normIntegralCore 1 1 0 0 = 1 / 12 := by
    rw [normIntegralCore_closed_form 0 (by norm_num) (by norm_num)]
    norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]
  have hnorm :
      (Real.sqrt (normIntegralSumLit 1 1 0 0))⁻¹ ^ 2 * normIntegralCore 1 1 0 0 = 1 / 2 := by
    rw [hlit, hcore, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨hlit, hcore, hnorm, by rw [hnorm]; norm_num⟩

/-- Physical counterexample at `b = 1, α = 0, A = 3, n = 0, l = 0` (`ε = 1, Λ = 0`, above
`criticalCoupling 0 0 0 = 1`) showing that normalizing with `normIntegralSumLit` yields squared
`L²` norm `1 / 2 ≠ 1`. -/
theorem radialWavefunction_normIntegralSumLit_ne_one :
    ∫ r in Ioi (0 : ℝ),
      (radialWavefunction (Real.sqrt (normIntegralSumLit 1 1 0 0))⁻¹ 1 0 3 0 0 r) ^ 2 = 1 / 2 ∧
    ∫ r in Ioi (0 : ℝ),
      (radialWavefunction (Real.sqrt (normIntegralSumLit 1 1 0 0))⁻¹ 1 0 3 0 0 r) ^ 2 ≠ 1 := by
  have hlam : nuLambda 0 0 = 0 := by rw [nuLambda_def, nuParamA_def]; norm_num
  have hcrit : criticalCoupling 0 0 0 = 1 := by rw [criticalCoupling_def, hlam]; norm_num
  have hε : nuEnergyParam 0 3 0 0 = 1 := by rw [nuEnergyParam_def, hlam]; norm_num
  have hint :
      ∫ r in Ioi (0 : ℝ),
        (radialWavefunction (Real.sqrt (normIntegralSumLit 1 1 0 0))⁻¹ 1 0 3 0 0 r) ^ 2 =
      1 / 2 := by
    rw [(integral_radialWavefunction_sq_eq (by norm_num) (by rw [hcrit]; norm_num)).2, hε, hlam]
    exact normIntegralSumLit_counterexample.2.2.1
  exact ⟨hint, by rw [hint]; norm_num⟩

end Papers.arxiv_1110_3153
