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

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_1109_5509.EllipseAsymptotics
public import Papers.arxiv_1109_5509.EllipseMinimumModulus

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1109_5509.HermiteContour

/-!
# Full-Range Gegenbauer Orthogonality, Incomplete Gamma Alignment, and Cauchy Bounds

Formalizes the remaining Section 2 preliminaries and Section 3 auxiliary expressions of Xie,
Wang, and Zhao (`arXiv:1109.5509`) under standard Lean axioms:

* Full-parameter `-1/2 < λ` (`λ ≠ 0`) normalization `(2.5)`, positivity, `L²`-orthogonality
  `(2.3)–(2.4)`, alignment with `Polynomial.gegenbauerNormSq`, and `C_n^{1/2} = L_n`.
* Gamma duplication and reflection identities `(2.9)–(2.10)` on their non-pole domains.
* Upper incomplete Gamma `(2.12)` and finite-series identity `(2.13)` reused directly via
  `Real.upperIncompleteGamma` (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`,
  under `0 < α`, `0 ≤ x`).
* Cauchy iterated-derivative contour representation and bound `(2.14)` on Bernstein ellipses.
* Chebyshev Joukowsky identity `(3.5)` for natural degrees and normalized ellipse error
  `(3.26)` (`ExpConv-arXiv-Sept2011.tex:736`).

## Main declarations

* `Papers.arxiv_1109_5509.gegenbauerPoly_half_eq_jacobiPoly`,
  `Papers.arxiv_1109_5509.gegenbauerPoly_half_eq_legendre`: Legendre identification.
* `Papers.arxiv_1109_5509.gamma_mul_gamma_add_half`,
  `Papers.arxiv_1109_5509.gamma_mul_gamma_neg`: Gamma formulas `(2.9)–(2.10)`.
* `Papers.arxiv_1109_5509.eval_one_gegenbauerPoly_eq_gamma_of_ne_zero`,
  `Papers.arxiv_1109_5509.gegenbauerNormConst_pos_of_ne_zero`,
  `Papers.arxiv_1109_5509.integral_gegenbauerPoly_mul_eq_zero_of_ne_zero`,
  `Papers.arxiv_1109_5509.integral_gegenbauerPoly_sq_of_ne_zero`,
  `Papers.arxiv_1109_5509.gegenbauerNormSq_eq_gegenbauerNormConst`: `(2.3)–(2.5)` for all
  `-1/2 < λ`, `λ ≠ 0`.
* `Papers.arxiv_1109_5509.cauchy_iteratedDeriv_bernsteinEllipse`,
  `Papers.arxiv_1109_5509.norm_iteratedDeriv_div_factorial_le_of_ellipse`: `(2.14)`.
* `Papers.arxiv_1109_5509.eval_chebyshevT_joukowsky_nat`,
  `Papers.arxiv_1109_5509.gegenbauerNormalizedMaxError`,
  `Papers.arxiv_1109_5509.gegenbauerNormalizedMaxError_le`: `(3.5)` and `(3.26)`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Section 2.1 (`eqs. (2.3)–(2.5)`, `ExpConv-arXiv-Sept2011.tex:248–260`):
    `integral_gegenbauerPoly_mul_eq_zero_of_ne_zero`, `integral_gegenbauerPoly_sq_of_ne_zero`,
    `gegenbauerNormSq_eq_gegenbauerNormConst`, `eval_one_gegenbauerPoly_eq_gamma_of_ne_zero`.
  - Section 2.2 (`eqs. (2.9)–(2.10)`, `ExpConv-arXiv-Sept2011.tex:296–307`):
    `gamma_mul_gamma_add_half`, `gamma_mul_gamma_neg`.
  - Section 2.2 (`eqs. (2.12)–(2.13)`, `ExpConv-arXiv-Sept2011.tex:316–321`): reused
    directly from `Real.upperIncompleteGamma_eq_integral`, `Real.upperIncompleteGamma_eq_gamma_sub`,
    and `Real.upperIncompleteGamma_nat_add_one` (for `0 < α`, `0 ≤ x`).
  - Eq. `(2.14)` (`ExpConv-arXiv-Sept2011.tex:332`):
    `norm_iteratedDeriv_div_factorial_le_of_ellipse`.
  - Eqs. `(3.5)` and `(3.26)` (`ExpConv-arXiv-Sept2011.tex:444,736`):
    `eval_chebyshevT_joukowsky_nat`, `gegenbauerNormalizedMaxError`,
    `gegenbauerNormalizedMaxError_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Interval Nat Real

namespace Papers.arxiv_1109_5509

section LegendreAndGamma

/-- Specialization at `λ = 1/2`: `C_n^{1/2}` agrees with the Legendre Jacobi polynomial
`jacobiPoly ℝ 0 0 n`. -/
theorem gegenbauerPoly_half_eq_jacobiPoly (n : ℕ) :
    gegenbauerPoly ℝ (1 / 2) n = jacobiPoly ℝ 0 0 n := by
  have h := gegenbauerPoly_eq_C_mul_jacobiPoly (by norm_num : (0 : ℝ) < 1 / 2) n
  have heq : Ring.choose ((n : ℝ) + 2 * (1 / 2 : ℝ) - 1) n /
      Ring.choose ((n : ℝ) + 1 / 2 - 1 / 2) n = 1 := by
    rw [show (n : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (n : ℝ) by ring,
      show (n : ℝ) + 1 / 2 - 1 / 2 = (n : ℝ) by ring]
    simp [Ring.choose_natCast]
  rw [h, heq, map_one, one_mul, show (1 / 2 : ℝ) - 1 / 2 = 0 by ring]

/-- Specialization at `λ = 1/2`: `C_n^{1/2}` agrees with `Polynomial.legendre n`. -/
theorem gegenbauerPoly_half_eq_legendre (n : ℕ) :
    gegenbauerPoly ℝ (1 / 2) n = Polynomial.legendre n := by
  have hl := Polynomial.legendre_ode n
  have hode : (1 - X ^ 2) * (Polynomial.legendre n).derivative.derivative +
      (C (0 - 0 : ℝ) - C (0 + 0 + 2 : ℝ) * X) * (Polynomial.legendre n).derivative +
      C ((n : ℝ) * ((n : ℝ) + 0 + 0 + 1)) * Polynomial.legendre n = 0 := by
    rw [sub_self, map_zero, zero_add, add_zero, zero_sub, zero_add]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hl
    rw [← hl]; ring
  have hreg : ∀ k < n, (k : ℝ) + (n : ℝ) + 0 + 0 + 1 ≠ 0 := fun k _ ↦ by positivity
  have hc := eq_C_mul_jacobiPoly_of_ode (K := ℝ) 0 0 n hreg
    (natDegree_legendre n).le hode
  have hev := congrArg (eval (1 : ℝ)) hc
  simp only [legendre_eval_one, eval_mul, eval_C, eval_one_jacobiPoly, zero_add,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at hev
  rw [show (Polynomial.legendre n).coeff n / (jacobiPoly ℝ 0 0 n).coeff n = 1 from hev.symm,
    map_one, one_mul] at hc
  exact (gegenbauerPoly_half_eq_jacobiPoly n).trans hc.symm

/-- Legendre duplication formula `(2.9)` (`ExpConv-arXiv-Sept2011.tex:296`) for `0 < x`. -/
theorem gamma_mul_gamma_add_half {x : ℝ} (hx : 0 < x) :
    Real.Gamma x * Real.Gamma (x + 1 / 2) =
      (2 : ℝ) ^ (1 - 2 * x) * Real.sqrt Real.pi * Real.Gamma (2 * x) := by
  have hΓ2x : Real.Gamma (2 * x) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine (div_eq_iff hΓ2x).mp ?_
  rw [Real.Gamma_mul_Gamma_add_half x]
  field_simp [hΓ2x]

/-- Euler reflection identity `(2.10)` (`ExpConv-arXiv-Sept2011.tex:306`) for `x > 0` and `x ∉ ℤ`:
`Γ(x) Γ(-x) = -π / (x sin(π x))`. -/
theorem gamma_mul_gamma_neg {x : ℝ} (hx : 0 < x) (hx_int : ¬ ∃ k : ℤ, x = (k : ℝ)) :
    Real.Gamma x * Real.Gamma (-x) = -Real.pi / (x * Real.sin (Real.pi * x)) := by
  have hsin : Real.sin (Real.pi * x) ≠ 0 := by
    intro hs
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    exact hx_int ⟨k, (mul_left_cancel₀ Real.pi_ne_zero (by linarith)).symm⟩
  have h1 := Real.Gamma_mul_Gamma_one_sub x
  have hrec : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
    rw [show (1 - x : ℝ) = -x + 1 by ring]
    exact Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  rw [hrec] at h1
  have hx0 : x ≠ 0 := hx.ne'
  have hmul : Real.Gamma x * Real.Gamma (-x) * (-x) = Real.pi / Real.sin (Real.pi * x) := by
    linarith
  have hdiv := congrArg (· / (-x)) hmul
  rw [mul_div_cancel_right₀ _ (neg_ne_zero.mpr hx0)] at hdiv
  rw [hdiv]; field_simp [hx0, hsin]

end LegendreAndGamma

section FullRangeOrthogonality

private lemma gamma_two_mul_ne_zero_of_neg_half_lt {lam : ℝ} (hlam : -1 / 2 < lam)
    (hne : lam ≠ 0) : Real.Gamma (2 * lam) ≠ 0 := by
  have hne2 : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hne
  intro h0
  have h1 := Real.Gamma_add_one hne2
  have hpos : 0 < Real.Gamma (2 * lam + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [h0, mul_zero] at h1
  linarith

/-- Closed-form endpoint value `(2.5)` (`ExpConv-arXiv-Sept2011.tex:259`) for `-1/2 < λ` (`λ ≠ 0`):
`C_n^λ(1) = Γ(n + 2λ) / (n! Γ(2λ))`. -/
theorem eval_one_gegenbauerPoly_eq_gamma_of_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam)
    (hne : lam ≠ 0) (n : ℕ) :
    (gegenbauerPoly ℝ lam n).eval 1 =
      Real.Gamma ((n : ℝ) + 2 * lam) / ((n ! : ℝ) * Real.Gamma (2 * lam)) := by
  rw [eval_one_gegenbauerPoly]
  have hpoch : (n ! : ℝ) * Ring.choose ((n : ℝ) + 2 * lam - 1) n =
      (ascPochhammer ℝ n).eval (2 * lam) := by
    have h : (n ! : ℝ) * Ring.multichoose (2 * lam) n =
        (ascPochhammer ℕ n).smeval (2 * lam) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2 * lam) n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
  have hne_nat : ∀ k : ℕ, 2 * lam ≠ -(k : ℝ) := by
    intro k hk
    rcases k with _ | k
    · simp only [Nat.cast_zero, neg_zero] at hk; exact hne (by linarith)
    · push_cast at hk; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgam := Real.Gamma_add_nat_div_Gamma_eq (2 * lam) hne_nat (n := n)
  rw [add_comm (2 * lam) (n : ℝ), ← hpoch] at hgam
  have hkf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ2 := gamma_two_mul_ne_zero_of_neg_half_lt hlam hne
  field_simp [hkf, hΓ2] at hgam ⊢
  linarith

/-- Strict positivity of `h_n^λ` (`eq. (2.4)`) for all `-1/2 < λ` (`λ ≠ 0`) and `n : ℕ`. -/
theorem gegenbauerNormConst_pos_of_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0)
    (n : ℕ) : 0 < gegenbauerNormConst lam n := by
  rw [gegenbauerNormConst_def]
  have hΓlam2 : 0 < (Real.Gamma lam) ^ 2 :=
    sq_pos_of_ne_zero (gamma_ne_zero_of_neg_half_lt hlam hne)
  rcases eq_or_ne n 0 with rfl | hn0
  · have hΓ2_eq : Real.Gamma (2 * lam) / lam = Real.Gamma (2 * lam + 1) / (2 * lam ^ 2) := by
      have h1 := Real.Gamma_add_one (mul_ne_zero two_ne_zero hne)
      field_simp [hne]; linarith
    have hpos_rat : 0 < Real.Gamma (2 * lam) / lam := by
      rw [hΓ2_eq]
      exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (mul_pos two_pos (sq_pos_of_ne_zero hne))
    have hrew :
        Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((0 : ℕ) + 2 * lam) /
          (((0 : ℕ)! : ℝ) * ((0 : ℕ) + lam) * (Real.Gamma lam) ^ 2) =
        (Real.pi * (2 : ℝ) ^ (1 - 2 * lam) / (Real.Gamma lam) ^ 2) *
          (Real.Gamma (2 * lam) / lam) := by
      simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]; ring
    rw [hrew]
    exact mul_pos (div_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _)) hΓlam2)
      hpos_rat
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hnum : 0 < Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) :=
      mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith))
    have hden : 0 < (n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2 :=
      mul_pos (mul_pos (Nat.cast_pos.mpr n.factorial_pos) (by linarith)) hΓlam2
    exact div_pos hnum hden

private lemma one_sub_sq_rpow_eq_jacobi_weight {a t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - t ^ 2) ^ a = (1 - t) ^ a * (1 + t) ^ a := by
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]

/-- Full-range off-diagonal orthogonality `(2.3)` (`ExpConv-arXiv-Sept2011.tex:248`) for `-1/2 < λ`.
-/
theorem integral_gegenbauerPoly_mul_eq_zero_of_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (-1 : ℝ)..1,
      (1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam m).eval t *
        (gegenbauerPoly ℝ lam n).eval t = 0 := by
  have hm_eq := gegenbauerPoly_eq_C_mul_ultrasphericalPoly hlam m
  have hn_eq := gegenbauerPoly_eq_C_mul_ultrasphericalPoly hlam n
  rw [ultrasphericalPoly_def, one_div] at hm_eq hn_eq
  let cm : ℝ := Ring.choose ((m : ℝ) + 2 * lam - 1) m / Ring.choose ((m : ℝ) + lam - 2⁻¹) m
  let cn : ℝ := Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 2⁻¹) n
  have hcongr :
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) *
          (gegenbauerPoly ℝ lam m).eval t * (gegenbauerPoly ℝ lam n).eval t =
        (cm * cn) * ∫ t in (-1 : ℝ)..1, (1 - t) ^ (lam - 1 / 2) * (1 + t) ^ (lam - 1 / 2) *
          (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) m).eval t *
          (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [hm_eq, hn_eq, eval_mul, eval_mul, eval_C, eval_C, one_sub_sq_rpow_eq_jacobi_weight ht]
    simp only [cm, cn, one_div]; ring
  rw [hcongr, integral_jacobiPoly_mul_eq_zero (by linarith) (by linarith) hmn, mul_zero]

/-- Full-range squared `L²` norm formula `(2.3)–(2.4)` (`ExpConv-arXiv-Sept2011.tex:248–254`)
for all `-1/2 < λ` (`λ ≠ 0`) and `n : ℕ`. -/
theorem integral_gegenbauerPoly_sq_of_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0)
    (n : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      (1 - t ^ 2) ^ (lam - 1 / 2) * ((gegenbauerPoly ℝ lam n).eval t) ^ 2 =
      gegenbauerNormConst lam n := by
  have hn_eq := gegenbauerPoly_eq_C_mul_ultrasphericalPoly hlam n
  rw [ultrasphericalPoly_def, one_div] at hn_eq
  let cn : ℝ := Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 2⁻¹) n
  have hcongr :
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) * ((gegenbauerPoly ℝ lam n).eval t) ^ 2 =
        cn ^ 2 * ∫ t in (-1 : ℝ)..1, (1 - t) ^ (lam - 1 / 2) * (1 + t) ^ (lam - 1 / 2) *
          ((jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [hn_eq, eval_mul, eval_C, one_sub_sq_rpow_eq_jacobi_weight ht]
    simp only [cn, one_div]; ring
  rw [hcongr, integral_jacobiPoly_sq (by linarith) (by linarith) n
    (Or.inr (fun h ↦ hne (by linarith)))]
  have hkf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  set g_lam : ℝ := Real.Gamma lam
  set g_2lam : ℝ := Real.Gamma (2 * lam)
  set g_half : ℝ := Real.Gamma (lam + 1 / 2)
  set g_nhalf : ℝ := Real.Gamma ((n : ℝ) + lam + 1 / 2)
  set g_n2lam : ℝ := Real.Gamma ((n : ℝ) + 2 * lam)
  have hcho1 : Ring.choose ((n : ℝ) + 2 * lam - 1) n = g_n2lam / ((n ! : ℝ) * g_2lam) := by
    rw [← eval_one_gegenbauerPoly ℝ lam n,
      eval_one_gegenbauerPoly_eq_gamma_of_ne_zero hlam hne n]
  have hcho2 : Ring.choose ((n : ℝ) + lam - 2⁻¹) n = g_nhalf / ((n ! : ℝ) * g_half) := by
    rw [show (n : ℝ) + lam - 2⁻¹ = (n : ℝ) + 2 * ((lam + 1 / 2) / 2) - 1 by ring,
      ← eval_one_gegenbauerPoly ℝ ((lam + 1 / 2) / 2) n,
      eval_one_gegenbauerPoly_eq_gamma_of_ne_zero (by linarith) (by linarith) n,
      show 2 * ((lam + 1 / 2) / 2) = lam + 1 / 2 by ring, ← add_assoc (n : ℝ) lam (1 / 2)]
  have hΓlam : g_lam ≠ 0 := gamma_ne_zero_of_neg_half_lt hlam hne
  have hΓ2lam : g_2lam ≠ 0 := gamma_two_mul_ne_zero_of_neg_half_lt hlam hne
  have hΓhalf : g_half ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓnhalf : g_nhalf ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hΓn2lam : g_n2lam ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa only [g_n2lam, g_2lam, Nat.cast_zero, zero_add] using hΓ2lam
    · have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
      exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcn_eq : cn = (g_n2lam * g_half) / (g_2lam * g_nhalf) := by
    dsimp [cn]; rw [hcho1, hcho2]; field_simp [hkf, hΓ2lam, hΓhalf, hΓnhalf]
  have hdup : g_half / g_2lam = (2 : ℝ) ^ (1 - 2 * lam) * Real.sqrt Real.pi / g_lam := by
    have h : Real.Gamma lam * Real.Gamma (lam + 1 / 2) =
        (2 : ℝ) ^ (1 - 2 * lam) * Real.sqrt Real.pi * Real.Gamma (2 * lam) := by
      rw [Real.Gamma_mul_Gamma_add_half lam]; ring
    exact (div_eq_div_iff hΓ2lam hΓlam).mpr (by linarith [h])
  have hnlam : (n : ℝ) + lam ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hne
    · have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
      linarith
  have h2pow :
      (2 : ℝ) ^ (2 * lam) * ((2 : ℝ) ^ (1 - 2 * lam)) ^ 2 = (2 : ℝ) * (2 : ℝ) ^ (1 - 2 * lam) := by
    calc (2 : ℝ) ^ (2 * lam) * ((2 : ℝ) ^ (1 - 2 * lam)) ^ 2
        = (2 : ℝ) ^ (2 * lam) * (2 : ℝ) ^ (2 * (1 - 2 * lam)) := by
          rw [← Real.rpow_two ((2 : ℝ) ^ (1 - 2 * lam)), ← Real.rpow_mul two_pos.le,
            mul_comm (1 - 2 * lam) 2]
      _ = (2 : ℝ) ^ (2 * lam + 2 * (1 - 2 * lam)) := by rw [← Real.rpow_add two_pos]
      _ = (2 : ℝ) ^ (1 + (1 - 2 * lam)) := by congr 1; ring
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - 2 * lam) := Real.rpow_add two_pos 1 (1 - 2 * lam)
      _ = (2 : ℝ) * (2 : ℝ) ^ (1 - 2 * lam) := by rw [Real.rpow_one]
  have h_rew :
      cn ^ 2 * (2 ^ (lam - 1 / 2 + (lam - 1 / 2) + 1) /
          (2 * (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1) *
        (Real.Gamma ((n : ℝ) + (lam - 1 / 2) + 1) * Real.Gamma ((n : ℝ) + (lam - 1 / 2) + 1) /
          (Real.Gamma ((n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1) * (n ! : ℝ)))) =
      (g_half / g_2lam) ^ 2 * (2 : ℝ) ^ (2 * lam) *
        (g_n2lam / (2 * ((n : ℝ) + lam) * (n ! : ℝ))) := by
    have ha1 : (n : ℝ) + (lam - 1 / 2) + 1 = (n : ℝ) + lam + 1 / 2 := by ring
    have ha2 : (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = (n : ℝ) + 2 * lam := by ring
    rw [hcn_eq, show (lam - 1 / 2 : ℝ) + (lam - 1 / 2) + 1 = 2 * lam by ring,
      show 2 * (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = 2 * ((n : ℝ) + lam) by ring,
      ha1, ha2]
    change (g_n2lam * g_half / (g_2lam * g_nhalf)) ^ 2 *
        ((2 : ℝ) ^ (2 * lam) / (2 * ((n : ℝ) + lam)) *
          (g_nhalf * g_nhalf / (g_n2lam * (n ! : ℝ)))) =
      (g_half / g_2lam) ^ 2 * (2 : ℝ) ^ (2 * lam) * (g_n2lam / (2 * ((n : ℝ) + lam) * (n ! : ℝ)))
    field_simp [hΓ2lam, hΓnhalf, hΓn2lam, hkf, hnlam]
  rw [h_rew, hdup, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, gegenbauerNormConst_def]
  have hlin :
      ((2 : ℝ) ^ (1 - 2 * lam)) ^ 2 * Real.pi / g_lam ^ 2 * (2 : ℝ) ^ (2 * lam) *
        (g_n2lam / (2 * ((n : ℝ) + lam) * (n ! : ℝ))) =
      Real.pi * ((2 : ℝ) ^ (2 * lam) * ((2 : ℝ) ^ (1 - 2 * lam)) ^ 2 / 2) *
        g_n2lam / ((n ! : ℝ) * ((n : ℝ) + lam) * g_lam ^ 2) := by
    field_simp [hΓlam, hnlam, hkf]
  rw [hlin, h2pow, mul_div_cancel_left₀ _ two_ne_zero]

/-- Carrier alignment between `Polynomial.gegenbauerNormSq` (`PaperLib`) and the explicit Gamma
constant `gegenbauerNormConst` (eq. `(2.4)`, `ExpConv-arXiv-Sept2011.tex:253`) for `-1/2 < λ`, `λ ≠
0`. -/
theorem gegenbauerNormSq_eq_gegenbauerNormConst {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0)
    (n : ℕ) :
    Polynomial.gegenbauerNormSq lam n = gegenbauerNormConst lam n := by
  rw [Polynomial.gegenbauerNormSq_def]
  exact integral_gegenbauerPoly_sq_of_ne_zero hlam hne n

end FullRangeOrthogonality

section ChebyshevAndNormalizedMaxError

/-- Identity `(3.5)` (`ExpConv-arXiv-Sept2011.tex:444`) for natural degrees:
`T_n(z) = (w^n + w^{-n}) / 2` where `z = (w + w⁻¹) / 2` and `w ≠ 0`. -/
theorem eval_chebyshevT_joukowsky_nat (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (Complex.joukowsky w) = (w ^ n + (w ^ n)⁻¹) / 2 := by
  simpa only [zpow_natCast, zpow_neg] using Complex.eval_chebyshevT_joukowsky hw (n : ℤ)

/-- Normalized maximum asymptotic error `E_n(ρ; λ)` defined in `(3.26)`
(`ExpConv-arXiv-Sept2011.tex:736`):
`A(ρ, λ)⁻¹ * sSup {‖(1 - w^{-2})^{-λ} - C_n^λ(J(w)) / (g_n^λ w^n)‖ | ‖w‖ = ρ}`. -/
@[expose] noncomputable def gegenbauerNormalizedMaxError (ρ lam : ℝ) (n : ℕ) : ℝ :=
  (gegenbauerAsymptoticConst ρ lam)⁻¹ *
    sSup ((fun w : ℂ ↦
      ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
        (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
          ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖) '' sphere (0 : ℂ) ρ)

/-- Definitional expansion of `gegenbauerNormalizedMaxError`. -/
theorem gegenbauerNormalizedMaxError_def (ρ lam : ℝ) (n : ℕ) :
    gegenbauerNormalizedMaxError ρ lam n =
      (gegenbauerAsymptoticConst ρ lam)⁻¹ *
        sSup ((fun w : ℂ ↦
          ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
            (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
              ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖) '' sphere (0 : ℂ) ρ) :=
  rfl

/-- Asymptotic upper bound for `E_n(ρ; λ)` (`(3.26)`) from Theorem 3.2 when `λ ≠ 1`. -/
theorem gegenbauerNormalizedMaxError_le {ρ lam ε : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (hne1 : lam ≠ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ K > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      gegenbauerNormalizedMaxError ρ lam n ≤ (n : ℝ) ^ (ε - 1) + K / (n : ℝ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1mr_pos : 0 < 1 - ρ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hρ0.le]
  have h1mr_lt : 1 - ρ⁻¹ ^ 2 < 1 := by linarith [sq_pos_of_pos (inv_pos.mpr hρ0)]
  have hrpow_ne : (1 - ρ⁻¹ ^ 2) ^ (-lam) ≠ 1 := by
    intro heq
    have hlog := congrArg Real.log heq
    rw [Real.log_rpow h1mr_pos, Real.log_one, mul_eq_zero] at hlog
    rcases hlog with hneg | hlog0
    · exact hne (by linarith)
    · rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hn1 <;> linarith
  have hA_pos : 0 < gegenbauerAsymptoticConst ρ lam := by
    rw [gegenbauerAsymptoticConst_def]
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne1)))
      (abs_pos.mpr (sub_ne_zero.mpr hrpow_ne))
  obtain ⟨C, hC, N, hN⟩ := gegenbauer_joukowsky_asymptotic_of_eps hρ hlam hne hε0 hε1
  refine ⟨C / gegenbauerAsymptoticConst ρ lam, div_pos hC hA_pos, max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hs_ne :
      ((fun w : ℂ ↦
        ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
          (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
            ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖) '' sphere (0 : ℂ) ρ).Nonempty :=
    ⟨_, ⟨(ρ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [abs_of_pos hρ0]), rfl⟩⟩
  have hsup :
      sSup ((fun w : ℂ ↦
        ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
          (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
            ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖) '' sphere (0 : ℂ) ρ) ≤
        gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C / (n : ℝ) := by
    refine csSup_le hs_ne ?_
    rintro y ⟨w, hw, rfl⟩
    exact hN n hnN w (mem_sphere_zero_iff_norm.mp hw)
  rw [gegenbauerNormalizedMaxError_def]
  calc (gegenbauerAsymptoticConst ρ lam)⁻¹ * sSup _
      ≤ (gegenbauerAsymptoticConst ρ lam)⁻¹ *
          (gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsup (inv_pos.mpr hA_pos).le
    _ = (n : ℝ) ^ (ε - 1) + (C / gegenbauerAsymptoticConst ρ lam) / (n : ℝ) := by
        field_simp [hA_pos.ne']

end ChebyshevAndNormalizedMaxError

section CauchyBounds

private lemma ofReal_Ioo_subset_bernsteinEllipse' {ρ : ℝ} (hρ : 1 < ρ) {t : ℝ}
    (ht : t ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    (t : ℂ) ∈ bernsteinEllipse ρ := by
  have ha : bernsteinSemiMajor ρ = 1 + bernsteinDist ρ := by
    rw [bernsteinSemiMajor_def, bernsteinDist_def]; ring
  have ha_pos : 0 < bernsteinSemiMajor ρ := bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have hδ : 0 < bernsteinDist ρ := bernsteinDist_pos hρ
  have ht_abs : |t| < bernsteinSemiMajor ρ := by
    rw [abs_lt, ha]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [mem_bernsteinEllipse_iff hρ]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  have h1 : |t / bernsteinSemiMajor ρ| < 1 := by
    rwa [abs_div, abs_of_pos ha_pos, div_lt_one ha_pos]
  nlinarith [sq_abs (t / bernsteinSemiMajor ρ), abs_nonneg (t / bernsteinSemiMajor ρ)]

private lemma dist_joukowsky_Ioo_ge' {ρ θ t : ℝ} (hρ : 1 < ρ)
    (ht : t ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    bernsteinDist ρ / 2 ≤ ‖joukowsky (circleMap 0 ρ θ) - (t : ℂ)‖ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw : ‖circleMap 0 ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ0]
  set p : ℝ := max (-1) (min 1 t)
  have hp_Icc : p ∈ Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have htp : |t - p| ≤ bernsteinDist ρ / 2 := by
    dsimp [p]
    rcases le_or_gt t (-1) with h1 | h1
    · rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1, abs_of_nonpos (by linarith)]
      linarith [ht.1]
    · rcases le_or_gt t 1 with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1.le, sub_self, abs_zero]
        exact (half_pos (bernsteinDist_pos hρ)).le
      · rw [min_eq_left h2.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          abs_of_pos (sub_pos.mpr h2)]
        linarith [ht.2]
  have hdist := norm_joukowsky_sub_ge_bernsteinDist hρ hw hp_Icc
  have htri : ‖joukowsky (circleMap 0 ρ θ) - (p : ℂ)‖ - ‖(t : ℂ) - (p : ℂ)‖ ≤
      ‖joukowsky (circleMap 0 ρ θ) - (t : ℂ)‖ := by
    simpa [sub_sub_sub_cancel_right] using
      norm_sub_norm_le (joukowsky (circleMap 0 ρ θ) - (p : ℂ)) ((t : ℂ) - (p : ℂ))
  have htp_c : ‖(t : ℂ) - (p : ℂ)‖ = |t - p| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

private noncomputable def cauchyContourInt (ρ : ℝ) (u : ℂ → ℂ) (r : ℕ) (t : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    u (joukowsky (circleMap 0 ρ θ)) *
      (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ r *
      deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ

private lemma continuous_u_mul_deriv_joukowsky {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U) :
    Continuous (fun θ : ℝ ↦ u (joukowsky (circleMap 0 ρ θ)) *
      deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have huJ : Continuous (fun θ : ℝ ↦ u (joukowsky (circleMap 0 ρ θ))) :=
    hu.continuousOn.comp_continuous (continuous_joukowsky_circleMap ρ) fun θ ↦ hρU
      ((frontier_bernsteinEllipse hρ ▸ frontier_subset_closure)
        (joukowsky_mem_bernsteinEllipseBoundary (by rw [norm_circleMap_zero, abs_of_pos hρ0])))
  exact huJ.mul (continuous_deriv_joukowsky_circleMap ρ)

private lemma hasDerivAt_cauchyContourInt {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (r : ℕ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)) :
    HasDerivAt (cauchyContourInt ρ u r) ((r : ℂ) * cauchyContourInt ρ u (r + 1) t₀) t₀ := by
  set s : Set ℝ := Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)
  let psi : ℝ → ℂ := fun θ ↦
    u (joukowsky (circleMap 0 ρ θ)) * deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ
  have hpsi_cont : Continuous psi := continuous_u_mul_deriv_joukowsky hρ hρU hu
  have hJ_cont : Continuous (fun θ : ℝ ↦ joukowsky (circleMap 0 ρ θ)) :=
    continuous_joukowsky_circleMap ρ
  let F : ℝ → ℝ → ℂ := fun t θ ↦ psi θ * (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ r
  let F' : ℝ → ℝ → ℂ := fun t θ ↦
    (r : ℂ) * (psi θ * (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ (r + 1))
  have hs_nhds : s ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hJ_ne : ∀ t ∈ s, ∀ θ : ℝ, joukowsky (circleMap 0 ρ θ) - (t : ℂ) ≠ 0 := fun t ht θ ↦
    norm_pos_iff.mp ((half_pos (bernsteinDist_pos hρ)).trans_le (dist_joukowsky_Ioo_ge' hρ ht))
  have hF_cont : ∀ t ∈ s, Continuous (F t) := fun t ht ↦
    hpsi_cont.mul (((hJ_cont.sub continuous_const).inv₀ (hJ_ne t ht)).pow r)
  have hF'_cont : Continuous (F' t₀) :=
    continuous_const.mul
      (hpsi_cont.mul (((hJ_cont.sub continuous_const).inv₀ (hJ_ne t₀ ht₀)).pow (r + 1)))
  obtain ⟨Bpsi, hBpsi⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hpsi_cont.continuousOn : ContinuousOn psi (Icc 0 (2 * Real.pi)))
  have hBpsi_nn : 0 ≤ Bpsi := (norm_nonneg (psi 0)).trans (hBpsi 0 ⟨le_rfl, by positivity⟩)
  set d₀ : ℝ := (bernsteinDist ρ / 2)⁻¹
  let B : ℝ := (r : ℝ) * (Bpsi * d₀ ^ (r + 1))
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) → ∀ t ∈ s, ‖F' t θ‖ ≤ B := by
    refine Eventually.of_forall fun θ hθ t ht ↦ ?_
    rw [uIoc_of_le (by positivity)] at hθ
    have hpsi_le : ‖psi θ‖ ≤ Bpsi := hBpsi θ (Ioc_subset_Icc_self hθ)
    have hinv_le : ‖(joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹‖ ≤ d₀ := by
      rw [norm_inv]
      exact inv_anti₀ (half_pos (bernsteinDist_pos hρ)) (dist_joukowsky_Ioo_ge' hρ ht)
    have hpow : ‖(joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ (r + 1)‖ ≤ d₀ ^ (r + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hinv_le (r + 1)
    dsimp [F']
    rw [norm_mul, _root_.norm_natCast, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hpsi_le hpow (norm_nonneg _) hBpsi_nn) (Nat.cast_nonneg r)
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) → ∀ t ∈ s,
      HasDerivAt (fun x : ℝ ↦ F x θ) (F' t θ) t := by
    refine Eventually.of_forall fun θ _ t ht ↦ ?_
    have hdg_base : HasDerivAt (fun x : ℝ ↦ joukowsky (circleMap 0 ρ θ) - (x : ℂ)) (-1) t := by
      simpa using (hasDerivAt_const t (joukowsky (circleMap 0 ρ θ))).fun_sub
        ((hasDerivAt_id t).ofReal_comp)
    have hdg : HasDerivAt (fun x : ℝ ↦ (joukowsky (circleMap 0 ρ θ) - (x : ℂ))⁻¹)
        ((joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ 2) t := by
      have hi := hdg_base.inv (hJ_ne t ht θ)
      convert hi using 1; rw [inv_pow]; ring
    have hd_pow : HasDerivAt (fun x : ℝ ↦ (joukowsky (circleMap 0 ρ θ) - (x : ℂ))⁻¹ ^ r)
        ((r : ℂ) * (joukowsky (circleMap 0 ρ θ) - (t : ℂ))⁻¹ ^ (r + 1)) t := by
      have hp := hdg.pow r
      convert hp using 1
      rcases r with _ | r'
      · simp
      · simp [pow_succ]; ring
    exact (hd_pow.const_mul (psi θ)).congr_deriv (by dsimp [F']; ring)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (eventually_of_mem hs_nhds fun t ht ↦ (hF_cont t ht).aestronglyMeasurable)
    ((hF_cont t₀ ht₀).intervalIntegrable 0 (2 * Real.pi))
    hF'_cont.aestronglyMeasurable h_bound intervalIntegrable_const h_diff).2
  have hconst := hmain.const_mul (2 * Real.pi * I)⁻¹
  have hfn_eq : (fun y : ℝ ↦ (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F y θ) =
      cauchyContourInt ρ u r := by
    ext y; dsimp [cauchyContourInt, F, psi]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
  rw [hfn_eq] at hconst
  refine hconst.congr_deriv ?_
  dsimp [cauchyContourInt, F']
  rw [intervalIntegral.integral_const_mul]
  have heq_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      psi θ * (joukowsky (circleMap 0 ρ θ) - (t₀ : ℂ))⁻¹ ^ (r + 1) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (joukowsky (circleMap 0 ρ θ)) *
          (joukowsky (circleMap 0 ρ θ) - (t₀ : ℂ))⁻¹ ^ (r + 1) *
          deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; dsimp [psi]; ring
  rw [heq_int]; ring

/-- **Cauchy integral formula for derivatives on the Bernstein ellipse**:
for `u` holomorphic on an open neighborhood of `closure (bernsteinEllipse ρ)` and `x₀ ∈ [-1, 1]`,
`u^{(m)}(x₀) = (m! / (2πi)) ∫_0^{2π} u(J(ρe^{iθ})) / (J(ρe^{iθ}) - x₀)^{m+1} d(J(ρe^{iθ}))`. -/
theorem cauchy_iteratedDeriv_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (m : ℕ) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    iteratedDeriv m (fun t : ℝ ↦ u (t : ℂ)) x₀ =
      ((m ! : ℂ) / (2 * Real.pi * I)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)) ^ (m + 1)) *
          deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨R, hρR, hRU⟩ := exists_gt_bernsteinEllipse_subset hρ hU hρU
  let s : Set ℝ := Ioo (-1 - bernsteinDist ρ / 2) (1 + bernsteinDist ρ / 2)
  have hx₀_s : x₀ ∈ s :=
    ⟨by linarith [hx₀.1, bernsteinDist_pos hρ], by linarith [hx₀.2, bernsteinDist_pos hρ]⟩
  have hstep : ∀ (k r : ℕ) {t : ℝ}, t ∈ s → 1 ≤ r →
      iteratedDeriv k (cauchyContourInt ρ u r) t =
        (∏ j ∈ Finset.range k, ((r : ℂ) + (j : ℂ))) * cauchyContourInt ρ u (r + k) t := by
    intro k
    induction k with
    | zero => intro r t _ _; simp
    | succ k ih =>
      intro r t ht hr
      have h_ev : deriv (cauchyContourInt ρ u r) =ᶠ[𝓝 t]
          fun y ↦ (r : ℂ) * cauchyContourInt ρ u (r + 1) y := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
        exact (hasDerivAt_cauchyContourInt hρ hρU hu r hy).deriv
      rw [iteratedDeriv_succ', h_ev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
        ih (r + 1) ht (by omega), Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, show r + 1 + k = r + (k + 1) by omega]
      have hprod : ∏ i ∈ Finset.range k, (((r + 1 : ℕ) : ℂ) + (i : ℂ)) =
          ∏ i ∈ Finset.range k, ((r : ℂ) + ((i + 1 : ℕ) : ℂ)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_; push_cast; ring
      rw [← hprod]; ring
  have h_eq : (fun t : ℝ ↦ u (t : ℂ)) =ᶠ[𝓝 x₀] cauchyContourInt ρ u 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_s] with t ht
    have hc := two_pi_I_inv_smul_circleIntegral_joukowsky_eq hρ hρR (hu.mono hRU)
      (ofReal_Ioo_subset_bernsteinEllipse' hρ ht)
    rw [← hc, smul_eq_mul, circleIntegral]
    dsimp [cauchyContourInt]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_joukowsky_circleMap_eq hρ0 θ, pow_one]; ring
  rw [h_eq.iteratedDeriv_eq m, hstep m 1 hx₀_s le_rfl]
  simp only [Nat.cast_one]
  have hprod_m : ∏ j ∈ Finset.range m, ((1 : ℂ) + (j : ℂ)) = (m ! : ℂ) := by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [hprod_m, add_comm 1 m]
  dsimp [cauchyContourInt]
  have hint_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (joukowsky (circleMap 0 ρ θ)) *
          (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ))⁻¹ ^ (m + 1) *
          deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)) ^ (m + 1)) *
          deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [inv_pow, div_eq_mul_inv]
  rw [hint_eq]; ring

/-- Cauchy analyticity derivative growth estimate `(2.14)` (`ExpConv-arXiv-Sept2011.tex:332`):
for `u` holomorphic on an open neighborhood of `closure (bernsteinEllipse ρ)` with
`‖u z‖ ≤ M_ρ` on `∂E_ρ`, every `m : ℕ` and `x₀ ∈ [-1, 1]` satisfy
`‖u^{(m)}(x₀)‖ / m! ≤ M_ρ * L(E_ρ) / (2π δ_ρ^{m+1}) ≤ M_ρ * √(ρ^2 + ρ^{-2}) / (2 δ_ρ^{m+1})`. -/
theorem norm_iteratedDeriv_div_factorial_le_of_ellipse {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hU : IsOpen U) (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u U) {M_ρ : ℝ} (hM_ρ : 0 ≤ M_ρ)
    (hu_ub : ∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) (m : ℕ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv m (fun t : ℝ ↦ u (t : ℂ)) x₀‖ / (m ! : ℝ) ≤
      M_ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) /
        (2 * Real.pi * (bernsteinDist ρ) ^ (m + 1)) ∧
    M_ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) /
        (2 * Real.pi * (bernsteinDist ρ) ^ (m + 1)) ≤
      M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (2 * (bernsteinDist ρ) ^ (m + 1)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hδ : 0 < bernsteinDist ρ := bernsteinDist_pos hρ
  have hdJ_cont : Continuous (fun θ : ℝ ↦
      ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) :=
    (continuous_deriv_joukowsky_circleMap ρ).norm
  have hper := bernsteinPerimeter_le hρ
  rw [bernsteinPerimeterBound_def] at hper
  refine ⟨?_, ?_⟩
  · rw [cauchy_iteratedDeriv_bernsteinEllipse hρ hU hρU hu m hx₀, norm_mul, norm_div,
      _root_.norm_natCast, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    have hmf_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    have hbd : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        ‖(u (joukowsky (circleMap 0 ρ θ)) / (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)) ^ (m + 1)) *
            deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖ ≤
          (M_ρ / (bernsteinDist ρ) ^ (m + 1)) *
            ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖ := by
      intro θ _
      have hnw : ‖circleMap 0 ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ0]
      have hzB : joukowsky (circleMap 0 ρ θ) ∈ bernsteinEllipseBoundary ρ :=
        joukowsky_mem_bernsteinEllipseBoundary hnw
      have hsub : (bernsteinDist ρ) ^ (m + 1) ≤
          ‖(joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)) ^ (m + 1)‖ := by
        rw [norm_pow]
        exact pow_le_pow_left₀ hδ.le (norm_joukowsky_sub_ge_bernsteinDist hρ hnw hx₀) (m + 1)
      rw [norm_mul, norm_div]
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ hM_ρ (hu_ub _ hzB) (pow_pos hδ (m + 1)) hsub) (norm_nonneg _)
    have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Filter.Eventually.of_forall hbd)
      ((continuous_const.mul hdJ_cont).intervalIntegrable 0 (2 * Real.pi))
    rw [intervalIntegral.integral_const_mul] at hint
    calc (m ! : ℝ) / (2 * Real.pi) *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            (u (joukowsky (circleMap 0 ρ θ)) /
              (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)) ^ (m + 1)) *
              deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖ / (m ! : ℝ)
        = (2 * Real.pi)⁻¹ *
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              (u (joukowsky (circleMap 0 ρ θ)) /
                (joukowsky (circleMap 0 ρ θ) - (x₀ : ℂ)) ^ (m + 1)) *
                deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖ := by
          field_simp [hmf_pos.ne', Real.pi_pos.ne']
      _ ≤ (2 * Real.pi)⁻¹ * ((M_ρ / (bernsteinDist ρ) ^ (m + 1)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = M_ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) /
            (2 * Real.pi * (bernsteinDist ρ) ^ (m + 1)) := by
          field_simp [Real.pi_pos.ne', (pow_pos hδ (m + 1)).ne']
  · have hmul := mul_le_mul_of_nonneg_left hper hM_ρ
    calc M_ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖deriv (fun s : ℝ ↦ joukowsky (circleMap 0 ρ s)) θ‖) /
            (2 * Real.pi * (bernsteinDist ρ) ^ (m + 1))
        ≤ M_ρ * (Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2)) /
            (2 * Real.pi * (bernsteinDist ρ) ^ (m + 1)) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (2 * (bernsteinDist ρ) ^ (m + 1)) := by
          field_simp [Real.pi_pos.ne', (pow_pos hδ (m + 1)).ne']

end CauchyBounds

end Papers.arxiv_1109_5509
