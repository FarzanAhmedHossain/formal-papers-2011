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

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Gegenbauer
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Core Definitions for Gegenbauer Interpolation and Spectral Differentiation

Defines the core mathematical objects of Xie, Wang, and Zhao (`arXiv:1109.5509`):
Gegenbauer binomial coefficients `g_k^λ`, ratio differences `d_{n,k}^λ`, Bernstein ellipse
remainder `R_n(ρ, λ)`, asymptotic constant `A(ρ, λ)`, `L²` normalization constants `h_n^λ`,
Bernstein ellipse perimeter and distance constants, Gegenbauer–Gauss and Gegenbauer–Gauss–Lobatto
nodes, Lagrange interpolants, interpolatory quadrature rules, and Gegenbauer Fourier partial sums.

## Main declarations

* `Papers.arxiv_1109_5509.gegenbauerCoeff`, `Papers.arxiv_1109_5509.gegenbauerCoeffC`,
  `Papers.arxiv_1109_5509.gegenbauerRatioDiff`,
  `Papers.arxiv_1109_5509.gegenbauerEllipseRemainder`,
  `Papers.arxiv_1109_5509.gegenbauerAsymptoticConst`.
* `Papers.arxiv_1109_5509.gegenbauerNormConst`,
  `Papers.arxiv_1109_5509.bernsteinPerimeterBound`,
  `Papers.arxiv_1109_5509.bernsteinDist`.
* `Papers.arxiv_1109_5509.gegenbauerGaussNodes`,
  `Papers.arxiv_1109_5509.gegenbauerGaussInterp`,
  `Papers.arxiv_1109_5509.gegenbauerLobattoNodal`,
  `Papers.arxiv_1109_5509.gegenbauerGaussLobattoNodes`,
  `Papers.arxiv_1109_5509.gegenbauerGaussLobattoInterp`,
  `Papers.arxiv_1109_5509.gegenbauerGaussQuad`,
  `Papers.arxiv_1109_5509.gegenbauerGaussLobattoQuad`.
* `Papers.arxiv_1109_5509.gegenbauerFourierCoeff`,
  `Papers.arxiv_1109_5509.gegenbauerPartialSum`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Eq. `(2.4)` (`ExpConv-arXiv-Sept2011.tex:253`): `gegenbauerNormConst`.
  - Eqs. `(2.17)–(2.18)` (`ExpConv-arXiv-Sept2011.tex:364–368`):
    `bernsteinPerimeterBound`, `bernsteinDist`.
  - Eq. `(3.2)` (`ExpConv-arXiv-Sept2011.tex:414`): `gegenbauerCoeff`, `gegenbauerCoeffC`.
  - Eqs. `(3.7)–(3.8)` and `(3.22)` (`ExpConv-arXiv-Sept2011.tex:467–476,650`):
    `gegenbauerRatioDiff`, `gegenbauerEllipseRemainder`, `gegenbauerAsymptoticConst`.
  - Section 2.3 and Section 4.3 (`eqs. (2.19), (4.24)`, `ExpConv-arXiv-Sept2011.tex:385,1159`):
    `gegenbauerGaussNodes`, `gegenbauerGaussInterp`, `gegenbauerLobattoNodal`,
    `gegenbauerGaussLobattoNodes`, `gegenbauerGaussLobattoInterp`,
    `gegenbauerGaussQuad`, `gegenbauerGaussLobattoQuad`.
  - Proposition A.1 (`ExpConv-arXiv-Sept2011.tex:1288`): `gegenbauerFourierCoeff`,
    `gegenbauerPartialSum`.

-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_1109_5509

section CoefficientsAndRemainder

/-- Real Gegenbauer binomial coefficient `g_k^λ = Ring.choose (k + λ - 1) k` (`g_0^λ = 1`). -/
@[expose] noncomputable def gegenbauerCoeff (lam : ℝ) (k : ℕ) : ℝ :=
  Ring.choose ((k : ℝ) + lam - 1) k

/-- Definitional expansion of `gegenbauerCoeff`. -/
theorem gegenbauerCoeff_def (lam : ℝ) (k : ℕ) :
    gegenbauerCoeff lam k = Ring.choose ((k : ℝ) + lam - 1) k :=
  rfl

@[simp, grind =]
theorem gegenbauerCoeff_zero (lam : ℝ) : gegenbauerCoeff lam 0 = 1 := by
  simp [gegenbauerCoeff_def]

@[simp, grind =]
theorem gegenbauerCoeff_one (lam : ℝ) : gegenbauerCoeff lam 1 = lam := by
  simp [gegenbauerCoeff_def]

/-- Recurrence `(k + 1) * g_{k+1}^λ = (k + λ) * g_k^λ`. -/
theorem gegenbauerCoeff_succ (lam : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * gegenbauerCoeff lam (k + 1) = ((k : ℝ) + lam) * gegenbauerCoeff lam k := by
  have h := Ring.choose_smul_choose (((k + 1 : ℕ) : ℝ) + lam - 1) (show 1 ≤ k + 1 by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one] at h
  have hring : (k : ℝ) + 1 + lam - 1 = (k : ℝ) + lam := by ring
  rw [show (k : ℝ) + 1 + lam - 1 = (k : ℝ) + lam from hring] at h
  rw [gegenbauerCoeff_def, gegenbauerCoeff_def]
  push_cast
  rw [show (k : ℝ) + 1 + lam - 1 = (k : ℝ) + lam from hring]
  exact h

/-- Gamma representation `g_k^λ = Γ(k + λ) / (k! * Γ(λ))` for `-1/2 < λ` and `λ ≠ 0`. -/
theorem gegenbauerCoeff_eq_gamma {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (k : ℕ) :
    gegenbauerCoeff lam k = Real.Gamma ((k : ℝ) + lam) / ((k ! : ℝ) * Real.Gamma lam) := by
  have h1 : (k ! : ℝ) * gegenbauerCoeff lam k = (ascPochhammer ℝ k).eval lam := by
    have h : (k ! : ℝ) * Ring.multichoose lam k = (ascPochhammer ℕ k).smeval lam := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer lam k
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
  have hne_nat : ∀ j : ℕ, lam ≠ -(j : ℝ) := by
    intro j hj
    rcases j with _ | j
    · simp only [Nat.cast_zero, neg_zero] at hj
      exact hne hj
    · push_cast at hj; linarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 := Real.Gamma_add_nat_div_Gamma_eq lam hne_nat (n := k)
  rw [add_comm lam (k : ℝ), ← h1] at h2
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hΓlam : Real.Gamma lam ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h1 := Real.Gamma_add_one hne
      have hpos1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
      intro h0; rw [h0, mul_zero] at h1; linarith
    · exact (Real.Gamma_pos_of_pos hpos).ne'
  field_simp [hkf, hΓlam] at h2 ⊢; linarith

/-- Strict positivity of `g_k^λ` for `0 < λ`. -/
theorem gegenbauerCoeff_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < gegenbauerCoeff lam k := by
  rw [gegenbauerCoeff_eq_gamma (by linarith) hlam.ne' k]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    (mul_pos (Nat.cast_pos.mpr k.factorial_pos) (Real.Gamma_pos_of_pos hlam))

/-- Strict negativity of `g_k^λ` for `-1/2 < λ < 0` and `1 ≤ k`. -/
theorem gegenbauerCoeff_neg {lam : ℝ} (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0)
    {k : ℕ} (hk : 1 ≤ k) :
    gegenbauerCoeff lam k < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  induction m with
  | zero => simpa using hlam2
  | succ m ih =>
    have hrec := gegenbauerCoeff_succ lam (m + 1)
    have h1 : 0 < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have h2 : 0 < ((m + 1 : ℕ) : ℝ) + lam := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hneg : gegenbauerCoeff lam (m + 2) * (((m + 1 : ℕ) : ℝ) + 1) < 0 := by
      rw [mul_comm, hrec]
      exact mul_neg_of_pos_of_neg h2 (ih (by omega))
    exact neg_of_mul_neg_left hneg h1.le

/-- Nonvanishing of `g_k^λ` for `-1/2 < λ` and `λ ≠ 0`. -/
theorem gegenbauerCoeff_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (k : ℕ) :
    gegenbauerCoeff lam k ≠ 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (gegenbauerCoeff_neg hlam hlt (Nat.one_le_iff_ne_zero.mpr hk0)).ne
    · exact (gegenbauerCoeff_pos hgt k).ne'

/-- At `λ = 1`, `g_k^1 = 1` for all `k`. -/
@[simp, grind =]
theorem gegenbauerCoeff_one_param (k : ℕ) : gegenbauerCoeff 1 k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := gegenbauerCoeff_succ 1 k
    rw [ih, mul_one] at h
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    exact mul_left_cancel₀ hk1 (by linear_combination h)

/-- Complex Gegenbauer binomial coefficient `g_k^λ = Ring.choose (k + λ - 1) k` for `λ : ℂ`. -/
@[expose] noncomputable def gegenbauerCoeffC (lam : ℂ) (k : ℕ) : ℂ :=
  Ring.choose ((k : ℂ) + lam - 1) k

/-- Definitional expansion of `gegenbauerCoeffC`. -/
theorem gegenbauerCoeffC_def (lam : ℂ) (k : ℕ) :
    gegenbauerCoeffC lam k = Ring.choose ((k : ℂ) + lam - 1) k :=
  rfl

@[simp, grind =]
theorem gegenbauerCoeffC_zero (lam : ℂ) : gegenbauerCoeffC lam 0 = 1 := by
  simp [gegenbauerCoeffC_def]

@[simp, grind =]
theorem gegenbauerCoeffC_one (lam : ℂ) : gegenbauerCoeffC lam 1 = lam := by
  simp [gegenbauerCoeffC_def]

/-- Complex recurrence `(k + 1) * g_{k+1}^λ = (k + λ) * g_k^λ`. -/
theorem gegenbauerCoeffC_succ (lam : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * gegenbauerCoeffC lam (k + 1) =
      ((k : ℂ) + lam) * gegenbauerCoeffC lam k := by
  have h := Ring.choose_smul_choose (((k + 1 : ℕ) : ℂ) + lam - 1) (show 1 ≤ k + 1 by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one] at h
  have hring : (k : ℂ) + 1 + lam - 1 = (k : ℂ) + lam := by ring
  rw [show (k : ℂ) + 1 + lam - 1 = (k : ℂ) + lam from hring] at h
  rw [gegenbauerCoeffC_def, gegenbauerCoeffC_def]
  push_cast
  rw [show (k : ℂ) + 1 + lam - 1 = (k : ℂ) + lam from hring]
  exact h

/-- Real-to-complex cast compatibility for `gegenbauerCoeff`. -/
@[simp, grind =]
theorem gegenbauerCoeffC_ofReal (lam : ℝ) (k : ℕ) :
    gegenbauerCoeffC (lam : ℂ) k = (gegenbauerCoeff lam k : ℂ) := by
  simp only [gegenbauerCoeffC_def, gegenbauerCoeff_def, ← Complex.ofReal_natCast,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub]
  exact (Ring.map_choose (algebraMap ℝ ℂ) ((k : ℝ) + lam - 1) k).symm

/-- Ratio difference `d_{n,k}^λ = 1 - g_{n-k}^λ / g_n^λ`. -/
@[expose] noncomputable def gegenbauerRatioDiff (lam : ℝ) (n k : ℕ) : ℝ :=
  1 - gegenbauerCoeff lam (n - k) / gegenbauerCoeff lam n

/-- Definitional expansion of `gegenbauerRatioDiff`. -/
theorem gegenbauerRatioDiff_def (lam : ℝ) (n k : ℕ) :
    gegenbauerRatioDiff lam n k = 1 - gegenbauerCoeff lam (n - k) / gegenbauerCoeff lam n :=
  rfl

@[simp, grind =]
theorem gegenbauerRatioDiff_zero {lam : ℝ} {n : ℕ} (hn : gegenbauerCoeff lam n ≠ 0) :
    gegenbauerRatioDiff lam n 0 = 0 := by
  simp [gegenbauerRatioDiff_def, div_self hn]

@[simp, grind =]
theorem gegenbauerRatioDiff_self (lam : ℝ) (n : ℕ) :
    gegenbauerRatioDiff lam n n = 1 - (gegenbauerCoeff lam n)⁻¹ := by
  simp only [gegenbauerRatioDiff_def, Nat.sub_self, gegenbauerCoeff_zero, one_div]

/-- Remainder series `R_n(ρ, λ) = ∑_{k=1}^n |d_{n,k}^λ| |g_k^λ| ρ^{-2k} +
∑_{k=n+1}^∞ |g_k^λ| ρ^{-2k}` bounding the asymptotic error on the Bernstein ellipse. -/
@[expose] noncomputable def gegenbauerEllipseRemainder (ρ lam : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n,
    |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) +
  ∑' k : ℕ, |gegenbauerCoeff lam (k + n + 1)| * ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))

/-- Definitional expansion of `gegenbauerEllipseRemainder`. -/
theorem gegenbauerEllipseRemainder_def (ρ lam : ℝ) (n : ℕ) :
    gegenbauerEllipseRemainder ρ lam n =
      (∑ k ∈ Finset.Icc 1 n,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) +
      ∑' k : ℕ, |gegenbauerCoeff lam (k + n + 1)| * ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ))) :=
  rfl

/-- Leading asymptotic constant `A(ρ, λ) = |1 - λ| * |(1 - ρ^{-2})^{-λ} - 1|`. -/
@[expose] noncomputable def gegenbauerAsymptoticConst (ρ lam : ℝ) : ℝ :=
  |1 - lam| * |(1 - ρ⁻¹ ^ 2) ^ (-lam) - 1|

/-- Definitional expansion of `gegenbauerAsymptoticConst`. -/
theorem gegenbauerAsymptoticConst_def (ρ lam : ℝ) :
    gegenbauerAsymptoticConst ρ lam = |1 - lam| * |(1 - ρ⁻¹ ^ 2) ^ (-lam) - 1| :=
  rfl

end CoefficientsAndRemainder

section GeometryAndNorms

/-- Squared weighted `L²` norm `h_n^λ` of `C_n^λ` on `[-1, 1]` against `(1 - x^2)^{λ - 1/2}`. -/
@[expose] noncomputable def gegenbauerNormConst (lam : ℝ) (n : ℕ) : ℝ :=
  Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) /
    ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2)

/-- Definitional expansion of `gegenbauerNormConst`. -/
theorem gegenbauerNormConst_def (lam : ℝ) (n : ℕ) :
    gegenbauerNormConst lam n =
      Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) /
        ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2) :=
  rfl

/-- Positivity of `h_n^λ` for `0 < λ`. -/
theorem gegenbauerNormConst_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < gegenbauerNormConst lam n := by
  rw [gegenbauerNormConst_def]
  have hnum : 0 < Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) :=
    mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hden : 0 < (n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2 :=
    mul_pos (mul_pos (Nat.cast_pos.mpr n.factorial_pos)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])) (sq_pos_of_pos (Real.Gamma_pos_of_pos hlam))
  exact div_pos hnum hden

/-- Perimeter upper bound `π * √(ρ^2 + ρ^{-2})` for the Bernstein ellipse `E_ρ`. -/
@[expose] noncomputable def bernsteinPerimeterBound (ρ : ℝ) : ℝ :=
  Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2)

/-- Definitional expansion of `bernsteinPerimeterBound`. -/
theorem bernsteinPerimeterBound_def (ρ : ℝ) :
    bernsteinPerimeterBound ρ = Real.pi * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) :=
  rfl

/-- Distance `δ_ρ = (ρ + ρ^{-1})/2 - 1` from the Bernstein ellipse `E_ρ` to `[-1, 1]`. -/
@[expose] noncomputable def bernsteinDist (ρ : ℝ) : ℝ :=
  (ρ + ρ⁻¹) / 2 - 1

/-- Definitional expansion of `bernsteinDist`. -/
theorem bernsteinDist_def (ρ : ℝ) : bernsteinDist ρ = (ρ + ρ⁻¹) / 2 - 1 :=
  rfl

/-- Algebraic factorization `δ_ρ = (ρ - 1)^2 / (2 * ρ)` for `ρ ≠ 0`. -/
theorem bernsteinDist_eq_div {ρ : ℝ} (hρ : ρ ≠ 0) :
    bernsteinDist ρ = (ρ - 1) ^ 2 / (2 * ρ) := by
  rw [bernsteinDist_def]
  field_simp [hρ]
  ring

/-- Positivity of `δ_ρ` for `1 < ρ`. -/
theorem bernsteinDist_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < bernsteinDist ρ := by
  rw [bernsteinDist_eq_div (zero_lt_one.trans hρ).ne']
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hρ)) (by positivity)

end GeometryAndNorms

section NodesAndInterpolation

/-- Bridge between `gegenbauerPoly ℝ lam n` and `ultrasphericalPoly ℝ lam n` for all `-1/2 < λ`. -/
theorem gegenbauerPoly_eq_C_mul_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    gegenbauerPoly ℝ lam n =
      C (Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n) *
        ultrasphericalPoly ℝ lam n := by
  have hreg : ∀ k < n, (k : ℝ) + (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 ≠ 0 := by
    intro k hkn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hode : (1 - X ^ 2) * (gegenbauerPoly ℝ lam n).derivative.derivative +
      (C ((lam - 1 / 2) - (lam - 1 / 2)) - C ((lam - 1 / 2) + (lam - 1 / 2) + 2) * X) *
        (gegenbauerPoly ℝ lam n).derivative +
      C ((n : ℝ) * ((n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1)) *
        gegenbauerPoly ℝ lam n = 0 := by
    have hg := gegenbauerPoly_ode ℝ lam n
    rw [sub_self, map_zero, zero_sub,
      show (lam - 1 / 2 : ℝ) + (lam - 1 / 2) + 2 = 2 * lam + 1 by ring,
      show (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = (n : ℝ) + 2 * lam by ring]
    linear_combination hg
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := ℝ) (lam - 1 / 2) (lam - 1 / 2) n hreg
    (natDegree_gegenbauerPoly_le ℝ lam n) hode
  have hev := congrArg (eval (1 : ℝ)) huniq
  simp only [eval_mul, eval_C, eval_one_gegenbauerPoly, eval_one_jacobiPoly] at hev
  rw [show lam - 1 / 2 + (n : ℝ) = (n : ℝ) + lam - 1 / 2 by ring] at hev
  have hcho_pos : 0 < Ring.choose ((n : ℝ) + lam - 1 / 2) n := by
    rw [show (n : ℝ) + lam - 1 / 2 = (n : ℝ) + (lam + 1 / 2) - 1 by ring]
    exact gegenbauerCoeff_pos (show 0 < lam + 1 / 2 by linarith) n
  have huniq' : gegenbauerPoly ℝ lam n =
      C (Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n) *
        jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n := by
    rwa [show (gegenbauerPoly ℝ lam n).coeff n /
          (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).coeff n =
        Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n from
      (eq_div_iff hcho_pos.ne').mpr hev.symm] at huniq
  simpa only [ultrasphericalPoly_def, one_div] using huniq'

/-- The `n + 1` Gegenbauer–Gauss nodes, defined as the strictly increasing zeros of
`C_{n+1}^λ(x)` on `(-1, 1)`. -/
@[expose] noncomputable def gegenbauerGaussNodes (lam : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  gegenbauerZero lam (n + 1) j

/-- Definitional expansion of `gegenbauerGaussNodes`. -/
theorem gegenbauerGaussNodes_def (lam : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    gegenbauerGaussNodes lam n j = gegenbauerZero lam (n + 1) j :=
  rfl

/-- Strict monotonicity of the Gegenbauer–Gauss nodes for `-1/2 < λ`. -/
theorem strictMono_gegenbauerGaussNodes {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    StrictMono (gegenbauerGaussNodes lam n) :=
  strictMono_gegenbauerZero hlam (n + 1)

/-- Injectivity of the Gegenbauer–Gauss nodes for `-1/2 < λ`. -/
theorem injective_gegenbauerGaussNodes {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    Function.Injective (gegenbauerGaussNodes lam n) :=
  (strictMono_gegenbauerGaussNodes hlam n).injective

/-- Every Gegenbauer–Gauss node lies in `(-1, 1)` for `-1/2 < λ`. -/
theorem gegenbauerGaussNodes_mem_Ioo {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (j : Fin (n + 1)) :
    gegenbauerGaussNodes lam n j ∈ Set.Ioo (-1 : ℝ) 1 :=
  gegenbauerZero_mem_Ioo hlam (n + 1) j

/-- Every Gegenbauer–Gauss node lies in `[-1, 1]` for `-1/2 < λ`. -/
theorem gegenbauerGaussNodes_mem_Icc {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (j : Fin (n + 1)) :
    gegenbauerGaussNodes lam n j ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gegenbauerGaussNodes_mem_Ioo hlam n j)

/-- Every Gegenbauer–Gauss node is a root of `C_{n+1}^λ(x)` for `-1/2 < λ`. -/
theorem eval_gegenbauerPoly_gegenbauerGaussNodes {lam : ℝ} (hlam : -1 / 2 < lam)
    (n : ℕ) (j : Fin (n + 1)) :
    (gegenbauerPoly ℝ lam (n + 1)).eval (gegenbauerGaussNodes lam n j) = 0 := by
  rw [gegenbauerPoly_eq_C_mul_ultrasphericalPoly hlam (n + 1), eval_mul,
    gegenbauerGaussNodes_def, eval_gegenbauerZero hlam (n + 1) j, mul_zero]

/-- Lagrange polynomial interpolant `I_n u` of degree `≤ n` at the `n + 1` Gegenbauer–Gauss
nodes. -/
@[expose] noncomputable def gegenbauerGaussInterp (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (gegenbauerGaussNodes lam n) (u ∘ gegenbauerGaussNodes lam n)

/-- Definitional expansion of `gegenbauerGaussInterp`. -/
theorem gegenbauerGaussInterp_def (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) :
    gegenbauerGaussInterp lam n u =
      Lagrange.interpolate Finset.univ (gegenbauerGaussNodes lam n)
        (u ∘ gegenbauerGaussNodes lam n) :=
  rfl

/-- Nodal interpolation property `(I_n u)(x_j) = u(x_j)` at the Gegenbauer–Gauss nodes. -/
@[simp]
theorem eval_gegenbauerGaussInterp_node {lam : ℝ} (hlam : -1 / 2 < lam)
    (n : ℕ) (u : ℝ → ℝ) (j : Fin (n + 1)) :
    (gegenbauerGaussInterp lam n u).eval (gegenbauerGaussNodes lam n j) =
      u (gegenbauerGaussNodes lam n j) :=
  Lagrange.eval_interpolate_at_node (u ∘ gegenbauerGaussNodes lam n)
    (injective_gegenbauerGaussNodes hlam n).injOn (Finset.mem_univ j)

/-- Degree bound `degree (I_n u) ≤ n` for the Gegenbauer–Gauss interpolant. -/
theorem degree_gegenbauerGaussInterp_le {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (u : ℝ → ℝ) :
    (gegenbauerGaussInterp lam n u).degree ≤ (n : WithBot ℕ) := by
  have h := Lagrange.degree_interpolate_lt (s := Finset.univ) (u ∘ gegenbauerGaussNodes lam n)
    (injective_gegenbauerGaussNodes hlam n).injOn
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases hd : (gegenbauerGaussInterp lam n u).degree with _ | d
  · exact bot_le
  · rw [← gegenbauerGaussInterp_def, hd] at h
    exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h))

/-- Nodal polynomial `Q_{n+1}(x) = (1 - x^2) * C_{n-1}^{λ+1}(x)` for Gegenbauer–Gauss–Lobatto
interpolation (`n ≥ 1`). -/
@[expose] noncomputable def gegenbauerLobattoNodal (lam : ℝ) (n : ℕ) : ℝ[X] :=
  (1 - X ^ 2) * gegenbauerPoly ℝ (lam + 1) (n - 1)

/-- Definitional expansion of `gegenbauerLobattoNodal`. -/
theorem gegenbauerLobattoNodal_def (lam : ℝ) (n : ℕ) :
    gegenbauerLobattoNodal lam n = (1 - X ^ 2) * gegenbauerPoly ℝ (lam + 1) (n - 1) :=
  rfl

/-- Exact natural degree `natDegree Q_{n+1} = n + 1` for `1 ≤ n` and `-1/2 < λ`. -/
theorem natDegree_gegenbauerLobattoNodal {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    (gegenbauerLobattoNodal lam n).natDegree = n + 1 := by
  have h1 : (1 - X ^ 2 : ℝ[X]) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp at this
  have h2 : gegenbauerPoly ℝ (lam + 1) (n - 1) ≠ 0 := by
    intro h0
    have := congrArg (eval 1) h0
    rw [eval_zero] at this
    exact (eval_one_gegenbauerPoly_pos (by linarith) (n - 1)).ne' this
  rw [gegenbauerLobattoNodal_def, natDegree_mul h1 h2, natDegree_one_sub_X_pow_two,
    natDegree_gegenbauerPoly (by linarith) (n - 1)]
  omega
where
  natDegree_one_sub_X_pow_two : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
    compute_degree!

/-- The `n + 1` Gegenbauer–Gauss–Lobatto nodes (`-1`, the `n - 1` interior zeros of
`C_{n-1}^{λ+1}`, and `1`, for `n ≥ 1`; defaulting to `0` at `n = 0`). -/
@[expose] noncomputable def gegenbauerGaussLobattoNodes (lam : ℝ) : (n : ℕ) → Fin (n + 1) → ℝ
  | 0, _ => 0
  | m + 1, j =>
      if hj0 : j.1 = 0 then -1
      else if hjm : j.1 = m + 1 then 1
      else gegenbauerZero (lam + 1) m ⟨j.1 - 1, by omega⟩

/-- Left endpoint `x_0 = -1` of the Gegenbauer–Gauss–Lobatto nodes for `1 ≤ n`. -/
@[simp]
theorem gegenbauerGaussLobattoNodes_zero (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gegenbauerGaussLobattoNodes lam n 0 = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  simp [gegenbauerGaussLobattoNodes]

/-- Right endpoint `x_n = 1` of the Gegenbauer–Gauss–Lobatto nodes for `1 ≤ n`. -/
@[simp]
theorem gegenbauerGaussLobattoNodes_last (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gegenbauerGaussLobattoNodes lam n (Fin.last n) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  simp [gegenbauerGaussLobattoNodes]

/-- Interior Gegenbauer–Gauss–Lobatto nodes (`1 ≤ j ≤ n - 1`). -/
theorem gegenbauerGaussLobattoNodes_interior (lam : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (n + 1)) (hj0 : j.1 ≠ 0) (hjn : j.1 ≠ n) :
    gegenbauerGaussLobattoNodes lam n j =
      gegenbauerZero (lam + 1) (n - 1) ⟨j.1 - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  simp [gegenbauerGaussLobattoNodes, hj0, hjn]

/-- Strict monotonicity of the Gegenbauer–Gauss–Lobatto nodes for `-1/2 < λ` and `1 ≤ n`. -/
theorem strictMono_gegenbauerGaussLobattoNodes {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (gegenbauerGaussLobattoNodes lam n) := by
  intro i j hij
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    rw [gegenbauerGaussLobattoNodes_zero lam hn]
    rcases eq_or_ne j.1 n with hjn | hjn
    · have hj_eq : j = Fin.last n := Fin.ext hjn
      subst hj_eq
      rw [gegenbauerGaussLobattoNodes_last lam hn]
      norm_num
    · rw [gegenbauerGaussLobattoNodes_interior lam hn j (by omega) hjn]
      exact (gegenbauerZero_mem_Ioo (by linarith) (n - 1) _).1
  · rcases eq_or_ne j.1 n with hjn | hjn
    · have hj_eq : j = Fin.last n := Fin.ext hjn
      subst hj_eq
      rw [gegenbauerGaussLobattoNodes_interior lam hn i hi0 (by omega),
        gegenbauerGaussLobattoNodes_last lam hn]
      exact (gegenbauerZero_mem_Ioo (by linarith) (n - 1) _).2
    · rw [gegenbauerGaussLobattoNodes_interior lam hn i hi0 (by omega),
        gegenbauerGaussLobattoNodes_interior lam hn j (by omega) hjn]
      exact strictMono_gegenbauerZero (by linarith) (n - 1)
        (Fin.mk_lt_mk.mpr (by omega))

/-- Injectivity of the Gegenbauer–Gauss–Lobatto nodes for `-1/2 < λ` and `1 ≤ n`. -/
theorem injective_gegenbauerGaussLobattoNodes {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (gegenbauerGaussLobattoNodes lam n) :=
  (strictMono_gegenbauerGaussLobattoNodes hlam hn).injective

/-- Every Gegenbauer–Gauss–Lobatto node lies in `[-1, 1]` for `-1/2 < λ`. -/
theorem gegenbauerGaussLobattoNodes_mem_Icc {lam : ℝ} (hlam : -1 / 2 < lam)
    (n : ℕ) (j : Fin (n + 1)) :
    gegenbauerGaussLobattoNodes lam n j ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [gegenbauerGaussLobattoNodes]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rcases eq_or_ne j.1 0 with hj0 | hj0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      rw [gegenbauerGaussLobattoNodes_zero lam hn]
      norm_num
    · rcases eq_or_ne j.1 n with hjn | hjn
      · have hj_eq : j = Fin.last n := Fin.ext hjn
        subst hj_eq
        rw [gegenbauerGaussLobattoNodes_last lam hn]
        norm_num
      · rw [gegenbauerGaussLobattoNodes_interior lam hn j hj0 hjn]
        exact Set.Ioo_subset_Icc_self (gegenbauerZero_mem_Ioo (by linarith) (n - 1) _)

/-- Every Gegenbauer–Gauss–Lobatto node is a root of `Q_{n+1}(x) = (1 - x^2) C_{n-1}^{λ+1}(x)`
for `-1/2 < λ` and `1 ≤ n`. -/
theorem eval_gegenbauerLobattoNodal_node {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    (gegenbauerLobattoNodal lam n).eval (gegenbauerGaussLobattoNodes lam n j) = 0 := by
  rw [gegenbauerLobattoNodal_def, eval_mul]
  rcases eq_or_ne j.1 0 with hj0 | hj0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    rw [gegenbauerGaussLobattoNodes_zero lam hn]
    simp
  · rcases eq_or_ne j.1 n with hjn | hjn
    · have hj_eq : j = Fin.last n := Fin.ext hjn
      subst hj_eq
      rw [gegenbauerGaussLobattoNodes_last lam hn]
      simp
    · rw [gegenbauerGaussLobattoNodes_interior lam hn j hj0 hjn,
        gegenbauerPoly_eq_C_mul_ultrasphericalPoly (by linarith) (n - 1), eval_mul,
        eval_gegenbauerZero (by linarith) (n - 1) _, mul_zero, mul_zero]

/-- Lagrange polynomial interpolant `I_n u` of degree `≤ n` at the `n + 1`
Gegenbauer–Gauss–Lobatto nodes. -/
@[expose] noncomputable def gegenbauerGaussLobattoInterp (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (gegenbauerGaussLobattoNodes lam n)
    (u ∘ gegenbauerGaussLobattoNodes lam n)

/-- Definitional expansion of `gegenbauerGaussLobattoInterp`. -/
theorem gegenbauerGaussLobattoInterp_def (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) :
    gegenbauerGaussLobattoInterp lam n u =
      Lagrange.interpolate Finset.univ (gegenbauerGaussLobattoNodes lam n)
        (u ∘ gegenbauerGaussLobattoNodes lam n) :=
  rfl

/-- Nodal interpolation property `(I_n u)(x_j) = u(x_j)` at the Gegenbauer–Gauss–Lobatto
nodes. -/
@[simp]
theorem eval_gegenbauerGaussLobattoInterp_node {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 1 ≤ n) (u : ℝ → ℝ) (j : Fin (n + 1)) :
    (gegenbauerGaussLobattoInterp lam n u).eval (gegenbauerGaussLobattoNodes lam n j) =
      u (gegenbauerGaussLobattoNodes lam n j) :=
  Lagrange.eval_interpolate_at_node (u ∘ gegenbauerGaussLobattoNodes lam n)
    (injective_gegenbauerGaussLobattoNodes hlam hn).injOn (Finset.mem_univ j)

/-- Degree bound `degree (I_n u) ≤ n` for the Gegenbauer–Gauss–Lobatto interpolant. -/
theorem degree_gegenbauerGaussLobattoInterp_le {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 1 ≤ n) (u : ℝ → ℝ) :
    (gegenbauerGaussLobattoInterp lam n u).degree ≤ (n : WithBot ℕ) := by
  have h := Lagrange.degree_interpolate_lt (s := Finset.univ)
    (u ∘ gegenbauerGaussLobattoNodes lam n)
    (injective_gegenbauerGaussLobattoNodes hlam hn).injOn
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases hd : (gegenbauerGaussLobattoInterp lam n u).degree with _ | d
  · exact bot_le
  · rw [← gegenbauerGaussLobattoInterp_def, hd] at h
    exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h))

/-- Interpolatory Gegenbauer–Gauss quadrature rule `∫_{-1}^1 (I_n u)(x) (1 - x^2)^{λ - 1/2} dx`. -/
@[expose] noncomputable def gegenbauerGaussQuad (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (gegenbauerGaussInterp lam n u).eval x * (1 - x ^ 2) ^ (lam - 1 / 2)

/-- Definitional expansion of `gegenbauerGaussQuad`. -/
theorem gegenbauerGaussQuad_def (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) :
    gegenbauerGaussQuad lam n u =
      ∫ x in (-1 : ℝ)..1, (gegenbauerGaussInterp lam n u).eval x * (1 - x ^ 2) ^ (lam - 1 / 2) :=
  rfl

/-- Interpolatory Gegenbauer–Gauss–Lobatto quadrature rule
`∫_{-1}^1 (I_n u)(x) (1 - x^2)^{λ - 1/2} dx`. -/
@[expose] noncomputable def gegenbauerGaussLobattoQuad (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (gegenbauerGaussLobattoInterp lam n u).eval x * (1 - x ^ 2) ^ (lam - 1 / 2)

/-- Definitional expansion of `gegenbauerGaussLobattoQuad`. -/
theorem gegenbauerGaussLobattoQuad_def (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) :
    gegenbauerGaussLobattoQuad lam n u =
      ∫ x in (-1 : ℝ)..1,
        (gegenbauerGaussLobattoInterp lam n u).eval x * (1 - x ^ 2) ^ (lam - 1 / 2) :=
  rfl

end NodesAndInterpolation

section Expansions

/-- Orthogonal Gegenbauer–Fourier expansion coefficient
`û_l^λ = (h_l^λ)⁻¹ ∫_{-1}^1 u(x) C_l^λ(x) (1 - x^2)^{λ - 1/2} dx`. -/
@[expose] noncomputable def gegenbauerFourierCoeff (lam : ℝ) (l : ℕ) (u : ℝ → ℝ) : ℝ :=
  (gegenbauerNormConst lam l)⁻¹ *
    ∫ x in (-1 : ℝ)..1, u x * (gegenbauerPoly ℝ lam l).eval x * (1 - x ^ 2) ^ (lam - 1 / 2)

/-- Definitional expansion of `gegenbauerFourierCoeff`. -/
theorem gegenbauerFourierCoeff_def (lam : ℝ) (l : ℕ) (u : ℝ → ℝ) :
    gegenbauerFourierCoeff lam l u =
      (gegenbauerNormConst lam l)⁻¹ *
        ∫ x in (-1 : ℝ)..1, u x * (gegenbauerPoly ℝ lam l).eval x * (1 - x ^ 2) ^ (lam - 1 / 2) :=
  rfl

/-- Orthogonal Gegenbauer partial sum `(π_n^λ u)(x) = ∑_{l=0}^n û_l^λ C_l^λ(x)`. -/
@[expose] noncomputable def gegenbauerPartialSum (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) : ℝ[X] :=
  ∑ l ∈ Finset.range (n + 1), C (gegenbauerFourierCoeff lam l u) * gegenbauerPoly ℝ lam l

/-- Definitional expansion of `gegenbauerPartialSum`. -/
theorem gegenbauerPartialSum_def (lam : ℝ) (n : ℕ) (u : ℝ → ℝ) :
    gegenbauerPartialSum lam n u =
      ∑ l ∈ Finset.range (n + 1), C (gegenbauerFourierCoeff lam l u) * gegenbauerPoly ℝ lam l :=
  rfl

end Expansions

end Papers.arxiv_1109_5509
