module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada, Sajad Salami, Andrej Dujella,
   and Juan C. Peral, "On the high rank π/3 and 2π/3-congruent number elliptic curves",
   arXiv:1102.4291v2 (2014-12-15), https://arxiv.org/abs/1102.4291. Original paper copyright (c)
   2011–2014 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_1102_4291.TwoPiDivThreeCurves

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Rank-$7$ $2\pi/3$-Congruent Number Elliptic Curve and High-Rank Summary

Explicit verification of the rank-$7$ $2\pi/3$-congruent number elliptic curve
$E_{n, 2\pi/3}$ for $n = 12748697412909916241$ ($u = 4127/10004$ in the Section 3.2.2 family)
from Section 4.3 of Ali S. Janfada, Sajad Salami, Andrej Dujella, and Juan C. Peral,
*On the high rank $\pi/3$ and $2\pi/3$-congruent number elliptic curves* (`arXiv:1102.4291v2`),
together with the bundled existence theorem covering ranks $3, 4, 5, 6, 7$.

## Main declarations

* `Papers.arxiv_1102_4291.squarefree_twoPiDivThree_12748697412909916241`: squarefreeness of
  $12748697412909916241 = 7 \cdot 17 \cdot 179 \cdot 1549 \cdot 1609 \cdot 15121 \cdot 15881$.
* `Papers.arxiv_1102_4291.equation_curve_twoPiDivThree_12748697412909916241`: exact displayed
  Weierstrass equation $y^2 = x^3 - 25497394825819832482 x^2 -
  487587857177807974195124652448906710243 x$.
* `Papers.arxiv_1102_4291.twoPiDivThreePoints12748697412909916241`: the seven explicit rational
  generators listed in Section 4.3.
* `Papers.arxiv_1102_4291.rank_bound_twoPiDivThree_12748697412909916241`: proof under standard
  Lean axioms that all seven listed points are $\mathbb{Z}$-linearly independent of infinite order
  and $7 \le r_{2\pi/3}(12748697412909916241) \le s_{2\pi/3}(12748697412909916241)$.
* `Papers.arxiv_1102_4291.exists_twoPiDivThree_highRank_curves`: bundled existence of squarefree
  $2\pi/3$-congruent numbers achieving $k \le r_{2\pi/3}(n) \le s_{2\pi/3}(n)$ for every
  $k \in \{3, 4, 5, 6, 7\}$.

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`), Section 4.3 (Rank 7,
  lines 687–709) and Table 6 (Ranks 3–6).
-/

public section

open WeierstrassCurve

namespace Papers.arxiv_1102_4291

private local instance instFactPrime3R7 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private local instance instFactPrime17R7 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private local instance instFactPrime179R7 : Fact (Nat.Prime 179) := ⟨by norm_num⟩
private local instance instFactPrime1549R7 : Fact (Nat.Prime 1549) := ⟨by norm_num⟩
private local instance instFactPrime1609R7 : Fact (Nat.Prime 1609) := ⟨by norm_num⟩
private local instance instFactPrime15121R7 : Fact (Nat.Prime 15121) := ⟨by norm_num⟩

section RankSevenHelpers

private lemma squarefree_prime_mul_r7 {p m : ℕ} (hp : Nat.Prime p) (hm : Squarefree m)
    (hcop : Nat.Coprime p m) : Squarefree (p * m) :=
  Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hm⟩

private lemma isThetaCongruent_of_point_r7 {n : ℕ} (hn : 0 < n) {x₀ y₀ : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x₀ y₀) (hy₀ : y₀ ≠ 0) :
    IsThetaCongruent 2 (-1) n := by
  have heq := (equation_curve_factored_iff 2 (-1) n x₀ y₀).mp hns.1
  have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hy_abs : 0 < |y₀| := abs_pos.mpr hy₀
  let A : ℚ := 3 * n
  let B : ℚ := n
  let v : ℚ := (x₀ ^ 2 + A * B) / (2 * |y₀|)
  let u : ℚ := (x₀ ^ 2 - 2 * A * x₀ - A * B) / (2 * |y₀|)
  let w : ℚ := |x₀ ^ 2 + 2 * B * x₀ - A * B| / (2 * |y₀|)
  have hw_nonneg : 0 ≤ w := div_nonneg (abs_nonneg _) (by positivity)
  have hy_sq : |y₀| ^ 2 = y₀ ^ 2 := sq_abs y₀
  have h2y_sq_ne : (2 * |y₀|) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos zero_lt_two hy_abs).ne'
  have heq' : y₀ ^ 2 = x₀ * (x₀ - A) * (x₀ + B) := by
    dsimp only [A, B]; linear_combination heq
  have hab : (w + u) * (w - u) = 4 * (n : ℚ) := by
    have hnum : (x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 - (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2 =
        4 * (n : ℚ) * (2 * |y₀|) ^ 2 := by
      dsimp only [A, B]; linear_combination -16 * (n : ℚ) * (hy_sq.trans heq')
    calc (w + u) * (w - u) = w ^ 2 - u ^ 2 := by ring
      _ = ((x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 - (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2) /
            (2 * |y₀|) ^ 2 := by
          dsimp only [w, u]; rw [div_pow, div_pow, sq_abs, sub_div]
      _ = 4 * (n : ℚ) := by rw [hnum, mul_div_cancel_right₀ _ h2y_sq_ne]
  have ha_pos : 0 < w + u := by nlinarith
  have hb_pos : 0 < w - u := by nlinarith
  have hc_pos : 0 < 2 * v := by dsimp only [v]; positivity
  refine (isThetaCongruent_iff 2 (-1) n).mpr ⟨hn, w + u, w - u, 2 * v, ha_pos, hb_pos, hc_pos,
    ?_, by push_cast; linear_combination hab⟩
  have hnum2 : 4 * (x₀ ^ 2 + A * B) ^ 2 =
      (2 * (x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 + 2 * (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2 +
        16 * (n : ℚ) * y₀ ^ 2) := by
    dsimp only [A, B]; linear_combination -16 * (n : ℚ) * heq'
  have hsq : (2 * v) ^ 2 = (w + u) ^ 2 + (w - u) ^ 2 + 4 * (n : ℚ) := by
    apply mul_right_cancel₀ h2y_sq_ne
    have h1 : (2 * v) ^ 2 * (2 * |y₀|) ^ 2 = 4 * (x₀ ^ 2 + A * B) ^ 2 := by
      dsimp only [v]; rw [mul_pow, div_pow, mul_assoc, div_mul_cancel₀ _ h2y_sq_ne]; ring
    have h2 : ((w + u) ^ 2 + (w - u) ^ 2 + 4 * (n : ℚ)) * (2 * |y₀|) ^ 2 =
        2 * (x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 + 2 * (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2 +
          16 * (n : ℚ) * y₀ ^ 2 := by
      have hwu : (w + u) ^ 2 + (w - u) ^ 2 = 2 * w ^ 2 + 2 * u ^ 2 := by ring
      rw [hwu, add_mul, add_mul]
      have hw2 : 2 * w ^ 2 * (2 * |y₀|) ^ 2 = 2 * (x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 := by
        dsimp only [w]; rw [div_pow, mul_assoc, div_mul_cancel₀ _ h2y_sq_ne, sq_abs]
      have hu2 : 2 * u ^ 2 * (2 * |y₀|) ^ 2 = 2 * (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2 := by
        dsimp only [u]; rw [div_pow, mul_assoc, div_mul_cancel₀ _ h2y_sq_ne]
      rw [hw2, hu2, mul_pow, hy_sq]; ring
    rw [h1, h2, hnum2]
  push_cast; linear_combination hsq - hab

private lemma add_some_eq_some_r7 {n : ℕ} {x₁ y₁ x₂ y₂ x₃ y₃ : ℚ} (lam : ℚ)
    (h₁ : (curve 2 (-1) n).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve 2 (-1) n).toAffine.Nonsingular x₂ y₂)
    (h₃ : (curve 2 (-1) n).toAffine.Nonsingular x₃ y₃)
    (hne : x₁ ≠ x₂) (hlam : lam * (x₂ - x₁) = y₂ - y₁)
    (hx₃ : x₃ = lam ^ 2 + 2 * (n : ℚ) - x₁ - x₂)
    (hy₃ : y₃ = lam * (x₁ - x₃) - y₁) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  have hsl : (curve 2 (-1) n).toAffine.slope x₁ x₂ y₁ y₂ = lam := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne, div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination hlam
  have haddX : (curve 2 (-1) n).toAffine.addX x₁ x₂ lam = x₃ := by
    simp only [WeierstrassCurve.Affine.addX, curve_a₁, curve_a₂]; push_cast; linear_combination -hx₃
  have haddY : (curve 2 (-1) n).toAffine.addY x₁ x₂ y₁ lam = y₃ := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, curve_a₁, curve_a₃, haddX]
    linear_combination -hy₃
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨by rw [hsl, haddX], by rw [hsl, haddY]⟩

private lemma double_some_eq_some_r7 {n : ℕ} {x₁ y₁ x₃ y₃ : ℚ} (lam : ℚ)
    (h₁ : (curve 2 (-1) n).toAffine.Nonsingular x₁ y₁)
    (h₃ : (curve 2 (-1) n).toAffine.Nonsingular x₃ y₃)
    (hy₁ : y₁ ≠ 0) (hlam : lam * (2 * y₁) = 3 * x₁ ^ 2 - 4 * (n : ℚ) * x₁ - 3 * (n : ℚ) ^ 2)
    (hx₃ : x₃ = lam ^ 2 + 2 * (n : ℚ) - 2 * x₁)
    (hy₃ : y₃ = lam * (x₁ - x₃) - y₁) :
    (2 : ℕ) • WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hy_neg : y₁ ≠ (curve 2 (-1) n).toAffine.negY x₁ y₁ := by
    simp only [WeierstrassCurve.Affine.negY, curve_a₁, curve_a₃]; intro h; apply hy₁; linarith
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg]
  have hsl : (curve 2 (-1) n).toAffine.slope x₁ x₁ y₁ y₁ = lam := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
    simp only [WeierstrassCurve.Affine.negY, curve_a₁, curve_a₂, curve_a₃, curve_a₄,
      zero_mul, sub_zero]
    have hden : 2 * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy₁
    rw [show y₁ - -y₁ = 2 * y₁ by ring, div_eq_iff hden]
    push_cast; linear_combination -hlam
  have haddX : (curve 2 (-1) n).toAffine.addX x₁ x₁ lam = x₃ := by
    simp only [WeierstrassCurve.Affine.addX, curve_a₁, curve_a₂]; push_cast; linear_combination -hx₃
  have haddY : (curve 2 (-1) n).toAffine.addY x₁ x₁ y₁ lam = y₃ := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, curve_a₁, curve_a₃, haddX]
    linear_combination -hy₃
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨by rw [hsl, haddX], by rw [hsl, haddY]⟩

private noncomputable abbrev muR7 (hn : 0 < 12748697412909916241) :=
  @WeierstrassCurve.Affine.μ ℚ _ (curve 2 (-1) 12748697412909916241).toAffine _
    instDecidableEqRat (isElliptic_curve isRationalCosine_twoPiDivThree hn)

private lemma one_mod_prime_ne_zero_r7 (p : ℕ) [hp : Fact p.Prime] : (1 : ℤ) % (p : ℤ) ≠ 0 := by
  have hp1 : (1 : ℤ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  rw [Int.emod_eq_of_lt zero_le_one hp1]; exact one_ne_zero

private lemma eval_tor0_zeroSign_r7 (hn : 0 < 12748697412909916241) {v : ZMod 2}
    (hv : (1 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) 12748697412909916241
      (muR7 hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v :=
  (toAdd_zeroSignChar_mu_torsionOrigin isRationalCosine_twoPiDivThree hn).trans hv

private lemma eval_tor0_zeroPrime_r7 {p : ℕ} [Fact p.Prime] (hn : 0 < 12748697412909916241)
    (e m : ℕ) {v : ZMod 2} (ha : 3 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) 12748697412909916241 p
      (muR7 hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionOrigin p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) ^ 2 - (-1 : ℤ) ^ 2).natAbs = 3 := by decide
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_tor0_posPrime_r7 {p : ℕ} [Fact p.Prime] (hn : 0 < 12748697412909916241)
    (e m : ℕ) {v : ZMod 2}
    (ha : 3 * 12748697412909916241 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) 12748697412909916241 p
      (muR7 hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionOrigin p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs * 12748697412909916241 =
      3 * 12748697412909916241 := by norm_num
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_torPos_zeroSign_r7 (hn : 0 < 12748697412909916241) {v : ZMod 2}
    (hv : (0 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) 12748697412909916241
      (muR7 hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v :=
  (toAdd_zeroSignChar_mu_torsionPos isRationalCosine_twoPiDivThree hn).trans hv

private lemma eval_torPos_zeroPrime_r7 {p : ℕ} [Fact p.Prime] (hn : 0 < 12748697412909916241)
    (e m : ℕ) {v : ZMod 2}
    (ha : 3 * 12748697412909916241 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) 12748697412909916241 p
      (muR7 hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionPos p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs * 12748697412909916241 =
      3 * 12748697412909916241 := by norm_num
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_torPos_posPrime_r7 {p : ℕ} [Fact p.Prime] (hn : 0 < 12748697412909916241)
    (e m : ℕ) {v : ZMod 2} (ha : 12 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) 12748697412909916241 p
      (muR7 hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionPos p isRationalCosine_twoPiDivThree hn]
  have heq : 2 * 2 * (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs = 12 := by decide
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_zeroSign_neg_r7 (hn : 0 < 12748697412909916241) {x y : ℚ}
    (hns : (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular x y) {v : ZMod 2}
    (hx : x < 0 := by norm_num) (hy : y ≠ 0 := by norm_num)
    (hv : (1 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) 12748697412909916241
      (muR7 hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_twoPiDivThree hn hns hy]
  simp [hx, hv]

private lemma eval_zeroSign_nonneg_r7 (hn : 0 < 12748697412909916241) {x y : ℚ}
    (hns : (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular x y) {v : ZMod 2}
    (hx : ¬ x < 0 := by norm_num) (hy : y ≠ 0 := by norm_num)
    (hv : (0 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) 12748697412909916241
      (muR7 hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_twoPiDivThree hn hns hy]
  simp [hx, hv]

private lemma eval_zeroPrime_div_r7 {p : ℕ} [Fact p.Prime] (hn : 0 < 12748697412909916241)
    {x y : ℚ} (hns : (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular x y)
    (ea : ℕ) (ma : ℤ) (eb : ℕ) (mb : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hma : ma % (p : ℤ) ≠ 0 := by norm_num) (hmb : mb % (p : ℤ) ≠ 0 := by norm_num)
    (hx : x = (((p : ℤ) ^ ea * ma : ℤ) : ℚ) / (((p : ℤ) ^ eb * mb : ℤ) : ℚ) := by norm_num)
    (hv : ((ea + eb : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) 12748697412909916241 p
      (muR7 hn (Multiplicative.ofAdd (.some x y hns)))) = v :=
  (toAdd_zeroPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    rfl rfl hma hmb hx).trans hv

private lemma eval_posPrime_div_r7 {p : ℕ} [Fact p.Prime] (hn : 0 < 12748697412909916241)
    {x y : ℚ} (hns : (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular x y)
    (ea : ℕ) (ma : ℤ) (eb : ℕ) (mb : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hma : ma % (p : ℤ) ≠ 0 := by norm_num) (hmb : mb % (p : ℤ) ≠ 0 := by norm_num)
    (hx : x - ((2 : ℚ) - (-1 : ℤ)) * (12748697412909916241 : ℕ) =
      (((p : ℤ) ^ ea * ma : ℤ) : ℚ) / (((p : ℤ) ^ eb * mb : ℤ) : ℚ) := by norm_num)
    (hv : ((ea + eb : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) 12748697412909916241 p
      (muR7 hn (Multiplicative.ofAdd (.some x y hns)))) = v :=
  (toAdd_posPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    rfl rfl hma hmb hx).trans hv

private lemma matrix_mul_eq_one_r7 (A B : Matrix (Fin 9) (Fin 9) (ZMod 2))
    (h : ∀ i j : Fin 9, ∑ k : Fin 9, A i k * B k j = if i = j then 1 else 0) : A * B = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact h i j

end RankSevenHelpers

/-! ### Rank-$7$ curve $E_{12748697412909916241, 2\pi/3}$ -/

section Curve12748697412909916241

/-- Prime factorization certifying squarefreeness of
$12748697412909916241 = 7 \cdot 17 \cdot 179 \cdot 1549 \cdot 1609 \cdot 15121 \cdot 15881$. -/
theorem squarefree_twoPiDivThree_12748697412909916241 : Squarefree 12748697412909916241 := by
  rw [show 12748697412909916241 =
      7 * (17 * (179 * (1549 * (1609 * (15121 * 15881))))) by norm_num]
  refine squarefree_prime_mul_r7 (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul_r7 (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul_r7 (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul_r7 (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul_r7 (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul_r7 (by norm_num) ?_ (by norm_num)
  exact (by norm_num : Nat.Prime 15881).squarefree

/-- Displayed Weierstrass equation of $E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
theorem equation_curve_twoPiDivThree_12748697412909916241 (x y : ℚ) :
    (curve 2 (-1) 12748697412909916241).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 25497394825819832482 * x ^ 2 -
        487587857177807974195124652448906710243 * x := by
  rw [equation_curve_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- $x$-coordinate of the first independent rational point $P_1$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7X1 : ℚ :=
  ((-3478204633589378700) : ℚ)

/-- $y$-coordinate of the first independent rational point $P_1$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7Y1 : ℚ :=
  (36679506851640921890704320210 : ℚ)

/-- $x$-coordinate of the second independent rational point $P_2$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7X2 : ℚ :=
  ((-11685945449719133341) : ℚ)

/-- $y$-coordinate of the second independent rational point $P_2$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7Y2 : ℚ :=
  (24902189295407704620035965640 : ℚ)

/-- $x$-coordinate of the third independent rational point $P_3$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7X3 : ℚ :=
  ((-6574179551855299730183742058990161459509481) : ℚ) /
    (575598836877796985970025 : ℚ)

/-- $y$-coordinate of the third independent rational point $P_3$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7Y3 : ℚ :=
  ((119826051081859 * 10 ^ 50
    + 83561934912266811338430015430061174843362327849928) : ℚ) /
    (436696651163690352697808271037724875 : ℚ)

/-- $x$-coordinate of the fourth independent rational point $P_4$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7X4 : ℚ :=
  (2582493196592574693159131199086103504610591321 : ℚ) /
    (64687220044469657223311844 : ℚ)

/-- $y$-coordinate of the fourth independent rational point $P_4$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7Y4 : ℚ :=
  ((308923524932023142 * 10 ^ 50
    + 21997048729788491399293938897794895484536268359945) : ℚ) /
    (520268738795246532880365302515244882328 : ℚ)

/-- $x$-coordinate of the fifth independent rational point $P_5$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7X5 : ℚ :=
  (937805074272703399240860666902959419125740930561 : ℚ) /
    (18861375626453019864153493504 : ℚ)

/-- $y$-coordinate of the fifth independent rational point $P_5$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7Y5 : ℚ :=
  ((4890320395039802418038 * 10 ^ 50
    + 81927753457123202312593870403347702145661045737215) : ℚ) /
    (2590359529565138681628317585534813599956992 : ℚ)

/-- $x$-coordinate of the sixth independent rational point $P_6$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7X6 : ℚ :=
  ((1104659735365516010974660708851802130043678 * 10 ^ 50
    + 6519686653884678929416873279865087505494460413809) : ℚ) /
    ((117483357503782515880 * 10 ^ 50
    + 82756719839642493430053195853237296682112610898176) : ℚ)

/-- $y$-coordinate of the sixth independent rational point $P_6$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7Y6 : ℚ :=
  ((115944978661240557516940917918503058918 * 10 ^ 100
    + 43656945679301079568896120922561344420004797345218 * 10 ^ 50
    + 72062223001309052693485039334574479253612479092855) : ℚ) /
    ((127339 * 10 ^ 100
    + 90581267336503130070320517181029706393379957579973 * 10 ^ 50
    + 1181838987997038913979664040418283343194807832576) : ℚ)

/-- $x$-coordinate of the seventh independent rational point $P_7$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7X7 : ℚ :=
  ((6046771701283526 * 10 ^ 100
    + 90791956712052363555568843154944505048349318846158 * 10 ^ 50
    + 38950389619168774330021927698790345943423897889681) : ℚ) /
    ((2423301702231258764005536765918408361894206534 * 10 ^ 50
    + 57595172659874108380495724928358099557362727572100) : ℚ)

/-- $y$-coordinate of the seventh independent rational point $P_7$ on
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3). -/
@[expose]
def r7Y7 : ℚ :=
  ((443585016756224890785321 * 10 ^ 150
    + 98748863339721784748308181318406861966475741024628 * 10 ^ 100
    + 8002936787493132026399208092614337027799493538356 * 10 ^ 50
    + 85031542447680431666242609511569190185523385359179) : ℚ) /
    ((11929197561369843274755658022749139202709640 * 10 ^ 100
    + 77714416107252979180915479163257283006645783982382 * 10 ^ 50
    + 68681123492906357126590476368689665452729291269000) : ℚ)

private def r7Q6X : ℚ :=
  (6695158602283661974536927765625 : ℚ) /
    (47989036096 : ℚ)

private def r7Q6Y : ℚ :=
  (15419004908762256494728186201761475015923082125 : ℚ) /
    (10512670203334144 : ℚ)

private def r7Q7X : ℚ :=
  (70173028030353586520894399455111704653665853441 : ℚ) /
    (193827190169873580027503524 : ℚ)

private def r7Q7Y : ℚ :=
  ((178865386377960416731 * 10 ^ 50
    + 69418698631189976210119061545476032659999982574205) : ℚ) /
    (2698497686295762825611599475266489222232 : ℚ)

private def r7R6X : ℚ :=
  ((76015966348366642842955231339593400 * 10 ^ 50
    + 10787723807121863783715050037407382188337954797889) : ℚ) /
    ((1643181699540550 * 10 ^ 50
    + 60522604877511719675895038023393089891837764000000) : ℚ)

private def r7R6Y : ℚ :=
  ((985287048065442448885982147 * 10 ^ 100
    + 93318254575788605459527024306245407476429411040152 * 10 ^ 50
    + 14649710169047402032592944030965351819816029823713) : ℚ) /
    ((666083053054548744695782950013925709549256095345 * 10 ^ 50
    + 37492781807060085792099992115659431257912000000000) : ℚ)

private def r7R7X : ℚ :=
  ((19038938557316443755504495626 * 10 ^ 100
    + 31652170948350273518143849746722774658151381429925 * 10 ^ 50
    + 12952015532587317353944591260137846149450237301841) : ℚ) /
    ((193314316 * 10 ^ 100
    + 10657982087636817107483857655119505452728645192004 * 10 ^ 50
    + 44264878810495720516311832498118884359428038480400) : ℚ)

private def r7R7Y : ℚ :=
  ((2183498933863497693686451784916480398156770 * 10 ^ 150
    + 13931466974804919276529562251890873987736249663633 * 10 ^ 100
    + 89008080146924369499507496018325174583574631559540 * 10 ^ 50
    + 80972118662800695684595766772595543266915676933961) : ℚ) /
    ((2687794284370 * 10 ^ 150
    + 86964292260940275779203117818892827626610251143575 * 10 ^ 100
    + 7458228188361246266883088707834144583753726706900 * 10 ^ 50
    + 31300377308442200776340306555592475757659525592000) : ℚ)

private def r7S45X : ℚ :=
  ((2476582588113822596 * 10 ^ 50
    + 81560912759355659777957638139010996776433776514881) : ℚ) /
    (428951203366633314511564283604370866647387680900 : ℚ)

private def r7S45Y : ℚ :=
  ((380 * 10 ^ 100
    + 74899230856776079944749735670385920525678331805242 * 10 ^ 50
    + 71023662646485848514128272385548572490823471981571) : ℚ) /
    ((2809388729257129753235 * 10 ^ 50
    + 35020629585227996308304166862999869871546274373000) : ℚ)

private def r7LamQ6 : ℚ :=
  (7018646079132054109602505368739516605626083 : ℚ) /
    (405361776631757746348889870958000 : ℚ)

private def r7LamP56 : ℚ :=
  ((22941694600375083589122811570013771175962 * 10 ^ 50
    + 365930511318283373132886334239532575541555956989) : ℚ) /
    ((235709825457561740902553597337 * 10 ^ 50
    + 43525554849737049989417903637418354272068787864000) : ℚ)

private def r7LamQ7 : ℚ :=
  ((392536141280715 * 10 ^ 50
    + 59473118089630203235089962485466326482702201557579) : ℚ) /
    (1390375187158415240669346871144953291874508837275137980 : ℚ)

private def r7Lam45 : ℚ :=
  (-(45807812064 * 10 ^ 50
    + 65972901615512375327377458394148132625787108543429) : ℚ) /
    (180858897801379268653751597649170186511624304927680 : ℚ)

private def r7LamS7 : ℚ :=
  ((13447154605860193705795074124181585 * 10 ^ 100
    + 45651463472916599005041012476303983847191903212550 * 10 ^ 50
    + 51386909126863784798944222791643169946665060932963) : ℚ) /
    ((448270023227376695854886 * 10 ^ 100
    + 51215040944260842085252825320975257674364920234359 * 10 ^ 50
    + 12336636472109983851236876530935288373274425149340) : ℚ)

/-- Nonsingularity of the first listed point on $E_{12748697412909916241, 2\pi/3}$. -/
theorem r7Nonsing1 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7X1 r7Y1 :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7X1, r7Y1]; norm_num)

/-- Nonsingularity of the second listed point on $E_{12748697412909916241, 2\pi/3}$. -/
theorem r7Nonsing2 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7X2 r7Y2 :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7X2, r7Y2]; norm_num)

/-- Nonsingularity of the third listed point on $E_{12748697412909916241, 2\pi/3}$. -/
theorem r7Nonsing3 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7X3 r7Y3 :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7X3, r7Y3]; norm_num)

/-- Nonsingularity of the fourth listed point on $E_{12748697412909916241, 2\pi/3}$. -/
theorem r7Nonsing4 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7X4 r7Y4 :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7X4, r7Y4]; norm_num)

/-- Nonsingularity of the fifth listed point on $E_{12748697412909916241, 2\pi/3}$. -/
theorem r7Nonsing5 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7X5 r7Y5 :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7X5, r7Y5]; norm_num)

/-- Nonsingularity of the sixth listed point on $E_{12748697412909916241, 2\pi/3}$. -/
theorem r7Nonsing6 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7X6 r7Y6 :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7X6, r7Y6]; norm_num)

/-- Nonsingularity of the seventh listed point on $E_{12748697412909916241, 2\pi/3}$. -/
theorem r7Nonsing7 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7X7 r7Y7 :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7X7, r7Y7]; norm_num)

private lemma r7NonsingQ6 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7Q6X r7Q6Y :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7Q6X, r7Q6Y]; norm_num)

private lemma r7NonsingQ7 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7Q7X r7Q7Y :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7Q7X, r7Q7Y]; norm_num)

private lemma r7NonsingR6 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7R6X r7R6Y :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7R6X, r7R6Y]; norm_num)

private lemma r7NonsingR7 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7R7X r7R7Y :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7R7X, r7R7Y]; norm_num)

private lemma r7NonsingS45 :
    (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7S45X r7S45Y :=
  nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by
    simp only [r7S45X, r7S45Y]; norm_num)

/-- The seven independent rational points on $E_{12748697412909916241, 2\pi/3}$ from Section 4.3
of `arXiv:1102.4291v2`. -/
@[expose]
def twoPiDivThreePoints12748697412909916241 :
    Fin 7 → (curve 2 (-1) 12748697412909916241).toAffine.Point :=
  ![.some r7X1 r7Y1 r7Nonsing1, .some r7X2 r7Y2 r7Nonsing2,
    .some r7X3 r7Y3 r7Nonsing3, .some r7X4 r7Y4 r7Nonsing4,
    .some r7X5 r7Y5 r7Nonsing5, .some r7X6 r7Y6 r7Nonsing6,
    .some r7X7 r7Y7 r7Nonsing7]

/-- Unfolded formula for `twoPiDivThreePoints12748697412909916241`. -/
theorem twoPiDivThreePoints12748697412909916241_def :
    twoPiDivThreePoints12748697412909916241 =
      ![.some r7X1 r7Y1 r7Nonsing1, .some r7X2 r7Y2 r7Nonsing2,
        .some r7X3 r7Y3 r7Nonsing3, .some r7X4 r7Y4 r7Nonsing4,
        .some r7X5 r7Y5 r7Nonsing5, .some r7X6 r7Y6 r7Nonsing6,
        .some r7X7 r7Y7 r7Nonsing7] := rfl

private def r7HalvedBasis : Fin 7 → (curve 2 (-1) 12748697412909916241).toAffine.Point :=
  ![.some r7X1 r7Y1 r7Nonsing1, .some r7X2 r7Y2 r7Nonsing2,
    .some r7X3 r7Y3 r7Nonsing3, .some r7X4 r7Y4 r7Nonsing4,
    .some r7X5 r7Y5 r7Nonsing5, .some r7Q6X r7Q6Y r7NonsingQ6,
    .some r7Q7X r7Q7Y r7NonsingQ7]

private lemma r7_two_nsmul_Q6_eq_P5_add_P6 :
    (2 : ℕ) • r7HalvedBasis 5 =
      twoPiDivThreePoints12748697412909916241 4 +
        twoPiDivThreePoints12748697412909916241 5 := by
  have h1 : (2 : ℕ) • WeierstrassCurve.Affine.Point.some r7Q6X r7Q6Y r7NonsingQ6 =
      .some r7R6X r7R6Y r7NonsingR6 :=
    double_some_eq_some_r7 r7LamQ6 r7NonsingQ6 r7NonsingR6
      (by simp only [r7Q6Y]; norm_num)
      (by simp only [r7LamQ6, r7Q6X, r7Q6Y]; norm_num)
      (by simp only [r7R6X, r7LamQ6, r7Q6X]; norm_num)
      (by simp only [r7R6Y, r7LamQ6, r7Q6X, r7R6X, r7Q6Y]; norm_num)
  have h2 : WeierstrassCurve.Affine.Point.some r7X5 r7Y5 r7Nonsing5 +
      .some r7X6 r7Y6 r7Nonsing6 = .some r7R6X r7R6Y r7NonsingR6 :=
    add_some_eq_some_r7 r7LamP56 r7Nonsing5 r7Nonsing6 r7NonsingR6
      (by simp only [r7X5, r7X6]; norm_num)
      (by simp only [r7LamP56, r7X5, r7X6, r7Y5, r7Y6]; norm_num)
      (by simp only [r7R6X, r7LamP56, r7X5, r7X6]; norm_num)
      (by simp only [r7R6Y, r7LamP56, r7X5, r7R6X, r7Y5]; norm_num)
  exact h1.trans h2.symm

private lemma r7_neg_P5 :
    -(twoPiDivThreePoints12748697412909916241 4) =
      .some r7X5 (-r7Y5) (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
        (by norm_num) (by simp only [r7X5, r7Y5]; norm_num)) := by
  change -WeierstrassCurve.Affine.Point.some r7X5 r7Y5 r7Nonsing5 = _
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp [WeierstrassCurve.Affine.negY]

private lemma r7_two_nsmul_Q7_eq_P4_sub_P5_add_P7 :
    (2 : ℕ) • r7HalvedBasis 6 =
      twoPiDivThreePoints12748697412909916241 3 -
        twoPiDivThreePoints12748697412909916241 4 +
        twoPiDivThreePoints12748697412909916241 6 := by
  have h1 : (2 : ℕ) • WeierstrassCurve.Affine.Point.some r7Q7X r7Q7Y r7NonsingQ7 =
      .some r7R7X r7R7Y r7NonsingR7 :=
    double_some_eq_some_r7 r7LamQ7 r7NonsingQ7 r7NonsingR7
      (by simp only [r7Q7Y]; norm_num)
      (by simp only [r7LamQ7, r7Q7X, r7Q7Y]; norm_num)
      (by simp only [r7R7X, r7LamQ7, r7Q7X]; norm_num)
      (by simp only [r7R7Y, r7LamQ7, r7Q7X, r7R7X, r7Q7Y]; norm_num)
  have hneg5 : (curve 2 (-1) 12748697412909916241).toAffine.Nonsingular r7X5 (-r7Y5) :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num)
      (by simp only [r7X5, r7Y5]; norm_num)
  have h2 : WeierstrassCurve.Affine.Point.some r7X4 r7Y4 r7Nonsing4 +
      .some r7X5 (-r7Y5) hneg5 = .some r7S45X r7S45Y r7NonsingS45 :=
    add_some_eq_some_r7 r7Lam45 r7Nonsing4 hneg5 r7NonsingS45
      (by simp only [r7X4, r7X5]; norm_num)
      (by simp only [r7Lam45, r7X4, r7X5, r7Y4, r7Y5]; norm_num)
      (by simp only [r7S45X, r7Lam45, r7X4, r7X5]; norm_num)
      (by simp only [r7S45Y, r7Lam45, r7X4, r7S45X, r7Y4]; norm_num)
  have h3 : WeierstrassCurve.Affine.Point.some r7S45X r7S45Y r7NonsingS45 +
      .some r7X7 r7Y7 r7Nonsing7 = .some r7R7X r7R7Y r7NonsingR7 :=
    add_some_eq_some_r7 r7LamS7 r7NonsingS45 r7Nonsing7 r7NonsingR7
      (by simp only [r7S45X, r7X7]; norm_num)
      (by simp only [r7LamS7, r7S45X, r7X7, r7S45Y, r7Y7]; norm_num)
      (by simp only [r7R7X, r7LamS7, r7S45X, r7X7]; norm_num)
      (by simp only [r7R7Y, r7LamS7, r7S45X, r7R7X, r7S45Y]; norm_num)
  rw [sub_eq_add_neg, r7_neg_P5]
  change (2 : ℕ) • WeierstrassCurve.Affine.Point.some r7Q7X r7Q7Y r7NonsingQ7 =
    (WeierstrassCurve.Affine.Point.some r7X4 r7Y4 r7Nonsing4 + .some r7X5 (-r7Y5) hneg5) +
      .some r7X7 r7Y7 r7Nonsing7
  rw [h1, h2, h3]

private noncomputable def charsR7 :
    Fin 9 → ((curve 2 (-1) 12748697412909916241).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 (-1) 12748697412909916241,
    zeroPrimeChar 2 (-1) 12748697412909916241 3,
    zeroPrimeChar 2 (-1) 12748697412909916241 17,
    zeroPrimeChar 2 (-1) 12748697412909916241 179,
    zeroPrimeChar 2 (-1) 12748697412909916241 1549,
    zeroPrimeChar 2 (-1) 12748697412909916241 1609,
    zeroPrimeChar 2 (-1) 12748697412909916241 15121,
    posPrimeChar 2 (-1) 12748697412909916241 1549,
    posPrimeChar 2 (-1) 12748697412909916241 15121]

private def matAR7 : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0, 0, 1, 1;
     0, 1, 1, 1, 1, 1, 1, 0, 0;
     1, 1, 0, 0, 0, 1, 0, 0, 0;
     1, 0, 1, 1, 0, 0, 0, 1, 1;
     1, 1, 1, 1, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 1, 0, 0, 0, 1, 0, 1;
     0, 0, 0, 0, 0, 1, 1, 1, 0]

private def matBR7 : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  !![0, 0, 1, 1, 1, 1, 1, 0, 0;
     1, 0, 1, 1, 1, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 1, 1;
     1, 0, 0, 0, 1, 0, 0, 1, 1;
     1, 1, 0, 1, 0, 1, 0, 0, 1;
     1, 0, 1, 0, 0, 1, 1, 0, 0;
     1, 0, 1, 0, 0, 0, 1, 0, 1;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0]

private lemma r7_halvedBasis_rank_bound (hn : 0 < 12748697412909916241) :
    LinearIndependent ℤ r7HalvedBasis ∧
      (∀ j : Fin 7, ¬ IsOfFinAddOrder (r7HalvedBasis j)) ∧
      7 ≤ mordellWeilRank 2 (-1) 12748697412909916241 ∧
      7 ≤ selmerRank isRationalCosine_twoPiDivThree hn := by
  refine rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn
    r7HalvedBasis charsR7 matAR7 matBR7 ?_ ?_ ?_ (matrix_mul_eq_one_r7 matAR7 matBR7 (by decide))
  · intro l
    fin_cases l
    · exact eval_tor0_zeroSign_r7 hn
    · exact eval_tor0_zeroPrime_r7 hn 1 1
    · exact eval_tor0_zeroPrime_r7 hn 0 3
    · exact eval_tor0_zeroPrime_r7 hn 0 3
    · exact eval_tor0_zeroPrime_r7 hn 0 3
    · exact eval_tor0_zeroPrime_r7 hn 0 3
    · exact eval_tor0_zeroPrime_r7 hn 0 3
    · exact eval_tor0_posPrime_r7 hn 1 24690827784848127
    · exact eval_tor0_posPrime_r7 hn 1 2529336170804163
  · intro l
    fin_cases l
    · exact eval_torPos_zeroSign_r7 hn
    · exact eval_torPos_zeroPrime_r7 hn 1 12748697412909916241
    · exact eval_torPos_zeroPrime_r7 hn 1 2249770131689985219
    · exact eval_torPos_zeroPrime_r7 hn 1 213665319769439937
    · exact eval_torPos_zeroPrime_r7 hn 1 24690827784848127
    · exact eval_torPos_zeroPrime_r7 hn 1 23770100832025947
    · exact eval_torPos_zeroPrime_r7 hn 1 2529336170804163
    · exact eval_torPos_posPrime_r7 hn 0 12
    · exact eval_torPos_posPrime_r7 hn 0 12
  · intro j l
    fin_cases j
    · fin_cases l
      · exact eval_zeroSign_neg_r7 hn r7Nonsing1
          (by simp only [r7X1]; norm_num)
          (by simp only [r7Y1]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing1 1 (-1159401544529792900) 0 (1)
          (by simp only [r7Y1]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X1]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing1 2 (-12035310150828300) 0 (1)
          (by simp only [r7Y1]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X1]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing1 2 (-108554808950700) 0 (1)
          (by simp only [r7Y1]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X1]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing1 0 (-3478204633589378700) 0 (1)
          (by simp only [r7Y1]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X1]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing1 1 (-2161718230944300) 0 (1)
          (by simp only [r7Y1]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X1]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing1 0 (-3478204633589378700) 0 (1)
          (by simp only [r7Y1]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X1]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing1 0 (-41724296872319127423) 0 (1)
          (by simp only [r7Y1]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X1]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing1 0 (-41724296872319127423) 0 (1)
          (by simp only [r7Y1]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X1]; norm_num)
    · fin_cases l
      · exact eval_zeroSign_neg_r7 hn r7Nonsing2
          (by simp only [r7X2]; norm_num)
          (by simp only [r7Y2]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing2 0 (-11685945449719133341) 0 (1)
          (by simp only [r7Y2]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X2]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing2 1 (-687408555865831373) 0 (1)
          (by simp only [r7Y2]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X2]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing2 1 (-65284611450944879) 0 (1)
          (by simp only [r7Y2]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X2]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing2 2 (-4870359497941) 0 (1)
          (by simp only [r7Y2]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X2]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing2 0 (-11685945449719133341) 0 (1)
          (by simp only [r7Y2]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X2]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing2 2 (-51109640701) 0 (1)
          (by simp only [r7Y2]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X2]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing2 1 (-32235014647158736) 0 (1)
          (by simp only [r7Y2]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X2]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing2 1 (-3302165047843984) 0 (1)
          (by simp only [r7Y2]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X2]; norm_num)
    · fin_cases l
      · exact eval_zeroSign_neg_r7 hn r7Nonsing3
          (by simp only [r7X3]; norm_num)
          (by simp only [r7Y3]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing3 3
          (-243488131550196286303101557740376350352203)
          0 (575598836877796985970025)
          (by simp only [r7Y3]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X3]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing3 1
          (-386716444226782337069631885822950674088793)
          0 (575598836877796985970025)
          (by simp only [r7Y3]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X3]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing3 1
          (-36727260066230724749629843904972969047539)
          0 (575598836877796985970025)
          (by simp only [r7Y3]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X3]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing3 0
          (-6574179551855299730183742058990161459509481)
          0 (575598836877796985970025)
          (by simp only [r7Y3]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X3]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing3 1
          (-4085879149692541783830790589801219055009)
          0 (575598836877796985970025)
          (by simp only [r7Y3]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X3]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing3 0
          (-6574179551855299730183742058990161459509481)
          0 (575598836877796985970025)
          (by simp only [r7Y3]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X3]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing3 0
          (-28588585759589081706003567769720986119537556)
          0 (575598836877796985970025)
          (by simp only [r7Y3]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X3]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing3 0
          (-28588585759589081706003567769720986119537556)
          0 (575598836877796985970025)
          (by simp only [r7Y3]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X3]; norm_num)
    · fin_cases l
      · exact eval_zeroSign_nonneg_r7 hn r7Nonsing4
          (by simp only [r7X4]; norm_num)
          (by simp only [r7Y4]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing4 0
          (2582493196592574693159131199086103504610591321)
          2 (7187468893829961913701316)
          (by simp only [r7Y4]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X4]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing4 0
          (2582493196592574693159131199086103504610591321)
          0 (64687220044469657223311844)
          (by simp only [r7Y4]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X4]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing4 0
          (2582493196592574693159131199086103504610591321)
          0 (64687220044469657223311844)
          (by simp only [r7Y4]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X4]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing4 2
          (1076307460317210292551820724875126543921)
          0 (64687220044469657223311844)
          (by simp only [r7Y4]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X4]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing4 0
          (2582493196592574693159131199086103504610591321)
          0 (64687220044469657223311844)
          (by simp only [r7Y4]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X4]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing4 0
          (2582493196592574693159131199086103504610591321)
          0 (64687220044469657223311844)
          (by simp only [r7Y4]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X4]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing4 1
          (70019246032782637173810015528261516217441)
          0 (64687220044469657223311844)
          (by simp only [r7Y4]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X4]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing4 0
          (108459812104780304982231714053277088620816109)
          0 (64687220044469657223311844)
          (by simp only [r7Y4]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X4]; norm_num)
    · fin_cases l
      · exact eval_zeroSign_nonneg_r7 hn r7Nonsing5
          (by simp only [r7X5]; norm_num)
          (by simp only [r7Y5]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing5 0
          (937805074272703399240860666902959419125740930561)
          0 (18861375626453019864153493504)
          (by simp only [r7Y5]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X5]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing5 0
          (937805074272703399240860666902959419125740930561)
          0 (18861375626453019864153493504)
          (by simp only [r7Y5]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X5]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing5 0
          (937805074272703399240860666902959419125740930561)
          0 (18861375626453019864153493504)
          (by simp only [r7Y5]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X5]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing5 0
          (937805074272703399240860666902959419125740930561)
          0 (18861375626453019864153493504)
          (by simp only [r7Y5]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X5]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing5 0
          (937805074272703399240860666902959419125740930561)
          0 (18861375626453019864153493504)
          (by simp only [r7Y5]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X5]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7Nonsing5 2
          (4101583444821273546668695667802506769121)
          0 (18861375626453019864153493504)
          (by simp only [r7Y5]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X5]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing5 0
          (216431162314052103965372508293681951813208135169)
          0 (18861375626453019864153493504)
          (by simp only [r7Y5]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X5]; norm_num)
      · exact eval_posPrime_div_r7 hn r7Nonsing5 1
          (14313283666030824943150089828297199379221489)
          0 (18861375626453019864153493504)
          (by simp only [r7Y5]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7X5]; norm_num)
    · fin_cases l
      · exact eval_zeroSign_nonneg_r7 hn r7NonsingQ6
          (by simp only [r7Q6X]; norm_num)
          (by simp only [r7Q6Y]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ6 0
          (6695158602283661974536927765625)
          0 (47989036096)
          (by simp only [r7Q6Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q6X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ6 1
          (393832858957862469090407515625)
          0 (47989036096)
          (by simp only [r7Q6Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q6X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ6 0
          (6695158602283661974536927765625)
          0 (47989036096)
          (by simp only [r7Q6Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q6X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ6 0
          (6695158602283661974536927765625)
          0 (47989036096)
          (by simp only [r7Q6Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q6X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ6 0
          (6695158602283661974536927765625)
          0 (47989036096)
          (by simp only [r7Q6Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q6X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ6 1 (442772210983642746811515625) 0 (47989036096)
          (by simp only [r7Q6Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q6X]; norm_num)
      · exact eval_posPrime_div_r7 hn r7NonsingQ6 0
          (4859765501308314613879870860217)
          0 (47989036096)
          (by simp only [r7Q6Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q6X]; norm_num)
      · exact eval_posPrime_div_r7 hn r7NonsingQ6 1 (321391806184003347257447977) 0 (47989036096)
          (by simp only [r7Q6Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q6X]; norm_num)
    · fin_cases l
      · exact eval_zeroSign_nonneg_r7 hn r7NonsingQ7
          (by simp only [r7Q7X]; norm_num)
          (by simp only [r7Q7Y]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ7 0
          (70173028030353586520894399455111704653665853441)
          0 (193827190169873580027503524)
          (by simp only [r7Q7Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q7X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ7 0
          (70173028030353586520894399455111704653665853441)
          0 (193827190169873580027503524)
          (by simp only [r7Q7Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q7X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ7 0
          (70173028030353586520894399455111704653665853441)
          0 (193827190169873580027503524)
          (by simp only [r7Q7Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q7X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ7 2
          (29246061008707417610017833390546934278041)
          0 (193827190169873580027503524)
          (by simp only [r7Q7Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q7X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ7 1
          (43612820404197381305714356404668554787859449)
          0 (193827190169873580027503524)
          (by simp only [r7Q7Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q7X]; norm_num)
      · exact eval_zeroPrime_div_r7 hn r7NonsingQ7 1
          (4640766353439163185033688212096534928487921)
          0 (193827190169873580027503524)
          (by simp only [r7Q7Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q7X]; norm_num)
      · exact eval_posPrime_div_r7 hn r7NonsingQ7 1
          (40516394729982433535089788057612103899385961)
          0 (193827190169873580027503524)
          (by simp only [r7Q7Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q7X]; norm_num)
      · exact eval_posPrime_div_r7 hn r7NonsingQ7 2
          (274486623269437526619546187838450799029)
          0 (193827190169873580027503524)
          (by simp only [r7Q7Y]; norm_num) (by norm_num) (by norm_num)
          (by simp only [r7Q7X]; norm_num)

private lemma linearIndependent_and_infOrder_of_halved_seven {G : Type*} [AddCommGroup G]
    (P Q : Fin 7 → G)
    (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) (h2 : P 2 = Q 2) (h3 : P 3 = Q 3) (h4 : P 4 = Q 4)
    (h5 : (2 : ℕ) • Q 5 = P 4 + P 5)
    (h6 : (2 : ℕ) • Q 6 = P 3 - P 4 + P 6)
    (hlinQ : LinearIndependent ℤ Q) :
    LinearIndependent ℤ P ∧ ∀ j : Fin 7, ¬ IsOfFinAddOrder (P j) := by
  have hP5 : P 5 = (2 : ℤ) • Q 5 - Q 4 := by
    rw [h4, ← natCast_zsmul] at h5
    exact eq_sub_of_add_eq' h5.symm
  have hP6 : P 6 = (2 : ℤ) • Q 6 - Q 3 + Q 4 := by
    rw [h3, h4, ← natCast_zsmul] at h6
    calc P 6 = ((2 : ℤ) • Q 6) - (Q 3 - Q 4) := eq_sub_of_add_eq' h6.symm
      _ = (2 : ℤ) • Q 6 - Q 3 + Q 4 := by abel
  have hlinP : LinearIndependent ℤ P := by
    rw [Fintype.linearIndependent_iff] at hlinQ ⊢
    intro c hc
    let d : Fin 7 → ℤ := ![c 0, c 1, c 2, c 3 - c 6, c 4 - c 5 + c 6, 2 * c 5, 2 * c 6]
    have hd_sum : ∑ i : Fin 7, d i • Q i = 0 := by
      simp only [Fin.sum_univ_seven] at hc ⊢
      rw [h0, h1, h2, h3, h4, hP5, hP6] at hc
      change c 0 • Q 0 + c 1 • Q 1 + c 2 • Q 2 + (c 3 - c 6) • Q 3 + (c 4 - c 5 + c 6) • Q 4 +
        (2 * c 5) • Q 5 + (2 * c 6) • Q 6 = 0
      rw [← hc]
      simp only [smul_add, smul_sub, sub_smul, add_smul, mul_smul]
      rw [← mul_smul (c 5) 2 (Q 5), mul_comm (c 5) 2, mul_smul 2 (c 5) (Q 5),
          ← mul_smul (c 6) 2 (Q 6), mul_comm (c 6) 2, mul_smul 2 (c 6) (Q 6)]
      abel
    have hd0 := hlinQ d hd_sum
    have hc5 : c 5 = 0 := by have := hd0 5; dsimp [d] at this; omega
    have hc6 : c 6 = 0 := by have := hd0 6; dsimp [d] at this; omega
    have hc3 : c 3 = 0 := by have := hd0 3; dsimp [d] at this; omega
    have hc4 : c 4 = 0 := by have := hd0 4; dsimp [d] at this; omega
    have hc0 : c 0 = 0 := hd0 0
    have hc1 : c 1 = 0 := hd0 1
    have hc2 : c 2 = 0 := hd0 2
    intro i; fin_cases i <;> assumption
  refine ⟨hlinP, fun j hj ↦ ?_⟩
  obtain ⟨a, ha, haP⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hj
  have hsum : ∑ j' : Fin 7, ((Pi.single j a : Fin 7 → ℤ) j') • P j' = 0 := by simp [haP]
  have hzero := (Fintype.linearIndependent_iff.mp hlinP) (Pi.single j a) hsum j
  exact ha (by simpa using hzero)

/-- Full verification of the rank-$7$ $2\pi/3$-congruent number curve
$E_{12748697412909916241, 2\pi/3}$ (Section 4.3): $n = 12748697412909916241$ is squarefree and
$2\pi/3$-congruent, the seven listed points are $\mathbb{Z}$-linearly independent of infinite
order, and $7 \le r_{2\pi/3}(12748697412909916241) \le s_{2\pi/3}(12748697412909916241)$. -/
theorem rank_bound_twoPiDivThree_12748697412909916241 :
    Squarefree 12748697412909916241 ∧
      IsThetaCongruent 2 (-1) 12748697412909916241 ∧
      LinearIndependent ℤ twoPiDivThreePoints12748697412909916241 ∧
      (∀ j : Fin 7, ¬ IsOfFinAddOrder (twoPiDivThreePoints12748697412909916241 j)) ∧
      7 ≤ mordellWeilRank 2 (-1) 12748697412909916241 ∧
      7 ≤ selmerRank isRationalCosine_twoPiDivThree
        (by norm_num : 0 < 12748697412909916241) := by
  have hn : 0 < 12748697412909916241 := by norm_num
  have hcong : IsThetaCongruent 2 (-1) 12748697412909916241 :=
    isThetaCongruent_of_point_r7 hn r7Nonsing1 (by simp only [r7Y1]; norm_num)
  obtain ⟨hlinQ, _, hrk, hsel⟩ := r7_halvedBasis_rank_bound hn
  have h0 : twoPiDivThreePoints12748697412909916241 0 = r7HalvedBasis 0 := by
    rw [show twoPiDivThreePoints12748697412909916241 0 = .some r7X1 r7Y1 r7Nonsing1 from rfl]
    rfl
  have h1 : twoPiDivThreePoints12748697412909916241 1 = r7HalvedBasis 1 := by
    rw [show twoPiDivThreePoints12748697412909916241 1 = .some r7X2 r7Y2 r7Nonsing2 from rfl]
    rfl
  have h2 : twoPiDivThreePoints12748697412909916241 2 = r7HalvedBasis 2 := by
    rw [show twoPiDivThreePoints12748697412909916241 2 = .some r7X3 r7Y3 r7Nonsing3 from rfl]
    rfl
  have h3 : twoPiDivThreePoints12748697412909916241 3 = r7HalvedBasis 3 := by
    rw [show twoPiDivThreePoints12748697412909916241 3 = .some r7X4 r7Y4 r7Nonsing4 from rfl]
    rfl
  have h4 : twoPiDivThreePoints12748697412909916241 4 = r7HalvedBasis 4 := by
    rw [show twoPiDivThreePoints12748697412909916241 4 = .some r7X5 r7Y5 r7Nonsing5 from rfl]
    rfl
  obtain ⟨hlinP, hinf⟩ := linearIndependent_and_infOrder_of_halved_seven
    twoPiDivThreePoints12748697412909916241 r7HalvedBasis h0 h1 h2 h3 h4
    r7_two_nsmul_Q6_eq_P5_add_P6 r7_two_nsmul_Q7_eq_P4_sub_P5_add_P7 hlinQ
  exact ⟨squarefree_twoPiDivThree_12748697412909916241, hcong, hlinP, hinf, hrk, hsel⟩

end Curve12748697412909916241

/-! ### Bundled existence of high-rank $2\pi/3$-congruent number curves (Ranks 3–7) -/

section Summary

/-- For each rank threshold $k \in \{3, 4, 5, 6, 7\}$, there exists a positive squarefree
$2\pi/3$-congruent integer $n$ whose curve $E_{n, 2\pi/3}$ satisfies
$k \le r_{2\pi/3}(n) \le s_{2\pi/3}(n)$ (Section 4.3 and Table 6 of `arXiv:1102.4291v2`). -/
theorem exists_twoPiDivThree_highRank_curves :
    ∀ k ∈ ({3, 4, 5, 6, 7} : Finset ℕ), ∃ (n : ℕ) (hn : 0 < n),
      Squarefree n ∧ IsThetaCongruent 2 (-1) n ∧
        k ≤ mordellWeilRank 2 (-1) n ∧
        k ≤ selmerRank isRationalCosine_twoPiDivThree hn := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hsf, hcong, _, _, hrk, hsel⟩ := rank_bound_twoPiDivThree_221
    exact ⟨221, by norm_num, hsf, hcong, hrk, hsel⟩
  · obtain ⟨hsf, hcong, _, _, hrk, hsel⟩ := rank_bound_twoPiDivThree_12710
    exact ⟨12710, by norm_num, hsf, hcong, hrk, hsel⟩
  · obtain ⟨hsf, hcong, _, _, hrk, hsel⟩ := rank_bound_twoPiDivThree_16470069
    exact ⟨16470069, by norm_num, hsf, hcong, hrk, hsel⟩
  · obtain ⟨hsf, hcong, _, _, hrk, hsel⟩ := rank_bound_twoPiDivThree_456249066
    exact ⟨456249066, by norm_num, hsf, hcong, hrk, hsel⟩
  · obtain ⟨hsf, hcong, _, _, hrk, hsel⟩ := rank_bound_twoPiDivThree_12748697412909916241
    exact ⟨12748697412909916241, by norm_num, hsf, hcong, hrk, hsel⟩

end Summary

end Papers.arxiv_1102_4291

end
