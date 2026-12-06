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

public import Papers.arxiv_1102_4291.ParametricFamilies

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.TwoTorsion

/-!
# Section 3.3 Quartic Subfamily with Rank $\ge 4$ for $2\pi/3$-Congruent Number Curves

This module formalizes Section 3.3 of Ali S. Janfada, Sajad Salami, Andrej Dujella, and
Juan C. Peral, *On the high rank $\pi/3$ and $2\pi/3$-congruent number elliptic curves*
(`arXiv:1102.4291v2`), completely under standard Lean axioms:

1. **Quartic Eq. (3.1)**: the fourth point $(x_4(w), y_4(w, z))$ on the Section 3.2.3 curve
   `family3Curve w` cut out by $25w^4 - 26w^3 + 699w^2 - 3770w + 13300 = z^2$.
2. **Birational equivalence with $E_Q$**: explicit rational inverse maps `quarticToElliptic` and
   `ellipticToQuartic` between Eq. (3.1) and
   $E_Q : Y^2 = X^3 + X^2 - 17220X - 352800 = (X + 120)(X + 21)(X - 140)$, matching both paper
   generator pairs $(315/74, 695275/5476) \leftrightarrow [255, 3450]$ and
   $(8, -342) \leftrightarrow [-22, 126]$.
3. **Rank $\ge 2$ of $E_Q$ and infinitude of rational parameters**: unconditional full-$2$-torsion
   $2$-descent on $E_Q$ proving $[255, 3450]$ and $[-22, 126]$ are $\mathbb{Z}$-linearly
   independent of infinite order (`2 ≤ Module.finrank ℤ quarticEllipticCurve.toAffine.Point`),
   yielding infinitely many rational solutions $(w, z)$ to Eq. (3.1) with $n_3(w) \neq 0$.
4. **Rank-$\ge 4$ specialization**: at $(w, z) = (8, -342)$, scaling yields the squarefree
   $2\pi/3$-congruent number curve $E_{226226, 2\pi/3}$ ($226226 = 2 \cdot 7 \cdot 11 \cdot 13
   \cdot 113$) with four $\mathbb{Z}$-linearly independent points of infinite order and
   $4 \le r_{2\pi/3}(226226) \le s_{2\pi/3}(226226)$.

## Main declarations

* `Papers.arxiv_1102_4291.quarticPoly`, `family3Point4X`, `family3Point4Y`,
  `family3_fourthPoint_equation`: Section 3.3 fourth point and Eq. (3.1).
* `Papers.arxiv_1102_4291.quarticEllipticCurve`, `quarticToElliptic`, `ellipticToQuartic`,
  `quarticToElliptic_mem`, `ellipticToQuartic_mem`, `ellipticToQuartic_quarticToElliptic`,
  `quarticToElliptic_ellipticToQuartic`, `quartic_birational_generators`: explicit birational
  equivalence with $E_Q$.
* `Papers.arxiv_1102_4291.quarticEllipticGenerators`, `rank_bound_quarticEllipticCurve`,
  `infinite_quartic_solutions`: rank $\ge 2$ of $E_Q$ and infinitude of Eq. (3.1) solutions.
* `Papers.arxiv_1102_4291.family3PointsAt8`, `rank_bound_family3_at_8`: rank $\ge 4$ at
  $(w, z) = (8, -342)$ ($n = 226226$).

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`), Section 3.3 (lines 384–400).
-/

public section

open WeierstrassCurve Polynomial

namespace Papers.arxiv_1102_4291

private local instance instFactPrime2QS : Fact (Nat.Prime 2) := ⟨by norm_num⟩
private local instance instFactPrime3QS : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private local instance instFactPrime5QS : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private local instance instFactPrime7QS : Fact (Nat.Prime 7) := ⟨by norm_num⟩
private local instance instFactPrime11QS : Fact (Nat.Prime 11) := ⟨by norm_num⟩
private local instance instFactPrime113QS : Fact (Nat.Prime 113) := ⟨by norm_num⟩

section QuarticHelpers

private noncomputable abbrev muQS {n : ℕ} (hn : 0 < n) :=
  @WeierstrassCurve.Affine.μ ℚ _ (curve 2 (-1) n).toAffine _
    instDecidableEqRat (isElliptic_curve isRationalCosine_twoPiDivThree hn)

private lemma matrix_mul_eq_one_qs {k : ℕ} (A B : Matrix (Fin k) (Fin k) (ZMod 2))
    (h : ∀ i j : Fin k, ∑ l : Fin k, A i l * B l j = if i = j then 1 else 0) : A * B = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact h i j

private lemma eval_tor0_zsign_qs {n : ℕ} (hn : 0 < n) {v : ZMod 2}
    (hv : (1 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muQS hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v :=
  (toAdd_zeroSignChar_mu_torsionOrigin isRationalCosine_twoPiDivThree hn).trans hv

private lemma eval_tor0_zp_qs {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muQS hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionOrigin p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) ^ 2 - (-1 : ℤ) ^ 2).natAbs = 3 := by decide
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_tor0_pp_qs {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 * n = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muQS hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionOrigin p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs * n = 3 * n := by simp
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_torPos_zsign_qs {n : ℕ} (hn : 0 < n) {v : ZMod 2}
    (hv : (0 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muQS hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v :=
  (toAdd_zeroSignChar_mu_torsionPos isRationalCosine_twoPiDivThree hn).trans hv

private lemma eval_torPos_zp_qs {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 * n = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muQS hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionPos p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs * n = 3 * n := by simp
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_torPos_pp_qs {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 12 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muQS hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionPos p isRationalCosine_twoPiDivThree hn]
  have heq : 2 * 2 * (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs = 12 := by decide
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_zsign_neg_qs {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) {v : ZMod 2}
    (hx : x < 0 := by norm_num) (hy : y ≠ 0 := by norm_num) (hv : (1 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muQS hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_twoPiDivThree hn hns hy]
  simp [hx, hv]

private lemma eval_zsign_nonneg_qs {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) {v : ZMod 2}
    (hx : ¬ x < 0 := by norm_num) (hy : y ≠ 0 := by norm_num)
    (hv : (0 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muQS hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_twoPiDivThree hn hns hy]
  simp [hx, hv]

private lemma eval_zp_div_qs {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) (ea : ℕ) (ma : ℤ) (eb : ℕ) (mb : ℤ)
    {v : ZMod 2} (hy : y ≠ 0 := by norm_num)
    (hma : ma % (p : ℤ) ≠ 0 := by norm_num) (hmb : mb % (p : ℤ) ≠ 0 := by norm_num)
    (hx : x = (((p : ℤ) ^ ea * ma : ℤ) : ℚ) / (((p : ℤ) ^ eb * mb : ℤ) : ℚ) := by norm_num)
    (hv : ((ea + eb : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muQS hn (Multiplicative.ofAdd (.some x y hns)))) = v :=
  (toAdd_zeroPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    rfl rfl hma hmb hx).trans hv

private lemma eval_pp_div_qs {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) (ea : ℕ) (ma : ℤ) (eb : ℕ) (mb : ℤ)
    {v : ZMod 2} (hy : y ≠ 0 := by norm_num)
    (hma : ma % (p : ℤ) ≠ 0 := by norm_num) (hmb : mb % (p : ℤ) ≠ 0 := by norm_num)
    (hx : x - ((2 : ℚ) - (-1 : ℤ)) * (n : ℕ) =
      (((p : ℤ) ^ ea * ma : ℤ) : ℚ) / (((p : ℤ) ^ eb * mb : ℤ) : ℚ) := by norm_num)
    (hv : ((ea + eb : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muQS hn (Multiplicative.ofAdd (.some x y hns)))) = v :=
  (toAdd_posPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    rfl rfl hma hmb hx).trans hv

end QuarticHelpers

/-! ### Section 3.3: Quartic Eq. (3.1), birational curve $E_Q$, and rank-$\ge 4$ subfamily -/

section SubfamilyRankFour

/-- Quartic polynomial $Q(w) = 25w^4 - 26w^3 + 699w^2 - 3770w + 13300$ in Eq. (3.1)
(Section 3.3 of `arXiv:1102.4291v2`). -/
@[expose]
def quarticPoly {K : Type*} [CommRing K] (w : K) : K :=
  25 * w ^ 4 - 26 * w ^ 3 + 699 * w ^ 2 - 3770 * w + 13300

/-- Fourth generator $x$-coordinate $x_4(w)$ on `family3Curve w` (Section 3.3). -/
@[expose]
def family3Point4X {K : Type*} [Field K] (w : K) : K :=
  -(1 / 4 : K) * (-5 + w) ^ 2 * (-2 + w) ^ 2 * (4 + w) ^ 2 * (25 + w) ^ 2 *
    (31 - 4 * w + w ^ 2) * (100 - 10 * w + 7 * w ^ 2)

/-- Fourth generator $y$-coordinate $y_4(w, z)$ on `family3Curve w` when $Q(w) = z^2$. -/
@[expose]
def family3Point4Y {K : Type*} [Field K] (w z : K) : K :=
  (1 / 8 : K) * (-5 + w) ^ 2 * (-2 + w) ^ 2 * (4 + w) ^ 2 * (25 + w) ^ 2 *
    (31 - 4 * w + w ^ 2) ^ 2 * (100 - 10 * w + 7 * w ^ 2) ^ 2 * z

/-- Whenever $(w, z)$ satisfies Eq. (3.1) ($Q(w) = z^2$), `(family3Point4X w, family3Point4Y w z)`
lies on `family3Curve w` (`y^2 = x^3 + A_3 x^2 + B_3 x`). -/
theorem family3_fourthPoint_equation {K : Type*} [Field K] [CharZero K] {w z : K}
    (hq : quarticPoly w = z ^ 2) :
    (family3Curve w).toAffine.Equation (family3Point4X w) (family3Point4Y w z) := by
  rw [family3Curve_def, equation_twistCurve_iff, family3Param_def, family3Point4X, family3Point4Y]
  rw [quarticPoly] at hq
  linear_combination
    ((1 / 64 : K) * (-5 + w) ^ 4 * (-2 + w) ^ 4 * (4 + w) ^ 4 * (25 + w) ^ 4 *
      (31 - 4 * w + w ^ 2) ^ 4 * (100 - 10 * w + 7 * w ^ 2) ^ 4) * (-hq)

/-- The elliptic curve $E_Q : Y^2 = X^3 + X^2 - 17220 X - 352800 = (X + 120)(X + 21)(X - 140)$
birational to the quartic Eq. (3.1) (Section 3.3 of `arXiv:1102.4291v2`). -/
@[expose]
def quarticEllipticCurve : WeierstrassCurve ℚ :=
  ⟨0, 1, 0, -17220, -352800⟩

instance isCharNeTwoNF_quarticEllipticCurve : quarticEllipticCurve.IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

/-- `quarticEllipticCurve` is elliptic over $\mathbb{Q}$. -/
instance isElliptic_quarticEllipticCurve : quarticEllipticCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  simp only [Δ, b₂, b₄, b₆, b₈, quarticEllipticCurve]
  norm_num

/-- Affine equation equivalence for `quarticEllipticCurve`. -/
theorem equation_quarticEllipticCurve_iff (X Y : ℚ) :
    quarticEllipticCurve.toAffine.Equation X Y ↔
      Y ^ 2 = X ^ 3 + X ^ 2 - 17220 * X - 352800 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [quarticEllipticCurve]
  constructor <;> intro h <;> linear_combination h

/-- Factored cubic polynomial of `quarticEllipticCurve`: $(X + 120)(X + 21)(X - 140)$. -/
theorem f_quarticEllipticCurve_eq :
    quarticEllipticCurve.toAffine.f =
      (Polynomial.X + Polynomial.C 120) * (Polynomial.X + Polynomial.C 21) *
        (Polynomial.X - Polynomial.C 140) := by
  simp only [WeierstrassCurve.Affine.f, quarticEllipticCurve, map_neg, map_ofNat, map_one]
  ring

/-- Forward birational map from the quartic $Q(w) = z^2$ to $E_Q$. -/
@[expose]
def quarticToElliptic (w z : ℚ) : ℚ × ℚ :=
  ((50 * w ^ 2 - 26 * w + 10 * z + 230) / 9,
   (500 * w ^ 3 - 390 * w ^ 2 + 6990 * w - 18850 + (100 * w - 26) * z) / 27)

/-- Inverse birational map from $E_Q$ (on $50 X + 2568 \neq 0$) back to $Q(w) = z^2$. -/
@[expose]
def ellipticToQuartic (X Y : ℚ) : ℚ × ℚ :=
  let w : ℚ := (15 * Y + 13 * X + 10140) / (50 * X + 2568)
  (w, (9 * X - 50 * w ^ 2 + 26 * w - 230) / 10)

/-- `quarticToElliptic` maps every solution of Eq. (3.1) onto `quarticEllipticCurve`. -/
theorem quarticToElliptic_mem {w z : ℚ} (hq : quarticPoly w = z ^ 2) :
    quarticEllipticCurve.toAffine.Equation
      (quarticToElliptic w z).1 (quarticToElliptic w z).2 := by
  rw [equation_quarticEllipticCurve_iff, quarticToElliptic]
  rw [quarticPoly] at hq
  linear_combination
    ((1000 / 729 : ℚ) * z + (5000 / 729) * w ^ 2 - (2600 / 729) * w + 69224 / 729) * hq

/-- `ellipticToQuartic` maps every point of `quarticEllipticCurve` with $50 X + 2568 \neq 0$ onto
a solution of Eq. (3.1). -/
theorem ellipticToQuartic_mem {X Y : ℚ}
    (hE : quarticEllipticCurve.toAffine.Equation X Y) (hd : 50 * X + 2568 ≠ 0) :
    quarticPoly (ellipticToQuartic X Y).1 = (ellipticToQuartic X Y).2 ^ 2 := by
  rw [equation_quarticEllipticCurve_iff] at hE
  dsimp only [ellipticToQuartic, quarticPoly]
  set w : ℚ := (15 * Y + 13 * X + 10140) / (50 * X + 2568)
  have hw : w * (50 * X + 2568) = 15 * Y + 13 * X + 10140 := div_mul_cancel₀ _ hd
  apply mul_left_cancel₀ hd
  linear_combination
    ((9 / 50 : ℚ) * (w * (50 * X + 2568) + (15 * Y + 13 * X + 10140)) -
      (18252 / 5 : ℚ) - (117 / 25 : ℚ) * X) * hw + (81 / 2 : ℚ) * hE

/-- `ellipticToQuartic` is a left inverse to `quarticToElliptic` whenever the denominator is
nonzero. -/
theorem ellipticToQuartic_quarticToElliptic {w z : ℚ}
    (hd : 50 * (quarticToElliptic w z).1 + 2568 ≠ 0) :
    ellipticToQuartic (quarticToElliptic w z).1 (quarticToElliptic w z).2 = (w, z) := by
  have hw : (ellipticToQuartic (quarticToElliptic w z).1 (quarticToElliptic w z).2).1 = w := by
    dsimp only [ellipticToQuartic, quarticToElliptic] at hd ⊢
    rw [div_eq_iff hd]
    ring
  refine Prod.ext hw ?_
  dsimp only [ellipticToQuartic]
  rw [show (15 * (quarticToElliptic w z).2 + 13 * (quarticToElliptic w z).1 + 10140) /
      (50 * (quarticToElliptic w z).1 + 2568) = w from hw]
  dsimp only [quarticToElliptic]
  ring

/-- `quarticToElliptic` is a left inverse to `ellipticToQuartic` whenever $50 X + 2568 \neq 0$. -/
theorem quarticToElliptic_ellipticToQuartic {X Y : ℚ} (hd : 50 * X + 2568 ≠ 0) :
    quarticToElliptic (ellipticToQuartic X Y).1 (ellipticToQuartic X Y).2 = (X, Y) := by
  refine Prod.ext ?_ ?_
  · dsimp only [quarticToElliptic, ellipticToQuartic]; ring
  · dsimp only [quarticToElliptic, ellipticToQuartic]
    set w : ℚ := (15 * Y + 13 * X + 10140) / (50 * X + 2568)
    have hw : w * (50 * X + 2568) = 15 * Y + 13 * X + 10140 := div_mul_cancel₀ _ hd
    linear_combination (1 / 15 : ℚ) * hw

/-- Exact match of both Section 3.3 generator pairs under the birational equivalence:
$(315/74, 695275/5476) \leftrightarrow (255, 3450)$ and $(8, -342) \leftrightarrow (-22, 126)$. -/
theorem quartic_birational_generators :
    quarticPoly (315 / 74 : ℚ) = (695275 / 5476 : ℚ) ^ 2 ∧
      quarticPoly (8 : ℚ) = (-342 : ℚ) ^ 2 ∧
      quarticToElliptic (315 / 74) (695275 / 5476) = (255, 3450) ∧
      ellipticToQuartic 255 3450 = (315 / 74, 695275 / 5476) ∧
      quarticToElliptic 8 (-342) = (-22, 126) ∧
      ellipticToQuartic (-22) 126 = (8, -342) := by
  simp only [quarticPoly, quarticToElliptic, ellipticToQuartic]
  norm_num

/-- The two explicit generators $[255, 3450]$ and $[-22, 126]$ on `quarticEllipticCurve`. -/
@[expose]
def quarticEllipticGenerators : Fin 2 → quarticEllipticCurve.toAffine.Point :=
  ![.some 255 3450 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((equation_quarticEllipticCurve_iff 255 3450).mpr (by norm_num))),
    .some (-22) 126 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((equation_quarticEllipticCurve_iff (-22) 126).mpr (by norm_num)))]

/-- Unconditional proof that `quarticEllipticCurve` has rank $\ge 2$ over $\mathbb{Q}$, with
generators $[255, 3450]$ and $[-22, 126]$ $\mathbb{Z}$-linearly independent of infinite order. -/
theorem rank_bound_quarticEllipticCurve :
    LinearIndependent ℤ quarticEllipticGenerators ∧
      (∀ j : Fin 2, ¬ IsOfFinAddOrder (quarticEllipticGenerators j)) ∧
      2 ≤ Module.finrank ℤ quarticEllipticCurve.toAffine.Point := by
  have hT0_ns : quarticEllipticCurve.toAffine.Nonsingular (-120) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((equation_quarticEllipticCurve_iff (-120) 0).mpr (by norm_num))
  have hT1_ns : quarticEllipticCurve.toAffine.Nonsingular (-21) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((equation_quarticEllipticCurve_iff (-21) 0).mpr (by norm_num))
  have hT2_ns : quarticEllipticCurve.toAffine.Nonsingular 140 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((equation_quarticEllipticCurve_iff 140 0).mpr (by norm_num))
  let T₀ : quarticEllipticCurve.toAffine.Point := .some (-120) 0 hT0_ns
  let T₁ : quarticEllipticCurve.toAffine.Point := .some (-21) 0 hT1_ns
  let T₂ : quarticEllipticCurve.toAffine.Point := .some 140 0 hT2_ns
  have h2T0 : (2 : ℕ) • T₀ = 0 := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      (by simp [WeierstrassCurve.Affine.negY, quarticEllipticCurve])
  have h2T1 : (2 : ℕ) • T₁ = 0 := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      (by simp [WeierstrassCurve.Affine.negY, quarticEllipticCurve])
  have h2T2 : (2 : ℕ) • T₂ = 0 := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      (by simp [WeierstrassCurve.Affine.negY, quarticEllipticCurve])
  have hT01 : T₀ + T₁ = T₂ := by
    dsimp only [T₀, T₁, T₂]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num : (-120 : ℚ) ≠ -21)]
    have hsl : quarticEllipticCurve.toAffine.slope (-120) (-21) 0 0 = 0 := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num : (-120 : ℚ) ≠ -21)]; norm_num
    simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, hsl]
    simp only [quarticEllipticCurve]
    constructor <;> norm_num
  have h2T : ∀ R : quarticEllipticCurve.toAffine.Point, (2 : ℕ) • R = 0 →
      ∃ d₀ d₁ : ℤ, (d₀ = 0 ∨ d₀ = 1) ∧ (d₁ = 0 ∨ d₁ = 1) ∧ d₀ • T₀ + d₁ • T₁ + R = 0 := by
    intro R h2R
    cases R with
    | zero =>
      exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simp [← WeierstrassCurve.Affine.Point.zero_def]⟩
    | some x y hns =>
      have hy : y = 0 := WeierstrassCurve.y_eq_zero_of_order_two (by norm_num) hns h2R
      subst hy
      have heq := (equation_quarticEllipticCurve_iff x 0).mp hns.1
      have hfac : (x + 120) * (x + 21) * (x - 140) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp hfac with h1 | hx2
      · rcases mul_eq_zero.mp h1 with hx0 | hx1
        · have hx : x = -120 := by linarith
          subst hx
          exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by simpa [T₀, ← two_nsmul] using h2T0⟩
        · have hx : x = -21 := by linarith
          subst hx
          exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by simpa [T₁, ← two_nsmul] using h2T1⟩
      · have hx : x = 140 := by linarith
        subst hx
        refine ⟨1, 1, Or.inr rfl, Or.inr rfl, ?_⟩
        rw [one_zsmul, one_zsmul, hT01, ← two_nsmul]; exact h2T2
  have hcard2 :
      Nat.card (nsmulAddMonoidHom (α := quarticEllipticCurve.toAffine.Point) 2).ker = 4 := by
    rw [WeierstrassCurve.Affine.card_ker_nsmul_two (W := quarticEllipticCurve.toAffine)]
    have heval : ∀ x : ℚ, quarticEllipticCurve.toAffine.f.eval x = 0 ↔
        x = -120 ∨ x = -21 ∨ x = 140 := by
      intro x
      rw [f_quarticEllipticCurve_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, or_assoc]
      constructor
      · rintro (h | h | h) <;> [left; right; right] <;> [linarith; left; right] <;> linarith
      · rintro (rfl | rfl | rfl) <;> norm_num
    have hroots : {x : ℚ // quarticEllipticCurve.toAffine.f.eval x = 0} ≃ Fin 3 :=
      { toFun := fun x ↦ if x.1 = -120 then 0 else if x.1 = -21 then 1 else 2
        invFun := fun i ↦ match i with
          | 0 => ⟨-120, (heval _).mpr (Or.inl rfl)⟩
          | 1 => ⟨-21, (heval _).mpr (Or.inr (Or.inl rfl))⟩
          | 2 => ⟨140, (heval _).mpr (Or.inr (Or.inr rfl))⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases (heval x).mp hx with rfl | rfl | rfl <;> norm_num
        right_inv := fun i ↦ by fin_cases i <;> norm_num }
    rw [Nat.card_congr hroots, Nat.card_fin]
  have he0 : quarticEllipticCurve.toAffine.f.eval (-120 : ℚ) = 0 := by
    rw [f_quarticEllipticCurve_eq]; simp
  let ev0 := evalRootMHom he0
  let φ : Fin 4 → (quarticEllipticCurve.toAffine.M →* Multiplicative (ZMod 2)) :=
    ![(ratPrimeParityChar 2).comp ev0, (ratPrimeParityChar 3).comp ev0,
      (ratPrimeParityChar 5).comp ev0, (ratPrimeParityChar 11).comp ev0]
  let A : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 1, 1; 0, 0, 0, 1; 0, 1, 1, 0; 1, 0, 0, 0]
  let B : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 0, 1; 1, 1, 1, 0; 1, 1, 0, 0; 0, 1, 0, 0]
  have hev_T0 : ev0 (@WeierstrassCurve.Affine.μ ℚ _ quarticEllipticCurve.toAffine _
      instDecidableEqRat inferInstance (Multiplicative.ofAdd T₀)) =
      QuotientGroup.mk (Units.mk0 (25740 : ℚ) (by norm_num)) := by
    simpa [ev0, T₀] using (evalRootMHom_mu_self he0 hT0_ns).trans (by
      congr 1; apply Units.ext; simp [quarticEllipticCurve]; norm_num)
  have hev_T1 : ev0 (@WeierstrassCurve.Affine.μ ℚ _ quarticEllipticCurve.toAffine _
      instDecidableEqRat inferInstance (Multiplicative.ofAdd T₁)) =
      QuotientGroup.mk (Units.mk0 (99 : ℚ) (by norm_num)) := by
    simpa [ev0, T₁] using (evalRootMHom_mu_of_ne he0 hT1_ns (by norm_num)).trans (by
      congr 1; apply Units.ext; norm_num)
  have hev_G1 : ev0 (@WeierstrassCurve.Affine.μ ℚ _ quarticEllipticCurve.toAffine _
      instDecidableEqRat inferInstance (Multiplicative.ofAdd (quarticEllipticGenerators 0))) =
      QuotientGroup.mk (Units.mk0 (375 : ℚ) (by norm_num)) := by
    change evalRootMHom he0 (@WeierstrassCurve.Affine.μ ℚ _ quarticEllipticCurve.toAffine _
      instDecidableEqRat inferInstance (Multiplicative.ofAdd (.some 255 3450 _))) = _
    exact (evalRootMHom_mu_of_ne he0 _ (by norm_num : (255 : ℚ) ≠ -120)).trans (by
      congr 1; apply Units.ext; norm_num)
  have hev_G2 : ev0 (@WeierstrassCurve.Affine.μ ℚ _ quarticEllipticCurve.toAffine _
      instDecidableEqRat inferInstance (Multiplicative.ofAdd (quarticEllipticGenerators 1))) =
      QuotientGroup.mk (Units.mk0 (98 : ℚ) (by norm_num)) := by
    change evalRootMHom he0 (@WeierstrassCurve.Affine.μ ℚ _ quarticEllipticCurve.toAffine _
      instDecidableEqRat inferInstance (Multiplicative.ofAdd (.some (-22) 126 _))) = _
    exact (evalRootMHom_mu_of_ne he0 _ (by norm_num : (-22 : ℚ) ≠ -120)).trans (by
      congr 1; apply Units.ext; norm_num)
  refine rank_and_linearIndependent_of_fullTwoTorsion quarticEllipticCurve T₀ T₁ h2T hcard2
    quarticEllipticGenerators φ A B ?_ ?_ ?_ (matrix_mul_eq_one_qs A B (by decide))
  · intro l
    fin_cases l
    · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 2 z)) hev_T0).trans
        (toAdd_ratPrimeParityChar_mk_div (p := 2) (a := 25740) (b := 1) (m_a := 6435) (m_b := 1)
          (e_a := 2) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
    · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 3 z)) hev_T0).trans
        (toAdd_ratPrimeParityChar_mk_div (p := 3) (a := 25740) (b := 1) (m_a := 2860) (m_b := 1)
          (e_a := 2) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
    · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 5 z)) hev_T0).trans
        (toAdd_ratPrimeParityChar_mk_div (p := 5) (a := 25740) (b := 1) (m_a := 5148) (m_b := 1)
          (e_a := 1) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
    · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 11 z)) hev_T0).trans
        (toAdd_ratPrimeParityChar_mk_div (p := 11) (a := 25740) (b := 1) (m_a := 2340) (m_b := 1)
          (e_a := 1) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
  · intro l
    fin_cases l
    · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 2 z)) hev_T1).trans
        (toAdd_ratPrimeParityChar_mk_div (p := 2) (a := 99) (b := 1) (m_a := 99) (m_b := 1)
          (e_a := 0) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
    · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 3 z)) hev_T1).trans
        (toAdd_ratPrimeParityChar_mk_div (p := 3) (a := 99) (b := 1) (m_a := 11) (m_b := 1)
          (e_a := 2) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
    · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 5 z)) hev_T1).trans
        (toAdd_ratPrimeParityChar_mk_div (p := 5) (a := 99) (b := 1) (m_a := 99) (m_b := 1)
          (e_a := 0) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
    · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 11 z)) hev_T1).trans
        (toAdd_ratPrimeParityChar_mk_div (p := 11) (a := 99) (b := 1) (m_a := 9) (m_b := 1)
          (e_a := 1) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
  · intro j l
    fin_cases j
    · fin_cases l
      · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 2 z)) hev_G1).trans
          (toAdd_ratPrimeParityChar_mk_div (p := 2) (a := 375) (b := 1) (m_a := 375) (m_b := 1)
            (e_a := 0) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))
      · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 3 z)) hev_G1).trans
          (toAdd_ratPrimeParityChar_mk_div (p := 3) (a := 375) (b := 1) (m_a := 125) (m_b := 1)
            (e_a := 1) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))
      · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 5 z)) hev_G1).trans
          (toAdd_ratPrimeParityChar_mk_div (p := 5) (a := 375) (b := 1) (m_a := 3) (m_b := 1)
            (e_a := 3) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))
      · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 11 z)) hev_G1).trans
          (toAdd_ratPrimeParityChar_mk_div (p := 11) (a := 375) (b := 1) (m_a := 375) (m_b := 1)
            (e_a := 0) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))
    · fin_cases l
      · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 2 z)) hev_G2).trans
          (toAdd_ratPrimeParityChar_mk_div (p := 2) (a := 98) (b := 1) (m_a := 49) (m_b := 1)
            (e_a := 1) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))
      · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 3 z)) hev_G2).trans
          (toAdd_ratPrimeParityChar_mk_div (p := 3) (a := 98) (b := 1) (m_a := 98) (m_b := 1)
            (e_a := 0) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))
      · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 5 z)) hev_G2).trans
          (toAdd_ratPrimeParityChar_mk_div (p := 5) (a := 98) (b := 1) (m_a := 98) (m_b := 1)
            (e_a := 0) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))
      · exact (congrArg (fun z ↦ Multiplicative.toAdd (ratPrimeParityChar 11 z)) hev_G2).trans
          (toAdd_ratPrimeParityChar_mk_div (p := 11) (a := 98) (b := 1) (m_a := 98) (m_b := 1)
            (e_a := 0) (e_b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num))

/-- Because `quarticEllipticCurve` has positive rank ($\ge 2$), there are infinitely many rational
parameters $w \in \mathbb{Q}$ with $n_3(w) \neq 0$ and $z \in \mathbb{Q}$ satisfying Eq. (3.1)
(so `family3Curve w` is an elliptic curve carrying all four explicit rational points). -/
theorem infinite_quartic_solutions :
    Set.Infinite {w : ℚ | family3Param w ≠ 0 ∧ ∃ z : ℚ, quarticPoly w = z ^ 2} := by
  classical
  have hinfG : ¬ IsOfFinAddOrder (quarticEllipticGenerators 0) :=
    rank_bound_quarticEllipticCurve.2.1 0
  have hinj : Function.Injective (fun n : ℕ ↦ n • quarticEllipticGenerators 0) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hadd : (b - a) • quarticEllipticGenerators 0 + a • quarticEllipticGenerators 0 =
          a • quarticEllipticGenerators 0 := by
        rw [← add_nsmul, Nat.sub_add_cancel hlt.le, hab.symm]
      have hsub : (b - a) • quarticEllipticGenerators 0 = 0 :=
        add_eq_right.mp hadd
      exact hinfG (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨b - a, by omega, hsub⟩)
    · have hadd : (a - b) • quarticEllipticGenerators 0 + b • quarticEllipticGenerators 0 =
          b • quarticEllipticGenerators 0 := by
        rw [← add_nsmul, Nat.sub_add_cancel hgt.le, hab]
      have hsub : (a - b) • quarticEllipticGenerators 0 = 0 :=
        add_eq_right.mp hadd
      exact hinfG (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨a - b, by omega, hsub⟩)
  let S_pts : Set quarticEllipticCurve.toAffine.Point :=
    Set.range (fun n : ℕ ↦ n • quarticEllipticGenerators 0)
  have hS_inf : S_pts.Infinite := Set.infinite_range_of_injective hinj
  have hbad_fin : ({P : quarticEllipticCurve.toAffine.Point |
      P = 0 ∨ ∃ x y h, P = .some x y h ∧
        (50 * x + 2568 = 0 ∨ (ellipticToQuartic x y).1 ∈ ({5, 2, -4, -25} : Set ℚ))}).Finite := by
    have h1 : ({0} : Set quarticEllipticCurve.toAffine.Point).Finite := Set.finite_singleton 0
    have h2 : ({P : quarticEllipticCurve.toAffine.Point |
        ∃ x y h, P = .some x y h ∧ 50 * x + 2568 = 0}).Finite := by
      refine Set.Finite.subset (s := ({P | ∃ y h, P = .some (-2568 / 50) y h})) ?_ ?_
      · have hy : Set.Finite {y : ℚ | y ^ 2 = (-2568 / 50) ^ 3 + (-2568 / 50) ^ 2 -
            17220 * (-2568 / 50) - 352800} := by
          let poly : ℚ[X] := X ^ 2 - C ((-2568 / 50) ^ 3 + (-2568 / 50) ^ 2 -
            17220 * (-2568 / 50) - 352800)
          have hne : poly ≠ 0 :=
            (Polynomial.monic_X_pow_sub_C _ (by norm_num : 2 ≠ 0)).ne_zero
          refine (poly.roots.toFinset.finite_toSet).subset fun y hy ↦ ?_
          change y ^ 2 = _ at hy
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot, poly, eval_sub, eval_pow, eval_X, eval_C]
          linarith
        refine (hy.image fun y ↦ if h : quarticEllipticCurve.toAffine.Nonsingular (-2568 / 50) y
            then WeierstrassCurve.Affine.Point.some (-2568 / 50) y h else 0).subset ?_
        rintro P ⟨y, h, rfl⟩
        exact ⟨y, (equation_quarticEllipticCurve_iff _ _).mp h.1, by simp only [h, ↓reduceDIte]⟩
      · rintro P ⟨x, y, h, rfl, hx⟩
        have hx' : x = -2568 / 50 := by linarith
        subst hx'
        exact ⟨y, h, rfl⟩
    have h3 : ({P : quarticEllipticCurve.toAffine.Point |
        ∃ x y h, P = .some x y h ∧ 50 * x + 2568 ≠ 0 ∧
          (ellipticToQuartic x y).1 ∈ ({5, 2, -4, -25} : Set ℚ)}).Finite := by
      have hW_fin : ({5, 2, -4, -25} : Set ℚ).Finite := by simp
      have hWZ :
          ({p : ℚ × ℚ | p.1 ∈ ({5, 2, -4, -25} : Set ℚ) ∧ quarticPoly p.1 = p.2 ^ 2}).Finite := by
        have hbi : (⋃ w₀ ∈ ({5, 2, -4, -25} : Set ℚ),
            {p : ℚ × ℚ | p.1 = w₀ ∧ quarticPoly w₀ = p.2 ^ 2}).Finite := by
          refine Set.Finite.biUnion hW_fin fun w₀ _ ↦ ?_
          let poly : ℚ[X] := X ^ 2 - C (quarticPoly w₀)
          have hne : poly ≠ 0 :=
            (Polynomial.monic_X_pow_sub_C _ (by norm_num : 2 ≠ 0)).ne_zero
          have hzf : {z : ℚ | quarticPoly w₀ = z ^ 2}.Finite := by
            refine (poly.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
            change quarticPoly w₀ = z ^ 2 at hz
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
              Polynomial.IsRoot, poly, eval_sub, eval_pow, eval_X, eval_C]
            linarith
          refine (hzf.image (fun z ↦ (w₀, z))).subset ?_
          rintro ⟨w, z⟩ ⟨hw, hz⟩
          have : w = w₀ := hw
          subst this
          exact ⟨z, hz, rfl⟩
        exact hbi.subset fun ⟨w, z⟩ ⟨hw, hz⟩ ↦ Set.mem_biUnion hw ⟨rfl, hz⟩
      refine (hWZ.image fun wz ↦
        let xy := quarticToElliptic wz.1 wz.2
        if h : quarticEllipticCurve.toAffine.Nonsingular xy.1 xy.2
        then WeierstrassCurve.Affine.Point.some xy.1 xy.2 h else 0).subset ?_
      rintro P ⟨x, y, h, rfl, hne, hw⟩
      refine ⟨ellipticToQuartic x y, ⟨hw, ellipticToQuartic_mem h.1 hne⟩, ?_⟩
      have hinv := quarticToElliptic_ellipticToQuartic (Y := y) hne
      simp only [hinv, h, ↓reduceDIte]
    refine (h1.union (h2.union h3)).subset ?_
    rintro P (rfl | ⟨x, y, h, rfl, hbad⟩)
    · exact Or.inl rfl
    · by_cases h50 : 50 * x + 2568 = 0
      · exact Or.inr (Or.inl ⟨x, y, h, rfl, h50⟩)
      · exact Or.inr (Or.inr ⟨x, y, h, rfl, h50, hbad.resolve_left h50⟩)
  let goodPts := S_pts \ {P : quarticEllipticCurve.toAffine.Point |
      P = 0 ∨ ∃ x y h, P = .some x y h ∧
        (50 * x + 2568 = 0 ∨ (ellipticToQuartic x y).1 ∈ ({5, 2, -4, -25} : Set ℚ))}
  have hgood_inf : goodPts.Infinite := hS_inf.sdiff hbad_fin
  let proj : quarticEllipticCurve.toAffine.Point → ℚ := fun P ↦
    match P with
    | 0 => 0
    | .some x y _ => (ellipticToQuartic x y).1
  have hproj_sub :
      proj '' goodPts ⊆ {w : ℚ | family3Param w ≠ 0 ∧ ∃ z : ℚ, quarticPoly w = z ^ 2} := by
    rintro w ⟨P, ⟨_, hnotbad⟩, rfl⟩
    cases P with
    | zero => exact absurd (Or.inl rfl) hnotbad
    | some x y h =>
      have h50 : 50 * x + 2568 ≠ 0 := fun h0 ↦ hnotbad (Or.inr ⟨x, y, h, rfl, Or.inl h0⟩)
      have hnw : (ellipticToQuartic x y).1 ∉ ({5, 2, -4, -25} : Set ℚ) :=
        fun h0 ↦ hnotbad (Or.inr ⟨x, y, h, rfl, Or.inr h0⟩)
      have hq : quarticPoly (ellipticToQuartic x y).1 = (ellipticToQuartic x y).2 ^ 2 :=
        ellipticToQuartic_mem h.1 h50
      refine ⟨?_, (ellipticToQuartic x y).2, hq⟩
      set w₀ := (ellipticToQuartic x y).1
      rw [family3Param_def]
      have hq1 : 0 < 31 - 4 * w₀ + w₀ ^ 2 := by nlinarith [sq_nonneg (w₀ - 2)]
      have hq2 : 0 < 100 - 10 * w₀ + 7 * w₀ ^ 2 := by nlinarith [sq_nonneg (7 * w₀ - 5)]
      have hq4 : 0 < 1025 - 280 * w₀ + 66 * w₀ ^ 2 - 4 * w₀ ^ 3 + 2 * w₀ ^ 4 := by
        have hcert : 1025 - 280 * w₀ + 66 * w₀ ^ 2 - 4 * w₀ ^ 3 + 2 * w₀ ^ 4 =
            2 * (w₀ ^ 2 - w₀ + 11) ^ 2 + 20 * (w₀ - 59 / 10) ^ 2 + 868 / 10 := by ring
        rw [hcert]; positivity
      have hne5 : -5 + w₀ ≠ 0 := fun h0 ↦ hnw (Or.inl (by linarith))
      have hne2 : -2 + w₀ ≠ 0 := fun h0 ↦ hnw (Or.inr (Or.inl (by linarith)))
      have hne4 : 4 + w₀ ≠ 0 := fun h0 ↦ hnw (Or.inr (Or.inr (Or.inl (by linarith))))
      have hne25 : 25 + w₀ ≠ 0 := fun h0 ↦ hnw (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        right; right; right; linarith)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hne5 hne2) hne4) hne25) hq1.ne') hq2.ne') hq4.ne'
  refine Set.Infinite.mono hproj_sub ?_
  by_contra hfin_img
  rw [Set.not_infinite] at hfin_img
  have hfib : ∀ w ∈ proj '' goodPts, (goodPts ∩ proj ⁻¹' {w}).Finite := by
    intro w _
    let poly : ℚ[X] := X ^ 2 - C (quarticPoly w)
    have hne : poly ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C _ (by norm_num : 2 ≠ 0)).ne_zero
    have hzf : {z : ℚ | quarticPoly w = z ^ 2}.Finite := by
      refine (poly.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
      change quarticPoly w = z ^ 2 at hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot, poly, eval_sub, eval_pow, eval_X, eval_C]
      linarith
    refine (hzf.image fun z ↦
      let xy := quarticToElliptic w z
      if h : quarticEllipticCurve.toAffine.Nonsingular xy.1 xy.2
      then WeierstrassCurve.Affine.Point.some xy.1 xy.2 h else 0).subset ?_
    rintro P ⟨⟨_, hnotbad⟩, hpw⟩
    cases P with
    | zero => exact absurd (Or.inl rfl) hnotbad
    | some x y h =>
      have h50 : 50 * x + 2568 ≠ 0 := fun h0 ↦ hnotbad (Or.inr ⟨x, y, h, rfl, Or.inl h0⟩)
      have hw : (ellipticToQuartic x y).1 = w := hpw
      refine ⟨(ellipticToQuartic x y).2, hw ▸ ellipticToQuartic_mem h.1 h50, ?_⟩
      have hinv := quarticToElliptic_ellipticToQuartic (Y := y) h50
      rw [hw] at hinv
      simp only [hinv, h, ↓reduceDIte]
  have hgood_fin : goodPts.Finite := by
    refine (hfin_img.biUnion hfib).subset fun P hP ↦ ?_
    exact Set.mem_biUnion ⟨P, hP, rfl⟩ ⟨hP, rfl⟩
  exact hgood_inf hgood_fin

/-- The four specialized points on $E_{226226, 2\pi/3}$ obtained from Section 3.3 at
$(w, z) = (8, -342)$ (corresponding to $[-22, 126] \in E_Q(\mathbb{Q})$). -/
@[expose]
def family3PointsAt8 : Fin 4 → (curve 2 (-1) 226226).toAffine.Point :=
  ![.some (-17419402 / 529) (818851249216 / 12167)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 995982 621492768
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 935753 528700445
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (-44044) (-76152076)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num))]

/-- Unconditional rank-$\ge 4$ verification in the Section 3.3 subfamily at $(w, z) = (8, -342)$:
$n_3(8) = 226226 \cdot 2916^2$ with $226226 = 2 \cdot 7 \cdot 11 \cdot 13 \cdot 113$ squarefree,
all four scaled points `family3PointsAt8` match `family3Point1..4` at $(8, -342)$ and are
$\mathbb{Z}$-linearly independent of infinite order, proving
$4 \le r_{2\pi/3}(226226) \le s_{2\pi/3}(226226)$. -/
theorem rank_bound_family3_at_8 :
    Squarefree 226226 ∧
      family3Param (8 : ℚ) = 226226 * 2916 ^ 2 ∧
      family3Point1X (8 : ℚ) / 2916 ^ 2 = -17419402 / 529 ∧
      family3Point2X (8 : ℚ) / 2916 ^ 2 = 995982 ∧
      family3Point3X (8 : ℚ) / 2916 ^ 2 = 935753 ∧
      family3Point4X (8 : ℚ) / 2916 ^ 2 = -44044 ∧
      LinearIndependent ℤ family3PointsAt8 ∧
      (∀ j : Fin 4, ¬ IsOfFinAddOrder (family3PointsAt8 j)) ∧
      4 ≤ mordellWeilRank 2 (-1) 226226 ∧
      4 ≤ selmerRank isRationalCosine_twoPiDivThree (by norm_num : 0 < 226226) := by
  have hsq : Squarefree 226226 := by
    rw [show 226226 = 2 * (7 * (11 * (13 * 113))) by norm_num]
    refine Nat.squarefree_mul_iff.mpr ⟨by norm_num, Nat.prime_two.squarefree, ?_⟩
    refine Nat.squarefree_mul_iff.mpr ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, ?_⟩
    refine Nat.squarefree_mul_iff.mpr ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, ?_⟩
    exact Nat.squarefree_mul_iff.mpr
      ⟨by norm_num, (by norm_num : Nat.Prime 13).squarefree,
        (by norm_num : Nat.Prime 113).squarefree⟩
  refine ⟨hsq, by rw [family3Param_def]; norm_num,
    by rw [family3Point1X_def]; norm_num,
    by rw [family3Point2X_def]; norm_num,
    by rw [family3Point3X_def]; norm_num,
    by simp [family3Point4X]; norm_num, ?_⟩
  have hn : 0 < 226226 := by norm_num
  have h1 : (curve 2 (-1) 226226).toAffine.Nonsingular (-17419402 / 529) (818851249216 / 12167) :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  have h2 : (curve 2 (-1) 226226).toAffine.Nonsingular 995982 621492768 :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  have h3 : (curve 2 (-1) 226226).toAffine.Nonsingular 935753 528700445 :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  have h4 : (curve 2 (-1) 226226).toAffine.Nonsingular (-44044) (-76152076) :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  let φ : Fin 6 → ((curve 2 (-1) 226226).toAffine.M →* Multiplicative (ZMod 2)) :=
    ![zeroSignChar 2 (-1) 226226, zeroPrimeChar 2 (-1) 226226 2, posPrimeChar 2 (-1) 226226 2,
      zeroPrimeChar 2 (-1) 226226 3, posPrimeChar 2 (-1) 226226 7, zeroPrimeChar 2 (-1) 226226 113]
  let A : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![1, 0, 1, 1, 1, 0;
       0, 1, 0, 1, 0, 1;
       1, 1, 0, 0, 1, 1;
       0, 1, 1, 1, 0, 0;
       0, 0, 0, 0, 1, 1;
       1, 0, 1, 0, 1, 0]
  let B : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![0, 1, 0, 1, 1, 1;
       0, 1, 1, 1, 0, 1;
       1, 1, 1, 0, 0, 0;
       1, 0, 0, 0, 0, 1;
       1, 0, 1, 1, 1, 0;
       1, 0, 1, 1, 0, 0]
  exact rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn
    family3PointsAt8 φ A B
    (fun l ↦ by fin_cases l <;> [exact eval_tor0_zsign_qs hn; exact eval_tor0_zp_qs hn 0 3;
      exact eval_tor0_pp_qs hn 1 339339; exact eval_tor0_zp_qs hn 1 1;
      exact eval_tor0_pp_qs hn 1 96954; exact eval_tor0_zp_qs hn 0 3])
    (fun l ↦ by fin_cases l <;> [exact eval_torPos_zsign_qs hn; exact eval_torPos_zp_qs hn 1 339339;
      exact eval_torPos_pp_qs hn 2 3; exact eval_torPos_zp_qs hn 1 226226;
      exact eval_torPos_pp_qs hn 0 12; exact eval_torPos_zp_qs hn 1 6006])
    (fun j l ↦ by
      fin_cases j
      · fin_cases l <;> [exact eval_zsign_neg_qs hn h1;
          exact eval_zp_div_qs hn h1 1 (-8709701) 0 529;
          exact eval_pp_div_qs hn h1 8 (-1470469) 0 529;
          exact eval_zp_div_qs hn h1 0 (-17419402) 0 529;
          exact eval_pp_div_qs hn h1 1 (-53777152) 0 529;
          exact eval_zp_div_qs hn h1 1 (-154154) 0 529]
      · fin_cases l <;> [exact eval_zsign_nonneg_qs hn h2;
          exact eval_zp_div_qs hn h2 1 497991 0 1;
          exact eval_pp_div_qs hn h2 3 39663 0 1;
          exact eval_zp_div_qs hn h2 1 331994 0 1;
          exact eval_pp_div_qs hn h2 0 317304 0 1;
          exact eval_zp_div_qs hn h2 2 78 0 1]
      · fin_cases l <;> [exact eval_zsign_nonneg_qs hn h3;
          exact eval_zp_div_qs hn h3 0 935753 0 1;
          exact eval_pp_div_qs hn h3 0 257075 0 1;
          exact eval_zp_div_qs hn h3 0 935753 0 1;
          exact eval_pp_div_qs hn h3 1 36725 0 1;
          exact eval_zp_div_qs hn h3 1 8281 0 1]
      · fin_cases l <;> [exact eval_zsign_neg_qs hn h4;
          exact eval_zp_div_qs hn h4 2 (-11011) 0 1;
          exact eval_pp_div_qs hn h4 1 (-361361) 0 1;
          exact eval_zp_div_qs hn h4 0 (-44044) 0 1;
          exact eval_pp_div_qs hn h4 1 (-103246) 0 1;
          exact eval_zp_div_qs hn h4 0 (-44044) 0 1])
    (matrix_mul_eq_one_qs A B (by decide))

end SubfamilyRankFour

end Papers.arxiv_1102_4291

end
