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

public import Papers.arxiv_1102_4291.TwoDescentBound

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# High-Rank $2\pi/3$-Congruent Number Elliptic Curves (Ranks 3–6)

This module formalizes the four explicit high-rank $2\pi/3$-congruent number elliptic curves
$E_{n, 2\pi/3} : y^2 = x^3 - 2nx^2 - 3n^2 x$ over $\mathbb{Q}$ (`r = 2`, `s = -1`) for
$n \in \{221, 12710, 16470069, 456249066\}$ from Section 4.3 (Table 6) of Ali S. Janfada,
Sajad Salami, Andrej Dujella, and Juan C. Peral, *On the high rank $\pi/3$ and
$2\pi/3$-congruent number elliptic curves* (`arXiv:1102.4291v2`). (The rank-$7$ curve
$n = 12748697412909916241$ and the combined rank-$3$ through rank-$7$ existence theorem are in
`Papers/arxiv_1102_4291/TwoPiDivThreeRankSeven.lean`.)

For each parameter $n$, we verify squarefreeness via prime factorization, establish the displayed
Weierstrass equation, construct the explicit rational points, prove that $n$ is a
$2\pi/3$-congruent number, and certify $\mathbb{Z}$-linear independence, infinite order, and the
rank bounds $k \le r_{2\pi/3}(n) \le s_{2\pi/3}(n)$ for $k = 3, 4, 5, 6$ via explicit $2$-descent
character matrices over $\mathbb{F}_2$.

## Main declarations

* `Papers.arxiv_1102_4291.squarefree_twoPiDivThree_221`,
  `equation_curve_twoPiDivThree_221`, `twoPiDivThreePoints221`, and
  `rank_bound_twoPiDivThree_221`: rank-$\ge 3$ verification for $E_{221, 2\pi/3}$.
* `Papers.arxiv_1102_4291.squarefree_twoPiDivThree_12710`,
  `equation_curve_twoPiDivThree_12710`, `twoPiDivThreePoints12710`, and
  `rank_bound_twoPiDivThree_12710`: rank-$\ge 4$ verification for $E_{12710, 2\pi/3}$.
* `Papers.arxiv_1102_4291.squarefree_twoPiDivThree_16470069`,
  `equation_curve_twoPiDivThree_16470069`, `twoPiDivThreePoints16470069`, and
  `rank_bound_twoPiDivThree_16470069`: rank-$\ge 5$ verification for $E_{16470069, 2\pi/3}$.
* `Papers.arxiv_1102_4291.squarefree_twoPiDivThree_456249066`,
  `equation_curve_twoPiDivThree_456249066`, `twoPiDivThreePoints456249066`, and
  `rank_bound_twoPiDivThree_456249066`: rank-$\ge 6$ verification for $E_{456249066, 2\pi/3}$.

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`), Section 4.3 and Table 6:
  - Rank 3 (`n = 221`); Rank 4 (`n = 12710`); Rank 5 (`n = 16470069`);
  - Rank 6 (`n = 456249066`; Table 6 label prints `4562490669`, prose prints `456249066`).
-/

public section

open WeierstrassCurve

namespace Papers.arxiv_1102_4291

private local instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
private local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
private local instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
private local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private local instance instFactPrime31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
private local instance instFactPrime37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩
private local instance instFactPrime41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩

/-! ### Reusable helpers for $\theta$-congruence, squarefreeness, and $2$-descent evaluations -/

section Helpers

private lemma isThetaCongruent_of_point {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x₀ y₀ : ℚ}
    (hns : (curve r s n).toAffine.Nonsingular x₀ y₀) (hy₀ : y₀ ≠ 0) :
    IsThetaCongruent r s n := by
  have heq := (equation_curve_factored_iff r s n x₀ y₀).mp hns.1
  have hrq : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
  have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hA : (0 : ℚ) < ((r : ℚ) - s) * n := mul_pos (by exact_mod_cast hrs.r_sub_s_pos) hnq
  have hB : (0 : ℚ) < ((r : ℚ) + s) * n := mul_pos (by exact_mod_cast hrs.r_add_s_pos) hnq
  have hy_abs : 0 < |y₀| := abs_pos.mpr hy₀
  let A : ℚ := ((r : ℚ) - s) * n
  let B : ℚ := ((r : ℚ) + s) * n
  let v : ℚ := (x₀ ^ 2 + A * B) / (2 * |y₀|)
  let u : ℚ := (x₀ ^ 2 - 2 * A * x₀ - A * B) / (2 * |y₀|)
  let w : ℚ := |x₀ ^ 2 + 2 * B * x₀ - A * B| / (2 * |y₀|)
  have hw_nonneg : 0 ≤ w := div_nonneg (abs_nonneg _) (by positivity)
  have hy_sq : |y₀| ^ 2 = y₀ ^ 2 := sq_abs y₀
  have h2y_sq_ne : (2 * |y₀|) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos zero_lt_two hy_abs).ne'
  have hab : (w + u) * (w - u) = 2 * (r : ℚ) * n := by
    have hnum : (x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 - (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2 =
        2 * (r : ℚ) * n * (2 * |y₀|) ^ 2 := by
      dsimp only [A, B]
      linear_combination -8 * (r : ℚ) * n * (hy_sq.trans heq)
    calc (w + u) * (w - u) = w ^ 2 - u ^ 2 := by ring
      _ = ((x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 - (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2) /
            (2 * |y₀|) ^ 2 := by
          dsimp only [w, u]; rw [div_pow, div_pow, sq_abs, sub_div]
      _ = 2 * (r : ℚ) * n := by rw [hnum, mul_div_cancel_right₀ _ h2y_sq_ne]
  have h2rn_pos : (0 : ℚ) < 2 * (r : ℚ) * n := by positivity
  have ha_pos : 0 < w + u := by nlinarith
  have hb_pos : 0 < w - u := by nlinarith
  have hc_pos : 0 < 2 * v := by dsimp only [v]; positivity
  rw [isThetaCongruent_iff]
  refine ⟨hn, w + u, w - u, 2 * v, ha_pos, hb_pos, hc_pos, ?_, hab⟩
  have hr_ne : (r : ℚ) ≠ 0 := hrq.ne'
  have hcos_num : (2 * (x₀ ^ 2 + A * B)) ^ 2 =
      2 * ((x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 + (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2) -
        4 * (s : ℚ) * n * (2 * |y₀|) ^ 2 := by
    dsimp only [A, B]
    linear_combination 16 * (s : ℚ) * n * (hy_sq.trans heq)
  have h2s : 2 * ((s : ℚ) / r) * (w + u) * (w - u) = 4 * (s : ℚ) * n := by
    calc 2 * ((s : ℚ) / r) * (w + u) * (w - u)
        = 2 * ((s : ℚ) / r) * ((w + u) * (w - u)) := by ring
      _ = 2 * ((s : ℚ) / r) * (2 * (r : ℚ) * n) := by rw [hab]
      _ = 4 * (s : ℚ) * n := by field_simp [hr_ne]; ring
  have hsum_sq : (w + u) ^ 2 + (w - u) ^ 2 =
      2 * ((x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 + (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2) /
        (2 * |y₀|) ^ 2 := by
    calc (w + u) ^ 2 + (w - u) ^ 2 = 2 * (w ^ 2 + u ^ 2) := by ring
      _ = 2 * ((x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 + (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2) /
            (2 * |y₀|) ^ 2 := by
          dsimp only [w, u]; rw [div_pow, div_pow, sq_abs]; ring
  have hv_sq : (2 * v) ^ 2 = (2 * (x₀ ^ 2 + A * B)) ^ 2 / (2 * |y₀|) ^ 2 := by
    dsimp only [v]; ring
  rw [hv_sq, hsum_sq, h2s, hcos_num, sub_div, mul_div_cancel_right₀ _ h2y_sq_ne]

private lemma coprime_prod_of_forall_mod_ne_zero {p : ℕ} (hp : Nat.Prime p) :
    ∀ {L : List ℕ}, (∀ q ∈ L, q % p ≠ 0) → Nat.Coprime p L.prod
  | [], _ => Nat.coprime_one_right p
  | q :: _, h => Nat.Coprime.mul_right
      (hp.coprime_iff_not_dvd.mpr (Nat.dvd_iff_mod_eq_zero.not.mpr (h q List.mem_cons_self)))
      (coprime_prod_of_forall_mod_ne_zero hp fun r hr ↦ h r (List.mem_cons_of_mem q hr))

private lemma squarefree_prod_of_primes :
    ∀ {L : List ℕ}, (∀ p ∈ L, Nat.Prime p) → L.Pairwise (· < ·) → Squarefree L.prod
  | [], _, _ => squarefree_one
  | p :: ps, hpr, hpw =>
    have hp : Nat.Prime p := hpr p List.mem_cons_self
    have hcop : Nat.Coprime p ps.prod :=
      coprime_prod_of_forall_mod_ne_zero hp fun q hq hmod ↦ by
        have hlt : p < q := List.rel_of_pairwise_cons hpw hq
        have hqp : Nat.Prime q := hpr q (List.mem_cons_of_mem p hq)
        rcases (Nat.dvd_prime hqp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | hpq
        · exact hp.ne_one h1
        · exact hlt.ne hpq
    Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree,
      squarefree_prod_of_primes (fun q hq ↦ hpr q (List.mem_cons_of_mem p hq)) hpw.of_cons⟩

private lemma equation_twoPiDivThree_of_coeffs {n : ℕ} {a₂ a₄ : ℚ}
    (ha₂ : 2 * (-1 : ℚ) * n = -a₂)
    (ha₄ : ((2 : ℚ) ^ 2 - (-1 : ℚ) ^ 2) * (n : ℚ) ^ 2 = a₄) (x y : ℚ) :
    (curve 2 (-1) n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - a₂ * x ^ 2 - a₄ * x := by
  rw [equation_curve_iff]; push_cast; rw [ha₂, ha₄]
  constructor <;> intro h <;> linear_combination h

private noncomputable abbrev muTwoPiDivThree {n : ℕ} (hn : 0 < n) :=
  @WeierstrassCurve.Affine.μ ℚ _ (curve 2 (-1) n).toAffine _
    instDecidableEqRat (isElliptic_curve isRationalCosine_twoPiDivThree hn)

private lemma one_mod_prime_ne_zero (p : ℕ) [hp : Fact p.Prime] : (1 : ℤ) % (p : ℤ) ≠ 0 := by
  have hp1 : (1 : ℤ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  rw [Int.emod_eq_of_lt zero_le_one hp1]; exact one_ne_zero

private lemma eval_tor0_zeroSign {n : ℕ} (hn : 0 < n) {v : ZMod 2}
    (hv : (1 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muTwoPiDivThree hn (Multiplicative.ofAdd
        (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v :=
  (toAdd_zeroSignChar_mu_torsionOrigin isRationalCosine_twoPiDivThree hn).trans hv

private lemma eval_tor0_zeroPrime {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muTwoPiDivThree hn (Multiplicative.ofAdd
        (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionOrigin p isRationalCosine_twoPiDivThree hn,
    show (((2 : ℕ) : ℤ) ^ 2 - (-1 : ℤ) ^ 2).natAbs = 3 by norm_num,
    padicValNat_eq_of_eq_pow_mul ha hm, hv]

private lemma eval_tor0_posPrime {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 * n = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muTwoPiDivThree hn (Multiplicative.ofAdd
        (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionOrigin p isRationalCosine_twoPiDivThree hn,
    show (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs = 3 by norm_num,
    padicValNat_eq_of_eq_pow_mul ha hm, hv]

private lemma eval_torPos_zeroSign {n : ℕ} (hn : 0 < n) {v : ZMod 2}
    (hv : (0 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muTwoPiDivThree hn (Multiplicative.ofAdd
        (torsionPos isRationalCosine_twoPiDivThree hn)))) = v :=
  (toAdd_zeroSignChar_mu_torsionPos isRationalCosine_twoPiDivThree hn).trans hv

private lemma eval_torPos_zeroPrime {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 * n = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muTwoPiDivThree hn (Multiplicative.ofAdd
        (torsionPos isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionPos p isRationalCosine_twoPiDivThree hn,
    show (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs = 3 by norm_num,
    padicValNat_eq_of_eq_pow_mul ha hm, hv]

private lemma eval_torPos_posPrime {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 12 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muTwoPiDivThree hn (Multiplicative.ofAdd
        (torsionPos isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionPos p isRationalCosine_twoPiDivThree hn,
    show 2 * 2 * (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs = 12 by norm_num,
    padicValNat_eq_of_eq_pow_mul ha hm, hv]

private lemma eval_zeroSign_neg {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num) (hx : x < 0 := by norm_num)
    (hv : (1 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muTwoPiDivThree hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_twoPiDivThree hn hns hy]
  simp only [hx, ↓reduceIte, hv]

private lemma eval_zeroSign_nonneg {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num) (hx : 0 ≤ x := by norm_num)
    (hv : (0 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muTwoPiDivThree hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_twoPiDivThree hn hns hy]
  simp only [not_lt.mpr hx, ↓reduceIte, hv]

private lemma eval_zeroPrime_int {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) (e : ℕ) (m : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hx : x = (((p : ℤ) ^ e * m : ℤ) : ℚ) / (1 : ℤ) := by norm_num)
    (hm : m % (p : ℤ) ≠ 0 := by norm_num)
    (hv : ((e + 0 : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muTwoPiDivThree hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    (a := (p : ℤ) ^ e * m) (b := 1) (e_a := e) (m_a := m) (e_b := 0) (m_b := 1)
    rfl (by simp) hm (one_mod_prime_ne_zero p) hx, hv]

private lemma eval_zeroPrime_div {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) (e : ℕ) (m b : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hx : x = (((p : ℤ) ^ e * m : ℤ) : ℚ) / (((p : ℤ) ^ 0 * b : ℤ) : ℚ) := by norm_num)
    (hm : m % (p : ℤ) ≠ 0 := by norm_num)
    (hb : b % (p : ℤ) ≠ 0 := by norm_num)
    (hv : ((e + 0 : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muTwoPiDivThree hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    (a := (p : ℤ) ^ e * m) (b := (p : ℤ) ^ 0 * b) (e_a := e) (m_a := m) (e_b := 0) (m_b := b)
    rfl rfl hm hb hx, hv]

private lemma eval_posPrime_int {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) (e : ℕ) (m : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hx : x - ((2 : ℚ) - (-1 : ℤ)) * n = (((p : ℤ) ^ e * m : ℤ) : ℚ) / (1 : ℤ) := by norm_num)
    (hm : m % (p : ℤ) ≠ 0 := by norm_num)
    (hv : ((e + 0 : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muTwoPiDivThree hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_posPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    (a := (p : ℤ) ^ e * m) (b := 1) (e_a := e) (m_a := m) (e_b := 0) (m_b := 1)
    rfl (by simp) hm (one_mod_prime_ne_zero p) hx, hv]

private lemma eval_posPrime_div {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) (e : ℕ) (m b : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hx : x - ((2 : ℚ) - (-1 : ℤ)) * n =
      (((p : ℤ) ^ e * m : ℤ) : ℚ) / (((p : ℤ) ^ 0 * b : ℤ) : ℚ) := by norm_num)
    (hm : m % (p : ℤ) ≠ 0 := by norm_num)
    (hb : b % (p : ℤ) ≠ 0 := by norm_num)
    (hv : ((e + 0 : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muTwoPiDivThree hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_posPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    (a := (p : ℤ) ^ e * m) (b := (p : ℤ) ^ 0 * b) (e_a := e) (m_a := m) (e_b := 0) (m_b := b)
    rfl rfl hm hb hx, hv]

private lemma matrix_mul_eq_one_of_decide {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : ∀ i j : Fin n, (∑ l : Fin m, A i l * B l j) = if i = j then 1 else 0) :
    A * B = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, h i j]

end Helpers

/-! ### Curve 1: $n = 221$ ($k = 3$) -/

section Curve221

/-- The integer $221 = 13 \cdot 17$ is squarefree. -/
theorem squarefree_twoPiDivThree_221 : Squarefree 221 := by
  rw [show (221 : ℕ) = [13, 17].prod by norm_num]
  refine squarefree_prod_of_primes ?_ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num

/-- Explicit affine Weierstrass equation of $E_{221, 2\pi/3}$:
$y^2 = x^3 - 442 x^2 - 146523 x$. -/
theorem equation_curve_twoPiDivThree_221 (x y : ℚ) :
    (curve 2 (-1) 221).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 442 * x ^ 2 - 146523 * x :=
  equation_twoPiDivThree_of_coeffs (by norm_num) (by norm_num) x y

/-- Explicit family of three rational points on $E_{221, 2\pi/3}(\mathbb{Q})$:
$(-204, 1734)$, $(-169, 2704)$, and $(4131, -249696)$. -/
@[expose]
def twoPiDivThreePoints221 : Fin 3 → (curve 2 (-1) 221).toAffine.Point :=
  ![.some (-204) 1734
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (-169) 2704
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 4131 (-249696)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num))]

/-- Unfolded formula for `Papers.arxiv_1102_4291.twoPiDivThreePoints221`. -/
theorem twoPiDivThreePoints221_def :
    twoPiDivThreePoints221 =
      ![.some (-204) 1734 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some (-169) 2704 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some 4131 (-249696) (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num))] := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_1102_4291.twoPiDivThreePoints221`. -/
theorem twoPiDivThreePoints221_apply (j : Fin 3) :
    twoPiDivThreePoints221 j =
      (![.some (-204) 1734 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some (-169) 2704 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some 4131 (-249696) (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num))] : Fin 3 → _) j := rfl

@[simp, grind =] theorem twoPiDivThreePoints221_zero :
    twoPiDivThreePoints221 0 = .some (-204) 1734
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints221_one :
    twoPiDivThreePoints221 1 = .some (-169) 2704
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints221_two :
    twoPiDivThreePoints221 2 = .some 4131 (-249696)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

private noncomputable def chars221 :
    Fin 5 → ((curve 2 (-1) 221).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 (-1) 221, zeroPrimeChar 2 (-1) 221 3, zeroPrimeChar 2 (-1) 221 13,
    posPrimeChar 2 (-1) 221 13, zeroPrimeChar 2 (-1) 221 17]

private def matA221 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1], ![1, 1, 0, 0, 1],
              ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1]]

private def matB221 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 0, 1, 0, 1], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1],
              ![0, 0, 1, 1, 1], ![1, 0, 0, 1, 1]]

/-- For $n = 221$, $n$ is squarefree and $2\pi/3$-congruent, the three rational points in
`twoPiDivThreePoints221` are $\mathbb{Z}$-linearly independent and of infinite order, and
$3 \le r_{2\pi/3}^g(221) \le s_{2\pi/3}(221)$. -/
theorem rank_bound_twoPiDivThree_221 :
    Squarefree 221 ∧ IsThetaCongruent 2 (-1) 221 ∧
      LinearIndependent ℤ twoPiDivThreePoints221 ∧
      (∀ j, ¬ IsOfFinAddOrder (twoPiDivThreePoints221 j)) ∧
      3 ≤ mordellWeilRank 2 (-1) 221 ∧
      3 ≤ selmerRank isRationalCosine_twoPiDivThree (by norm_num : 0 < 221) := by
  have hn : 0 < 221 := by norm_num
  have hcong : IsThetaCongruent 2 (-1) 221 :=
    isThetaCongruent_of_point isRationalCosine_twoPiDivThree hn
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn
        (x := -204) (y := 1734) (by norm_num)) (by norm_num)
  refine ⟨squarefree_twoPiDivThree_221, hcong,
    rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn
      twoPiDivThreePoints221 chars221 matA221 matB221 ?_ ?_ ?_
      (matrix_mul_eq_one_of_decide matA221 matB221 (by decide))⟩
  · intro l
    fin_cases l <;> [exact eval_tor0_zeroSign hn; exact eval_tor0_zeroPrime hn 1 1;
      exact eval_tor0_zeroPrime hn 0 3; exact eval_tor0_posPrime hn 1 51;
      exact eval_tor0_zeroPrime hn 0 3]
  · intro l
    fin_cases l <;> [exact eval_torPos_zeroSign hn; exact eval_torPos_zeroPrime hn 1 221;
      exact eval_torPos_zeroPrime hn 1 51; exact eval_torPos_posPrime hn 0 12;
      exact eval_torPos_zeroPrime hn 1 39]
  · intro j l
    fin_cases j
    · fin_cases l <;> [exact eval_zeroSign_neg hn _; exact eval_zeroPrime_int hn _ 1 (-68);
        exact eval_zeroPrime_int hn _ 0 (-204); exact eval_posPrime_int hn _ 0 (-867);
        exact eval_zeroPrime_int hn _ 1 (-12)]
    · fin_cases l <;> [exact eval_zeroSign_neg hn _; exact eval_zeroPrime_int hn _ 0 (-169);
        exact eval_zeroPrime_int hn _ 2 (-1); exact eval_posPrime_int hn _ 1 (-64);
        exact eval_zeroPrime_int hn _ 0 (-169)]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _; exact eval_zeroPrime_int hn _ 5 17;
        exact eval_zeroPrime_int hn _ 0 4131; exact eval_posPrime_int hn _ 0 3468;
        exact eval_zeroPrime_int hn _ 1 243]

end Curve221

/-! ### Curve 2: $n = 12710$ ($k = 4$) -/

section Curve12710

/-- The integer $12710 = 2 \cdot 5 \cdot 31 \cdot 41$ is squarefree. -/
theorem squarefree_twoPiDivThree_12710 : Squarefree 12710 := by
  rw [show (12710 : ℕ) = [2, 5, 31, 41].prod by norm_num]
  refine squarefree_prod_of_primes ?_ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num

/-- Explicit affine Weierstrass equation of $E_{12710, 2\pi/3}$:
$y^2 = x^3 - 25420 x^2 - 484632300 x$. -/
theorem equation_curve_twoPiDivThree_12710 (x y : ℚ) :
    (curve 2 (-1) 12710).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 25420 * x ^ 2 - 484632300 * x :=
  equation_twoPiDivThree_of_coeffs (by norm_num) (by norm_num) x y

/-- Explicit family of four rational points on $E_{12710, 2\pi/3}(\mathbb{Q})$:
$(-310, 384400)$, $(-9920, -1153200)$, $(48050, 5381600)$, and $(76880, 16337000)$. -/
@[expose]
def twoPiDivThreePoints12710 : Fin 4 → (curve 2 (-1) 12710).toAffine.Point :=
  ![.some (-310) 384400
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (-9920) (-1153200)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 48050 5381600
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 76880 16337000
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num))]

/-- Unfolded formula for `Papers.arxiv_1102_4291.twoPiDivThreePoints12710`. -/
theorem twoPiDivThreePoints12710_def :
    twoPiDivThreePoints12710 =
      ![.some (-310) 384400 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some (-9920) (-1153200) (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some 48050 5381600 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some 76880 16337000 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num))] := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_1102_4291.twoPiDivThreePoints12710`. -/
theorem twoPiDivThreePoints12710_apply (j : Fin 4) :
    twoPiDivThreePoints12710 j =
      (![.some (-310) 384400 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some (-9920) (-1153200) (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some 48050 5381600 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)),
        .some 76880 16337000 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num))] : Fin 4 → _) j := rfl

@[simp, grind =] theorem twoPiDivThreePoints12710_zero :
    twoPiDivThreePoints12710 0 = .some (-310) 384400
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints12710_one :
    twoPiDivThreePoints12710 1 = .some (-9920) (-1153200)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints12710_two :
    twoPiDivThreePoints12710 2 = .some 48050 5381600
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints12710_three :
    twoPiDivThreePoints12710 3 = .some 76880 16337000
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

private noncomputable def chars12710 :
    Fin 6 → ((curve 2 (-1) 12710).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 (-1) 12710, zeroPrimeChar 2 (-1) 12710 2, posPrimeChar 2 (-1) 12710 2,
    zeroPrimeChar 2 (-1) 12710 3, posPrimeChar 2 (-1) 12710 31, zeroPrimeChar 2 (-1) 12710 41]

private def matA12710 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1, 1, 0], ![0, 1, 0, 1, 0, 1], ![1, 1, 1, 0, 0, 0],
              ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 1, 0]]

private def matB12710 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 0, 1, 0, 1, 1], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1],
              ![1, 0, 1, 0, 1, 0], ![0, 0, 1, 1, 1, 0], ![1, 1, 0, 1, 1, 0]]

/-- For $n = 12710$, $n$ is squarefree and $2\pi/3$-congruent, the four rational points in
`twoPiDivThreePoints12710` are $\mathbb{Z}$-linearly independent and of infinite order, and
$4 \le r_{2\pi/3}^g(12710) \le s_{2\pi/3}(12710)$. -/
theorem rank_bound_twoPiDivThree_12710 :
    Squarefree 12710 ∧ IsThetaCongruent 2 (-1) 12710 ∧
      LinearIndependent ℤ twoPiDivThreePoints12710 ∧
      (∀ j, ¬ IsOfFinAddOrder (twoPiDivThreePoints12710 j)) ∧
      4 ≤ mordellWeilRank 2 (-1) 12710 ∧
      4 ≤ selmerRank isRationalCosine_twoPiDivThree (by norm_num : 0 < 12710) := by
  have hn : 0 < 12710 := by norm_num
  have hcong : IsThetaCongruent 2 (-1) 12710 :=
    isThetaCongruent_of_point isRationalCosine_twoPiDivThree hn
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn
        (x := -310) (y := 384400) (by norm_num)) (by norm_num)
  refine ⟨squarefree_twoPiDivThree_12710, hcong,
    rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn
      twoPiDivThreePoints12710 chars12710 matA12710 matB12710 ?_ ?_ ?_
      (matrix_mul_eq_one_of_decide matA12710 matB12710 (by decide))⟩
  · intro l
    fin_cases l <;> [exact eval_tor0_zeroSign hn; exact eval_tor0_zeroPrime hn 0 3;
      exact eval_tor0_posPrime hn 1 19065; exact eval_tor0_zeroPrime hn 1 1;
      exact eval_tor0_posPrime hn 1 1230; exact eval_tor0_zeroPrime hn 0 3]
  · intro l
    fin_cases l <;> [exact eval_torPos_zeroSign hn; exact eval_torPos_zeroPrime hn 1 19065;
      exact eval_torPos_posPrime hn 2 3; exact eval_torPos_zeroPrime hn 1 12710;
      exact eval_torPos_posPrime hn 0 12; exact eval_torPos_zeroPrime hn 1 930]
  · intro j l
    fin_cases j
    · fin_cases l <;> [exact eval_zeroSign_neg hn _; exact eval_zeroPrime_int hn _ 1 (-155);
        exact eval_posPrime_int hn _ 3 (-4805); exact eval_zeroPrime_int hn _ 0 (-310);
        exact eval_posPrime_int hn _ 2 (-40); exact eval_zeroPrime_int hn _ 0 (-310)]
    · fin_cases l <;> [exact eval_zeroSign_neg hn _; exact eval_zeroPrime_int hn _ 6 (-155);
        exact eval_posPrime_int hn _ 1 (-24025); exact eval_zeroPrime_int hn _ 0 (-9920);
        exact eval_posPrime_int hn _ 2 (-50); exact eval_zeroPrime_int hn _ 0 (-9920)]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _; exact eval_zeroPrime_int hn _ 1 24025;
        exact eval_posPrime_int hn _ 6 155; exact eval_zeroPrime_int hn _ 0 48050;
        exact eval_posPrime_int hn _ 1 320; exact eval_zeroPrime_int hn _ 0 48050]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _; exact eval_zeroPrime_int hn _ 4 4805;
        exact eval_posPrime_int hn _ 1 19375; exact eval_zeroPrime_int hn _ 0 76880;
        exact eval_posPrime_int hn _ 1 1250; exact eval_zeroPrime_int hn _ 0 76880]

end Curve12710

/-! ### Curve 3: $n = 16470069$ ($k = 5$) -/

section Curve16470069

/-- The integer $16470069 = 3 \cdot 7 \cdot 11 \cdot 37 \cdot 41 \cdot 47$ is squarefree. -/
theorem squarefree_twoPiDivThree_16470069 : Squarefree 16470069 := by
  rw [show (16470069 : ℕ) = [3, 7, 11, 37, 41, 47].prod by norm_num]
  refine squarefree_prod_of_primes ?_ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num

/-- Explicit affine Weierstrass equation of $E_{16470069, 2\pi/3}$:
$y^2 = x^3 - 32940138 x^2 - 813789518594283 x$. -/
theorem equation_curve_twoPiDivThree_16470069 (x y : ℚ) :
    (curve 2 (-1) 16470069).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 32940138 * x ^ 2 - 813789518594283 * x :=
  equation_twoPiDivThree_of_coeffs (by norm_num) (by norm_num) x y

/-- Explicit family of five rational points on $E_{16470069, 2\pi/3}(\mathbb{Q})$. -/
@[expose]
def twoPiDivThreePoints16470069 : Fin 5 → (curve 2 (-1) 16470069).toAffine.Point :=
  ![.some (-3115959 / 4) (-198146948769 / 8)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (-16255958103 / 1024) (-813789518594283 / 32768)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (118172745075 / 1849) (-21701053829180880 / 79507)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (174895662711 / 3481) (-10850526914590440 / 205379)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (18013358979 / 361) (-275820552686448 / 6859)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num))]

/-- Unfolded formula for `Papers.arxiv_1102_4291.twoPiDivThreePoints16470069`. -/
theorem twoPiDivThreePoints16470069_def :
    twoPiDivThreePoints16470069 =
      ![.some (-3115959 / 4) (-198146948769 / 8)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (-16255958103 / 1024) (-813789518594283 / 32768)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (118172745075 / 1849) (-21701053829180880 / 79507)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (174895662711 / 3481) (-10850526914590440 / 205379)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (18013358979 / 361) (-275820552686448 / 6859)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num))] := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_1102_4291.twoPiDivThreePoints16470069`. -/
theorem twoPiDivThreePoints16470069_apply (j : Fin 5) :
    twoPiDivThreePoints16470069 j =
      (![.some (-3115959 / 4) (-198146948769 / 8)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (-16255958103 / 1024) (-813789518594283 / 32768)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (118172745075 / 1849) (-21701053829180880 / 79507)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (174895662711 / 3481) (-10850526914590440 / 205379)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (18013358979 / 361) (-275820552686448 / 6859)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num))] : Fin 5 → _) j := rfl

@[simp, grind =] theorem twoPiDivThreePoints16470069_zero :
    twoPiDivThreePoints16470069 0 = .some (-3115959 / 4) (-198146948769 / 8)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints16470069_one :
    twoPiDivThreePoints16470069 1 = .some (-16255958103 / 1024) (-813789518594283 / 32768)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints16470069_two :
    twoPiDivThreePoints16470069 2 = .some (118172745075 / 1849) (-21701053829180880 / 79507)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints16470069_three :
    twoPiDivThreePoints16470069 3 = .some (174895662711 / 3481) (-10850526914590440 / 205379)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints16470069_four :
    twoPiDivThreePoints16470069 4 = .some (18013358979 / 361) (-275820552686448 / 6859)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

private noncomputable def chars16470069 :
    Fin 7 → ((curve 2 (-1) 16470069).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 (-1) 16470069, zeroPrimeChar 2 (-1) 16470069 3,
    posPrimeChar 2 (-1) 16470069 3, zeroPrimeChar 2 (-1) 16470069 7,
    posPrimeChar 2 (-1) 16470069 7, zeroPrimeChar 2 (-1) 16470069 37,
    posPrimeChar 2 (-1) 16470069 37]

private def matA16470069 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 1, 0, 1], ![0, 0, 1, 1, 0, 1, 0],
              ![1, 1, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 1, 1],
              ![0, 1, 1, 0, 1, 1, 0], ![0, 1, 1, 0, 1, 0, 1],
              ![0, 0, 1, 0, 1, 0, 0]]

private def matB16470069 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 1, 0],
              ![1, 0, 0, 1, 1, 0, 1], ![1, 1, 1, 0, 1, 1, 0],
              ![1, 0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 1, 1],
              ![0, 0, 1, 1, 1, 0, 1]]

/-- For $n = 16470069$, $n$ is squarefree and $2\pi/3$-congruent, the five rational points in
`twoPiDivThreePoints16470069` are $\mathbb{Z}$-linearly independent and of infinite order, and
$5 \le r_{2\pi/3}^g(16470069) \le s_{2\pi/3}(16470069)$. -/
theorem rank_bound_twoPiDivThree_16470069 :
    Squarefree 16470069 ∧ IsThetaCongruent 2 (-1) 16470069 ∧
      LinearIndependent ℤ twoPiDivThreePoints16470069 ∧
      (∀ j, ¬ IsOfFinAddOrder (twoPiDivThreePoints16470069 j)) ∧
      5 ≤ mordellWeilRank 2 (-1) 16470069 ∧
      5 ≤ selmerRank isRationalCosine_twoPiDivThree (by norm_num : 0 < 16470069) := by
  have hn : 0 < 16470069 := by norm_num
  have hcong : IsThetaCongruent 2 (-1) 16470069 :=
    isThetaCongruent_of_point isRationalCosine_twoPiDivThree hn
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn
        (x := -3115959 / 4) (y := -198146948769 / 8) (by norm_num)) (by norm_num)
  refine ⟨squarefree_twoPiDivThree_16470069, hcong,
    rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn
      twoPiDivThreePoints16470069 chars16470069 matA16470069 matB16470069 ?_ ?_ ?_
      (matrix_mul_eq_one_of_decide matA16470069 matB16470069 (by decide))⟩
  · intro l
    fin_cases l <;> [exact eval_tor0_zeroSign hn; exact eval_tor0_zeroPrime hn 1 1;
      exact eval_tor0_posPrime hn 2 5490023; exact eval_tor0_zeroPrime hn 0 3;
      exact eval_tor0_posPrime hn 1 7058601; exact eval_tor0_zeroPrime hn 0 3;
      exact eval_tor0_posPrime hn 1 1335411]
  · intro l
    fin_cases l <;> [exact eval_torPos_zeroSign hn; exact eval_torPos_zeroPrime hn 2 5490023;
      exact eval_torPos_posPrime hn 1 4; exact eval_torPos_zeroPrime hn 1 7058601;
      exact eval_torPos_posPrime hn 0 12; exact eval_torPos_zeroPrime hn 1 1335411;
      exact eval_torPos_posPrime hn 0 12]
  · intro j l
    fin_cases j
    · fin_cases l <;> [exact eval_zeroSign_neg hn _;
        exact eval_zeroPrime_div hn _ 1 (-1038653) 4;
        exact eval_posPrime_div hn _ 1 (-66918929) 4;
        exact eval_zeroPrime_div hn _ 2 (-63591) 4;
        exact eval_posPrime_div hn _ 1 (-28679541) 4;
        exact eval_zeroPrime_div hn _ 0 (-3115959) 4;
        exact eval_posPrime_div hn _ 0 (-200756787) 4]
    · fin_cases l <;> [exact eval_zeroSign_neg hn _;
        exact eval_zeroPrime_div hn _ 2 (-1806217567) 1024;
        exact eval_posPrime_div hn _ 3 (-2476000373) 1024;
        exact eval_zeroPrime_div hn _ 2 (-331754247) 1024;
        exact eval_posPrime_div hn _ 1 (-9550287153) 1024;
        exact eval_zeroPrime_div hn _ 1 (-439350219) 1024;
        exact eval_posPrime_div hn _ 1 (-1806811083) 1024]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_div hn _ 1 39390915025 1849;
        exact eval_posPrime_div hn _ 1 8937757444 1849;
        exact eval_zeroPrime_div hn _ 2 2411688675 1849;
        exact eval_posPrime_div hn _ 1 3830467476 1849;
        exact eval_zeroPrime_div hn _ 1 3193857975 1849;
        exact eval_posPrime_div hn _ 2 19586028 1849]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_div hn _ 1 58298554237 3481;
        exact eval_posPrime_div hn _ 1 966244048 3481;
        exact eval_zeroPrime_div hn _ 2 3569299239 3481;
        exact eval_posPrime_div hn _ 1 414104592 3481;
        exact eval_zeroPrime_div hn _ 2 127754319 3481;
        exact eval_posPrime_div hn _ 1 78344112 3481]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_div hn _ 2 2001484331 361;
        exact eval_posPrime_div hn _ 3 6528676 361;
        exact eval_zeroPrime_div hn _ 2 367619571 361;
        exact eval_posPrime_div hn _ 1 25182036 361;
        exact eval_zeroPrime_div hn _ 0 18013358979 361;
        exact eval_posPrime_div hn _ 0 176274252 361]

end Curve16470069

/-! ### Curve 4: $n = 456249066$ ($k = 6$) -/

section Curve456249066

/-- The integer $456249066 = 2 \cdot 3 \cdot 7 \cdot 13 \cdot 41 \cdot 89 \cdot 229$ is
squarefree. -/
theorem squarefree_twoPiDivThree_456249066 : Squarefree 456249066 := by
  rw [show (456249066 : ℕ) = [2, 3, 7, 13, 41, 89, 229].prod by norm_num]
  refine squarefree_prod_of_primes ?_ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num

/-- Explicit affine Weierstrass equation of $E_{456249066, 2\pi/3}$:
$y^2 = x^3 - 912498132 x^2 - 624489630677617068 x$. -/
theorem equation_curve_twoPiDivThree_456249066 (x y : ℚ) :
    (curve 2 (-1) 456249066).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 912498132 * x ^ 2 - 624489630677617068 * x :=
  equation_twoPiDivThree_of_coeffs (by norm_num) (by norm_num) x y

/-- Explicit family of six rational points on $E_{456249066, 2\pi/3}(\mathbb{Q})$. -/
@[expose]
def twoPiDivThreePoints456249066 : Fin 6 → (curve 2 (-1) 456249066).toAffine.Point :=
  ![.some 1372171206 2930957696016
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 24303608784 3714988879700280
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 1677715326 (-33259028622624)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 3635049873 (-183588193835865)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (27273656667348 / 18769) (39342846732689875284 / 2571353)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (36967427406 / 25) (2217080599939296 / 125)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num))]

/-- Unfolded formula for `Papers.arxiv_1102_4291.twoPiDivThreePoints456249066`. -/
theorem twoPiDivThreePoints456249066_def :
    twoPiDivThreePoints456249066 =
      ![.some 1372171206 2930957696016
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some 24303608784 3714988879700280
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some 1677715326 (-33259028622624)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some 3635049873 (-183588193835865)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (27273656667348 / 18769) (39342846732689875284 / 2571353)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (36967427406 / 25) (2217080599939296 / 125)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num))] := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_1102_4291.twoPiDivThreePoints456249066`. -/
theorem twoPiDivThreePoints456249066_apply (j : Fin 6) :
    twoPiDivThreePoints456249066 j =
      (![.some 1372171206 2930957696016
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some 24303608784 3714988879700280
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some 1677715326 (-33259028622624)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some 3635049873 (-183588193835865)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (27273656667348 / 18769) (39342846732689875284 / 2571353)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num)),
        .some (36967427406 / 25) (2217080599939296 / 125)
          (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
            (by norm_num) (by norm_num))] : Fin 6 → _) j := rfl

@[simp, grind =] theorem twoPiDivThreePoints456249066_zero :
    twoPiDivThreePoints456249066 0 = .some 1372171206 2930957696016
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints456249066_one :
    twoPiDivThreePoints456249066 1 = .some 24303608784 3714988879700280
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints456249066_two :
    twoPiDivThreePoints456249066 2 = .some 1677715326 (-33259028622624)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints456249066_three :
    twoPiDivThreePoints456249066 3 = .some 3635049873 (-183588193835865)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

@[simp, grind =] theorem twoPiDivThreePoints456249066_four :
    twoPiDivThreePoints456249066 4 =
      .some (27273656667348 / 18769) (39342846732689875284 / 2571353)
        (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num)) := rfl

@[simp, grind =] theorem twoPiDivThreePoints456249066_five :
    twoPiDivThreePoints456249066 5 = .some (36967427406 / 25) (2217080599939296 / 125)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)) :=
  rfl

private noncomputable def chars456249066 :
    Fin 8 → ((curve 2 (-1) 456249066).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 (-1) 456249066, zeroPrimeChar 2 (-1) 456249066 2,
    posPrimeChar 2 (-1) 456249066 2, zeroPrimeChar 2 (-1) 456249066 3,
    posPrimeChar 2 (-1) 456249066 7, zeroPrimeChar 2 (-1) 456249066 13,
    posPrimeChar 2 (-1) 456249066 13, zeroPrimeChar 2 (-1) 456249066 41]

private def matA456249066 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 1, 0, 1],
              ![0, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 1, 0],
              ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0],
              ![0, 0, 1, 1, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 1, 0]]

private def matB456249066 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1, 1, 1, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 0],
              ![0, 0, 1, 1, 0, 1, 1, 1], ![0, 0, 1, 0, 1, 1, 1, 0],
              ![0, 0, 1, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0, 1, 0],
              ![0, 0, 0, 1, 0, 1, 1, 0], ![0, 1, 1, 0, 0, 0, 1, 0]]

/-- For $n = 456249066$, $n$ is squarefree and $2\pi/3$-congruent, the six rational points in
`twoPiDivThreePoints456249066` are $\mathbb{Z}$-linearly independent and of infinite order, and
$6 \le r_{2\pi/3}^g(456249066) \le s_{2\pi/3}(456249066)$. -/
theorem rank_bound_twoPiDivThree_456249066 :
    Squarefree 456249066 ∧ IsThetaCongruent 2 (-1) 456249066 ∧
      LinearIndependent ℤ twoPiDivThreePoints456249066 ∧
      (∀ j, ¬ IsOfFinAddOrder (twoPiDivThreePoints456249066 j)) ∧
      6 ≤ mordellWeilRank 2 (-1) 456249066 ∧
      6 ≤ selmerRank isRationalCosine_twoPiDivThree (by norm_num : 0 < 456249066) := by
  have hn : 0 < 456249066 := by norm_num
  have hcong : IsThetaCongruent 2 (-1) 456249066 :=
    isThetaCongruent_of_point isRationalCosine_twoPiDivThree hn
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn
        (x := 1372171206) (y := 2930957696016) (by norm_num)) (by norm_num)
  refine ⟨squarefree_twoPiDivThree_456249066, hcong,
    rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn
      twoPiDivThreePoints456249066 chars456249066 matA456249066 matB456249066 ?_ ?_ ?_
      (matrix_mul_eq_one_of_decide matA456249066 matB456249066 (by decide))⟩
  · intro l
    fin_cases l <;> [exact eval_tor0_zeroSign hn; exact eval_tor0_zeroPrime hn 0 3;
      exact eval_tor0_posPrime hn 1 684373599; exact eval_tor0_zeroPrime hn 1 1;
      exact eval_tor0_posPrime hn 1 195535314; exact eval_tor0_zeroPrime hn 0 3;
      exact eval_tor0_posPrime hn 1 105288246; exact eval_tor0_zeroPrime hn 0 3]
  · intro l
    fin_cases l <;> [exact eval_torPos_zeroSign hn; exact eval_torPos_zeroPrime hn 1 684373599;
      exact eval_torPos_posPrime hn 2 3; exact eval_torPos_zeroPrime hn 2 152083022;
      exact eval_torPos_posPrime hn 0 12; exact eval_torPos_zeroPrime hn 1 105288246;
      exact eval_torPos_posPrime hn 0 12; exact eval_torPos_zeroPrime hn 1 33384078]
  · intro j l
    fin_cases j
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_int hn _ 1 686085603; exact eval_posPrime_int hn _ 3 428001;
        exact eval_zeroPrime_int hn _ 1 457390402; exact eval_posPrime_int hn _ 1 489144;
        exact eval_zeroPrime_int hn _ 0 1372171206; exact eval_posPrime_int hn _ 0 3424008;
        exact eval_zeroPrime_int hn _ 0 1372171206]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_int hn _ 4 1518975549; exact eval_posPrime_int hn _ 1 11467430793;
        exact eval_zeroPrime_int hn _ 2 2700400976; exact eval_posPrime_int hn _ 1 3276408798;
        exact eval_zeroPrime_int hn _ 2 143808336; exact eval_posPrime_int hn _ 1 1764220122;
        exact eval_zeroPrime_int hn _ 0 24303608784]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_int hn _ 1 838857663; exact eval_posPrime_int hn _ 6 4827627;
        exact eval_zeroPrime_int hn _ 2 186412814; exact eval_posPrime_int hn _ 2 6305472;
        exact eval_zeroPrime_int hn _ 0 1677715326; exact eval_posPrime_int hn _ 0 308968128;
        exact eval_zeroPrime_int hn _ 2 998046]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_int hn _ 0 3635049873; exact eval_posPrime_int hn _ 0 2266302675;
        exact eval_zeroPrime_int hn _ 1 1211683291; exact eval_posPrime_int hn _ 2 46251075;
        exact eval_zeroPrime_int hn _ 1 279619221; exact eval_posPrime_int hn _ 2 13410075;
        exact eval_zeroPrime_int hn _ 2 2162433]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_div hn _ 2 6818414166837 18769;
        exact eval_posPrime_div hn _ 1 791820254043 18769;
        exact eval_zeroPrime_div hn _ 7 12470807804 18769;
        exact eval_posPrime_div hn _ 1 226234358298 18769;
        exact eval_zeroPrime_div hn _ 1 2097973589796 18769;
        exact eval_posPrime_div hn _ 2 9370653894 18769;
        exact eval_zeroPrime_div hn _ 2 16224661908 18769]
    · fin_cases l <;> [exact eval_zeroSign_nonneg hn _;
        exact eval_zeroPrime_div hn _ 1 18483713703 25;
        exact eval_posPrime_div hn _ 6 42949179 25;
        exact eval_zeroPrime_div hn _ 3 1369163978 25;
        exact eval_posPrime_div hn _ 1 392678208 25;
        exact eval_zeroPrime_div hn _ 2 218742174 25;
        exact eval_posPrime_div hn _ 1 211442112 25;
        exact eval_zeroPrime_div hn _ 0 36967427406 25]

end Curve456249066

end Papers.arxiv_1102_4291

end
