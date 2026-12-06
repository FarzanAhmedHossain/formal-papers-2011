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

public import Papers.arxiv_1102_4291.Defs

import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_1102_4291.TwoDescentBound

/-!
# High-Rank $\pi/3$-Congruent Number Elliptic Curves

Explicit verification of all five high-rank $\theta = \pi/3$ congruent number elliptic curves
$E_{n,\pi/3}$ ($r = 2$, $s = 1$) with Mordell–Weil ranks $3, 4, 5, 6, 7$ over $\mathbb{Q}$ from
Section 4.2 (Table 4) of Ali S. Janfada, Sajad Salami, Andrej Dujella, and Juan C. Peral,
*On the high rank $\pi/3$ and $2\pi/3$-congruent number elliptic curves* (`arXiv:1102.4291v2`).

For each parameter $n \in \{646, 172081, 221746, 11229594411, 365803464586\}$ we prove under
standard Lean axioms that $n$ is squarefree and $\pi/3$-congruent, verify the displayed affine
Weierstrass equation of $E_{n,\pi/3}$, construct the explicit rational generator family on
`(curve 2 1 n).toAffine.Point`, and establish $\mathbb{Z}$-linear independence, infinite order, and
the rank bounds $k \le r_{\pi/3}(n) \le s_{\pi/3}(n)$ via the $\mathbb{F}_2$-matrix $2$-descent
engine in `Papers/arxiv_1102_4291/TwoDescentBound.lean`.

## Main declarations

* `Papers.arxiv_1102_4291.squarefree_646`, `equation_piDivThree_646_iff`,
  `piDivThreePoints646`, `rank_bound_piDivThree_646`:
  rank-$3$ curve $E_{646,\pi/3}$ ($646 = 2 \cdot 17 \cdot 19$).
* `Papers.arxiv_1102_4291.squarefree_172081`, `equation_piDivThree_172081_iff`,
  `piDivThreePoints172081`, `rank_bound_piDivThree_172081`:
  rank-$4$ curve $E_{172081,\pi/3}$ ($172081 = 7 \cdot 13 \cdot 31 \cdot 61$).
* `Papers.arxiv_1102_4291.squarefree_221746`, `equation_piDivThree_221746_iff`,
  `piDivThreePoints221746`, `rank_bound_piDivThree_221746`:
  rank-$5$ curve $E_{221746,\pi/3}$ ($221746 = 2 \cdot 7 \cdot 47 \cdot 337$).
* `Papers.arxiv_1102_4291.squarefree_11229594411`, `equation_piDivThree_11229594411_iff`,
  `piDivThreePoints11229594411`, `rank_bound_piDivThree_11229594411`:
  rank-$6$ curve $E_{11229594411,\pi/3}$
  ($11229594411 = 3 \cdot 7 \cdot 31 \cdot 139 \cdot 193 \cdot 643$).
* `Papers.arxiv_1102_4291.squarefree_365803464586`, `equation_piDivThree_365803464586_iff`,
  `piDivThreePoints365803464586`, `rank_bound_piDivThree_365803464586`:
  rank-$7$ curve $E_{365803464586,\pi/3}$
  ($365803464586 = 2 \cdot 7 \cdot 17 \cdot 47 \cdot 53 \cdot 97 \cdot 6361$).
* `Papers.arxiv_1102_4291.exists_piDivThree_highRank_curves`: bundled existence of squarefree
  $\pi/3$-congruent numbers achieving $k \le r_{\pi/3}(n) \le s_{\pi/3}(n)$ for every
  $k \in \{3, 4, 5, 6, 7\}$.

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`), Section 4.2 and Table 4:
  - Rank 3 (`n = 646`); Rank 4 (`n = 172081`); Rank 5 (`n = 221746`);
  - Rank 6 (`n = 11229594411`); Rank 7 (`n = 365803464586`).
-/

public section

namespace Papers.arxiv_1102_4291

private local instance instFactPrime2Pi3 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
private local instance instFactPrime3Pi3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private local instance instFactPrime7Pi3 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
private local instance instFactPrime13Pi3 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
private local instance instFactPrime17Pi3 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private local instance instFactPrime19Pi3 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
private local instance instFactPrime31Pi3 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
private local instance instFactPrime97Pi3 : Fact (Nat.Prime 97) := ⟨by norm_num⟩
private local instance instFactPrime139Pi3 : Fact (Nat.Prime 139) := ⟨by norm_num⟩
private local instance instFactPrime193Pi3 : Fact (Nat.Prime 193) := ⟨by norm_num⟩
private local instance instFactPrime337Pi3 : Fact (Nat.Prime 337) := ⟨by norm_num⟩

/-! ### Triangle witness and $2$-descent character evaluation helpers -/

section Helpers

private lemma isThetaCongruent_of_point {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x₀ y₀ : ℚ}
    (hns : (curve r s n).toAffine.Nonsingular x₀ y₀) (hy₀ : y₀ ≠ 0) :
    IsThetaCongruent r s n := by
  have hrq : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
  have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  let A : ℚ := ((r : ℚ) - s) * n; let B : ℚ := ((r : ℚ) + s) * n
  have hA : 0 < A := mul_pos (by exact_mod_cast hrs.r_sub_s_pos) hnq
  have hB : 0 < B := mul_pos (by exact_mod_cast hrs.r_add_s_pos) hnq
  have hy_abs : 0 < |y₀| := abs_pos.mpr hy₀
  have h2y : (2 * |y₀| : ℚ) ≠ 0 := (mul_pos zero_lt_two hy_abs).ne'
  have hden_sq : (2 * |y₀|) ^ 2 = 4 * y₀ ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hy2_ne : 4 * y₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy₀)
  have hy_sq : y₀ ^ 2 = x₀ * (x₀ - A) * (x₀ + B) :=
    (equation_curve_factored_iff r s n x₀ y₀).mp hns.1
  let v : ℚ := (x₀ ^ 2 + A * B) / (2 * |y₀|)
  let u : ℚ := (x₀ ^ 2 - 2 * A * x₀ - A * B) / (2 * |y₀|)
  let w : ℚ := |x₀ ^ 2 + 2 * B * x₀ - A * B| / (2 * |y₀|)
  have hw_nonneg : 0 ≤ w := div_nonneg (abs_nonneg _) (mul_pos zero_lt_two hy_abs).le
  have hw_sq : w ^ 2 * (4 * y₀ ^ 2) = (x₀ ^ 2 + 2 * B * x₀ - A * B) ^ 2 := by
    rw [← hden_sq]; dsimp [w]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2y), sq_abs]
  have hu_sq : u ^ 2 * (4 * y₀ ^ 2) = (x₀ ^ 2 - 2 * A * x₀ - A * B) ^ 2 := by
    rw [← hden_sq]; dsimp [u]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
  have hv_sq : (2 * v) ^ 2 * (4 * y₀ ^ 2) = 4 * (x₀ ^ 2 + A * B) ^ 2 := by
    rw [← hden_sq]; dsimp [v]; rw [mul_pow, div_pow]; field_simp [h2y]; ring
  have hab : (w + u) * (w - u) = 2 * (r : ℚ) * n := by
    apply mul_right_cancel₀ hy2_ne
    have hdiff : ((w + u) * (w - u)) * (4 * y₀ ^ 2) =
        w ^ 2 * (4 * y₀ ^ 2) - u ^ 2 * (4 * y₀ ^ 2) := by ring
    rw [hdiff, hw_sq, hu_sq, hy_sq]; dsimp [A, B]; ring
  have hab_pos : 0 < (w + u) * (w - u) := by rw [hab]; positivity
  refine ⟨hn, w + u, w - u, 2 * v, by nlinarith, by nlinarith, by dsimp [v]; positivity, ?_, hab⟩
  have hcos_term : 2 * ((s : ℚ) / r) * (w + u) * (w - u) = 4 * s * n := by
    calc 2 * ((s : ℚ) / r) * (w + u) * (w - u)
        = 2 * ((s : ℚ) / r) * ((w + u) * (w - u)) := by ring
      _ = 2 * ((s : ℚ) / r) * (2 * r * n) := by rw [hab]
      _ = 4 * s * n := by field_simp [hrq.ne']; ring
  rw [hcos_term]; apply mul_right_cancel₀ hy2_ne
  have hrhs : ((w + u) ^ 2 + (w - u) ^ 2 - 4 * (s : ℚ) * n) * (4 * y₀ ^ 2) =
      2 * (w ^ 2 * (4 * y₀ ^ 2)) + 2 * (u ^ 2 * (4 * y₀ ^ 2)) - 16 * s * n * y₀ ^ 2 := by ring
  rw [hv_sq, hrhs, hw_sq, hu_sq, hy_sq]; dsimp [A, B]; ring

private lemma squarefree_of_primes : ∀ {l : List ℕ} {n : ℕ},
    (∀ p ∈ l, Nat.Prime p) → (l.Pairwise fun a b ↦ Nat.gcd a b = 1) → l.prod = n → Squarefree n
  | [], _, _, _, rfl => squarefree_one
  | p :: ps, _, hp, hcop, rfl => by
    obtain ⟨hcop_head, hcop_tail⟩ := List.pairwise_cons.mp hcop
    exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_list_prod_right_iff.mpr hcop_head,
      (hp p List.mem_cons_self).squarefree,
      squarefree_of_primes (fun q hq ↦ hp q (List.mem_cons_of_mem p hq)) hcop_tail rfl⟩

private noncomputable abbrev muPiDivThree {n : ℕ} (hn : 0 < n)
    (P : (curve 2 1 n).toAffine.Point) : (curve 2 1 n).toAffine.M :=
  @WeierstrassCurve.Affine.μ ℚ _ (curve 2 1 n).toAffine _
    instDecidableEqRat (isElliptic_curve isRationalCosine_piDivThree hn)
    (Multiplicative.ofAdd P)

private lemma eval_zeroSign_torsionOrigin {n : ℕ} (hn : 0 < n) :
    Multiplicative.toAdd (zeroSignChar 2 1 n
      (muPiDivThree hn (torsionOrigin isRationalCosine_piDivThree hn))) = 1 :=
  toAdd_zeroSignChar_mu_torsionOrigin isRationalCosine_piDivThree hn

private lemma eval_zeroPrime_torsionOrigin_three {n : ℕ} (hn : 0 < n) :
    Multiplicative.toAdd (zeroPrimeChar 2 1 n 3
      (muPiDivThree hn (torsionOrigin isRationalCosine_piDivThree hn))) = 1 := by
  rw [toAdd_zeroPrimeChar_mu_torsionOrigin 3 isRationalCosine_piDivThree hn]
  change (padicValNat 3 3 : ZMod 2) = 1
  rw [padicValNat_eq_of_eq_pow_mul (p := 3) (a := 3) (e := 1) (m := 1) rfl (by norm_num)]; rfl

private lemma eval_zeroPrime_torsionOrigin_ne {n p : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hp : 3 % p ≠ 0 := by norm_num) :
    Multiplicative.toAdd (zeroPrimeChar 2 1 n p
      (muPiDivThree hn (torsionOrigin isRationalCosine_piDivThree hn))) = 0 := by
  rw [toAdd_zeroPrimeChar_mu_torsionOrigin p isRationalCosine_piDivThree hn]
  change (padicValNat p 3 : ZMod 2) = 0
  rw [padicValNat_eq_of_eq_pow_mul (p := p) (a := 3) (e := 0) (m := 3) (by norm_num) hp]; rfl

private lemma eval_posPrime_torsionOrigin {n p : ℕ} [Fact p.Prime] (hn : 0 < n)
    (e m : ℕ) {v : ZMod 2} (hnm : n = p ^ e * m := by norm_num)
    (hm : m % p ≠ 0 := by norm_num) (hv : (e : ZMod 2) = v := by rfl) :
    Multiplicative.toAdd (posPrimeChar 2 1 n p
      (muPiDivThree hn (torsionOrigin isRationalCosine_piDivThree hn))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionOrigin p isRationalCosine_piDivThree hn]
  change (padicValNat p (1 * n) : ZMod 2) = v
  rw [one_mul, padicValNat_eq_of_eq_pow_mul hnm hm, hv]

private lemma eval_zeroSign_torsionPos {n : ℕ} (hn : 0 < n) :
    Multiplicative.toAdd (zeroSignChar 2 1 n
      (muPiDivThree hn (torsionPos isRationalCosine_piDivThree hn))) = 0 :=
  toAdd_zeroSignChar_mu_torsionPos isRationalCosine_piDivThree hn

private lemma eval_zeroPrime_torsionPos {n p : ℕ} [Fact p.Prime] (hn : 0 < n)
    (e m : ℕ) {v : ZMod 2} (hnm : n = p ^ e * m := by norm_num)
    (hm : m % p ≠ 0 := by norm_num) (hv : (e : ZMod 2) = v := by rfl) :
    Multiplicative.toAdd (zeroPrimeChar 2 1 n p
      (muPiDivThree hn (torsionPos isRationalCosine_piDivThree hn))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionPos p isRationalCosine_piDivThree hn]
  change (padicValNat p (1 * n) : ZMod 2) = v
  rw [one_mul, padicValNat_eq_of_eq_pow_mul hnm hm, hv]

private lemma eval_posPrime_torsionPos {n p : ℕ} [hp : Fact p.Prime] (hn : 0 < n) :
    Multiplicative.toAdd (posPrimeChar 2 1 n p
      (muPiDivThree hn (torsionPos isRationalCosine_piDivThree hn))) = 0 := by
  rw [toAdd_posPrimeChar_mu_torsionPos p isRationalCosine_piDivThree hn]
  change (padicValNat p 4 : ZMod 2) = 0
  by_cases hp2 : p = 2
  · subst hp2
    rw [padicValNat_eq_of_eq_pow_mul (p := 2) (a := 4) (e := 2) (m := 1) rfl (by norm_num)]; rfl
  · have hmod : 4 % p ≠ 0 := by
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      rcases eq_or_lt_of_le hp3 with rfl | hgt
      · norm_num
      · have hp4 : 4 ≤ p := hgt
        rcases eq_or_lt_of_le hp4 with rfl | hgt4
        · exact absurd hp.out (by norm_num : ¬ Nat.Prime 4)
        · rw [Nat.mod_eq_of_lt hgt4]; norm_num
    rw [padicValNat_eq_of_eq_pow_mul (p := p) (a := 4) (e := 0) (m := 4) (by norm_num) hmod]; rfl

private lemma eval_zeroSign_neg {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 1 n).toAffine.Nonsingular x y)
    (hy : y ≠ 0 := by norm_num) (hx : x < 0 := by norm_num) :
    Multiplicative.toAdd (zeroSignChar 2 1 n (muPiDivThree hn (.some x y hns))) = 1 := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_piDivThree hn hns hy]; simp [hx]

private lemma eval_zeroSign_nonneg {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 1 n).toAffine.Nonsingular x y)
    (hy : y ≠ 0 := by norm_num) (hx : ¬ x < 0 := by norm_num) :
    Multiplicative.toAdd (zeroSignChar 2 1 n (muPiDivThree hn (.some x y hns))) = 0 := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_piDivThree hn hns hy]; simp [hx]

private lemma eval_zeroPrime_int {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 1 n).toAffine.Nonsingular x y) (e_a : ℕ) (m_a : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hx : x = (((p : ℤ) ^ e_a * m_a : ℤ) : ℚ) / 1 := by norm_num)
    (hma : m_a % p ≠ 0 := by norm_num) (hmb : (1 : ℤ) % p ≠ 0 := by norm_num)
    (hv : ((e_a + 0 : ℕ) : ZMod 2) = v := by rfl) :
    Multiplicative.toAdd (zeroPrimeChar 2 1 n p (muPiDivThree hn (.some x y hns))) = v := by
  rw [toAdd_zeroPrimeChar_mu_some_div p isRationalCosine_piDivThree hn hns hy
    rfl (by simp : (1 : ℤ) = (p : ℤ) ^ 0 * 1) hma hmb hx, hv]

private lemma eval_posPrime_int {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 1 n).toAffine.Nonsingular x y) (e_a : ℕ) (m_a : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hx : x - ((2 : ℚ) - (1 : ℤ)) * n = (((p : ℤ) ^ e_a * m_a : ℤ) : ℚ) / 1 := by norm_num)
    (hma : m_a % p ≠ 0 := by norm_num) (hmb : (1 : ℤ) % p ≠ 0 := by norm_num)
    (hv : ((e_a + 0 : ℕ) : ZMod 2) = v := by rfl) :
    Multiplicative.toAdd (posPrimeChar 2 1 n p (muPiDivThree hn (.some x y hns))) = v := by
  rw [toAdd_posPrimeChar_mu_some_div p isRationalCosine_piDivThree hn hns hy
    rfl (by simp : (1 : ℤ) = (p : ℤ) ^ 0 * 1) hma hmb hx, hv]

private lemma eval_zeroPrime_div {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 1 n).toAffine.Nonsingular x y) (e_a e_b : ℕ) (m_a m_b : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hx : x = (((p : ℤ) ^ e_a * m_a : ℤ) : ℚ) / (((p : ℤ) ^ e_b * m_b : ℤ) : ℚ) := by norm_num)
    (hma : m_a % p ≠ 0 := by norm_num) (hmb : m_b % p ≠ 0 := by norm_num)
    (hv : ((e_a + e_b : ℕ) : ZMod 2) = v := by rfl) :
    Multiplicative.toAdd (zeroPrimeChar 2 1 n p (muPiDivThree hn (.some x y hns))) = v := by
  rw [toAdd_zeroPrimeChar_mu_some_div p isRationalCosine_piDivThree hn hns hy
    rfl rfl hma hmb hx, hv]

private lemma eval_posPrime_div {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 1 n).toAffine.Nonsingular x y) (e_a e_b : ℕ) (m_a m_b : ℤ) {v : ZMod 2}
    (hy : y ≠ 0 := by norm_num)
    (hx : x - ((2 : ℚ) - (1 : ℤ)) * n =
      (((p : ℤ) ^ e_a * m_a : ℤ) : ℚ) / (((p : ℤ) ^ e_b * m_b : ℤ) : ℚ) := by norm_num)
    (hma : m_a % p ≠ 0 := by norm_num) (hmb : m_b % p ≠ 0 := by norm_num)
    (hv : ((e_a + e_b : ℕ) : ZMod 2) = v := by rfl) :
    Multiplicative.toAdd (posPrimeChar 2 1 n p (muPiDivThree hn (.some x y hns))) = v := by
  rw [toAdd_posPrimeChar_mu_some_div p isRationalCosine_piDivThree hn hns hy
    rfl rfl hma hmb hx, hv]

private lemma rank_bound_piDivThree_of_matrix {n k m : ℕ} (hn : 0 < n) (hsq : Squarefree n)
    {x₀ y₀ : ℚ} (hns₀ : (curve 2 1 n).toAffine.Nonsingular x₀ y₀) (hy₀ : y₀ ≠ 0)
    (P : Fin k → (curve 2 1 n).toAffine.Point)
    (φ : Fin m → ((curve 2 1 n).toAffine.M →* Multiplicative (ZMod 2)))
    (A : Matrix (Fin (k + 2)) (Fin m) (ZMod 2))
    (B : Matrix (Fin m) (Fin (k + 2)) (ZMod 2))
    (hA0 : ∀ l : Fin m, Multiplicative.toAdd (φ l (muPiDivThree hn
      (torsionOrigin isRationalCosine_piDivThree hn))) = A 0 l)
    (hA1 : ∀ l : Fin m, Multiplicative.toAdd (φ l (muPiDivThree hn
      (torsionPos isRationalCosine_piDivThree hn))) = A 1 l)
    (hAP : ∀ (j : Fin k) (l : Fin m),
      Multiplicative.toAdd (φ l (muPiDivThree hn (P j))) = A j.succ.succ l)
    (hAB : A * B = 1 := by decide) :
    Squarefree n ∧ IsThetaCongruent 2 1 n ∧ LinearIndependent ℤ P ∧
      (∀ j : Fin k, ¬ IsOfFinAddOrder (P j)) ∧
      k ≤ mordellWeilRank 2 1 n ∧ k ≤ selmerRank isRationalCosine_piDivThree hn := by
  obtain ⟨hlin, hinf, hmw, hsel⟩ :=
    rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_piDivThree hn P φ A B
      hA0 hA1 hAP hAB
  exact ⟨hsq, isThetaCongruent_of_point isRationalCosine_piDivThree hn hns₀ hy₀,
    hlin, hinf, hmw, hsel⟩

end Helpers

/-! ### Rank-$3$ curve $E_{646,\pi/3}$ -/
section Curve646
/-- `646 = 2 * 17 * 19` is squarefree. -/
theorem squarefree_646 : Squarefree 646 :=
  squarefree_of_primes (l := [2, 17, 19]) (by simp; norm_num) (by decide) (by norm_num)
/-- The affine Weierstrass equation of $E_{646,\pi/3}$ is $y^2 = x^3 + 1292 x^2 - 1251948 x$. -/
theorem equation_piDivThree_646_iff (x y : ℚ) :
    (curve 2 1 646).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 1292 * x ^ 2 - 1251948 * x := by
  rw [equation_curve_iff]; norm_num
/-- The three independent rational points on $E_{646,\pi/3}$: `(-722, 34656)`, `(6137, 521645)`,
`(-1216, 40432)`. -/
@[expose]
def piDivThreePoints646 : Fin 3 → (curve 2 1 646).toAffine.Point :=
  ![.some (-722) 34656
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some 6137 521645
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (-1216) 40432
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))]
theorem piDivThreePoints646_def : piDivThreePoints646 =
    ![.some (-722) 34656
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some 6137 521645
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (-1216) 40432
        (nonsingular_curve_of_equation isRationalCosine_piDivThree
          (by norm_num) (by norm_num))] := rfl
@[simp, grind =] theorem piDivThreePoints646_apply (j : Fin 3) : piDivThreePoints646 j =
    (![.some (-722) 34656
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some 6137 521645
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (-1216) 40432
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))] :
      Fin 3 → (curve 2 1 646).toAffine.Point) j := rfl
private noncomputable def piDivThreeChars646 :
    Fin 5 → ((curve 2 1 646).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 1 646, zeroPrimeChar 2 1 646 2, zeroPrimeChar 2 1 646 3,
    zeroPrimeChar 2 1 646 17, posPrimeChar 2 1 646 19]
private def piDivThreeMatA646 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0, 1], ![0, 1, 0, 1, 0], ![1, 1, 0, 0, 1], ![0, 0, 0, 1, 1],
    ![1, 0, 0, 0, 1]]
private def piDivThreeMatB646 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 1, 0], ![0, 0, 1, 0, 1], ![1, 0, 0, 0, 1], ![0, 1, 1, 0, 1],
    ![0, 1, 1, 1, 1]]
/-- Rank-$3$ verification for $E_{646,\pi/3}$: `646` is a squarefree $\pi/3$-congruent number, the
three points in `piDivThreePoints646` are $\mathbb{Z}$-linearly independent of infinite order,
and $3 \le r_{\pi/3}^g(646) \le s_{\pi/3}(646)$. -/
theorem rank_bound_piDivThree_646 :
    Squarefree 646 ∧ IsThetaCongruent 2 1 646 ∧ LinearIndependent ℤ piDivThreePoints646 ∧
      (∀ j, ¬ IsOfFinAddOrder (piDivThreePoints646 j)) ∧ 3 ≤ mordellWeilRank 2 1 646 ∧
      3 ≤ selmerRank isRationalCosine_piDivThree (by norm_num : 0 < 646) :=
  let hn : 0 < 646 := by norm_num
  rank_bound_piDivThree_of_matrix hn squarefree_646
    (nonsingular_curve_of_equation isRationalCosine_piDivThree hn
      (x := (-722)) (y := 34656) (by norm_num))
    (by norm_num) piDivThreePoints646 piDivThreeChars646 piDivThreeMatA646 piDivThreeMatB646
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionOrigin hn | ⟨1, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨2, _⟩ => eval_zeroPrime_torsionOrigin_three hn
      | ⟨3, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨4, _⟩ => eval_posPrime_torsionOrigin hn 1 34)
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionPos hn | ⟨1, _⟩ => eval_zeroPrime_torsionPos hn 1 323
      | ⟨2, _⟩ => eval_zeroPrime_torsionPos hn 0 646 | ⟨3, _⟩ => eval_zeroPrime_torsionPos hn 1 38
      | ⟨4, _⟩ => eval_posPrime_torsionPos hn)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨0, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 1 (-361)
      | ⟨0, _⟩, ⟨2, _⟩ => eval_zeroPrime_int hn _ 0 (-722)
      | ⟨0, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 0 (-722)
      | ⟨0, _⟩, ⟨4, _⟩ => eval_posPrime_int hn _ 1 (-72)
      | ⟨1, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨1, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 0 6137
      | ⟨1, _⟩, ⟨2, _⟩ => eval_zeroPrime_int hn _ 0 6137
      | ⟨1, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 1 361
      | ⟨1, _⟩, ⟨4, _⟩ => eval_posPrime_int hn _ 1 289 | ⟨2, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨2, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 6 (-19)
      | ⟨2, _⟩, ⟨2, _⟩ => eval_zeroPrime_int hn _ 0 (-1216)
      | ⟨2, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 0 (-1216)
      | ⟨2, _⟩, ⟨4, _⟩ => eval_posPrime_int hn _ 1 (-98))
end Curve646

/-! ### Rank-$4$ curve $E_{172081,\pi/3}$ -/
section Curve172081
/-- `172081 = 7 * 13 * 31 * 61` is squarefree. -/
theorem squarefree_172081 : Squarefree 172081 :=
  squarefree_of_primes (l := [7, 13, 31, 61]) (by simp; norm_num) (by decide) (by norm_num)
/-- The affine Weierstrass equation of $E_{172081,\pi/3}$ is
$y^2 = x^3 + 344162 x^2 - 88835611683 x$. -/
theorem equation_piDivThree_172081_iff (x y : ℚ) :
    (curve 2 1 172081).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 344162 * x ^ 2 - 88835611683 * x := by
  rw [equation_curve_iff]; norm_num
/-- The four independent rational points on $E_{172081,\pi/3}$: `(-505141, -61627202)`, `(-58621,
-78669382)`, `(-440076, -143244738)`, `(224175, 92987790)`. -/
@[expose]
def piDivThreePoints172081 : Fin 4 → (curve 2 1 172081).toAffine.Point :=
  ![.some (-505141) (-61627202)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (-58621) (-78669382)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (-440076) (-143244738)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some 224175 92987790
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))]
theorem piDivThreePoints172081_def : piDivThreePoints172081 =
    ![.some (-505141) (-61627202)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (-58621) (-78669382)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (-440076) (-143244738)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some 224175 92987790
        (nonsingular_curve_of_equation isRationalCosine_piDivThree
          (by norm_num) (by norm_num))] := rfl
@[simp, grind =] theorem piDivThreePoints172081_apply (j : Fin 4) : piDivThreePoints172081 j =
    (![.some (-505141) (-61627202)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (-58621) (-78669382)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (-440076) (-143244738)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some 224175 92987790
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))] :
      Fin 4 → (curve 2 1 172081).toAffine.Point) j := rfl
private noncomputable def piDivThreeChars172081 :
    Fin 6 → ((curve 2 1 172081).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 1 172081, posPrimeChar 2 1 172081 2, zeroPrimeChar 2 1 172081 7,
    posPrimeChar 2 1 172081 7, zeroPrimeChar 2 1 172081 13, posPrimeChar 2 1 172081 13]
private def piDivThreeMatA172081 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0], ![1, 1, 0, 1, 0, 1], ![1, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 0]]
private def piDivThreeMatB172081 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 1], ![1, 0, 1, 0, 0, 1],
    ![0, 1, 1, 0, 1, 1], ![1, 0, 0, 1, 0, 1]]
/-- Rank-$4$ verification for $E_{172081,\pi/3}$: `172081` is a squarefree $\pi/3$-congruent
number, the four points in `piDivThreePoints172081` are $\mathbb{Z}$-linearly independent of
infinite order, and $4 \le r_{\pi/3}^g(172081) \le s_{\pi/3}(172081)$. -/
theorem rank_bound_piDivThree_172081 :
    Squarefree 172081 ∧ IsThetaCongruent 2 1 172081 ∧ LinearIndependent ℤ piDivThreePoints172081 ∧
      (∀ j, ¬ IsOfFinAddOrder (piDivThreePoints172081 j)) ∧ 4 ≤ mordellWeilRank 2 1 172081 ∧
      4 ≤ selmerRank isRationalCosine_piDivThree (by norm_num : 0 < 172081) :=
  let hn : 0 < 172081 := by norm_num
  rank_bound_piDivThree_of_matrix hn squarefree_172081
    (nonsingular_curve_of_equation isRationalCosine_piDivThree hn
      (x := (-505141)) (y := (-61627202)) (by norm_num))
    (by norm_num) piDivThreePoints172081 piDivThreeChars172081
    piDivThreeMatA172081 piDivThreeMatB172081
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionOrigin hn
      | ⟨1, _⟩ => eval_posPrime_torsionOrigin hn 0 172081
      | ⟨2, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨3, _⟩ => eval_posPrime_torsionOrigin hn 1 24583
      | ⟨4, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨5, _⟩ => eval_posPrime_torsionOrigin hn 1 13237)
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionPos hn | ⟨1, _⟩ => eval_posPrime_torsionPos hn
      | ⟨2, _⟩ => eval_zeroPrime_torsionPos hn 1 24583 | ⟨3, _⟩ => eval_posPrime_torsionPos hn
      | ⟨4, _⟩ => eval_zeroPrime_torsionPos hn 1 13237 | ⟨5, _⟩ => eval_posPrime_torsionPos hn)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨0, _⟩, ⟨1, _⟩ => eval_posPrime_int hn _ 1 (-338611)
      | ⟨0, _⟩, ⟨2, _⟩ => eval_zeroPrime_int hn _ 2 (-10309)
      | ⟨0, _⟩, ⟨3, _⟩ => eval_posPrime_int hn _ 1 (-96746)
      | ⟨0, _⟩, ⟨4, _⟩ => eval_zeroPrime_int hn _ 2 (-2989)
      | ⟨0, _⟩, ⟨5, _⟩ => eval_posPrime_int hn _ 1 (-52094)
      | ⟨1, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨1, _⟩, ⟨1, _⟩ => eval_posPrime_int hn _ 1 (-115351)
      | ⟨1, _⟩, ⟨2, _⟩ => eval_zeroPrime_int hn _ 0 (-58621)
      | ⟨1, _⟩, ⟨3, _⟩ => eval_posPrime_int hn _ 0 (-230702)
      | ⟨1, _⟩, ⟨4, _⟩ => eval_zeroPrime_int hn _ 0 (-58621)
      | ⟨1, _⟩, ⟨5, _⟩ => eval_posPrime_int hn _ 0 (-230702)
      | ⟨2, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨2, _⟩, ⟨1, _⟩ => eval_posPrime_int hn _ 0 (-612157)
      | ⟨2, _⟩, ⟨2, _⟩ => eval_zeroPrime_int hn _ 1 (-62868)
      | ⟨2, _⟩, ⟨3, _⟩ => eval_posPrime_int hn _ 2 (-12493)
      | ⟨2, _⟩, ⟨4, _⟩ => eval_zeroPrime_int hn _ 2 (-2604)
      | ⟨2, _⟩, ⟨5, _⟩ => eval_posPrime_int hn _ 1 (-47089)
      | ⟨3, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨3, _⟩, ⟨1, _⟩ => eval_posPrime_int hn _ 1 26047
      | ⟨3, _⟩, ⟨2, _⟩ => eval_zeroPrime_int hn _ 2 4575
      | ⟨3, _⟩, ⟨3, _⟩ => eval_posPrime_int hn _ 1 7442
      | ⟨3, _⟩, ⟨4, _⟩ => eval_zeroPrime_int hn _ 0 224175
      | ⟨3, _⟩, ⟨5, _⟩ => eval_posPrime_int hn _ 0 52094)
end Curve172081

/-! ### Rank-$5$ curve $E_{221746,\pi/3}$ -/
section Curve221746
/-- `221746 = 2 * 7 * 47 * 337` is squarefree. -/
theorem squarefree_221746 : Squarefree 221746 :=
  squarefree_of_primes (l := [2, 7, 47, 337]) (by simp; norm_num) (by decide) (by norm_num)
/-- The affine Weierstrass equation of $E_{221746,\pi/3}$ is
$y^2 = x^3 + 443492 x^2 - 147513865548 x$. -/
theorem equation_piDivThree_221746_iff (x y : ℚ) :
    (curve 2 1 221746).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 443492 * x ^ 2 - 147513865548 * x := by
  rw [equation_curve_iff]; norm_num
/-- The five independent rational points on $E_{221746,\pi/3}$: `(345450, 207822720)`, `(-15792,
49357896)`, `(994896, 1130036040)`, `(-13254, -45063600)`, `(-386575, -255989965)`. -/
@[expose]
def piDivThreePoints221746 : Fin 5 → (curve 2 1 221746).toAffine.Point :=
  ![.some 345450 207822720
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (-15792) 49357896
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some 994896 1130036040
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (-13254) (-45063600)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (-386575) (-255989965)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))]
theorem piDivThreePoints221746_def : piDivThreePoints221746 =
    ![.some 345450 207822720
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (-15792) 49357896
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some 994896 1130036040
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (-13254) (-45063600)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (-386575) (-255989965)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree
          (by norm_num) (by norm_num))] := rfl
@[simp, grind =] theorem piDivThreePoints221746_apply (j : Fin 5) : piDivThreePoints221746 j =
    (![.some 345450 207822720
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (-15792) 49357896
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some 994896 1130036040
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (-13254) (-45063600)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (-386575) (-255989965)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))] :
      Fin 5 → (curve 2 1 221746).toAffine.Point) j := rfl
private noncomputable def piDivThreeChars221746 :
    Fin 7 → ((curve 2 1 221746).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 1 221746, zeroPrimeChar 2 1 221746 2, posPrimeChar 2 1 221746 2,
    zeroPrimeChar 2 1 221746 7, posPrimeChar 2 1 221746 7, zeroPrimeChar 2 1 221746 337,
    posPrimeChar 2 1 221746 337]
private def piDivThreeMatA221746 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0, 1, 0, 1], ![0, 1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 0, 0],
    ![1, 0, 1, 1, 1, 0, 0], ![0, 0, 1, 0, 1, 0, 0], ![1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0, 0]]
private def piDivThreeMatB221746 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of ![![0, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 1, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 0, 1], ![0, 1, 0, 0, 1, 1, 1], ![1, 0, 1, 1, 0, 1, 1]]
/-- Rank-$5$ verification for $E_{221746,\pi/3}$: `221746` is a squarefree $\pi/3$-congruent
number, the five points in `piDivThreePoints221746` are $\mathbb{Z}$-linearly independent of
infinite order, and $5 \le r_{\pi/3}^g(221746) \le s_{\pi/3}(221746)$. -/
theorem rank_bound_piDivThree_221746 :
    Squarefree 221746 ∧ IsThetaCongruent 2 1 221746 ∧ LinearIndependent ℤ piDivThreePoints221746 ∧
      (∀ j, ¬ IsOfFinAddOrder (piDivThreePoints221746 j)) ∧ 5 ≤ mordellWeilRank 2 1 221746 ∧
      5 ≤ selmerRank isRationalCosine_piDivThree (by norm_num : 0 < 221746) :=
  let hn : 0 < 221746 := by norm_num
  rank_bound_piDivThree_of_matrix hn squarefree_221746
    (nonsingular_curve_of_equation isRationalCosine_piDivThree hn
      (x := 345450) (y := 207822720) (by norm_num))
    (by norm_num) piDivThreePoints221746 piDivThreeChars221746
    piDivThreeMatA221746 piDivThreeMatB221746
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionOrigin hn | ⟨1, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨2, _⟩ => eval_posPrime_torsionOrigin hn 1 110873
      | ⟨3, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨4, _⟩ => eval_posPrime_torsionOrigin hn 1 31678
      | ⟨5, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨6, _⟩ => eval_posPrime_torsionOrigin hn 1 658)
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionPos hn | ⟨1, _⟩ => eval_zeroPrime_torsionPos hn 1 110873
      | ⟨2, _⟩ => eval_posPrime_torsionPos hn | ⟨3, _⟩ => eval_zeroPrime_torsionPos hn 1 31678
      | ⟨4, _⟩ => eval_posPrime_torsionPos hn | ⟨5, _⟩ => eval_zeroPrime_torsionPos hn 1 658
      | ⟨6, _⟩ => eval_posPrime_torsionPos hn)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨0, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 1 172725
      | ⟨0, _⟩, ⟨2, _⟩ => eval_posPrime_int hn _ 3 15463
      | ⟨0, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 2 7050
      | ⟨0, _⟩, ⟨4, _⟩ => eval_posPrime_int hn _ 1 17672
      | ⟨0, _⟩, ⟨5, _⟩ => eval_zeroPrime_int hn _ 0 345450
      | ⟨0, _⟩, ⟨6, _⟩ => eval_posPrime_int hn _ 0 123704
      | ⟨1, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨1, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 4 (-987)
      | ⟨1, _⟩, ⟨2, _⟩ => eval_posPrime_int hn _ 1 (-118769)
      | ⟨1, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 1 (-2256)
      | ⟨1, _⟩, ⟨4, _⟩ => eval_posPrime_int hn _ 1 (-33934)
      | ⟨1, _⟩, ⟨5, _⟩ => eval_zeroPrime_int hn _ 0 (-15792)
      | ⟨1, _⟩, ⟨6, _⟩ => eval_posPrime_int hn _ 0 (-237538)
      | ⟨2, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨2, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 4 62181
      | ⟨2, _⟩, ⟨2, _⟩ => eval_posPrime_int hn _ 1 386575
      | ⟨2, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 2 20304
      | ⟨2, _⟩, ⟨4, _⟩ => eval_posPrime_int hn _ 1 110450
      | ⟨2, _⟩, ⟨5, _⟩ => eval_zeroPrime_int hn _ 0 994896
      | ⟨2, _⟩, ⟨6, _⟩ => eval_posPrime_int hn _ 0 773150
      | ⟨3, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨3, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 1 (-6627)
      | ⟨3, _⟩, ⟨2, _⟩ => eval_posPrime_int hn _ 3 (-29375)
      | ⟨3, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 0 (-13254)
      | ⟨3, _⟩, ⟨4, _⟩ => eval_posPrime_int hn _ 0 (-235000)
      | ⟨3, _⟩, ⟨5, _⟩ => eval_zeroPrime_int hn _ 0 (-13254)
      | ⟨3, _⟩, ⟨6, _⟩ => eval_posPrime_int hn _ 0 (-235000)
      | ⟨4, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨4, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 0 (-386575)
      | ⟨4, _⟩, ⟨2, _⟩ => eval_posPrime_int hn _ 0 (-608321)
      | ⟨4, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 1 (-55225)
      | ⟨4, _⟩, ⟨4, _⟩ => eval_posPrime_int hn _ 1 (-86903)
      | ⟨4, _⟩, ⟨5, _⟩ => eval_zeroPrime_int hn _ 0 (-386575)
      | ⟨4, _⟩, ⟨6, _⟩ => eval_posPrime_int hn _ 0 (-608321))
end Curve221746

/-! ### Rank-$6$ curve $E_{11229594411,\pi/3}$ -/
section Curve11229594411
/-- `11229594411 = 3 * 7 * 31 * 139 * 193 * 643` is squarefree. -/
theorem squarefree_11229594411 : Squarefree 11229594411 :=
  squarefree_of_primes (l := [3, 7, 31, 139, 193, 643]) (by simp; norm_num) (by decide)
    (by norm_num)
/-- The affine Weierstrass equation of $E_{11229594411,\pi/3}$ is
$y^2 = x^3 + 22459188822 x^2 - 378311371906687310763 x$. -/
theorem equation_piDivThree_11229594411_iff (x y : ℚ) :
    (curve 2 1 11229594411).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 22459188822 * x ^ 2 - 378311371906687310763 * x := by
  rw [equation_curve_iff]; norm_num
/-- The six independent rational points on $E_{11229594411,\pi/3}$: `(904103532759/25,
-992069570757491352/125)`, `(1541731888897/16, 2090318638263775025/64)`,
`(265444083202036/2025, 4636387440736982658134/91125)`, `(719501508201/64,
40873417425022581/512)`, `(13006760076899764/269361, 1693181585331404000267498/139798359)`,
`(50286669020153449/278784, 11896090671289659453790795/147197952)`. -/
@[expose]
def piDivThreePoints11229594411 : Fin 6 → (curve 2 1 11229594411).toAffine.Point :=
  ![.some (904103532759 / 25) (-992069570757491352 / 125)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (1541731888897 / 16) (2090318638263775025 / 64)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (265444083202036 / 2025) (4636387440736982658134 / 91125)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (719501508201 / 64) (40873417425022581 / 512)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (13006760076899764 / 269361) (1693181585331404000267498 / 139798359)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (50286669020153449 / 278784) (11896090671289659453790795 / 147197952)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))]
theorem piDivThreePoints11229594411_def : piDivThreePoints11229594411 =
    ![.some (904103532759 / 25) (-992069570757491352 / 125)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (1541731888897 / 16) (2090318638263775025 / 64)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (265444083202036 / 2025) (4636387440736982658134 / 91125)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (719501508201 / 64) (40873417425022581 / 512)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (13006760076899764 / 269361) (1693181585331404000267498 / 139798359)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (50286669020153449 / 278784) (11896090671289659453790795 / 147197952)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree
          (by norm_num) (by norm_num))] := rfl
@[simp, grind =] theorem piDivThreePoints11229594411_apply (j : Fin 6) :
    piDivThreePoints11229594411 j =
    (![.some (904103532759 / 25) (-992069570757491352 / 125)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (1541731888897 / 16) (2090318638263775025 / 64)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (265444083202036 / 2025) (4636387440736982658134 / 91125)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (719501508201 / 64) (40873417425022581 / 512)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (13006760076899764 / 269361) (1693181585331404000267498 / 139798359)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (50286669020153449 / 278784) (11896090671289659453790795 / 147197952)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))] :
      Fin 6 → (curve 2 1 11229594411).toAffine.Point) j := rfl
private noncomputable def piDivThreeChars11229594411 :
    Fin 8 → ((curve 2 1 11229594411).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 1 11229594411, zeroPrimeChar 2 1 11229594411 3, zeroPrimeChar 2 1 11229594411 7,
    posPrimeChar 2 1 11229594411 7, zeroPrimeChar 2 1 11229594411 31,
    posPrimeChar 2 1 11229594411 139, zeroPrimeChar 2 1 11229594411 193,
    posPrimeChar 2 1 11229594411 193]
private def piDivThreeMatA11229594411 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 0, 1, 0, 1], ![0, 1, 1, 0, 1, 0, 1, 0], ![0, 1, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 1, 1, 0, 1], ![0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 1]]
private def piDivThreeMatB11229594411 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 1, 1, 0], ![0, 1, 0, 1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 1], ![0, 1, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1], ![0, 1, 1, 0, 0, 0, 1, 1]]
/-- Rank-$6$ verification for $E_{11229594411,\pi/3}$: `11229594411` is a squarefree
$\pi/3$-congruent number, the six points in `piDivThreePoints11229594411` are
$\mathbb{Z}$-linearly independent of infinite order, and $6 \le r_{\pi/3}^g(11229594411) \le
s_{\pi/3}(11229594411)$. -/
theorem rank_bound_piDivThree_11229594411 :
    Squarefree 11229594411 ∧ IsThetaCongruent 2 1 11229594411 ∧
      LinearIndependent ℤ piDivThreePoints11229594411 ∧
      (∀ j, ¬ IsOfFinAddOrder (piDivThreePoints11229594411 j)) ∧
      6 ≤ mordellWeilRank 2 1 11229594411 ∧
      6 ≤ selmerRank isRationalCosine_piDivThree (by norm_num : 0 < 11229594411) :=
  let hn : 0 < 11229594411 := by norm_num
  rank_bound_piDivThree_of_matrix hn squarefree_11229594411
    (nonsingular_curve_of_equation isRationalCosine_piDivThree hn
      (x := (904103532759 / 25)) (y := (-992069570757491352 / 125)) (by norm_num))
    (by norm_num) piDivThreePoints11229594411 piDivThreeChars11229594411
    piDivThreeMatA11229594411 piDivThreeMatB11229594411
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionOrigin hn | ⟨1, _⟩ => eval_zeroPrime_torsionOrigin_three hn
      | ⟨2, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨3, _⟩ => eval_posPrime_torsionOrigin hn 1 1604227773
      | ⟨4, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨5, _⟩ => eval_posPrime_torsionOrigin hn 1 80788449
      | ⟨6, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨7, _⟩ => eval_posPrime_torsionOrigin hn 1 58184427)
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionPos hn | ⟨1, _⟩ => eval_zeroPrime_torsionPos hn 1 3743198137
      | ⟨2, _⟩ => eval_zeroPrime_torsionPos hn 1 1604227773 | ⟨3, _⟩ => eval_posPrime_torsionPos hn
      | ⟨4, _⟩ => eval_zeroPrime_torsionPos hn 1 362244981 | ⟨5, _⟩ => eval_posPrime_torsionPos hn
      | ⟨6, _⟩ => eval_zeroPrime_torsionPos hn 1 58184427 | ⟨7, _⟩ => eval_posPrime_torsionPos hn)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨0, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 1 0 301367844253 25
      | ⟨0, _⟩, ⟨2, _⟩ => eval_zeroPrime_div hn _ 1 0 129157647537 25
      | ⟨0, _⟩, ⟨3, _⟩ => eval_posPrime_div hn _ 1 0 89051953212 25
      | ⟨0, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 2 0 940794519 25
      | ⟨0, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 0 0 623363672484 25
      | ⟨0, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 1 0 4684474263 25
      | ⟨0, _⟩, ⟨7, _⟩ => eval_posPrime_div hn _ 1 0 3229863588 25
      | ⟨1, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨1, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 0 0 1541731888897 16
      | ⟨1, _⟩, ⟨2, _⟩ => eval_zeroPrime_div hn _ 0 0 1541731888897 16
      | ⟨1, _⟩, ⟨3, _⟩ => eval_posPrime_div hn _ 0 0 1362058378321 16
      | ⟨1, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 0 0 1541731888897 16
      | ⟨1, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 1 0 9798981139 16
      | ⟨1, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 1 0 7988248129 16
      | ⟨1, _⟩, ⟨7, _⟩ => eval_posPrime_div hn _ 1 0 7057297297 16
      | ⟨2, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨2, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 0 4 265444083202036 25
      | ⟨2, _⟩, ⟨2, _⟩ => eval_zeroPrime_div hn _ 0 0 265444083202036 2025
      | ⟨2, _⟩, ⟨3, _⟩ => eval_posPrime_div hn _ 0 0 242704154519761 2025
      | ⟨2, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 1 0 8562712361356 2025
      | ⟨2, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 1 0 1746073054099 2025
      | ⟨2, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 2 0 7126206964 2025
      | ⟨2, _⟩, ⟨7, _⟩ => eval_posPrime_div hn _ 1 0 1257534479377 2025
      | ⟨3, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨3, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 1 0 239833836067 64
      | ⟨3, _⟩, ⟨2, _⟩ => eval_zeroPrime_div hn _ 2 0 14683704249 64
      | ⟨3, _⟩, ⟨3, _⟩ => eval_posPrime_div hn _ 1 0 115352271 64
      | ⟨3, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 2 0 748700841 64
      | ⟨3, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 0 0 807465897 64
      | ⟨3, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 0 0 719501508201 64
      | ⟨3, _⟩, ⟨7, _⟩ => eval_posPrime_div hn _ 0 0 807465897 64
      | ⟨4, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨4, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 0 2 13006760076899764 29929
      | ⟨4, _⟩, ⟨2, _⟩ => eval_zeroPrime_div hn _ 2 0 265444083202036 269361
      | ⟨4, _⟩, ⟨3, _⟩ => eval_posPrime_div hn _ 1 0 1425992185251199 269361
      | ⟨4, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 1 0 419572905706444 269361
      | ⟨4, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 1 0 71812556091787 269361
      | ⟨4, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 2 0 349184141236 269361
      | ⟨4, _⟩, ⟨7, _⟩ => eval_posPrime_div hn _ 1 0 51719923817401 269361
      | ⟨5, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨5, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 0 2 50286669020153449 30976
      | ⟨5, _⟩, ⟨2, _⟩ => eval_zeroPrime_div hn _ 0 0 50286669020153449 278784
      | ⟨5, _⟩, ⟨3, _⟩ => eval_posPrime_div hn _ 0 0 47156037771877225 278784
      | ⟨5, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 0 0 50286669020153449 278784
      | ⟨5, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 1 0 339252070301275 278784
      | ⟨5, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 2 0 1350013933801 278784
      | ⟨5, _⟩, ⟨7, _⟩ => eval_posPrime_div hn _ 1 0 244331801926825 278784)
end Curve11229594411

/-! ### Rank-$7$ curve $E_{365803464586,\pi/3}$ -/
section Curve365803464586
/-- `365803464586 = 2 * 7 * 17 * 47 * 53 * 97 * 6361` is squarefree. -/
theorem squarefree_365803464586 : Squarefree 365803464586 :=
  squarefree_of_primes (l := [2, 7, 17, 47, 53, 97, 6361]) (by simp; norm_num) (by decide)
    (by norm_num)
/-- The affine Weierstrass equation of $E_{365803464586,\pi/3}$ is
$y^2 = x^3 + 731606929172 x^2 - 401436524109362868454188 x$. -/
theorem equation_piDivThree_365803464586_iff (x y : ℚ) :
    (curve 2 1 365803464586).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 731606929172 * x ^ 2 - 401436524109362868454188 * x := by
  rw [equation_curve_iff]; norm_num
/-- The seven independent rational points on $E_{365803464586,\pi/3}$: `(433764757524,
212456676940982628)`, `(1291274050073, -1689545579159165609)`, `(-59335333874904423/3644281,
-570541659890431976790514695/6956932429)`, `(11954902524369/4, -45277466996084516865/8)`,
`(2138828658027602/5329, 56890395483549429623312/389017)`, `(786769181014433554/80089,
721982407380536692088852160/22665187)`, `(-562236028164373765342/540237049,
3617165210435366625559445197360/12556729729907)`. -/
@[expose]
def piDivThreePoints365803464586 : Fin 7 → (curve 2 1 365803464586).toAffine.Point :=
  ![.some 433764757524 212456676940982628
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some 1291274050073 (-1689545579159165609)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (-59335333874904423 / 3644281) (-570541659890431976790514695 / 6956932429)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (11954902524369 / 4) (-45277466996084516865 / 8)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (2138828658027602 / 5329) (56890395483549429623312 / 389017)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (786769181014433554 / 80089) (721982407380536692088852160 / 22665187)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
    .some (-562236028164373765342 / 540237049) (3617165210435366625559445197360 / 12556729729907)
      (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))]
theorem piDivThreePoints365803464586_def : piDivThreePoints365803464586 =
    ![.some 433764757524 212456676940982628
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some 1291274050073 (-1689545579159165609)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (-59335333874904423 / 3644281) (-570541659890431976790514695 / 6956932429)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (11954902524369 / 4) (-45277466996084516865 / 8)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (2138828658027602 / 5329) (56890395483549429623312 / 389017)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (786769181014433554 / 80089) (721982407380536692088852160 / 22665187)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
      .some (-562236028164373765342 / 540237049) (3617165210435366625559445197360 / 12556729729907)
        (nonsingular_curve_of_equation isRationalCosine_piDivThree
          (by norm_num) (by norm_num))] := rfl
@[simp, grind =] theorem piDivThreePoints365803464586_apply (j : Fin 7) :
    piDivThreePoints365803464586 j =
    (![.some 433764757524 212456676940982628
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some 1291274050073 (-1689545579159165609)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (-59335333874904423 / 3644281) (-570541659890431976790514695 / 6956932429)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (11954902524369 / 4) (-45277466996084516865 / 8)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (2138828658027602 / 5329) (56890395483549429623312 / 389017)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (786769181014433554 / 80089) (721982407380536692088852160 / 22665187)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num)),
       .some (-562236028164373765342 / 540237049) (3617165210435366625559445197360 / 12556729729907)
         (nonsingular_curve_of_equation isRationalCosine_piDivThree (by norm_num) (by norm_num))] :
      Fin 7 → (curve 2 1 365803464586).toAffine.Point) j := rfl
private noncomputable def piDivThreeChars365803464586 :
    Fin 9 → ((curve 2 1 365803464586).toAffine.M →* Multiplicative (ZMod 2)) :=
  ![zeroSignChar 2 1 365803464586, zeroPrimeChar 2 1 365803464586 2,
    posPrimeChar 2 1 365803464586 2, zeroPrimeChar 2 1 365803464586 3,
    zeroPrimeChar 2 1 365803464586 7, posPrimeChar 2 1 365803464586 7,
    zeroPrimeChar 2 1 365803464586 17, zeroPrimeChar 2 1 365803464586 97,
    posPrimeChar 2 1 365803464586 97]
private def piDivThreeMatA365803464586 : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1, 0, 1, 0, 0, 1], ![0, 1, 0, 0, 1, 0, 1, 1, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 1, 0], ![1, 0, 0, 1, 1, 1, 0, 1, 1],
    ![0, 0, 0, 1, 1, 0, 0, 1, 1], ![0, 1, 1, 0, 0, 0, 0, 0, 1], ![0, 1, 1, 0, 0, 1, 1, 0, 1],
    ![1, 1, 1, 0, 1, 0, 1, 0, 1]]
private def piDivThreeMatB365803464586 : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 1, 1, 0],
    ![1, 1, 1, 1, 0, 0, 0, 0, 1], ![1, 1, 0, 1, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 1, 0, 1, 1],
    ![0, 1, 1, 0, 1, 0, 0, 0, 1], ![0, 1, 1, 0, 1, 0, 1, 1, 1], ![0, 1, 1, 1, 0, 1, 0, 1, 0],
    ![1, 0, 1, 0, 0, 0, 0, 1, 1]]
/-- Rank-$7$ verification for $E_{365803464586,\pi/3}$: `365803464586` is a squarefree
$\pi/3$-congruent number, the seven points in `piDivThreePoints365803464586` are
$\mathbb{Z}$-linearly independent of infinite order, and $7 \le r_{\pi/3}^g(365803464586) \le
s_{\pi/3}(365803464586)$. -/
theorem rank_bound_piDivThree_365803464586 :
    Squarefree 365803464586 ∧ IsThetaCongruent 2 1 365803464586 ∧
      LinearIndependent ℤ piDivThreePoints365803464586 ∧
      (∀ j, ¬ IsOfFinAddOrder (piDivThreePoints365803464586 j)) ∧
      7 ≤ mordellWeilRank 2 1 365803464586 ∧
      7 ≤ selmerRank isRationalCosine_piDivThree (by norm_num : 0 < 365803464586) :=
  let hn : 0 < 365803464586 := by norm_num
  rank_bound_piDivThree_of_matrix hn squarefree_365803464586
    (nonsingular_curve_of_equation isRationalCosine_piDivThree hn
      (x := 433764757524) (y := 212456676940982628) (by norm_num))
    (by norm_num) piDivThreePoints365803464586 piDivThreeChars365803464586
    piDivThreeMatA365803464586 piDivThreeMatB365803464586
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionOrigin hn | ⟨1, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨2, _⟩ => eval_posPrime_torsionOrigin hn 1 182901732293
      | ⟨3, _⟩ => eval_zeroPrime_torsionOrigin_three hn
      | ⟨4, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨5, _⟩ => eval_posPrime_torsionOrigin hn 1 52257637798
      | ⟨6, _⟩ => eval_zeroPrime_torsionOrigin_ne hn | ⟨7, _⟩ => eval_zeroPrime_torsionOrigin_ne hn
      | ⟨8, _⟩ => eval_posPrime_torsionOrigin hn 1 3771169738)
    (fun
      | ⟨0, _⟩ => eval_zeroSign_torsionPos hn
      | ⟨1, _⟩ => eval_zeroPrime_torsionPos hn 1 182901732293
      | ⟨2, _⟩ => eval_posPrime_torsionPos hn
      | ⟨3, _⟩ => eval_zeroPrime_torsionPos hn 0 365803464586
      | ⟨4, _⟩ => eval_zeroPrime_torsionPos hn 1 52257637798
      | ⟨5, _⟩ => eval_posPrime_torsionPos hn
      | ⟨6, _⟩ => eval_zeroPrime_torsionPos hn 1 21517850858
      | ⟨7, _⟩ => eval_zeroPrime_torsionPos hn 1 3771169738 | ⟨8, _⟩ => eval_posPrime_torsionPos hn)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨0, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 2 108441189381
      | ⟨0, _⟩, ⟨2, _⟩ => eval_posPrime_int hn _ 1 33980646469
      | ⟨0, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 1 144588252508
      | ⟨0, _⟩, ⟨4, _⟩ => eval_zeroPrime_int hn _ 1 61966393932
      | ⟨0, _⟩, ⟨5, _⟩ => eval_posPrime_int hn _ 2 1386965162
      | ⟨0, _⟩, ⟨6, _⟩ => eval_zeroPrime_int hn _ 2 1500916116
      | ⟨0, _⟩, ⟨7, _⟩ => eval_zeroPrime_int hn _ 0 433764757524
      | ⟨0, _⟩, ⟨8, _⟩ => eval_posPrime_int hn _ 0 67961292938
      | ⟨1, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨1, _⟩, ⟨1, _⟩ => eval_zeroPrime_int hn _ 0 1291274050073
      | ⟨1, _⟩, ⟨2, _⟩ => eval_posPrime_int hn _ 0 925470585487
      | ⟨1, _⟩, ⟨3, _⟩ => eval_zeroPrime_int hn _ 0 1291274050073
      | ⟨1, _⟩, ⟨4, _⟩ => eval_zeroPrime_int hn _ 1 184467721439
      | ⟨1, _⟩, ⟨5, _⟩ => eval_posPrime_int hn _ 1 132210083641
      | ⟨1, _⟩, ⟨6, _⟩ => eval_zeroPrime_int hn _ 0 1291274050073
      | ⟨1, _⟩, ⟨7, _⟩ => eval_zeroPrime_int hn _ 1 13312103609
      | ⟨1, _⟩, ⟨8, _⟩ => eval_posPrime_int hn _ 2 98360143
      | ⟨2, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨2, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 0 0 (-59335333874904423) 3644281
      | ⟨2, _⟩, ⟨2, _⟩ => eval_posPrime_div hn _ 0 0 (-1392425949599837089) 3644281
      | ⟨2, _⟩, ⟨3, _⟩ => eval_zeroPrime_div hn _ 1 0 (-19778444624968141) 3644281
      | ⟨2, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 1 0 (-8476476267843489) 3644281
      | ⟨2, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 1 0 (-198917992799976727) 3644281
      | ⟨2, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 2 0 (-205312573961607) 3644281
      | ⟨2, _⟩, ⟨7, _⟩ => eval_zeroPrime_div hn _ 1 0 (-611704472937159) 3644281
      | ⟨2, _⟩, ⟨8, _⟩ => eval_posPrime_div hn _ 1 0 (-14354906696905537) 3644281
      | ⟨3, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨3, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 0 2 11954902524369 1
      | ⟨3, _⟩, ⟨2, _⟩ => eval_posPrime_div hn _ 0 2 10491688666025 1
      | ⟨3, _⟩, ⟨3, _⟩ => eval_zeroPrime_div hn _ 1 0 3984967508123 4
      | ⟨3, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 1 0 1707843217767 4
      | ⟨3, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 2 0 214116095225 4
      | ⟨3, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 2 0 41366444721 4
      | ⟨3, _⟩, ⟨7, _⟩ => eval_zeroPrime_div hn _ 1 0 123246417777 4
      | ⟨3, _⟩, ⟨8, _⟩ => eval_posPrime_div hn _ 1 0 108161738825 4
      | ⟨4, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨4, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 1 0 1069414329013801 5329
      | ⟨4, _⟩, ⟨2, _⟩ => eval_posPrime_div hn _ 3 0 23682749406101 5329
      | ⟨4, _⟩, ⟨3, _⟩ => eval_zeroPrime_div hn _ 0 0 2138828658027602 5329
      | ⟨4, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 0 0 2138828658027602 5329
      | ⟨4, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 0 0 189461995248808 5329
      | ⟨4, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 0 0 2138828658027602 5329
      | ⟨4, _⟩, ⟨7, _⟩ => eval_zeroPrime_div hn _ 2 0 227317319378 5329
      | ⟨4, _⟩, ⟨8, _⟩ => eval_posPrime_div hn _ 1 0 1953216445864 5329
      | ⟨5, _⟩, ⟨0, _⟩ => eval_zeroSign_nonneg hn _
      | ⟨5, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 1 0 393384590507216777 80089
      | ⟨5, _⟩, ⟨2, _⟩ => eval_posPrime_div hn _ 3 0 94684043417400675 80089
      | ⟨5, _⟩, ⟨3, _⟩ => eval_zeroPrime_div hn _ 0 0 786769181014433554 80089
      | ⟨5, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 2 0 16056513898253746 80089
      | ⟨5, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 1 0 108210335334172200 80089
      | ⟨5, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 1 0 46280540059672562 80089
      | ⟨5, _⟩, ⟨7, _⟩ => eval_zeroPrime_div hn _ 2 0 83618788501906 80089
      | ⟨5, _⟩, ⟨8, _⟩ => eval_posPrime_div hn _ 1 0 7808993271538200 80089
      | ⟨6, _⟩, ⟨0, _⟩ => eval_zeroSign_neg hn _
      | ⟨6, _⟩, ⟨1, _⟩ => eval_zeroPrime_div hn _ 1 0 (-281118014082186882671) 540237049
      | ⟨6, _⟩, ⟨2, _⟩ => eval_posPrime_div hn _ 3 0 (-94982076548286301507) 540237049
      | ⟨6, _⟩, ⟨3, _⟩ => eval_zeroPrime_div hn _ 0 0 (-562236028164373765342) 540237049
      | ⟨6, _⟩, ⟨4, _⟩ => eval_zeroPrime_div hn _ 1 0 (-80319432594910537906) 540237049
      | ⟨6, _⟩, ⟨5, _⟩ => eval_posPrime_div hn _ 2 0 (-15507277803801845144) 540237049
      | ⟨6, _⟩, ⟨6, _⟩ => eval_zeroPrime_div hn _ 1 0 (-33072707539080809726) 540237049
      | ⟨6, _⟩, ⟨7, _⟩ => eval_zeroPrime_div hn _ 2 0 (-59755131062214238) 540237049
      | ⟨6, _⟩, ⟨8, _⟩ => eval_posPrime_div hn _ 1 0 (-7833573323570004248) 540237049)
end Curve365803464586

/-! ### Bundled existence across ranks $3$ through $7$ -/

section Summary

/-- For every rank threshold $k \in \{3, 4, 5, 6, 7\}$, there exists a squarefree positive
$\pi/3$-congruent number $n$ whose associated elliptic curve $E_{n,\pi/3}$ satisfies
$k \le r_{\pi/3}^g(n) \le s_{\pi/3}(n)$. -/
theorem exists_piDivThree_highRank_curves :
    ∀ k ∈ ({3, 4, 5, 6, 7} : Finset ℕ), ∃ (n : ℕ) (hn : 0 < n),
      Squarefree n ∧ IsThetaCongruent 2 1 n ∧
        k ≤ mordellWeilRank 2 1 n ∧ k ≤ selmerRank isRationalCosine_piDivThree hn := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hsq, htc, _, _, hmw, hsel⟩ := rank_bound_piDivThree_646
    exact ⟨646, by norm_num, hsq, htc, hmw, hsel⟩
  · obtain ⟨hsq, htc, _, _, hmw, hsel⟩ := rank_bound_piDivThree_172081
    exact ⟨172081, by norm_num, hsq, htc, hmw, hsel⟩
  · obtain ⟨hsq, htc, _, _, hmw, hsel⟩ := rank_bound_piDivThree_221746
    exact ⟨221746, by norm_num, hsq, htc, hmw, hsel⟩
  · obtain ⟨hsq, htc, _, _, hmw, hsel⟩ := rank_bound_piDivThree_11229594411
    exact ⟨11229594411, by norm_num, hsq, htc, hmw, hsel⟩
  · obtain ⟨hsq, htc, _, _, hmw, hsel⟩ := rank_bound_piDivThree_365803464586
    exact ⟨365803464586, by norm_num, hsq, htc, hmw, hsel⟩

end Summary

end Papers.arxiv_1102_4291

end
