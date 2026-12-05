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

public import Papers.arxiv_1112_4830.QHermite

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases

/-!
# Symmetric Expansions I: Carlitz Rogers--Szegő Series, $\sigma_n^{(3)}$, and $\sigma_n^{(4)}$

Carlitz Rogers--Szegő generating functions $\zeta_n(x \mid a, q)$ and
$\lambda_{n, m}(x, y \mid a, q)$, symmetric expansion polynomials $\sigma_n^{(3)}(a, b, c \mid q)$,
rational symmetric coefficients $\sigma_n^{(4)}(a, b, c, d \mid q)$, characteristic-free finite
double-Carlitz reduction to $\sigma_n^{(4)}$, and majorant summability against $w_n(1 \mid q)$ for
`arXiv:1112.4830v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.rogersSzegoZeta`, `Papers.arxiv_1112_4830.rogersSzegoZeta_zero`,
  `Papers.arxiv_1112_4830.rogersSzegoZeta_eq`, `Papers.arxiv_1112_4830.rogersSzegoLambda`,
  `Papers.arxiv_1112_4830.rogersSzegoLambda_zero_zero`,
  `Papers.arxiv_1112_4830.rogersSzegoLambda_zero_zero_ne_zero`,
  `Papers.arxiv_1112_4830.rogersSzegoLambda_div_zero_zero`.
* `Papers.arxiv_1112_4830.sigma3`, `Papers.arxiv_1112_4830.sigma3_comp_perm`,
  `Papers.arxiv_1112_4830.hasSum_sigma3`, `Papers.arxiv_1112_4830.tsum_sigma3`,
  `Papers.arxiv_1112_4830.hasSum_sigma3_swap`, `Papers.arxiv_1112_4830.tsum_sigma3_swap`,
  `Papers.arxiv_1112_4830.summable_norm_sigma3_mul_rogersSzego_one`,
  `Papers.arxiv_1112_4830.summable_abs_sigma3_mul_rogersSzego_one`.
* `Papers.arxiv_1112_4830.sigma4`, `Papers.arxiv_1112_4830.double_carlitz_sum_eq_sigma4`,
  `Papers.arxiv_1112_4830.summable_norm_sigma4_mul_rogersSzego_one`,
  `Papers.arxiv_1112_4830.summable_abs_sigma4_mul_rogersSzego_one`.

## Source correspondence

Corresponds to Section 1.2, Section 2, and Section 4 of `main.tex` (`arXiv:1112.4830v3`):

* Eqs. (1.7)--(1.11) (lines 299--336): `rogersSzegoZeta`,
  `rogersSzegoZeta_zero`, `rogersSzegoZeta_eq`, `rogersSzegoLambda`, `rogersSzegoLambda_zero_zero`,
  `rogersSzegoLambda_zero_zero_ne_zero`, `rogersSzegoLambda_div_zero_zero`.
* Eq. (2.10) and Remark 7 (lines 660--696): `sigma3`, `sigma3_comp_perm`,
  `hasSum_sigma3`, `tsum_sigma3`, `hasSum_sigma3_swap`, `tsum_sigma3_swap`,
  `summable_abs_sigma3_mul_rogersSzego_one`.
* Eq. (2.12) and finite-sum reduction (lines 738--745 and 1223--1268): `sigma4`,
  `double_carlitz_sum_eq_sigma4`, `summable_abs_sigma4_mul_rogersSzego_one`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 1: Carlitz Rogers--Szegő series $\zeta_n$ and $\lambda_{n, m}$ -/

section RogersSzegoCarlitzSeries

/-- Carlitz single Rogers--Szegő generating series
$\zeta_n(x \mid a, q) = \sum_{m = 0}^\infty \frac{a^m}{(q; q)_m} w_{n + m}(x \mid q)$ over a normed
field `𝕜`. -/
noncomputable def rogersSzegoZeta {𝕜 : Type*} [NormedField 𝕜] (q a x : 𝕜) (n : ℕ) : 𝕜 :=
  ∑' m : ℕ, a ^ m / TauCeti.qPochhammer q q m * rogersSzego q x (n + m)

/-- Defining infinite-series unfolding of `rogersSzegoZeta`. -/
theorem rogersSzegoZeta_def {𝕜 : Type*} [NormedField 𝕜] (q a x : 𝕜) (n : ℕ) :
    rogersSzegoZeta q a x n =
      ∑' m : ℕ, a ^ m / TauCeti.qPochhammer q q m * rogersSzego q x (n + m) :=
  rfl

/-- Carlitz double Rogers--Szegő generating series
$\lambda_{n, m}(x, y \mid a, q) = \sum_{k = 0}^\infty \frac{a^k}{(q; q)_k} w_{n + k}(x \mid q)
w_{m + k}(y \mid q)$ over a normed field `𝕜`. -/
noncomputable def rogersSzegoLambda {𝕜 : Type*} [NormedField 𝕜] (q a x y : 𝕜) (n m : ℕ) : 𝕜 :=
  ∑' k : ℕ, a ^ k / TauCeti.qPochhammer q q k * rogersSzego q x (n + k) * rogersSzego q y (m + k)

/-- Defining infinite-series unfolding of `rogersSzegoLambda`. -/
theorem rogersSzegoLambda_def {𝕜 : Type*} [NormedField 𝕜] (q a x y : 𝕜) (n m : ℕ) :
    rogersSzegoLambda q a x y n m =
      ∑' k : ℕ,
        a ^ k / TauCeti.qPochhammer q q k * rogersSzego q x (n + k) * rogersSzego q y (m + k) :=
  rfl

private lemma norm_mul_lt_one_of_lt_of_le {𝕜 : Type*} [NormedField 𝕜] {a x : 𝕜} (ha : ‖a‖ < 1)
    (hx : ‖x‖ ≤ 1) : ‖a * x‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg a) hx).trans_lt ha

private lemma norm_mul_lt_one_of_le_of_lt {𝕜 : Type*} [NormedField 𝕜] {x a : 𝕜} (hx : ‖x‖ ≤ 1)
    (ha : ‖a‖ < 1) : ‖x * a‖ < 1 := by
  rw [mul_comm]
  exact norm_mul_lt_one_of_lt_of_le ha hx

private lemma norm_mul_le_one {𝕜 : Type*} [NormedField 𝕜] {x y : 𝕜} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx

/-- Convergent evaluation (`HasSum` form) of the Carlitz single Rogers--Szegő series
$\sum_{m = 0}^\infty \frac{a^m}{(q; q)_m} w_{n + m}(x \mid q) =
\frac{\mu_n(x \mid a, q)}{(a; q)_\infty (a x; q)_\infty}$ for $\lVert q \rVert < 1$,
$\lVert a \rVert < 1$, and $\lVert x \rVert \le 1$. -/
theorem hasSum_rogersSzegoZeta {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q a x : 𝕜}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    HasSum (fun m : ℕ ↦ a ^ m / TauCeti.qPochhammer q q m * rogersSzego q x (n + m))
      (carlitzMu q a x n /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (a * x) q)) := by
  have hxa : ‖x * a‖ < 1 := norm_mul_lt_one_of_le_of_lt hx ha
  have h1a : ‖(1 : 𝕜) * a‖ < 1 := by simpa using ha
  have hs := hasSum_symQPoly_two_shift hq hxa h1a n
  simp only [one_mul, one_pow, mul_one, symQPoly_two_one_right] at hs
  have hrhs :
      (∑ r ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n r * TauCeti.qPochhammer a q r * x ^ r) /
        (TauCeti.qPochhammerInf (x * a) q * TauCeti.qPochhammerInf a q) =
      carlitzMu q a x n /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (a * x) q) := by
    rw [carlitzMu_def, mul_comm x a, mul_comm (TauCeti.qPochhammerInf (a * x) q)]
  exact (congrArg (HasSum _) hrhs).mp hs

/-- Base evaluation $\zeta_0(x \mid a, q) = \frac{1}{(a; q)_\infty (a x; q)_\infty}$ for
$\lVert q \rVert < 1$, $\lVert a \rVert < 1$, and $\lVert x \rVert \le 1$. -/
theorem rogersSzegoZeta_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q a x : 𝕜}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    rogersSzegoZeta q a x 0 =
      1 / (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (a * x) q) := by
  simpa [rogersSzegoZeta_def] using (hasSum_rogersSzegoZeta hq ha hx 0).tsum_eq

/-- Factorization $\zeta_n(x \mid a, q) = \zeta_0(x \mid a, q) \, \mu_n(x \mid a, q)$ for
$\lVert q \rVert < 1$, $\lVert a \rVert < 1$, and $\lVert x \rVert \le 1$. -/
theorem rogersSzegoZeta_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q a x : 𝕜}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    rogersSzegoZeta q a x n = rogersSzegoZeta q a x 0 * carlitzMu q a x n := by
  rw [rogersSzegoZeta_def, (hasSum_rogersSzegoZeta hq ha hx n).tsum_eq,
    rogersSzegoZeta_zero hq ha hx, one_div_mul_eq_div]

/-- Base evaluation $\lambda_{0, 0}(x, y \mid a, q) =
\frac{(x y a^2; q)_\infty}{(a; q)_\infty (a x; q)_\infty (a y; q)_\infty (a x y; q)_\infty}$ for
$\lVert q \rVert < 1$, $\lVert a \rVert < 1$, $\lVert x \rVert \le 1$, and
$\lVert y \rVert \le 1$. -/
theorem rogersSzegoLambda_zero_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q a x y : 𝕜}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    rogersSzegoLambda q a x y 0 0 =
      TauCeti.qPochhammerInf (x * y * a ^ 2) q /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (a * x) q *
          TauCeti.qPochhammerInf (a * y) q * TauCeti.qPochhammerInf (a * x * y) q) := by
  have hxa : ‖x * a‖ < 1 := norm_mul_lt_one_of_le_of_lt hx ha
  have hya : ‖y * a‖ < 1 := norm_mul_lt_one_of_le_of_lt hy ha
  have hxy : ‖x * y‖ ≤ 1 := norm_mul_le_one hx hy
  have hxya : ‖x * y * a‖ < 1 := norm_mul_lt_one_of_le_of_lt hxy ha
  have hs := (hasSum_rogersSzego_shift_mul hq ha hxa hya hxya 0 0).tsum_eq
  rw [rogersSzegoLambda_def, hs, Finset.sum_range_one, Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, Nat.add_zero, TauCeti.qPochhammer_zero, mul_one, div_one,
    Nat.sub_zero, pow_zero]
  congr 1
  rw [show y * a = a * y by ring, show x * a = a * x by ring, show x * y * a = a * x * y by ring]
  ring

/-- Nonvanishing $\lambda_{0, 0}(x, y \mid a, q) \ne 0$ for $\lVert q \rVert < 1$,
$\lVert a \rVert < 1$, $\lVert x \rVert \le 1$, and $\lVert y \rVert \le 1$. -/
theorem rogersSzegoLambda_zero_zero_ne_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q a x y : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    rogersSzegoLambda q a x y 0 0 ≠ 0 := by
  have hax : ‖a * x‖ < 1 := norm_mul_lt_one_of_lt_of_le ha hx
  have hay : ‖a * y‖ < 1 := norm_mul_lt_one_of_lt_of_le ha hy
  have haxy : ‖a * x * y‖ < 1 := norm_mul_lt_one_of_lt_of_le hax hy
  have hxya2 : ‖x * y * a ^ 2‖ < 1 := by
    rw [show x * y * a ^ 2 = (a * x) * (a * y) by ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hax.le).trans_lt hay
  rw [rogersSzegoLambda_zero_zero hq ha hx hy]
  exact div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hxya2)
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha)
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hax))
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hay))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq haxy))

/-- Carlitz quotient formula for $\lambda_{m, n}(x, y \mid a, q) / \lambda_{0, 0}(x, y \mid a, q)$
when $\lVert q \rVert < 1$, $\lVert a \rVert < 1$, $\lVert x \rVert \le 1$, and
$\lVert y \rVert \le 1$. -/
theorem rogersSzegoLambda_div_zero_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q a x y : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m n : ℕ) :
    rogersSzegoLambda q a x y m n / rogersSzegoLambda q a x y 0 0 =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * QAnalogue.qBinom q m j *
          (TauCeti.qPochhammer (a * x) q j * TauCeti.qPochhammer (a * y) q k *
            TauCeti.qPochhammer (x * y * a) q (k + j) /
            TauCeti.qPochhammer (x * y * a ^ 2) q (k + j)) *
          x ^ (m - j) * y ^ (n - k) := by
  have hxa : ‖x * a‖ < 1 := norm_mul_lt_one_of_le_of_lt hx ha
  have hya : ‖y * a‖ < 1 := norm_mul_lt_one_of_le_of_lt hy ha
  have hxy : ‖x * y‖ ≤ 1 := norm_mul_le_one hx hy
  have hxya : ‖x * y * a‖ < 1 := norm_mul_lt_one_of_le_of_lt hxy ha
  have hs := (hasSum_rogersSzego_shift_mul hq ha hxa hya hxya m n).tsum_eq
  have hpref :
      TauCeti.qPochhammerInf (x * y * a ^ 2) q /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (y * a) q *
          TauCeti.qPochhammerInf (x * a) q * TauCeti.qPochhammerInf (x * y * a) q) =
      rogersSzegoLambda q a x y 0 0 := by
    rw [rogersSzegoLambda_zero_zero hq ha hx hy]
    congr 1
    rw [show y * a = a * y by ring, show x * a = a * x by ring, show x * y * a = a * x * y by ring]
    ring
  rw [rogersSzegoLambda_def, hs, hpref,
    mul_div_cancel_left₀ _ (rogersSzegoLambda_zero_zero_ne_zero hq ha hx hy)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm x a, mul_comm y a, Nat.add_comm j k]
  ring

end RogersSzegoCarlitzSeries

/-! ### Part 2: Symmetric expansion coefficients $\sigma_n^{(3)}$ and $\sigma_n^{(4)}$ -/

section SigmaThreeAndFour

private lemma summable_succ_pow_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ d * r ^ n := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    rw [zero_pow hn0, mul_zero]
  · have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1) :=
      (summable_nat_add_iff 1 (f := fun m : ℕ ↦ (m : ℝ) ^ d * r ^ m)).mpr
        (summable_pow_mul_geometric_of_norm_lt_one d hnorm)
    refine (hshift.mul_right r⁻¹).congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ r n, mul_assoc, mul_assoc,
      mul_inv_cancel₀ hrpos.ne', mul_one]

/-- Three-parameter symmetric $q$-polynomial $\sigma_n^{(3)}(a, b, c \mid q) =
\sum_{j = 0}^n \binom{n}{j}_q q^{\binom{j}{2}} (-a b c)^j S_{n - j}^{(3)}(a, b, c \mid q)$ over a
commutative ring `R`. -/
def sigma3 {R : Type*} [CommRing R] (q a b c : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n j * q ^ (j.choose 2) * (-(a * b * c)) ^ j *
      symQPoly q ![a, b, c] (n - j)

/-- Explicit finite-sum unfolding of `sigma3`. -/
theorem sigma3_def {R : Type*} [CommRing R] (q a b c : R) (n : ℕ) :
    sigma3 q a b c n =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n j * q ^ (j.choose 2) * (-(a * b * c)) ^ j *
          symQPoly q ![a, b, c] (n - j) :=
  rfl

/-- Base evaluation $\sigma_0^{(3)}(a, b, c \mid q) = 1$. -/
@[simp, grind =]
theorem sigma3_zero {R : Type*} [CommRing R] (q a b c : R) : sigma3 q a b c 0 = 1 := by
  simp [sigma3_def]

/-- Ring homomorphisms commute with `sigma3`. -/
theorem map_sigma3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q a b c : R) (n : ℕ) :
    f (sigma3 q a b c n) = sigma3 (f q) (f a) (f b) (f c) n := by
  have hvec : f ∘ ![a, b, c] = ![f a, f b, f c] := by
    funext i; fin_cases i <;> rfl
  simp [sigma3_def, QAnalogue.map_qBinom, map_symQPoly, hvec]

/-- Full $\mathfrak{S}_3$-permutation invariance of $\sigma_n^{(3)}(a, b, c \mid q)$ in any
commutative ring `R`. -/
theorem sigma3_comp_perm {R : Type*} [CommRing R] (q : R) (v : Fin 3 → R) (π : Equiv.Perm (Fin 3))
    (n : ℕ) :
    sigma3 q (v (π 0)) (v (π 1)) (v (π 2)) n = sigma3 q (v 0) (v 1) (v 2) n := by
  have hprod : v (π 0) * v (π 1) * v (π 2) = v 0 * v 1 * v 2 := by
    have h1 : ∏ i : Fin 3, v (π i) = ∏ i : Fin 3, v i := Equiv.prod_comp π v
    simpa only [Fin.prod_univ_three, mul_assoc] using h1
  have hvπ : ![v (π 0), v (π 1), v (π 2)] = v ∘ π := by
    funext i; fin_cases i <;> rfl
  have hv : ![v 0, v 1, v 2] = v := by
    funext i; fin_cases i <;> rfl
  rw [sigma3_def, sigma3_def, hprod, hvπ, hv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symQPoly_comp_perm q v π (n - j)]

private lemma sigma3_cauchy_term {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (a b c t : 𝕜) (n : ℕ) :
    t ^ n / TauCeti.qPochhammer q q n * sigma3 q a b c n =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : 𝕜) ^ j * q ^ (j.choose 2) * (a * b * c * t) ^ j / TauCeti.qPochhammer q q j) *
          (t ^ (n - j) / TauCeti.qPochhammer q q (n - j) * symQPoly q ![a, b, c] (n - j)) := by
  rw [sigma3_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hqj := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
  have hqnj := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - j)
  have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hneg : (-(a * b * c)) ^ j = (-1 : 𝕜) ^ j * (a * b * c) ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hjn, hneg, mul_pow (a * b * c) t j,
    show t ^ n = t ^ j * t ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hjn]]
  field_simp [hqj, hqnj, hqn]

/-- Generating series (`HasSum` form) for $\sigma_n^{(3)}(a, b, c \mid q)$ in a complete normed
field `𝕜`: when $\lVert q \rVert < 1$ and $\lVert a t \rVert, \lVert b t \rVert,
\lVert c t \rVert < 1$,
$\sum_{n = 0}^\infty \frac{t^n}{(q; q)_n} \sigma_n^{(3)}(a, b, c \mid q) =
\frac{(a b c t; q)_\infty}{(a t; q)_\infty (b t; q)_\infty (c t; q)_\infty}$. -/
theorem hasSum_sigma3 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t a b c : 𝕜}
    (hq : ‖q‖ < 1) (hat : ‖a * t‖ < 1) (hbt : ‖b * t‖ < 1) (hct : ‖c * t‖ < 1) :
    HasSum (fun n : ℕ ↦ t ^ n / TauCeti.qPochhammer q q n * sigma3 q a b c n)
      (TauCeti.qPochhammerInf (a * b * c * t) q /
        (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q *
          TauCeti.qPochhammerInf (c * t) q)) := by
  have hv : ∀ i : Fin 3, ‖![a, b, c] i * t‖ < 1 := fun i ↦ by
    fin_cases i
    · simpa using hat
    · simpa using hbt
    · simpa using hct
  have hf_norm := QCalculus.summable_norm_euler_qPochhammerInf hq (a * b * c * t)
  have hg_norm := summable_norm_symQPoly hq hv
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [(QCalculus.hasSum_euler_qPochhammerInf hq (a * b * c * t)).tsum_eq,
    tsum_symQPoly hq hv] at hcauchy
  have hprod :
      (∏ i : Fin 3, TauCeti.qPochhammerInf (![a, b, c] i * t) q) =
        TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q *
          TauCeti.qPochhammerInf (c * t) q := by
    rw [Fin.prod_univ_three]
    simp [mul_assoc]
  rw [hprod, mul_one_div] at hcauchy
  exact hcauchy.congr_fun fun n ↦ sigma3_cauchy_term hq a b c t n

/-- Generating series (`tsum` form) for $\sigma_n^{(3)}(a, b, c \mid q)$ in a complete normed field
`𝕜` when $\lVert q \rVert < 1$ and $\lVert a t \rVert, \lVert b t \rVert, \lVert c t \rVert < 1$. -/
theorem tsum_sigma3 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t a b c : 𝕜}
    (hq : ‖q‖ < 1) (hat : ‖a * t‖ < 1) (hbt : ‖b * t‖ < 1) (hct : ‖c * t‖ < 1) :
    (∑' n : ℕ, t ^ n / TauCeti.qPochhammer q q n * sigma3 q a b c n) =
      TauCeti.qPochhammerInf (a * b * c * t) q /
        (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q *
          TauCeti.qPochhammerInf (c * t) q) :=
  (hasSum_sigma3 hq hat hbt hct).tsum_eq

/-- Generating series (`HasSum` form) for $\sigma_n^{(3)}(a, c, b \mid q)$ under individual unit
ball bounds $\lVert q \rVert, \lVert a \rVert, \lVert b \rVert, \lVert c \rVert, \lVert t \rVert <
1$. -/
theorem hasSum_sigma3_swap {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t a b c : 𝕜}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ t ^ n / TauCeti.qPochhammer q q n * sigma3 q a c b n)
      (TauCeti.qPochhammerInf (a * b * c * t) q /
        (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q *
          TauCeti.qPochhammerInf (c * t) q)) := by
  have hat : ‖a * t‖ < 1 := norm_mul_lt_one_of_lt_of_le ha ht.le
  have hbt : ‖b * t‖ < 1 := norm_mul_lt_one_of_lt_of_le hb ht.le
  have hct : ‖c * t‖ < 1 := norm_mul_lt_one_of_lt_of_le hc ht.le
  refine (hasSum_sigma3 hq hat hbt hct).congr_fun fun n ↦ ?_
  have hswap := sigma3_comp_perm q ![a, b, c] (Equiv.swap 1 2) n
  have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  rw [h0] at hswap
  simpa using congrArg (t ^ n / TauCeti.qPochhammer q q n * ·) hswap

/-- Generating series (`tsum` form) for $\sigma_n^{(3)}(a, c, b \mid q)$ under individual unit ball
bounds $\lVert q \rVert, \lVert a \rVert, \lVert b \rVert, \lVert c \rVert, \lVert t \rVert < 1$. -/
theorem tsum_sigma3_swap {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t a b c : 𝕜}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, t ^ n / TauCeti.qPochhammer q q n * sigma3 q a c b n) =
      TauCeti.qPochhammerInf (a * b * c * t) q /
        (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q *
          TauCeti.qPochhammerInf (c * t) q) :=
  (hasSum_sigma3_swap hq ha hb hc ht).tsum_eq

private lemma symQPoly_ones_three_le {q : ℝ} (hq : |q| < 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n k : ℕ, ‖QAnalogue.qBinom q n k‖ ≤ C) (m : ℕ) :
    symQPoly q (fun _ : Fin 3 ↦ (1 : ℝ)) m ≤ C ^ 2 * (m + 1 : ℝ) ^ 2 := by
  have h2 : ∀ s : ℕ, symQPoly q (fun _ : Fin 2 ↦ (1 : ℝ)) s ≤ C * (s + 1 : ℝ) := fun s ↦ by
    have heq : (fun _ : Fin 2 ↦ (1 : ℝ)) = ![1, 1] := by funext i; fin_cases i <;> rfl
    rw [heq, symQPoly_two_one_right, rogersSzego_one_right]
    calc
      (∑ k ∈ Finset.range (s + 1), QAnalogue.qBinom q s k)
          ≤ ∑ _ ∈ Finset.range (s + 1), C :=
            Finset.sum_le_sum fun k _ ↦
              (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC s k)
      _ = C * (s + 1 : ℝ) := by simp [mul_comm]
  rw [symQPoly_succ_vars]
  have hinit : Fin.init (fun _ : Fin 3 ↦ (1 : ℝ)) = fun _ : Fin 2 ↦ (1 : ℝ) := rfl
  rw [hinit]
  calc
    (∑ s ∈ Finset.range (m + 1),
        QAnalogue.qBinom q m s * symQPoly q (fun _ : Fin 2 ↦ (1 : ℝ)) s * 1 ^ (m - s))
        ≤ ∑ _ ∈ Finset.range (m + 1), C * (C * (m + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsm : (s : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hs)
          rw [one_pow, mul_one]
          have hqb_nn : 0 ≤ QAnalogue.qBinom q m s := qBinom_nonneg_of_abs_lt_one hq m s
          have hqb_le : QAnalogue.qBinom q m s ≤ C :=
            (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC m s)
          exact mul_le_mul hqb_le
            ((h2 s).trans (mul_le_mul_of_nonneg_left (by linarith) hC0))
            (symQPoly_ones_nonneg_of_abs_lt_one hq 2 s) hC0
    _ = C ^ 2 * (m + 1 : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Complex majorant summability
$\sum_{n = 0}^\infty \frac{\lVert \sigma_n^{(3)}(a, b, c \mid q) \rVert}{(q; q)_n} w_n(1 \mid q) <
\infty$ for real $|q| < 1$ and complex $\lVert a \rVert, \lVert b \rVert, \lVert c \rVert < 1$. -/
theorem summable_norm_sigma3_mul_rogersSzego_one {q : ℝ} (hq : |q| < 1) {a b c : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    Summable fun n : ℕ ↦
      ‖sigma3 (q : ℂ) a b c n‖ / TauCeti.qPochhammer q q n * rogersSzego q 1 n := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  obtain ⟨C, hC1, hC⟩ := exists_norm_qBinom_le hqr
  obtain ⟨W, hW1, hW⟩ := rogersSzego_one_le_mul_succ hq
  let B : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hB : ∀ n : ℕ, (TauCeti.qPochhammer q q n)⁻¹ ≤ B := fun n ↦
    (Real.le_norm_self _).trans (norm_inv_qPochhammer_self_le hqr n)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hB0 : 0 ≤ B := (inv_pos.mpr (qPochhammer_self_pos_of_abs_lt_one hq 0)).le.trans (hB 0)
  let r : ℝ := max ‖a‖ (max ‖b‖ ‖c‖)
  have hr0 : 0 ≤ r := (norm_nonneg a).trans (le_max_left _ _)
  have hr1 : r < 1 := max_lt ha (max_lt hb hc)
  have har : ‖a‖ ≤ r := le_max_left _ _
  have hbr : ‖b‖ ≤ r := (le_max_left ‖b‖ ‖c‖).trans (le_max_right _ _)
  have hcr : ‖c‖ ≤ r := (le_max_right ‖b‖ ‖c‖).trans (le_max_right _ _)
  have hmaj : Summable fun n : ℕ ↦ (B * W * C ^ 3) * ((n + 1 : ℝ) ^ 4 * r ^ n) :=
    (summable_succ_pow_mul_geometric hr0 hr1 4).mul_left _
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg
      (div_nonneg (norm_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq n).le)
      (rogersSzego_one_pos_of_abs_lt_one hq n).le)
    (fun n ↦ ?_) hmaj
  have hsig_le : ‖sigma3 (q : ℂ) a b c n‖ ≤ C ^ 3 * (n + 1 : ℝ) ^ 3 * r ^ n := by
    rw [sigma3_def]
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ j ∈ Finset.range (n + 1),
          ‖QAnalogue.qBinom (q : ℂ) n j * (q : ℂ) ^ j.choose 2 * (-(a * b * c)) ^ j *
            symQPoly (q : ℂ) ![a, b, c] (n - j)‖)
          ≤ ∑ _ ∈ Finset.range (n + 1), C ^ 3 * (n + 1 : ℝ) ^ 2 * r ^ n := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            have hqb_map : QAnalogue.qBinom (q : ℂ) n j = ((QAnalogue.qBinom q n j : ℝ) : ℂ) :=
              (QAnalogue.map_qBinom Complex.ofRealHom q n j).symm
            have hqb_le : ‖QAnalogue.qBinom (q : ℂ) n j‖ ≤ C := by
              rw [hqb_map, Complex.norm_real]; exact hC n j
            have hqpow : ‖(q : ℂ) ^ j.choose 2‖ ≤ 1 := by
              rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_one₀ (abs_nonneg q) hq.le
            have habc_le : ‖-(a * b * c)‖ ^ j ≤ r ^ j := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ j
              rw [norm_neg, norm_mul, norm_mul]
              exact (mul_le_of_le_one_right
                  (mul_nonneg (norm_nonneg a) (norm_nonneg b)) hc.le).trans
                ((mul_le_of_le_one_right (norm_nonneg a) hb.le).trans har)
            have hsym_le : ‖symQPoly (q : ℂ) ![a, b, c] (n - j)‖ ≤
                r ^ (n - j) * (C ^ 2 * (n + 1 : ℝ) ^ 2) := by
              have hsup :
                  ((Finset.univ.sup (fun i : Fin 3 ↦ ‖![a, b, c] i‖₊) : NNReal) : ℝ) ≤ r := by
                rw [← NNReal.coe_mk r hr0, NNReal.coe_le_coe]
                refine Finset.sup_le fun i _ ↦ ?_
                rw [← NNReal.coe_le_coe]
                fin_cases i
                · exact har
                · exact hbr
                · exact hcr
              have hnj_le : ((n - j : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 :=
                add_le_add_left (Nat.cast_le.mpr (Nat.sub_le n j)) 1
              have hones := (symQPoly_ones_three_le hq hC0 hC (n - j)).trans
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hnj_le 2)
                  (sq_nonneg C))
              exact (norm_symQPoly_le hq ![a, b, c] (n - j)).trans
                (mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hsup (n - j)) hones
                  (symQPoly_ones_nonneg_of_abs_lt_one hq 3 (n - j)) (pow_nonneg hr0 _))
            rw [norm_mul, norm_mul, norm_mul, norm_pow (-(a * b * c))]
            calc
              ‖QAnalogue.qBinom (q : ℂ) n j‖ * ‖(q : ℂ) ^ j.choose 2‖ * ‖-(a * b * c)‖ ^ j *
                  ‖symQPoly (q : ℂ) ![a, b, c] (n - j)‖
                  ≤ (C * 1 * r ^ j) * (r ^ (n - j) * (C ^ 2 * (n + 1 : ℝ) ^ 2)) := by
                    refine mul_le_mul
                      (mul_le_mul (mul_le_mul hqb_le hqpow (norm_nonneg _) hC0) habc_le
                        (by positivity) (by positivity))
                      hsym_le (norm_nonneg _) (by positivity)
              _ = C ^ 3 * (n + 1 : ℝ) ^ 2 * (r ^ j * r ^ (n - j)) := by ring
              _ = C ^ 3 * (n + 1 : ℝ) ^ 2 * r ^ n := by rw [← pow_add, Nat.add_sub_of_le hjn]
      _ = C ^ 3 * (n + 1 : ℝ) ^ 3 * r ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [div_eq_mul_inv]
  calc
    ‖sigma3 (q : ℂ) a b c n‖ * (TauCeti.qPochhammer q q n)⁻¹ * rogersSzego q 1 n
        ≤ (C ^ 3 * (n + 1 : ℝ) ^ 3 * r ^ n) * B * (W * (n + 1 : ℝ)) := by
          refine mul_le_mul
            (mul_le_mul hsig_le (hB n)
              (inv_pos.mpr (qPochhammer_self_pos_of_abs_lt_one hq n)).le (by positivity))
            (hW n) (rogersSzego_one_pos_of_abs_lt_one hq n).le (by positivity)
    _ = (B * W * C ^ 3) * ((n + 1 : ℝ) ^ 4 * r ^ n) := by ring

/-- Real majorant summability
$\sum_{n = 0}^\infty \frac{|\sigma_n^{(3)}(a, b, c \mid q)|}{(q; q)_n} w_n(1 \mid q) < \infty$ for
real $|q|, |a|, |b|, |c| < 1$. -/
theorem summable_abs_sigma3_mul_rogersSzego_one {q a b c : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (hb : |b| < 1) (hc : |c| < 1) :
    Summable fun n : ℕ ↦ |sigma3 q a b c n| / TauCeti.qPochhammer q q n * rogersSzego q 1 n := by
  have hac : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  have hbc : ‖(b : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hb
  have hcc : ‖(c : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hc
  refine (summable_norm_sigma3_mul_rogersSzego_one hq hac hbc hcc).congr fun n ↦ ?_
  have hmap : ((sigma3 q a b c n : ℝ) : ℂ) = sigma3 (q : ℂ) (a : ℂ) (b : ℂ) (c : ℂ) n :=
    map_sigma3 Complex.ofRealHom q a b c n
  rw [← hmap, Complex.norm_real, Real.norm_eq_abs]

/-- Four-parameter Askey--Wilson expansion coefficient
$\sigma_n^{(4)}(a, b, c, d \mid q) = \sum_{j = 0}^n \binom{n}{j}_q \frac{(b d; q)_j}{(a b c d; q)_j}
S_{n - j}^{(2)}(b, d \mid q) \sum_{k = 0}^j \binom{j}{k}_q (c b; q)_k a^k (a d; q)_{j - k}
c^{j - k}$ over a field `K`. -/
def sigma4 {K : Type*} [Field K] (q a b c d : K) (n : ℕ) : K :=
  ∑ j ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n j *
      (TauCeti.qPochhammer (b * d) q j / TauCeti.qPochhammer (a * b * c * d) q j) *
      symQPoly q ![b, d] (n - j) *
      ∑ k ∈ Finset.range (j + 1),
        QAnalogue.qBinom q j k * TauCeti.qPochhammer (c * b) q k * a ^ k *
          TauCeti.qPochhammer (a * d) q (j - k) * c ^ (j - k)

/-- Explicit finite-sum unfolding of `sigma4`. -/
theorem sigma4_def {K : Type*} [Field K] (q a b c d : K) (n : ℕ) :
    sigma4 q a b c d n =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n j *
          (TauCeti.qPochhammer (b * d) q j / TauCeti.qPochhammer (a * b * c * d) q j) *
          symQPoly q ![b, d] (n - j) *
          ∑ k ∈ Finset.range (j + 1),
            QAnalogue.qBinom q j k * TauCeti.qPochhammer (c * b) q k * a ^ k *
              TauCeti.qPochhammer (a * d) q (j - k) * c ^ (j - k) :=
  rfl

/-- Base evaluation $\sigma_0^{(4)}(a, b, c, d \mid q) = 1$. -/
@[simp, grind =]
theorem sigma4_zero {K : Type*} [Field K] (q a b c d : K) : sigma4 q a b c d 0 = 1 := by
  simp [sigma4_def]

/-- Field homomorphisms commute with `sigma4`. -/
theorem map_sigma4 {K L : Type*} [Field K] [Field L] (f : K →+* L) (q a b c d : K) (n : ℕ) :
    f (sigma4 q a b c d n) = sigma4 (f q) (f a) (f b) (f c) (f d) n := by
  have hvec : f ∘ ![b, d] = ![f b, f d] := by
    funext i; fin_cases i <;> rfl
  simp [sigma4_def, QAnalogue.map_qBinom, TauCeti.map_qPochhammer, map_symQPoly, hvec]

private lemma sum_range_add_le_swap {M : Type*} [AddCommMonoid M] (N : ℕ) (G : ℕ → ℕ → M) :
    (∑ m ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (N - m + 1), G m t) =
      ∑ t ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - t + 1), G m t := by
  have h1 := sum_range_triangular_swap N (fun r m ↦ G m (r - m))
  have h2 := sum_range_triangular_swap N (fun r t ↦ G (r - t) t)
  simp only [Nat.add_sub_cancel_left] at h1 h2
  rw [← h1, ← h2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_range_reflect (fun m ↦ G m (r - m)) (r + 1)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htr : t ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  rw [show r + 1 - 1 - t = r - t by omega, Nat.sub_sub_self htr]

/-- Characteristic-free finite triple-sum reduction from the double Carlitz expansion to
`sigma4` over any field `K` (including $q = 0$ and $q = 1$). -/
theorem double_carlitz_sum_eq_sigma4 {K : Type*} [Field K] (q a b c d : K) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      QAnalogue.qBinom q n k *
        ∑ s ∈ Finset.range (k + 1), ∑ t ∈ Finset.range (n - k + 1),
          QAnalogue.qBinom q k s * QAnalogue.qBinom q (n - k) t *
            (TauCeti.qPochhammer (b * c) q s * TauCeti.qPochhammer (a * d) q t *
              TauCeti.qPochhammer (b * d) q (s + t) /
              TauCeti.qPochhammer (a * b * c * d) q (s + t)) *
            a ^ s * b ^ (k - s) * c ^ t * d ^ (n - k - t)) =
      sigma4 q a b c d n := by
  let P : ℕ → ℕ → K := fun s t ↦
    TauCeti.qPochhammer (b * c) q s * TauCeti.qPochhammer (a * d) q t *
      TauCeti.qPochhammer (b * d) q (s + t) /
      TauCeti.qPochhammer (a * b * c * d) q (s + t)
  have hdist :
      (∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k *
          ∑ s ∈ Finset.range (k + 1), ∑ t ∈ Finset.range (n - k + 1),
            QAnalogue.qBinom q k s * QAnalogue.qBinom q (n - k) t * P s t *
              a ^ s * b ^ (k - s) * c ^ t * d ^ (n - k - t)) =
      ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - s + 1),
        ∑ t ∈ Finset.range (n - s - m + 1),
          QAnalogue.qBinom q n s * QAnalogue.qBinom q (n - s) m *
            QAnalogue.qBinom q (n - s - m) t * P s t *
            a ^ s * b ^ m * c ^ t * d ^ (n - s - m - t) := by
    calc
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k *
            ∑ s ∈ Finset.range (k + 1), ∑ t ∈ Finset.range (n - k + 1),
              QAnalogue.qBinom q k s * QAnalogue.qBinom q (n - k) t * P s t *
                a ^ s * b ^ (k - s) * c ^ t * d ^ (n - k - t))
          = ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (k + 1),
              (QAnalogue.qBinom q n k *
                ∑ t ∈ Finset.range (n - k + 1),
                  QAnalogue.qBinom q k s * QAnalogue.qBinom q (n - k) t * P s t *
                    a ^ s * b ^ (k - s) * c ^ t * d ^ (n - k - t)) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - s + 1),
            (QAnalogue.qBinom q n (s + m) *
              ∑ t ∈ Finset.range (n - (s + m) + 1),
                QAnalogue.qBinom q (s + m) s * QAnalogue.qBinom q (n - (s + m)) t * P s t *
                  a ^ s * b ^ (s + m - s) * c ^ t * d ^ (n - (s + m) - t)) :=
            sum_range_triangular_swap n _
      _ = ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - s + 1),
            ∑ t ∈ Finset.range (n - s - m + 1),
              QAnalogue.qBinom q n s * QAnalogue.qBinom q (n - s) m *
                QAnalogue.qBinom q (n - s - m) t * P s t *
                a ^ s * b ^ m * c ^ t * d ^ (n - s - m - t) := by
            refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun m hm ↦ ?_
            have hsm : s + m ≤ n := by
              have := Finset.mem_range.mp hs; have := Finset.mem_range.mp hm; omega
            rw [show n - (s + m) = n - s - m by omega, Nat.add_sub_cancel_left, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hqb := qBinom_mul_qBinom q (Nat.le_add_right s m) hsm
            rw [Nat.add_sub_cancel_left] at hqb
            calc
              QAnalogue.qBinom q n (s + m) *
                  (QAnalogue.qBinom q (s + m) s * QAnalogue.qBinom q (n - s - m) t * P s t *
                    a ^ s * b ^ m * c ^ t * d ^ (n - s - m - t))
                  = (QAnalogue.qBinom q n (s + m) * QAnalogue.qBinom q (s + m) s) *
                      QAnalogue.qBinom q (n - s - m) t * P s t *
                      a ^ s * b ^ m * c ^ t * d ^ (n - s - m - t) := by ring
              _ = QAnalogue.qBinom q n s * QAnalogue.qBinom q (n - s) m *
                    QAnalogue.qBinom q (n - s - m) t * P s t *
                    a ^ s * b ^ m * c ^ t * d ^ (n - s - m - t) := by rw [hqb]
  change (∑ k ∈ Finset.range (n + 1),
      QAnalogue.qBinom q n k *
        ∑ s ∈ Finset.range (k + 1), ∑ t ∈ Finset.range (n - k + 1),
          QAnalogue.qBinom q k s * QAnalogue.qBinom q (n - k) t * P s t *
            a ^ s * b ^ (k - s) * c ^ t * d ^ (n - k - t)) = sigma4 q a b c d n
  rw [hdist]
  have hmid :
      (∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - s + 1),
        ∑ t ∈ Finset.range (n - s - m + 1),
          QAnalogue.qBinom q n s * QAnalogue.qBinom q (n - s) m *
            QAnalogue.qBinom q (n - s - m) t * P s t *
            a ^ s * b ^ m * c ^ t * d ^ (n - s - m - t)) =
      ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n - s + 1),
        QAnalogue.qBinom q n (s + t) *
          (TauCeti.qPochhammer (b * d) q (s + t) / TauCeti.qPochhammer (a * b * c * d) q (s + t)) *
          symQPoly q ![b, d] (n - (s + t)) *
          (QAnalogue.qBinom q (s + t) s * TauCeti.qPochhammer (c * b) q s * a ^ s *
            TauCeti.qPochhammer (a * d) q t * c ^ t) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [sum_range_add_le_swap (n - s)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hst : s + t ≤ n := by
      have := Finset.mem_range.mp hs; have := Finset.mem_range.mp ht; omega
    have htn : t ≤ n - s := by omega
    rw [show n - (s + t) = n - s - t by omega, symQPoly_two_eq]
    have hrhs :
        QAnalogue.qBinom q n (s + t) *
            (TauCeti.qPochhammer (b * d) q (s + t) /
              TauCeti.qPochhammer (a * b * c * d) q (s + t)) *
            (∑ m ∈ Finset.range (n - s - t + 1),
              QAnalogue.qBinom q (n - s - t) m * b ^ m * d ^ (n - s - t - m)) *
            (QAnalogue.qBinom q (s + t) s * TauCeti.qPochhammer (c * b) q s * a ^ s *
              TauCeti.qPochhammer (a * d) q t * c ^ t) =
          ∑ m ∈ Finset.range (n - s - t + 1),
            QAnalogue.qBinom q n s * QAnalogue.qBinom q (n - s) m *
              QAnalogue.qBinom q (n - s - m) t * P s t *
              a ^ s * b ^ m * c ^ t * d ^ (n - s - m - t) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmt : m ≤ n - s - t := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hms : m ≤ n - s := by omega
      have hsub1 : t ≤ n - s - m := by omega
      have hsub2 : n - s - m ≤ n - s := Nat.sub_le (n - s) m
      have hqb1 : QAnalogue.qBinom q (n - s) m * QAnalogue.qBinom q (n - s - m) t =
          QAnalogue.qBinom q (n - s) t * QAnalogue.qBinom q (n - s - t) m := by
        rw [← QAnalogue.qBinom_sub_self q hms, qBinom_mul_qBinom q hsub1 hsub2,
          ← QAnalogue.qBinom_sub_self q (show n - s - m - t ≤ n - s - t by omega),
          show n - s - t - (n - s - m - t) = m by omega]
      have hqb2 : QAnalogue.qBinom q n (s + t) * QAnalogue.qBinom q (s + t) s =
          QAnalogue.qBinom q n s * QAnalogue.qBinom q (n - s) t := by
        simpa only [Nat.add_sub_cancel_left] using qBinom_mul_qBinom q (Nat.le_add_right s t) hst
      dsimp only [P]
      rw [mul_comm b c, show n - s - m - t = n - s - t - m by omega]
      calc
        QAnalogue.qBinom q n (s + t) *
            (TauCeti.qPochhammer (b * d) q (s + t) /
              TauCeti.qPochhammer (a * b * c * d) q (s + t)) *
            (QAnalogue.qBinom q (n - s - t) m * b ^ m * d ^ (n - s - t - m)) *
            (QAnalogue.qBinom q (s + t) s * TauCeti.qPochhammer (c * b) q s * a ^ s *
              TauCeti.qPochhammer (a * d) q t * c ^ t)
            = (QAnalogue.qBinom q n (s + t) * QAnalogue.qBinom q (s + t) s) *
                QAnalogue.qBinom q (n - s - t) m *
                (TauCeti.qPochhammer (c * b) q s * TauCeti.qPochhammer (a * d) q t *
                  TauCeti.qPochhammer (b * d) q (s + t) /
                  TauCeti.qPochhammer (a * b * c * d) q (s + t)) *
                a ^ s * b ^ m * c ^ t * d ^ (n - s - t - m) := by ring
        _ = QAnalogue.qBinom q n s *
              (QAnalogue.qBinom q (n - s) t * QAnalogue.qBinom q (n - s - t) m) *
              (TauCeti.qPochhammer (c * b) q s * TauCeti.qPochhammer (a * d) q t *
                TauCeti.qPochhammer (b * d) q (s + t) /
                TauCeti.qPochhammer (a * b * c * d) q (s + t)) *
              a ^ s * b ^ m * c ^ t * d ^ (n - s - t - m) := by rw [hqb2]; ring
        _ = QAnalogue.qBinom q n s * QAnalogue.qBinom q (n - s) m *
              QAnalogue.qBinom q (n - s - m) t *
              (TauCeti.qPochhammer (c * b) q s * TauCeti.qPochhammer (a * d) q t *
                TauCeti.qPochhammer (b * d) q (s + t) /
                TauCeti.qPochhammer (a * b * c * d) q (s + t)) *
              a ^ s * b ^ m * c ^ t * d ^ (n - s - t - m) := by rw [← hqb1]; ring
    exact hrhs.symm
  rw [hmid]
  let F : ℕ → ℕ → K := fun j k ↦
    QAnalogue.qBinom q n j *
      (TauCeti.qPochhammer (b * d) q j / TauCeti.qPochhammer (a * b * c * d) q j) *
      symQPoly q ![b, d] (n - j) *
      (QAnalogue.qBinom q j k * TauCeti.qPochhammer (c * b) q k * a ^ k *
        TauCeti.qPochhammer (a * d) q (j - k) * c ^ (j - k))
  have hswap := (sum_range_triangular_swap n F).symm
  simp only [F, Nat.add_sub_cancel_left] at hswap
  rw [hswap, sigma4_def]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Complex majorant summability
$\sum_{n = 0}^\infty \frac{\lVert \sigma_n^{(4)}(a, b, c, d \mid q) \rVert}{(q; q)_n} w_n(1 \mid q)
< \infty$ for real $|q| < 1$ and complex
$\lVert a \rVert, \lVert b \rVert, \lVert c \rVert, \lVert d \rVert < 1$. -/
theorem summable_norm_sigma4_mul_rogersSzego_one {q : ℝ} (hq : |q| < 1) {a b c d : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    Summable fun n : ℕ ↦
      ‖sigma4 (q : ℂ) a b c d n‖ / TauCeti.qPochhammer q q n * rogersSzego q 1 n := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  obtain ⟨C, hC1, hC⟩ := exists_norm_qBinom_le hqc
  obtain ⟨W, hW1, hW⟩ := rogersSzego_one_le_mul_succ hq
  let B : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hB : ∀ n : ℕ, (TauCeti.qPochhammer q q n)⁻¹ ≤ B := fun n ↦
    (Real.le_norm_self _).trans (norm_inv_qPochhammer_self_le hqr n)
  let M : ℝ := Real.exp (1 / (1 - ‖(q : ℂ)‖))
  have hpoch_le : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ∀ m : ℕ, ‖TauCeti.qPochhammer z (q : ℂ) m‖ ≤ M :=
    fun {z} hz m ↦
      (QCalculus.norm_qPochhammer_le_exp z hqc m).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hz (sub_pos.mpr hqc).le))
  have habcd : ‖a * b * c * d‖ < 1 :=
    norm_mul_lt_one_of_lt_of_le
      (norm_mul_lt_one_of_lt_of_le (norm_mul_lt_one_of_lt_of_le ha hb.le) hc.le) hd.le
  have habcd_inf : TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc habcd
  let D : ℝ := 2 * M / ‖TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ)‖
  have hD0 : 0 ≤ D := by dsimp only [D, M]; positivity
  have hinv_abcd : ∀ j : ℕ, ‖(TauCeti.qPochhammer (a * b * c * d) (q : ℂ) j)⁻¹‖ ≤ D := fun j ↦ by
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hqc (a * b * c * d) j
    have hinv : (TauCeti.qPochhammer (a * b * c * d) (q : ℂ) j)⁻¹ =
        TauCeti.qPochhammerInf (a * b * c * d * (q : ℂ) ^ j) (q : ℂ) /
          TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ) := by
      rw [hfac]
      field_simp [left_ne_zero_of_mul (hfac ▸ habcd_inf), right_ne_zero_of_mul (hfac ▸ habcd_inf)]
    rw [hinv, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have hqk : ‖a * b * c * d * (q : ℂ) ^ j‖ ≤ 1 := by
      refine norm_mul_le_one habcd.le ?_
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqc.le
    have h1 : ‖1 - a * b * c * d * (q : ℂ) ^ j‖ ≤ 2 :=
      (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
    have h2 : ‖(q : ℂ)‖ * ‖a * b * c * d * (q : ℂ) ^ j‖ / (1 - ‖(q : ℂ)‖) ≤
        1 / (1 - ‖(q : ℂ)‖) :=
      div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) hqk).trans hqc.le) (sub_pos.mpr hqc).le
    exact (TauCeti.norm_qPochhammerInf_le hqc _).trans
      (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))
  let r : ℝ := max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖)
  have hr0 : 0 ≤ r := (norm_nonneg a).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hr1 : r < 1 := max_lt (max_lt ha hb) (max_lt hc hd)
  have har : ‖a‖ ≤ r := (le_max_left ‖a‖ ‖b‖).trans (le_max_left _ _)
  have hbr : ‖b‖ ≤ r := (le_max_right ‖a‖ ‖b‖).trans (le_max_left _ _)
  have hcr : ‖c‖ ≤ r := (le_max_left ‖c‖ ‖d‖).trans (le_max_right _ _)
  have hdr : ‖d‖ ≤ r := (le_max_right ‖c‖ ‖d‖).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hM0 : 0 ≤ M := Real.exp_nonneg _
  have hmaj : Summable fun n : ℕ ↦ (B * W * C ^ 3 * M ^ 3 * D) * ((n + 1 : ℝ) ^ 4 * r ^ n) :=
    (summable_succ_pow_mul_geometric hr0 hr1 4).mul_left _
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg
      (div_nonneg (norm_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq n).le)
      (rogersSzego_one_pos_of_abs_lt_one hq n).le)
    (fun n ↦ ?_) hmaj
  have hbd1 : ‖b * d‖ ≤ 1 := (norm_mul_lt_one_of_lt_of_le hb hd.le).le
  have hcb1 : ‖c * b‖ ≤ 1 := (norm_mul_lt_one_of_lt_of_le hc hb.le).le
  have had1 : ‖a * d‖ ≤ 1 := (norm_mul_lt_one_of_lt_of_le ha hd.le).le
  have hsig4_le : ‖sigma4 (q : ℂ) a b c d n‖ ≤ C ^ 3 * M ^ 3 * D * (n + 1 : ℝ) ^ 3 * r ^ n := by
    rw [sigma4_def]
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ j ∈ Finset.range (n + 1),
          ‖QAnalogue.qBinom (q : ℂ) n j *
            (TauCeti.qPochhammer (b * d) (q : ℂ) j /
              TauCeti.qPochhammer (a * b * c * d) (q : ℂ) j) *
            symQPoly (q : ℂ) ![b, d] (n - j) *
            ∑ k ∈ Finset.range (j + 1),
              QAnalogue.qBinom (q : ℂ) j k * TauCeti.qPochhammer (c * b) (q : ℂ) k * a ^ k *
                TauCeti.qPochhammer (a * d) (q : ℂ) (j - k) * c ^ (j - k)‖)
          ≤ ∑ _ ∈ Finset.range (n + 1), C ^ 3 * M ^ 3 * D * (n + 1 : ℝ) ^ 2 * r ^ n := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            have hsym_bd : ‖symQPoly (q : ℂ) ![b, d] (n - j)‖ ≤
                C * (n + 1 : ℝ) * r ^ (n - j) := by
              rw [symQPoly_two_eq]
              refine (norm_sum_le _ _).trans ?_
              calc
                (∑ m ∈ Finset.range (n - j + 1),
                    ‖QAnalogue.qBinom (q : ℂ) (n - j) m * b ^ m * d ^ (n - j - m)‖)
                    ≤ ∑ _ ∈ Finset.range (n - j + 1), C * r ^ (n - j) := by
                      refine Finset.sum_le_sum fun m hm ↦ ?_
                      have hmnj : m ≤ n - j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
                      rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
                      refine mul_le_mul (hC (n - j) m) ?_ (by positivity) hC0
                      calc
                        ‖b‖ ^ m * ‖d‖ ^ (n - j - m)
                            ≤ r ^ m * r ^ (n - j - m) :=
                              mul_le_mul (pow_le_pow_left₀ (norm_nonneg b) hbr m)
                                (pow_le_pow_left₀ (norm_nonneg d) hdr (n - j - m))
                                (pow_nonneg (norm_nonneg d) _) (pow_nonneg hr0 m)
                        _ = r ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hmnj]
                _ ≤ C * (n + 1 : ℝ) * r ^ (n - j) := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                      have hle : ((n - j + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
                        exact_mod_cast Nat.add_le_add_right (Nat.sub_le n j) 1
                      calc
                        ((n - j + 1 : ℕ) : ℝ) * (C * r ^ (n - j))
                            ≤ (n + 1 : ℝ) * (C * r ^ (n - j)) :=
                              mul_le_mul_of_nonneg_right hle (mul_nonneg hC0 (pow_nonneg hr0 _))
                        _ = C * (n + 1 : ℝ) * r ^ (n - j) := by ring
            have hinner :
                ‖∑ k ∈ Finset.range (j + 1),
                    QAnalogue.qBinom (q : ℂ) j k * TauCeti.qPochhammer (c * b) (q : ℂ) k * a ^ k *
                      TauCeti.qPochhammer (a * d) (q : ℂ) (j - k) * c ^ (j - k)‖ ≤
                  C * M ^ 2 * (n + 1 : ℝ) * r ^ j := by
              refine (norm_sum_le _ _).trans ?_
              calc
                (∑ k ∈ Finset.range (j + 1),
                    ‖QAnalogue.qBinom (q : ℂ) j k * TauCeti.qPochhammer (c * b) (q : ℂ) k * a ^ k *
                      TauCeti.qPochhammer (a * d) (q : ℂ) (j - k) * c ^ (j - k)‖)
                    ≤ ∑ _ ∈ Finset.range (j + 1), C * M ^ 2 * r ^ j := by
                      refine Finset.sum_le_sum fun k hk ↦ ?_
                      have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
                      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
                      have hac_pow : ‖a‖ ^ k * ‖c‖ ^ (j - k) ≤ r ^ j := by
                        calc
                          ‖a‖ ^ k * ‖c‖ ^ (j - k) ≤ r ^ k * r ^ (j - k) :=
                            mul_le_mul (pow_le_pow_left₀ (norm_nonneg a) har k)
                              (pow_le_pow_left₀ (norm_nonneg c) hcr (j - k))
                              (pow_nonneg (norm_nonneg c) _) (pow_nonneg hr0 k)
                          _ = r ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
                      calc
                        ‖QAnalogue.qBinom (q : ℂ) j k‖ *
                            ‖TauCeti.qPochhammer (c * b) (q : ℂ) k‖ * ‖a‖ ^ k *
                            ‖TauCeti.qPochhammer (a * d) (q : ℂ) (j - k)‖ * ‖c‖ ^ (j - k)
                            = (‖QAnalogue.qBinom (q : ℂ) j k‖ *
                                ‖TauCeti.qPochhammer (c * b) (q : ℂ) k‖ *
                                ‖TauCeti.qPochhammer (a * d) (q : ℂ) (j - k)‖) *
                                (‖a‖ ^ k * ‖c‖ ^ (j - k)) := by ring
                        _ ≤ (C * M * M) * r ^ j := by
                              refine mul_le_mul
                                (mul_le_mul
                                  (mul_le_mul (hC j k) (hpoch_le hcb1 k) (norm_nonneg _) hC0)
                                  (hpoch_le had1 (j - k)) (norm_nonneg _) (mul_nonneg hC0 hM0))
                                hac_pow (by positivity) (by positivity)
                        _ = C * M ^ 2 * r ^ j := by ring
                _ ≤ C * M ^ 2 * (n + 1 : ℝ) * r ^ j := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                      have hle : ((j + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
                        exact_mod_cast Nat.add_le_add_right hjn 1
                      calc
                        ((j + 1 : ℕ) : ℝ) * (C * M ^ 2 * r ^ j)
                            ≤ (n + 1 : ℝ) * (C * M ^ 2 * r ^ j) :=
                              mul_le_mul_of_nonneg_right hle (by positivity)
                        _ = C * M ^ 2 * (n + 1 : ℝ) * r ^ j := by ring
            have hdiv_le :
                ‖TauCeti.qPochhammer (b * d) (q : ℂ) j /
                    TauCeti.qPochhammer (a * b * c * d) (q : ℂ) j‖ ≤ M * D := by
              rw [div_eq_mul_inv, norm_mul]
              exact mul_le_mul (hpoch_le hbd1 j) (hinv_abcd j) (norm_nonneg _) hM0
            rw [norm_mul, norm_mul, norm_mul]
            calc
              ‖QAnalogue.qBinom (q : ℂ) n j‖ *
                  ‖TauCeti.qPochhammer (b * d) (q : ℂ) j /
                    TauCeti.qPochhammer (a * b * c * d) (q : ℂ) j‖ *
                  ‖symQPoly (q : ℂ) ![b, d] (n - j)‖ *
                  ‖∑ k ∈ Finset.range (j + 1),
                    QAnalogue.qBinom (q : ℂ) j k * TauCeti.qPochhammer (c * b) (q : ℂ) k * a ^ k *
                      TauCeti.qPochhammer (a * d) (q : ℂ) (j - k) * c ^ (j - k)‖
                  ≤ (C * (M * D) * (C * (n + 1 : ℝ) * r ^ (n - j))) *
                      (C * M ^ 2 * (n + 1 : ℝ) * r ^ j) := by
                    refine mul_le_mul
                      (mul_le_mul
                        (mul_le_mul (hC n j) hdiv_le (norm_nonneg _) hC0)
                        hsym_bd (norm_nonneg _) (by positivity))
                      hinner (norm_nonneg _) (by positivity)
              _ = C ^ 3 * M ^ 3 * D * (n + 1 : ℝ) ^ 2 * (r ^ (n - j) * r ^ j) := by ring
              _ = C ^ 3 * M ^ 3 * D * (n + 1 : ℝ) ^ 2 * r ^ n := by
                    rw [← pow_add, Nat.sub_add_cancel hjn]
      _ = C ^ 3 * M ^ 3 * D * (n + 1 : ℝ) ^ 3 * r ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [div_eq_mul_inv]
  calc
    ‖sigma4 (q : ℂ) a b c d n‖ * (TauCeti.qPochhammer q q n)⁻¹ * rogersSzego q 1 n
        ≤ (C ^ 3 * M ^ 3 * D * (n + 1 : ℝ) ^ 3 * r ^ n) * B * (W * (n + 1 : ℝ)) := by
          refine mul_le_mul
            (mul_le_mul hsig4_le (hB n)
              (inv_pos.mpr (qPochhammer_self_pos_of_abs_lt_one hq n)).le (by positivity))
            (hW n) (rogersSzego_one_pos_of_abs_lt_one hq n).le (by positivity)
    _ = (B * W * C ^ 3 * M ^ 3 * D) * ((n + 1 : ℝ) ^ 4 * r ^ n) := by ring

/-- Real majorant summability
$\sum_{n = 0}^\infty \frac{|\sigma_n^{(4)}(a, b, c, d \mid q)|}{(q; q)_n} w_n(1 \mid q) < \infty$
for real $|q|, |a|, |b|, |c|, |d| < 1$. -/
theorem summable_abs_sigma4_mul_rogersSzego_one {q a b c d : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (hb : |b| < 1) (hc : |c| < 1) (hd : |d| < 1) :
    Summable fun n : ℕ ↦ |sigma4 q a b c d n| / TauCeti.qPochhammer q q n * rogersSzego q 1 n := by
  have hac : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  have hbc : ‖(b : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hb
  have hcc : ‖(c : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hc
  have hdc : ‖(d : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hd
  refine (summable_norm_sigma4_mul_rogersSzego_one hq hac hbc hcc hdc).congr fun n ↦ ?_
  have hmap : ((sigma4 q a b c d n : ℝ) : ℂ) =
      sigma4 (q : ℂ) (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) n :=
    map_sigma4 Complex.ofRealHom q a b c d n
  rw [← hmap, Complex.norm_real, Real.norm_eq_abs]

end SigmaThreeAndFour

end Papers.arxiv_1112_4830
