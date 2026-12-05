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

public import Papers.arxiv_1112_4830.HermiteDensity.Orthogonality

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Big $q$-Hermite Polynomials $h_n(x \mid a, q)$ and Orthogonality

Formalization of the big $q$-Hermite density $f_{bh}(x \mid a, q) = f_h(x \mid q)
\varphi_h(x \mid a, q)$, big $q$-Hermite polynomials $h_n(x \mid a, q)$ (`bigQHermitePoly`,
`bigQHermite`), their three-term recurrence (`main.tex` lines 502--504), moment evaluations, and
full $L^2$ orthogonality Eq. (2.5) for `arXiv:1112.4830v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.bigQHermiteDensity`,
  `Papers.arxiv_1112_4830.hasSum_bigQHermiteDensity`,
  `Papers.arxiv_1112_4830.bigQHermiteDensity_eq_tsum`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_bigQHermiteDensity`.
* `Papers.arxiv_1112_4830.bigQHermitePoly`, `Papers.arxiv_1112_4830.bigQHermite`,
  `Papers.arxiv_1112_4830.eval_bigQHermitePoly`, `Papers.arxiv_1112_4830.bigQHermite_def`,
  `Papers.arxiv_1112_4830.bigQHermite_succ_succ`,
  `Papers.arxiv_1112_4830.integral_bigQHermite_bigQHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_bigQHermite_mul_bigQHermiteDensity`.

## Source correspondence

Corresponds to Section 2 (lines 491--519) of `main.tex` (`arXiv:1112.4830v3`):

* Eqs. (2.4)--(2.5), series expansion, three-term recurrence (lines 502--504), and continuous
  $q$-Hermite moments (lines 508--519):
  `bigQHermiteDensity`, `hasSum_bigQHermiteDensity`, `bigQHermiteDensity_eq_tsum`,
  `integral_contQHermite_mul_bigQHermiteDensity`, `bigQHermitePoly`, `bigQHermite`,
  `bigQHermite_succ_succ`, `integral_bigQHermite_bigQHermiteDensity`,
  `integral_bigQHermite_mul_bigQHermiteDensity`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 4: Big $q$-Hermite polynomials and density $f_{bh}(x \mid a, q)$ -/

section BigQHermite

/-- Big $q$-Hermite orthogonalizing density:
$f_{bh}(x \mid a, q) = f_h(x \mid q) \varphi_h(x \mid a, q)$. -/
noncomputable def bigQHermiteDensity (q a x : ℝ) : ℝ :=
  qHermiteDensity q x * qHermiteKernel q a x

/-- Explicit formula for `bigQHermiteDensity`. -/
theorem bigQHermiteDensity_def (q a x : ℝ) :
    bigQHermiteDensity q a x = qHermiteDensity q x * qHermiteKernel q a x :=
  rfl

/-- Expansion of `bigQHermiteDensity` (`HasSum` form):
$\sum_{j = 0}^\infty \frac{a^j}{(q; q)_j} h_j(x \mid q) f_h(x \mid q) = f_{bh}(x \mid a, q)$
for $|q| < 1$, $|a| < 1$, and $|x| \le 1$. -/
theorem hasSum_bigQHermiteDensity {q a x : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hx : |x| ≤ 1) :
    HasSum (fun j : ℕ ↦ a ^ j / TauCeti.qPochhammer q q j * contQHermite q x j *
        qHermiteDensity q x)
      (bigQHermiteDensity q a x) := by
  have hs : Summable fun j : ℕ ↦ a ^ j / TauCeti.qPochhammer q q j * contQHermite q x j :=
    (summable_norm_qHermiteKernel hq ha hx).of_norm
  rw [bigQHermiteDensity_def, qHermiteKernel_def, mul_comm (qHermiteDensity q x)]
  exact hs.hasSum.mul_right (qHermiteDensity q x)

/-- Series expansion (`Eq` form) of `bigQHermiteDensity`. -/
theorem bigQHermiteDensity_eq_tsum (q a x : ℝ) :
    bigQHermiteDensity q a x =
      qHermiteDensity q x * ∑' j : ℕ, a ^ j / TauCeti.qPochhammer q q j * contQHermite q x j :=
  rfl

/-- Continuous $q$-Hermite moment evaluation against `bigQHermiteDensity`:
$\int_{-1}^1 h_n(x \mid q) f_{bh}(x \mid a, q) \, dx = a^n$ for $|q| < 1$ and $|a| < 1$. -/
theorem integral_contQHermite_mul_bigQHermiteDensity {q a : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, contQHermite q x n * bigQHermiteDensity q a x) = a ^ n := by
  have hmaj : Summable fun j : ℕ ↦ |a| ^ j / TauCeti.qPochhammer q q j * rogersSzego q 1 j :=
    (hasSum_rogersSzego_one (by rwa [Real.norm_eq_abs] : ‖q‖ < 1)
      (by rw [Real.norm_of_nonneg (abs_nonneg a)]; exact ha)).summable
  have hbd : ∀ j : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖a ^ j / TauCeti.qPochhammer q q j * contQHermite q x j‖ ≤
        |a| ^ j / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
    intro j x hx
    have hpoch := qPochhammer_self_pos_of_abs_lt_one hq j
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hpoch]
    exact mul_le_mul_of_nonneg_left (abs_contQHermite_le_rogersSzego_one hq (abs_le.mpr hx) j)
      (by positivity)
  have hmom := integral_contQHermite_mul_qHermiteDensity_tsum hq (fun j ↦ a ^ j) hmaj hbd n
  refine Eq.trans ?_ hmom
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [bigQHermiteDensity_def, qHermiteKernel_def]
  ring

/-- Big $q$-Hermite polynomials $h_n(x \mid a, q)$ over a commutative ring `R`, defined directly
by the connection expansion $h_n(x \mid a, q) = \sum_{k = 0}^n \binom{n}{k}_q (-a)^k
q^{\binom{k}{2}} h_{n - k}(x \mid q)$. -/
noncomputable def bigQHermitePoly {R : Type*} [CommRing R] (a q : R) : ℕ → Polynomial R
  | n => ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (QAnalogue.qBinom q n k * (-a) ^ k * q ^ (k.choose 2)) *
        contQHermitePoly q (n - k)

/-- Pointwise big $q$-Hermite polynomial evaluation $h_n(x \mid a, q)$ in any commutative ring
`R`. -/
noncomputable def bigQHermite {R : Type*} [CommRing R] (x a q : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * (-a) ^ k * q ^ (k.choose 2) * contQHermite q x (n - k)

/-- Evaluation of `bigQHermitePoly` coincides with `bigQHermite`. -/
theorem eval_bigQHermitePoly {R : Type*} [CommRing R] (x a q : R) (n : ℕ) :
    (bigQHermitePoly a q n).eval x = bigQHermite x a q n := by
  simp [bigQHermitePoly, bigQHermite, Polynomial.eval_finsetSum]

/-- Explicit connection formula for `bigQHermite` in terms of `contQHermite`. -/
theorem bigQHermite_def {R : Type*} [CommRing R] (x a q : R) (n : ℕ) :
    bigQHermite x a q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (-a) ^ k * q ^ (k.choose 2) * contQHermite q x (n - k) :=
  rfl

/-- Base case $h_0(x \mid a, q) = 1$. -/
@[simp, grind =]
theorem bigQHermite_zero {R : Type*} [CommRing R] (x a q : R) : bigQHermite x a q 0 = 1 := by
  simp [bigQHermite_def]

/-- Linear big $q$-Hermite polynomial $h_1(x \mid a, q) = 2 x - a$. -/
@[simp, grind =]
theorem bigQHermite_one {R : Type*} [CommRing R] (x a q : R) :
    bigQHermite x a q 1 = 2 * x - a := by
  rw [bigQHermite_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, pow_zero, mul_one, one_mul,
    contQHermite_one, Nat.sub_self, QAnalogue.qBinom_self, pow_one, contQHermite_zero,
    show Nat.choose 0 2 = 0 by decide, show Nat.choose 1 2 = 0 by decide]
  ring

/-- Ring homomorphisms commute with `bigQHermite`. -/
theorem map_bigQHermite {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x a q : R)
    (n : ℕ) :
    f (bigQHermite x a q n) = bigQHermite (f x) (f a) (f q) n := by
  simp only [bigQHermite_def, map_sum, map_mul, map_pow, map_neg, QAnalogue.map_qBinom,
    map_contQHermite]

private lemma qBinom_succ_mul_one_sub_pow {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k =
      (1 - q ^ (n + 1 - k)) * QAnalogue.qBinom q (n + 1) k := by
  rw [← QAnalogue.one_sub_mul_qInt, ← QAnalogue.one_sub_mul_qInt]
  have h := QAnalogue.qBinom_mul_qInt_sub q n k
  calc
    (1 - q) * QAnalogue.qInt q (n + 1) * QAnalogue.qBinom q n k
        = (QAnalogue.qInt q (n + 1) * QAnalogue.qBinom q n k) * (1 - q) := by ring
    _ = (QAnalogue.qBinom q (n + 1) k * QAnalogue.qInt q (n + 1 - k)) * (1 - q) := by rw [h]
    _ = (1 - q) * QAnalogue.qInt q (n + 1 - k) * QAnalogue.qBinom q (n + 1) k := by ring

/-- Three-term recurrence for big $q$-Hermite polynomials in any commutative ring `R`:
$h_{n + 2}(x \mid a, q) = (2 x - a q^{n + 1}) h_{n + 1}(x \mid a, q) -
(1 - q^{n + 1}) h_n(x \mid a, q)$. -/
theorem bigQHermite_succ_succ {R : Type*} [CommRing R] (x a q : R) (n : ℕ) :
    bigQHermite x a q (n + 2) =
      (2 * x - a * q ^ (n + 1)) * bigQHermite x a q (n + 1) -
        (1 - q ^ (n + 1)) * bigQHermite x a q n := by
  let c : ℕ → ℕ → R := fun m k ↦ QAnalogue.qBinom q m k * (-a) ^ k * q ^ (k.choose 2)
  have hcho : ∀ k : ℕ, (k + 1).choose 2 = k.choose 2 + k := fun k ↦ by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hc_rec_top : ∀ j : ℕ,
      c (n + 2) (j + 1) = c (n + 1) (j + 1) - a * q ^ (n + 1) * c (n + 1) j := by
    intro j
    dsimp only [c]
    have hqbin := QAnalogue.qBinom_succ_succ' q (n + 1) j
    have hj_cho : (j + 1).choose 2 = j.choose 2 + j := hcho j
    rcases le_or_gt j (n + 1) with hjn1 | hjn1
    · rw [hqbin, hj_cho, pow_add q (j.choose 2) j, pow_succ (-a) j]
      have hpow1 : q ^ (n + 1 - j) * q ^ j = q ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        (QAnalogue.qBinom q (n + 1) (j + 1) +
            q ^ (n + 1 - j) * QAnalogue.qBinom q (n + 1) j) *
            ((-a) ^ j * (-a)) * (q ^ (j.choose 2) * q ^ j)
            = QAnalogue.qBinom q (n + 1) (j + 1) * ((-a) ^ j * (-a)) *
                (q ^ (j.choose 2) * q ^ j) -
              a * (q ^ (n + 1 - j) * q ^ j) *
                (QAnalogue.qBinom q (n + 1) j * (-a) ^ j * q ^ (j.choose 2)) := by ring
        _ = QAnalogue.qBinom q (n + 1) (j + 1) * ((-a) ^ j * (-a)) *
              (q ^ (j.choose 2) * q ^ j) -
            a * q ^ (n + 1) * (QAnalogue.qBinom q (n + 1) j * (-a) ^ j * q ^ (j.choose 2)) := by
          rw [hpow1]
    · have hj1_gt : n + 2 < j + 1 := by omega
      have hj_gt : n + 1 < j := hjn1
      have hj1_gt' : n + 1 < j + 1 := by omega
      rw [QAnalogue.qBinom_eq_zero_of_lt q hj1_gt, QAnalogue.qBinom_eq_zero_of_lt q hj1_gt',
        QAnalogue.qBinom_eq_zero_of_lt q hj_gt]
      simp
  have hc0 : c (n + 2) 0 = c (n + 1) 0 := by
    simp [c]
  have h_expand : ∀ m : ℕ, bigQHermite x a q m =
      ∑ k ∈ Finset.range (m + 1), c m k * contQHermite q x (m - k) := fun _ ↦ rfl
  have h_rec_rhs :
      (2 * x - a * q ^ (n + 1)) * bigQHermite x a q (n + 1) -
          (1 - q ^ (n + 1)) * bigQHermite x a q n =
        (∑ k ∈ Finset.range (n + 2), c (n + 1) k * (2 * x * contQHermite q x (n + 1 - k))) -
          (∑ k ∈ Finset.range (n + 2),
            a * q ^ (n + 1) * c (n + 1) k * contQHermite q x (n + 1 - k)) -
          (∑ k ∈ Finset.range (n + 1), (1 - q ^ (n + 1)) * c n k * contQHermite q x (n - k)) := by
    rw [h_expand (n + 1), h_expand n, sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h_2x_sub :
      (∑ k ∈ Finset.range (n + 2), c (n + 1) k * (2 * x * contQHermite q x (n + 1 - k))) -
          (∑ k ∈ Finset.range (n + 1), (1 - q ^ (n + 1)) * c n k * contQHermite q x (n - k)) =
        ∑ k ∈ Finset.range (n + 2), c (n + 1) k * contQHermite q x (n + 2 - k) := by
    have h_split :
        (∑ k ∈ Finset.range (n + 2), c (n + 1) k * (2 * x * contQHermite q x (n + 1 - k))) =
          (∑ k ∈ Finset.range (n + 2), c (n + 1) k * contQHermite q x (n + 2 - k)) +
            ∑ k ∈ Finset.range (n + 1),
              c (n + 1) k * (1 - q ^ (n + 1 - k)) * contQHermite q x (n - k) := by
      have hterm1 : ∀ k ∈ Finset.range (n + 2),
          c (n + 1) k * (2 * x * contQHermite q x (n + 1 - k)) =
            c (n + 1) k * contQHermite q x (n + 2 - k) +
              (if k = n + 1 then 0 else
                c (n + 1) k * (1 - q ^ (n + 1 - k)) * contQHermite q x (n - k)) := by
        intro k hk
        have hk' : k ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        by_cases hkeq : k = n + 1
        · subst hkeq; simp [contQHermite_one]
        · rw [ite_eq_right (fun h ↦ absurd h hkeq)]
          have hkn : k ≤ n := by omega
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          have hsub2 : n + 2 - k = (n - k) + 2 := by omega
          have hrec := contQHermite_succ_succ q x (n - k)
          rw [hsub, hsub2, hrec]
          ring
      rw [Finset.sum_congr rfl hterm1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_range_succ (fun k ↦ if k = n + 1 then (0 : R) else
        c (n + 1) k * (1 - q ^ (n + 1 - k)) * contQHermite q x (n - k)) (n + 1)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < n + 1 := Finset.mem_range.mp hk
      rw [ite_eq_right (fun h ↦ absurd h hk'.ne)]
    have h_cn : ∀ k ∈ Finset.range (n + 1),
        (1 - q ^ (n + 1)) * c n k = c (n + 1) k * (1 - q ^ (n + 1 - k)) := by
      intro k _
      dsimp only [c]
      have hq := qBinom_succ_mul_one_sub_pow q n k
      linear_combination (-a) ^ k * q ^ (k.choose 2) * hq
    rw [h_split, add_sub_assoc]
    have hsum_eq :
        (∑ k ∈ Finset.range (n + 1),
            c (n + 1) k * (1 - q ^ (n + 1 - k)) * contQHermite q x (n - k)) =
          ∑ k ∈ Finset.range (n + 1), (1 - q ^ (n + 1)) * c n k * contQHermite q x (n - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h_cn k hk]
    rw [hsum_eq, sub_self, add_zero]
  rw [h_rec_rhs]
  have h_reassoc :
      (∑ k ∈ Finset.range (n + 2), c (n + 1) k * (2 * x * contQHermite q x (n + 1 - k))) -
          (∑ k ∈ Finset.range (n + 2),
            a * q ^ (n + 1) * c (n + 1) k * contQHermite q x (n + 1 - k)) -
          (∑ k ∈ Finset.range (n + 1), (1 - q ^ (n + 1)) * c n k * contQHermite q x (n - k)) =
        ((∑ k ∈ Finset.range (n + 2), c (n + 1) k * (2 * x * contQHermite q x (n + 1 - k))) -
            (∑ k ∈ Finset.range (n + 1), (1 - q ^ (n + 1)) * c n k * contQHermite q x (n - k))) -
          ∑ k ∈ Finset.range (n + 2),
            a * q ^ (n + 1) * c (n + 1) k * contQHermite q x (n + 1 - k) := by ring
  rw [h_reassoc, h_2x_sub, h_expand (n + 2),
    Finset.sum_range_succ' (fun k ↦ c (n + 2) k * contQHermite q x (n + 2 - k)) (n + 2),
    Finset.sum_range_succ' (fun k ↦ c (n + 1) k * contQHermite q x (n + 2 - k)) (n + 1),
    Nat.sub_zero, hc0]
  have h_diff_last : c (n + 1) (n + 2) = 0 := by
    dsimp only [c]; rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega : n + 1 < n + 2), zero_mul,
      zero_mul]
  have hterm_diff : ∀ j ∈ Finset.range (n + 1),
      c (n + 2) (j + 1) * contQHermite q x (n + 1 - j) =
        c (n + 1) (j + 1) * contQHermite q x (n + 2 - (j + 1)) -
          a * q ^ (n + 1) * c (n + 1) j * contQHermite q x (n + 1 - j) := by
    intro j _
    rw [show n + 2 - (j + 1) = n + 1 - j by omega, hc_rec_top j]
    ring
  have hlast_term :
      c (n + 2) (n + 1 + 1) * contQHermite q x (n + 1 - (n + 1)) =
        0 - a * q ^ (n + 1) * c (n + 1) (n + 1) * contQHermite q x (n + 1 - (n + 1)) := by
    rw [hc_rec_top (n + 1), h_diff_last]
    ring
  have hshift_c :
      (∑ k ∈ Finset.range (n + 2), c (n + 2) (k + 1) * contQHermite q x (n + 2 - (k + 1))) =
        ∑ j ∈ Finset.range (n + 2), c (n + 2) (j + 1) * contQHermite q x (n + 1 - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show n + 2 - (j + 1) = n + 1 - j by omega]
  rw [hshift_c, Finset.sum_range_succ (fun j ↦ c (n + 2) (j + 1) * contQHermite q x (n + 1 - j))
    (n + 1), Finset.sum_congr rfl hterm_diff, hlast_term, Finset.sum_sub_distrib,
    Finset.sum_range_succ (fun j ↦ a * q ^ (n + 1) * c (n + 1) j * contQHermite q x (n + 1 - j))
      (n + 1)]
  ring

private lemma qBinom_mul_qpow_choose_two_sum {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero n))]
    have hc := QCalculus.qPochhammer_eq_sum_qBinom (1 : R) q (n + 1)
    rw [TauCeti.qPochhammer_one_left_succ] at hc
    simpa only [one_pow, mul_one] using hc.symm

/-- Big $q$-Hermite moment against $f_{bh}(x \mid a, q)$:
$\int_{-1}^1 h_n(x \mid a, q) f_{bh}(x \mid a, q) \, dx = \delta_{n, 0}$ for $|q| < 1$ and
$|a| < 1$. -/
theorem integral_bigQHermite_bigQHermiteDensity {q a : ℝ} (hq : |q| < 1) (ha : |a| < 1) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, bigQHermite x a q n * bigQHermiteDensity q a x) =
      if n = 0 then 1 else 0 := by
  have heq :
      (fun x : ℝ ↦ bigQHermite x a q n * bigQHermiteDensity q a x) =
        fun x : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            (QAnalogue.qBinom q n k * (-a) ^ k * q ^ (k.choose 2)) *
              (contQHermite q x (n - k) * bigQHermiteDensity q a x) := by
    ext x
    rw [bigQHermite_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul,
      integral_contQHermite_mul_bigQHermiteDensity hq ha]
    have hpow : ∀ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (-a) ^ k * q ^ (k.choose 2) * a ^ (n - k) =
          a ^ n * ((-1 : ℝ) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k) := by
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [neg_eq_neg_one_mul a, mul_pow]
      calc
        QAnalogue.qBinom q n k * ((-1 : ℝ) ^ k * a ^ k) * q ^ (k.choose 2) * a ^ (n - k)
            = (a ^ k * a ^ (n - k)) *
                ((-1 : ℝ) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k) := by ring
        _ = a ^ n * ((-1 : ℝ) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k) := by
              rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, qBinom_mul_qpow_choose_two_sum]
    split_ifs with hn
    · subst hn; simp
    · simp
  · intro k _
    have hp : Continuous fun x : ℝ ↦ contQHermite q x (n - k) := by
      simpa only [contQHermite_def] using (contQHermitePoly q (n - k)).continuous
    have hcont : ContinuousOn
        (fun x : ℝ ↦
          (QAnalogue.qBinom q n k * (-a) ^ k * q ^ (k.choose 2)) *
            (contQHermite q x (n - k) * bigQHermiteDensity q a x))
        (Set.uIcc (-1 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact continuousOn_const.mul (hp.continuousOn.mul
        ((continuousOn_qHermiteDensity hq).mul (continuousOn_qHermiteKernel hq ha)))
    exact hcont.intervalIntegrable

private lemma bigQHermite_intervalIntegrable {q a : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (k m : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ contQHermite q x k * bigQHermite x a q m * bigQHermiteDensity q a x)
      MeasureTheory.volume (-1) 1 := by
  have hk : Continuous fun x : ℝ ↦ contQHermite q x k := by
    simpa only [contQHermite_def] using (contQHermitePoly q k).continuous
  have hm : Continuous fun x : ℝ ↦ bigQHermite x a q m := by
    simp_rw [← eval_bigQHermitePoly]
    exact (bigQHermitePoly a q m).continuous
  have hcont : ContinuousOn
      (fun x : ℝ ↦ contQHermite q x k * bigQHermite x a q m * bigQHermiteDensity q a x)
      (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact (hk.continuousOn.mul hm.continuousOn).mul
      ((continuousOn_qHermiteDensity hq).mul (continuousOn_qHermiteKernel hq ha))
  exact hcont.intervalIntegrable

private lemma two_mul_bigQHermite_eq {R : Type*} [CommRing R] (x a q : R) {m : ℕ}
    (hm : 1 ≤ m) :
    2 * x * bigQHermite x a q m =
      bigQHermite x a q (m + 1) + a * q ^ m * bigQHermite x a q m +
        (1 - q ^ m) * bigQHermite x a q (m - 1) := by
  cases m with
  | zero => omega
  | succ m =>
    have hrec := bigQHermite_succ_succ x a q m
    simp only [Nat.add_sub_cancel]
    linear_combination -hrec

private lemma contQHermite_mul_bigQHermite_integral_of_lt {q a : ℝ} (hq : |q| < 1) (ha : |a| < 1) :
    ∀ k : ℕ, ∀ m : ℕ, k < m →
      (∫ x in (-1 : ℝ)..1,
          contQHermite q x k * bigQHermite x a q m * bigQHermiteDensity q a x) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hkm
    cases k with
    | zero =>
      have hm0 : m ≠ 0 := by omega
      have h0 := integral_bigQHermite_bigQHermiteDensity hq ha m
      rw [ite_eq_right (fun h ↦ absurd h hm0)] at h0
      simpa using h0
    | succ k =>
      cases k with
      | zero =>
        have h2 : 1 ≤ m := by omega
        have hrew :
            (fun x : ℝ ↦ contQHermite q x 1 * bigQHermite x a q m * bigQHermiteDensity q a x) =
              fun x : ℝ ↦
                contQHermite q x 0 * bigQHermite x a q (m + 1) * bigQHermiteDensity q a x +
                  a * q ^ m *
                    (contQHermite q x 0 * bigQHermite x a q m * bigQHermiteDensity q a x) +
                  (1 - q ^ m) *
                    (contQHermite q x 0 * bigQHermite x a q (m - 1) *
                      bigQHermiteDensity q a x) := by
          ext x
          rw [contQHermite_one, contQHermite_zero]
          have h2m := two_mul_bigQHermite_eq x a q h2
          calc
            2 * x * bigQHermite x a q m * bigQHermiteDensity q a x
                = (bigQHermite x a q (m + 1) + a * q ^ m * bigQHermite x a q m +
                    (1 - q ^ m) * bigQHermite x a q (m - 1)) * bigQHermiteDensity q a x := by
                  rw [h2m]
            _ = 1 * bigQHermite x a q (m + 1) * bigQHermiteDensity q a x +
                  a * q ^ m * (1 * bigQHermite x a q m * bigQHermiteDensity q a x) +
                  (1 - q ^ m) * (1 * bigQHermite x a q (m - 1) * bigQHermiteDensity q a x) := by
                ring
        have hi1 := bigQHermite_intervalIntegrable hq ha 0 (m + 1)
        have hi2 := (bigQHermite_intervalIntegrable hq ha 0 m).const_mul (a * q ^ m)
        have hi3 := (bigQHermite_intervalIntegrable hq ha 0 (m - 1)).const_mul (1 - q ^ m)
        rw [hrew, intervalIntegral.integral_add (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          ih 0 (by omega) (m + 1) (by omega), ih 0 (by omega) m (by omega),
          ih 0 (by omega) (m - 1) (by omega)]
        ring
      | succ k =>
        have h2 : 1 ≤ m := by omega
        have hrew :
            (fun x : ℝ ↦
                contQHermite q x (k + 2) * bigQHermite x a q m * bigQHermiteDensity q a x) =
              fun x : ℝ ↦
                (contQHermite q x (k + 1) * bigQHermite x a q (m + 1) * bigQHermiteDensity q a x +
                    a * q ^ m *
                      (contQHermite q x (k + 1) * bigQHermite x a q m * bigQHermiteDensity q a x) +
                    (1 - q ^ m) *
                      (contQHermite q x (k + 1) * bigQHermite x a q (m - 1) *
                        bigQHermiteDensity q a x)) -
                  (1 - q ^ (k + 1)) *
                    (contQHermite q x k * bigQHermite x a q m * bigQHermiteDensity q a x) := by
          ext x
          have hc := contQHermite_succ_succ q x k
          have hm := two_mul_bigQHermite_eq x a q h2
          calc
            contQHermite q x (k + 2) * bigQHermite x a q m * bigQHermiteDensity q a x
                = ((2 * x * contQHermite q x (k + 1) - (1 - q ^ (k + 1)) * contQHermite q x k) *
                    bigQHermite x a q m) * bigQHermiteDensity q a x := by rw [hc]
            _ = (contQHermite q x (k + 1) * (2 * x * bigQHermite x a q m) -
                    (1 - q ^ (k + 1)) * (contQHermite q x k * bigQHermite x a q m)) *
                  bigQHermiteDensity q a x := by ring
            _ = (contQHermite q x (k + 1) *
                    (bigQHermite x a q (m + 1) + a * q ^ m * bigQHermite x a q m +
                      (1 - q ^ m) * bigQHermite x a q (m - 1)) -
                    (1 - q ^ (k + 1)) * (contQHermite q x k * bigQHermite x a q m)) *
                  bigQHermiteDensity q a x := by rw [hm]
            _ = _ := by ring
        have hi1 := bigQHermite_intervalIntegrable hq ha (k + 1) (m + 1)
        have hi2 := (bigQHermite_intervalIntegrable hq ha (k + 1) m).const_mul (a * q ^ m)
        have hi3 := (bigQHermite_intervalIntegrable hq ha (k + 1) (m - 1)).const_mul (1 - q ^ m)
        have hi4 := (bigQHermite_intervalIntegrable hq ha k m).const_mul (1 - q ^ (k + 1))
        rw [hrew, intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
          intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          ih (k + 1) (by omega) (m + 1) (by omega), ih (k + 1) (by omega) m (by omega),
          ih (k + 1) (by omega) (m - 1) (by omega), ih k (by omega) m (by omega)]
        ring

private lemma integral_contQHermite_mul_bigQHermite_self {q a : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (m : ℕ) :
    (∫ x in (-1 : ℝ)..1,
        contQHermite q x m * bigQHermite x a q m * bigQHermiteDensity q a x) =
      TauCeti.qPochhammer q q m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simpa using integral_bigQHermite_bigQHermiteDensity hq ha 0
    | succ m =>
      cases m with
      | zero =>
        have hrew :
            (fun x : ℝ ↦ contQHermite q x 1 * bigQHermite x a q 1 * bigQHermiteDensity q a x) =
              fun x : ℝ ↦
                contQHermite q x 0 * bigQHermite x a q 2 * bigQHermiteDensity q a x +
                  a * q ^ 1 *
                    (contQHermite q x 0 * bigQHermite x a q 1 * bigQHermiteDensity q a x) +
                  (1 - q ^ 1) *
                    (contQHermite q x 0 * bigQHermite x a q 0 * bigQHermiteDensity q a x) := by
          ext x
          rw [contQHermite_one, contQHermite_zero]
          have h2m := two_mul_bigQHermite_eq x a q (by omega : 1 ≤ 1)
          simp only [Nat.sub_self] at h2m
          rw [h2m]
          ring
        have hi1 := bigQHermite_intervalIntegrable hq ha 0 2
        have hi2 := (bigQHermite_intervalIntegrable hq ha 0 1).const_mul (a * q ^ 1)
        have hi3 := (bigQHermite_intervalIntegrable hq ha 0 0).const_mul (1 - q ^ 1)
        rw [hrew, intervalIntegral.integral_add (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          contQHermite_mul_bigQHermite_integral_of_lt hq ha 0 2 (by omega),
          contQHermite_mul_bigQHermite_integral_of_lt hq ha 0 1 (by omega), ih 0 (by omega),
          TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]
        ring
      | succ m =>
        have hrew :
            (fun x : ℝ ↦
                contQHermite q x (m + 2) * bigQHermite x a q (m + 2) * bigQHermiteDensity q a x) =
              fun x : ℝ ↦
                (contQHermite q x (m + 1) * bigQHermite x a q (m + 3) * bigQHermiteDensity q a x +
                    a * q ^ (m + 2) *
                      (contQHermite q x (m + 1) * bigQHermite x a q (m + 2) *
                        bigQHermiteDensity q a x) +
                    (1 - q ^ (m + 2)) *
                      (contQHermite q x (m + 1) * bigQHermite x a q (m + 1) *
                        bigQHermiteDensity q a x)) -
                  (1 - q ^ (m + 1)) *
                    (contQHermite q x m * bigQHermite x a q (m + 2) *
                      bigQHermiteDensity q a x) := by
          ext x
          have hc := contQHermite_succ_succ q x m
          have hm := two_mul_bigQHermite_eq x a q (by omega : 1 ≤ m + 2)
          simp only [show m + 2 - 1 = m + 1 by omega] at hm
          calc
            contQHermite q x (m + 2) * bigQHermite x a q (m + 2) * bigQHermiteDensity q a x
                = ((2 * x * contQHermite q x (m + 1) - (1 - q ^ (m + 1)) * contQHermite q x m) *
                    bigQHermite x a q (m + 2)) * bigQHermiteDensity q a x := by rw [hc]
            _ = (contQHermite q x (m + 1) * (2 * x * bigQHermite x a q (m + 2)) -
                    (1 - q ^ (m + 1)) * (contQHermite q x m * bigQHermite x a q (m + 2))) *
                  bigQHermiteDensity q a x := by ring
            _ = (contQHermite q x (m + 1) *
                    (bigQHermite x a q (m + 3) + a * q ^ (m + 2) * bigQHermite x a q (m + 2) +
                      (1 - q ^ (m + 2)) * bigQHermite x a q (m + 1)) -
                    (1 - q ^ (m + 1)) * (contQHermite q x m * bigQHermite x a q (m + 2))) *
                  bigQHermiteDensity q a x := by rw [hm]
            _ = _ := by ring
        have hi1 := bigQHermite_intervalIntegrable hq ha (m + 1) (m + 3)
        have hi2 := (bigQHermite_intervalIntegrable hq ha (m + 1) (m + 2)).const_mul
          (a * q ^ (m + 2))
        have hi3 := (bigQHermite_intervalIntegrable hq ha (m + 1) (m + 1)).const_mul
          (1 - q ^ (m + 2))
        have hi4 := (bigQHermite_intervalIntegrable hq ha m (m + 2)).const_mul (1 - q ^ (m + 1))
        rw [hrew, intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
          intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          contQHermite_mul_bigQHermite_integral_of_lt hq ha (m + 1) (m + 3) (by omega),
          contQHermite_mul_bigQHermite_integral_of_lt hq ha (m + 1) (m + 2) (by omega),
          ih (m + 1) (by omega),
          contQHermite_mul_bigQHermite_integral_of_lt hq ha m (m + 2) (by omega)]
        have hqp : TauCeti.qPochhammer q q (m + 2) =
            TauCeti.qPochhammer q q (m + 1) * (1 - q ^ (m + 2)) := by
          rw [TauCeti.qPochhammer_succ, ← pow_succ' q (m + 1)]
        rw [hqp]
        ring

private lemma integral_bigQHermite_mul_of_le {q a : ℝ} (hq : |q| < 1) (ha : |a| < 1) {n m : ℕ}
    (hnm : n ≤ m) :
    (∫ x in (-1 : ℝ)..1,
        bigQHermite x a q n * bigQHermite x a q m * bigQHermiteDensity q a x) =
      if n = m then TauCeti.qPochhammer q q n else 0 := by
  have heq :
      (fun x : ℝ ↦ bigQHermite x a q n * bigQHermite x a q m * bigQHermiteDensity q a x) =
        fun x : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            (QAnalogue.qBinom q n k * (-a) ^ k * q ^ (k.choose 2)) *
              (contQHermite q x (n - k) * bigQHermite x a q m * bigQHermiteDensity q a x) := by
    ext x
    rw [bigQHermite_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp only [↓reduceIte]
      rw [Finset.sum_range_succ' _ n]
      have h0 :
          (∑ k ∈ Finset.range n,
              QAnalogue.qBinom q n (k + 1) * (-a) ^ (k + 1) * q ^ ((k + 1).choose 2) *
                ∫ x in (-1 : ℝ)..1,
                  contQHermite q x (n - (k + 1)) * bigQHermite x a q n *
                    bigQHermiteDensity q a x) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : k < n := Finset.mem_range.mp hk
        rw [contQHermite_mul_bigQHermite_integral_of_lt hq ha (n - (k + 1)) n (by omega), mul_zero]
      rw [h0, zero_add, Nat.sub_zero, QAnalogue.qBinom_zero_right, pow_zero,
        show Nat.choose 0 2 = 0 by decide, pow_zero, mul_one, mul_one, one_mul,
        integral_contQHermite_mul_bigQHermite_self hq ha n]
    · rw [ite_eq_right (fun h ↦ absurd h hlt.ne)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [contQHermite_mul_bigQHermite_integral_of_lt hq ha (n - k) m (by omega), mul_zero]
  · intro k _
    exact (bigQHermite_intervalIntegrable hq ha (n - k) m).const_mul _

/-- Full $L^2$ orthogonality of big $q$-Hermite polynomials against $f_{bh}(x \mid a, q)$:
$\int_{-1}^1 h_n(x \mid a, q) h_m(x \mid a, q) f_{bh}(x \mid a, q) \, dx = (q; q)_n \, \delta_{nm}$
for $|q| < 1$ and $|a| < 1$. -/
theorem integral_bigQHermite_mul_bigQHermiteDensity {q a : ℝ} (hq : |q| < 1) (ha : |a| < 1)
    (n m : ℕ) :
    (∫ x in (-1 : ℝ)..1, bigQHermite x a q n * bigQHermite x a q m * bigQHermiteDensity q a x) =
      if n = m then TauCeti.qPochhammer q q n else 0 := by
  rcases le_total n m with hnm | hmn
  · exact integral_bigQHermite_mul_of_le hq ha hnm
  · have hswap :
        (fun x : ℝ ↦ bigQHermite x a q n * bigQHermite x a q m * bigQHermiteDensity q a x) =
          fun x : ℝ ↦ bigQHermite x a q m * bigQHermite x a q n * bigQHermiteDensity q a x := by
      ext x; ring
    rw [hswap, integral_bigQHermite_mul_of_le hq ha hmn]
    by_cases hnm' : n = m
    · subst hnm'; simp
    · simp [hnm', Ne.symm hnm']

end BigQHermite

end Papers.arxiv_1112_4830
