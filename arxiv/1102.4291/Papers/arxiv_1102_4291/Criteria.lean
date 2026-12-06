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

public import Mathlib.Data.Nat.PrimeFin
public import PaperLib.AlgebraicGeometry.AbelianVariety.MazurTorsion
public import Papers.arxiv_1102_4291.Defs
public import TauCeti.Data.Rat.SquarefreePart

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Papers.arxiv_1102_4291.TwoDescentBound

/-!
# Fujiwara's Criterion, Rational Torsion Exclusions, and Kan's Parametrization

This module formalizes the classical $\theta = \pi/2$ congruent-number specialization, the odd
prime factor counting function $w(n)$, Fujiwara's criterion (Theorem 2.1) characterizing
$\theta$-congruent numbers via non-$2$-torsion rational points and positive Mordell–Weil rank on
$E_{n,\theta}$, elementary exclusions of rational $3$-torsion and $4$-torsion outside
$\{1, 2, 3, 6\}$ together with sharpness witnesses at each exceptional value $n \in \{1, 2, 3, 6\}$,
and Kan's quartic parametrization (Lemma 2.2, Eq. (2.1)) of squarefree $\theta$-congruent numbers.

Part (i), the exclusions of rational $3$- and $4$-torsion, the sharpness witnesses on
$\{1, 2, 3, 6\}$, the Mazur-conditional torsion reduction
`torsion_eq_two_torsion_of_ne_of_isMazurTorsionGroup`, and Kan's parametrization are proved under
standard Lean axioms. The unconditional Theorem 2.1(ii) statements `torsion_eq_two_torsion_of_ne`,
`isThetaCongruent_iff_mordellWeilRank_pos`, and `fujiwara_criterion` additionally invoke the
`PaperLib` megatheorem `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` (Mazur's rational
torsion theorem over $\mathbb{Q}$) to rule out prime torsion orders $5$ and $7$.

## Main declarations

* `Papers.arxiv_1102_4291.isThetaCongruent_piDivTwo_iff`: specialization of `IsThetaCongruent` at
  $(r, s) = (1, 0)$ ($\theta = \pi/2$) to classical congruent numbers.
* `Papers.arxiv_1102_4291.oddPrimeFactorsCount`, `oddPrimeFactorsCount_def`, and
  `oddPrimeFactorsCount_eq_card_filter_odd`: the odd prime factor count $w(n)$.
* `Papers.arxiv_1102_4291.isThetaCongruent_iff_exists_two_nsmul_ne_zero`: Theorem 2.1(i),
  equating `IsThetaCongruent r s n` with $\exists P \in E_{n,\theta}(\mathbb{Q}),\, 2P \neq 0$.
* `Papers.arxiv_1102_4291.not_exists_addOrderOf_eq_four_of_ne` and
  `not_exists_addOrderOf_eq_three_of_ne`: exclusion of rational points of order $4$
  ($n \notin \{1, 2\}$) and order $3$ ($n \notin \{1, 2, 3, 6\}$) under standard Lean axioms.
* `Papers.arxiv_1102_4291.exists_addOrderOf_eq_four_one`, `exists_addOrderOf_eq_four_two`,
  `exists_addOrderOf_eq_three_three`, `exists_addOrderOf_eq_three_six`, and
  `exists_non_two_torsion_of_mem_exceptions`: sharpness on $\{1, 2, 3, 6\}$.
* `Papers.arxiv_1102_4291.torsion_eq_two_torsion_of_ne_of_isMazurTorsionGroup`,
  `torsion_eq_two_torsion_of_ne`, `isThetaCongruent_iff_mordellWeilRank_pos`, and
  `fujiwara_criterion`: Theorem 2.1(ii) and combined statement.
* `Papers.arxiv_1102_4291.kanPoly`, `sqfreePartNat`, `isThetaCongruent_sqfreeCore_kanPoly`,
  `isThetaCongruent_iff_exists_sqfreeCore`, and `isThetaCongruent_iff_exists_coprime_sq_mul`:
  Kan's quartic parametrization (Lemma 2.2, Eq. (2.1)).

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`):
  - Section 1: $\theta = \pi/2$ classical congruent-number specialization.
  - Section 2, Theorem 2.1: `isThetaCongruent_iff_exists_two_nsmul_ne_zero`,
    `torsion_eq_two_torsion_of_ne`, `isThetaCongruent_iff_mordellWeilRank_pos`,
    `fujiwara_criterion`, and sharpness on $\{1, 2, 3, 6\}$.
  - Section 2, Lemma 2.2 and Eq. (2.1): `kanPoly`, `sqfreePartNat`,
    `isThetaCongruent_sqfreeCore_kanPoly`, `isThetaCongruent_iff_exists_sqfreeCore`, and
    `isThetaCongruent_iff_exists_coprime_sq_mul`.
  - Section 4.1: `oddPrimeFactorsCount` ($w(n)$).
-/

public section

open WeierstrassCurve

namespace Papers.arxiv_1102_4291

/-! ### Classical $\pi/2$ specialization and odd prime factor count -/

section ClassicalAndPrimeCount

/-- At $(r, s) = (1, 0)$ ($\theta = \pi / 2$), `IsThetaCongruent 1 0 n` recovers the classical
congruent-number property: $n > 0$ is the area $\frac{1}{2} a b$ of a right triangle with positive
rational sides $a, b, c$ satisfying $c^2 = a^2 + b^2$. -/
theorem isThetaCongruent_piDivTwo_iff (n : ℕ) :
    IsThetaCongruent 1 0 n ↔
      0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        c ^ 2 = a ^ 2 + b ^ 2 ∧ (1 / 2 : ℚ) * a * b = n := by
  rw [isThetaCongruent_iff]
  refine and_congr_right' (exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun c ↦
    and_congr_right' (and_congr_right' (and_congr_right' ?_)))
  simp only [Int.cast_zero, Nat.cast_one, zero_div, mul_zero, zero_mul, sub_zero]
  refine and_congr_right' ⟨fun h ↦ by linear_combination (1 / 2 : ℚ) * h,
    fun h ↦ by linear_combination 2 * h⟩

/-- Number of odd prime factors $w(n)$ of a natural number $n$, defined as the cardinality of
`n.primeFactors.erase 2`. -/
@[expose]
def oddPrimeFactorsCount (n : ℕ) : ℕ :=
  (n.primeFactors.erase 2).card

/-- Unfolded formula for `Papers.arxiv_1102_4291.oddPrimeFactorsCount`. -/
theorem oddPrimeFactorsCount_def (n : ℕ) :
    oddPrimeFactorsCount n = (n.primeFactors.erase 2).card :=
  rfl

/-- Characterization of `oddPrimeFactorsCount` as the number of odd prime divisors of $n$. -/
@[simp, grind =]
theorem oddPrimeFactorsCount_eq_card_filter_odd (n : ℕ) :
    oddPrimeFactorsCount n = (n.primeFactors.filter Odd).card := by
  rw [oddPrimeFactorsCount_def]
  congr 1; ext p
  simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors]
  refine ⟨fun ⟨hne, hp, hdvd, hn⟩ ↦ ⟨⟨hp, hdvd, hn⟩, hp.odd_of_ne_two hne⟩,
    fun ⟨⟨hp, hdvd, hn⟩, hodd⟩ ↦ ⟨?_, hp, hdvd, hn⟩⟩
  rintro rfl
  exact absurd hodd (by decide)

end ClassicalAndPrimeCount

/-! ### Fujiwara's criterion part (i): non-$2$-torsion rational points -/

section FujiwaraPartOne

/-- A positive integer $n$ is $\theta$-congruent for rational cosine parameters $(r, s)$ if and
only if the elliptic curve $E_{n,\theta}(\mathbb{Q})$ has a rational point $P$ with $2 P \neq 0$. -/
theorem isThetaCongruent_iff_exists_two_nsmul_ne_zero {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    IsThetaCongruent r s n ↔ ∃ P : (curve r s n).toAffine.Point, (2 : ℕ) • P ≠ 0 := by
  have hr_ne : (r : ℚ) ≠ 0 := hrs.r_rat_ne_zero
  have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  set A : ℚ := ((r : ℚ) - s) * n
  set B : ℚ := ((r : ℚ) + s) * n
  have hA : 0 < A := mul_pos (by exact_mod_cast hrs.r_sub_s_pos) hnq
  have hB : 0 < B := mul_pos (by exact_mod_cast hrs.r_add_s_pos) hnq
  constructor
  · intro hcong
    obtain ⟨_, a, b, c, ha, hb, hc, hcos, hab⟩ := (isThetaCongruent_iff r s n).mp hcong
    have hcos' : c ^ 2 = a ^ 2 + b ^ 2 - 4 * (s : ℚ) * n := by
      have hterm : 2 * ((s : ℚ) / r) * a * b = 4 * (s : ℚ) * n := by
        calc 2 * ((s : ℚ) / r) * a * b = 2 * ((s : ℚ) / r) * (a * b) := by ring
          _ = 2 * ((s : ℚ) / r) * (2 * r * n) := by rw [hab]
          _ = 4 * (s : ℚ) * n := by field_simp [hr_ne]; ring
      rw [hcos, hterm]
    set u : ℚ := (a - b) / 2
    set v : ℚ := c / 2
    set w : ℚ := (a + b) / 2
    have hv : 0 < v := by positivity
    have hw : 0 < w := by positivity
    have hv2u2 : v ^ 2 - u ^ 2 = A := by
      dsimp [u, v, A]; linear_combination (1 / 4 : ℚ) * hcos' + (1 / 2 : ℚ) * hab
    have hw2v2 : w ^ 2 - v ^ 2 = B := by
      dsimp [v, w, B]; linear_combination -(1 / 4 : ℚ) * hcos' + (1 / 2 : ℚ) * hab
    have hvu : 0 < v + u := by
      have hprod : 0 < (v + u) * (v - u) := by linear_combination -hv2u2 + hA
      nlinarith
    have hwu : w + u = a := by dsimp [u, w]; ring
    set x : ℚ := (v + w) * (v + u)
    set y : ℚ := (v + w) * (v + u) * (w + u)
    have hy_pos : 0 < y := by
      rw [show y = (v + w) * (v + u) * a from by dsimp [y]; rw [hwu]]; positivity
    have heq_fac : y ^ 2 = x * (x - A) * (x + B) := by
      dsimp [x, y]; rw [← hv2u2, ← hw2v2]; ring
    have hns : (curve r s n).toAffine.Nonsingular x y := by
      have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
      exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
        ((equation_curve_factored_iff r s n x y).mpr heq_fac)
    refine ⟨.some x y hns, ?_⟩
    have hy_neg : y ≠ (curve r s n).toAffine.negY x y := by
      simp only [WeierstrassCurve.Affine.negY, curve_a₁, curve_a₃]; linarith
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  · rintro ⟨P, hP⟩
    cases P with
    | zero => exact absurd (by simp : (2 : ℕ) • (0 : (curve r s n).toAffine.Point) = 0) hP
    | some x₀ y₀ hns =>
      have hy₀ : y₀ ≠ 0 := by
        rintro rfl; refine hP ?_; rw [two_nsmul]
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq
          (by simp [WeierstrassCurve.Affine.negY])
      have heq : y₀ ^ 2 = x₀ * (x₀ - A) * (x₀ + B) :=
        (equation_curve_factored_iff r s n x₀ y₀).mp hns.1
      set Y : ℚ := |y₀|
      have hY_pos : 0 < Y := abs_pos.mpr hy₀
      have h2Y_ne : 2 * Y ≠ 0 := by positivity
      have hY_sq : Y ^ 2 = x₀ * (x₀ - A) * (x₀ + B) := by dsimp [Y]; rw [sq_abs, heq]
      set v : ℚ := (x₀ ^ 2 + A * B) / (2 * Y)
      set u : ℚ := (x₀ ^ 2 - 2 * A * x₀ - A * B) / (2 * Y)
      set w : ℚ := |x₀ ^ 2 + 2 * B * x₀ - A * B| / (2 * Y)
      have hv_pos : 0 < v := div_pos (by positivity) (by positivity)
      have hw_nonneg : 0 ≤ w := div_nonneg (abs_nonneg _) (by positivity)
      have hv2u2 : v ^ 2 - u ^ 2 = A := by
        dsimp [v, u]; rw [div_pow, div_pow, ← sub_div, div_eq_iff (pow_ne_zero 2 h2Y_ne)]
        linear_combination -4 * A * hY_sq
      have hw2v2 : w ^ 2 - v ^ 2 = B := by
        dsimp [w, v]; rw [div_pow, sq_abs, div_pow, ← sub_div, div_eq_iff (pow_ne_zero 2 h2Y_ne)]
        linear_combination -4 * B * hY_sq
      have hw_pos : 0 < w := by nlinarith
      have hwu_prod : (w + u) * (w - u) = A + B := by linear_combination hv2u2 + hw2v2
      refine (isThetaCongruent_iff r s n).mpr ⟨hn, w + u, w - u, 2 * v, by nlinarith,
        by nlinarith, by positivity, ?_, by rw [hwu_prod]; dsimp [A, B]; ring⟩
      have hab_eq : (w + u) * (w - u) = 2 * (r : ℚ) * n := by rw [hwu_prod]; dsimp [A, B]; ring
      have hterm : 2 * ((s : ℚ) / r) * (w + u) * (w - u) = 2 * (B - A) := by
        calc 2 * ((s : ℚ) / r) * (w + u) * (w - u)
            = 2 * ((s : ℚ) / r) * ((w + u) * (w - u)) := by ring
          _ = 2 * ((s : ℚ) / r) * (2 * r * n) := by rw [hab_eq]
          _ = 4 * (s : ℚ) * n := by field_simp [hr_ne]; ring
          _ = 2 * (B - A) := by dsimp [A, B]; ring
      rw [hterm]; linear_combination -2 * hw2v2 + 2 * hv2u2

end FujiwaraPartOne

/-! ### Exclusion of rational $4$-torsion and $3$-torsion, plus sharpness on $\{1, 2, 3, 6\}$ -/

private lemma rat_eq_natAbs_div_den {q : ℚ} (hq : 0 < q.num) :
    q = (q.num.natAbs : ℚ) / q.den := by
  have hnum : (q.num : ℚ) = (q.num.natAbs : ℕ) :=
    (congrArg ((↑) : ℤ → ℚ) (Int.natAbs_of_nonneg hq.le).symm).trans (Int.cast_natCast _)
  conv_lhs => rw [← Rat.num_div_den q]
  rw [hnum]

section TorsionExclusionsAndSharpness

private lemma exists_odd_prime_dvd_of_squarefree {n : ℕ}
    (hn : 0 < n) (hsq : Squarefree n) (hne1 : n ≠ 1) (hne2 : n ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm1 : m ≠ 1 := fun h ↦ hne2 (by omega)
    have hm2 : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ Nat.prime_two.not_isUnit (hsq 2 ⟨k, by rw [hk]; ring⟩)
    exact ⟨m.minFac, Nat.minFac_prime hm1, fun h ↦ hm2 (h ▸ Nat.minFac_dvd m),
      dvd_mul_of_dvd_right (Nat.minFac_dvd m) 2⟩
  · exact ⟨n.minFac, Nat.minFac_prime hne1, fun h ↦ h2 (h ▸ Nat.minFac_dvd n), Nat.minFac_dvd n⟩

private lemma exists_prime_ge_five_dvd_of_squarefree {n : ℕ}
    (hn : 0 < n) (hsq : Squarefree n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne3 : n ≠ 3) (hne6 : n ≠ 6) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
  have step1 :
      ∃ m₁ : ℕ, 0 < m₁ ∧ Squarefree m₁ ∧ m₁ ∣ n ∧ ¬ 2 ∣ m₁ ∧ (n = m₁ ∨ n = 2 * m₁) := by
    by_cases h2 : 2 ∣ n
    · obtain ⟨m₁, rfl⟩ := h2
      have hm₁_2 : ¬ 2 ∣ m₁ := fun ⟨k, hk⟩ ↦
        Nat.prime_two.not_isUnit (hsq 2 ⟨k, by rw [hk]; ring⟩)
      exact ⟨m₁, by omega, hsq.squarefree_of_dvd (dvd_mul_left m₁ 2), dvd_mul_left m₁ 2,
        hm₁_2, Or.inr rfl⟩
    · exact ⟨n, hn, hsq, dvd_refl n, h2, Or.inl rfl⟩
  obtain ⟨m₁, hm₁_pos, hm₁_sq, hm₁_dvd, hm₁_2, hm₁_eq⟩ := step1
  have step2 :
      ∃ m₂ : ℕ, 0 < m₂ ∧ m₂ ∣ m₁ ∧ ¬ 2 ∣ m₂ ∧ ¬ 3 ∣ m₂ ∧ (m₁ = m₂ ∨ m₁ = 3 * m₂) := by
    by_cases h3 : 3 ∣ m₁
    · obtain ⟨m₂, rfl⟩ := h3
      have hm₂_3 : ¬ 3 ∣ m₂ := fun ⟨k, hk⟩ ↦
        Nat.prime_three.not_isUnit (hm₁_sq 3 ⟨k, by rw [hk]; ring⟩)
      exact ⟨m₂, by omega, dvd_mul_left m₂ 3, fun h ↦ hm₁_2 (dvd_mul_of_dvd_right h 3),
        hm₂_3, Or.inr rfl⟩
    · exact ⟨m₁, hm₁_pos, dvd_refl m₁, hm₁_2, h3, Or.inl rfl⟩
  obtain ⟨m₂, _, hm₂_dvd, hm₂_2, hm₂_3, hm₂_eq⟩ := step2
  have hm₂_ne1 : m₂ ≠ 1 := by
    rintro rfl
    rcases hm₂_eq with rfl | rfl <;> rcases hm₁_eq with rfl | rfl
    exacts [hne1 rfl, hne2 rfl, hne3 rfl, hne6 rfl]
  set p := m₂.minFac
  have hp : p.Prime := Nat.minFac_prime hm₂_ne1
  have hpm₂ : p ∣ m₂ := Nat.minFac_dvd m₂
  have hp2 : p ≠ 2 := fun h ↦ hm₂_2 (h ▸ hpm₂)
  have hp3 : p ≠ 3 := fun h ↦ hm₂_3 (h ▸ hpm₂)
  have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
  have hp_ge2 : 2 ≤ p := hp.two_le
  exact ⟨p, hp, by omega, dvd_trans hpm₂ (dvd_trans hm₂_dvd hm₁_dvd)⟩

private lemma padicValNat_mul_of_ne_zero {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_mul ha hb
private lemma padicValNat_pow_eq {p : ℕ} [Fact p.Prime] (a k : ℕ) :
    padicValNat p (a ^ k) = k * padicValNat p a := by
  simp only [Nat.padicValNat_def, Nat.multiplicity_pow]
private lemma padicValNat_eq_zero_of_not_dvd' {p a : ℕ} (h : ¬ p ∣ a) : padicValNat p a = 0 := by
  simp only [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h
private lemma pow_padicValNat_dvd' (p a : ℕ) : p ^ padicValNat p a ∣ a := by
  rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p a
private lemma le_padicValNat_of_pow_dvd {p d a : ℕ} [Fact p.Prime] (ha : a ≠ 0) (h : p ^ d ∣ a) :
    d ≤ padicValNat p a := by rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le ha).mp h

private lemma padicValNat_eq_one_of_squarefree_dvd {p n : ℕ} [hp : Fact p.Prime]
    (hsq : Squarefree n) (hdvd : p ∣ n) : padicValNat p n = 1 := by
  obtain ⟨m, rfl⟩ := hdvd
  refine padicValNat_eq_of_eq_pow_mul (e := 1) (m := m) (by rw [pow_one]) fun hmod ↦ ?_
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  exact hp.out.not_isUnit (hsq p ⟨k, by rw [hk]; ring⟩)

/-- For rational cosine parameters $(r, s)$ and any squarefree positive integer $n \notin \{1, 2\}$,
the elliptic curve $E_{n,\theta}(\mathbb{Q})$ has no rational point of additive order $4$. -/
theorem not_exists_addOrderOf_eq_four_of_ne {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (hsq : Squarefree n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) :
    ¬ ∃ P : (curve r s n).toAffine.Point, addOrderOf P = 4 := by
  rintro ⟨P, hP4⟩
  set Q : (curve r s n).toAffine.Point := (2 : ℕ) • P with hQ_def
  have h2Q : (2 : ℕ) • Q = 0 := by
    rw [hQ_def, ← mul_nsmul, show (2 * 2 : ℕ) = 4 from rfl, ← hP4, addOrderOf_nsmul_eq_zero]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hdvd : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP4] at hdvd; omega
  let μ' := @WeierstrassCurve.Affine.μ ℚ _ (curve r s n).toAffine _
    instDecidableEqRat (isElliptic_curve hrs hn)
  have hchar_zero : ∀ φ : (curve r s n).toAffine.M →* Multiplicative (ZMod 2),
      Multiplicative.toAdd (φ (μ' (Multiplicative.ofAdd Q))) = 0 := fun φ ↦ by
    rw [hQ_def, two_nsmul, ofAdd_add, map_mul, map_mul, toAdd_mul]
    have h2z : (2 : ZMod 2) = 0 := rfl
    linear_combination Multiplicative.toAdd (φ (μ' (Multiplicative.ofAdd P))) * h2z
  rcases (two_nsmul_eq_zero_iff hrs hn Q).mp h2Q with h0 | hOrig | hPos | hNeg
  · exact hQ_ne h0
  · have h1 := hchar_zero (zeroSignChar r s n)
    rw [hOrig, toAdd_zeroSignChar_mu_torsionOrigin hrs hn] at h1; exact absurd h1 (by decide)
  · obtain ⟨p, hp, hp2, hpn⟩ := exists_odd_prime_dvd_of_squarefree hn hsq hne1 hne2
    have : Fact p.Prime := ⟨hp⟩
    set k : ℕ := ((r : ℤ) - s).natAbs
    have hk_ne : k ≠ 0 := Int.natAbs_ne_zero.mpr hrs.r_sub_s_pos.ne'
    have hz1 := hchar_zero (zeroPrimeChar r s n p)
    rw [hPos, toAdd_zeroPrimeChar_mu_torsionPos p hrs hn] at hz1
    change ((padicValNat p (k * n) : ℕ) : ZMod 2) = 0 at hz1
    rw [padicValNat_mul_of_ne_zero hk_ne hn.ne',
      padicValNat_eq_one_of_squarefree_dvd hsq hpn] at hz1
    have hpk : p ∣ k := by
      by_contra hndvd; rw [padicValNat_eq_zero_of_not_dvd' hndvd] at hz1
      exact absurd hz1 (by decide)
    have hp_not_r : ¬ p ∣ r := fun hpr ↦ by
      have hprZ : (p : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr hpr
      have hpsZ : (p : ℤ) ∣ s := by simpa using dvd_sub hprZ (Int.natCast_dvd.mpr hpk)
      have hgcd : p ∣ Int.gcd r s := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hprZ hpsZ)
      rw [((isRationalCosine_iff r s).mp hrs).2.2] at hgcd; exact hp.not_dvd_one hgcd
    have hp_not_2 : ¬ p ∣ 2 := fun h ↦
      hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
    have hv2r : padicValNat p (2 * r) = 0 :=
      padicValNat_eq_zero_of_not_dvd' fun h ↦ (hp.dvd_mul.mp h).elim hp_not_2 hp_not_r
    have hz2 := hchar_zero (posPrimeChar r s n p)
    rw [hPos, toAdd_posPrimeChar_mu_torsionPos p hrs hn] at hz2
    change ((padicValNat p (2 * r * k) : ℕ) : ZMod 2) = 0 at hz2
    rw [padicValNat_mul_of_ne_zero (mul_ne_zero two_ne_zero hrs.r_pos.ne') hk_ne,
      hv2r, zero_add] at hz2
    push_cast at hz1; rw [hz2, zero_add] at hz1; exact absurd hz1 (by decide)
  · have h1 := hchar_zero (zeroSignChar r s n)
    rw [hNeg, ← torsionOrigin_add_torsionPos hrs hn, ofAdd_add, map_mul, map_mul, toAdd_mul,
      toAdd_zeroSignChar_mu_torsionOrigin hrs hn, toAdd_zeroSignChar_mu_torsionPos hrs hn] at h1
    exact absurd h1 (by decide)

private lemma exists_coprime_quartic_of_addOrderOf_eq_three {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n)
    {P : (curve r s n).toAffine.Point} (hP3 : addOrderOf P = 3) :
    ∃ (a b : ℕ) (q₀ : ℚ), 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ q₀ ≠ 0 ∧
      n * a * q₀.den ^ 2 = b * q₀.num.natAbs ^ 2 ∧
      3 * (a : ℤ) ^ 4 + 8 * s * (a : ℤ) ^ 3 * b -
        6 * ((r : ℤ) ^ 2 - s ^ 2) * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 -
        ((r : ℤ) ^ 2 - s ^ 2) ^ 2 * (b : ℤ) ^ 4 = 0 := by
  cases P with
  | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, addOrderOf_zero] at hP3; omega
  | some x₀ y₀ hns =>
    have h30 : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x₀ y₀ hns = 0 := by
      rw [← hP3]; exact addOrderOf_nsmul_eq_zero (x := WeierstrassCurve.Affine.Point.some x₀ y₀ hns)
    have h2neg : WeierstrassCurve.Affine.Point.some x₀ y₀ hns +
        WeierstrassCurve.Affine.Point.some x₀ y₀ hns =
        -WeierstrassCurve.Affine.Point.some x₀ y₀ hns :=
      eq_neg_of_add_eq_zero_left (by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at h30; exact h30)
    have hy₀ : y₀ ≠ 0 := by
      rintro rfl
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        (by simp [WeierstrassCurve.Affine.negY])] at h2neg
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ (neg_eq_zero.mp h2neg.symm)
    have hy_neg : y₀ ≠ (curve r s n).toAffine.negY x₀ y₀ := by
      simp only [WeierstrassCurve.Affine.negY, curve_a₁, curve_a₃]; exact fun h ↦ hy₀ (by linarith)
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg,
      WeierstrassCurve.Affine.Point.neg_some] at h2neg
    have hx_eq : (curve r s n).toAffine.addX x₀ x₀
        ((curve r s n).toAffine.slope x₀ x₀ y₀ y₀) = x₀ :=
      ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp h2neg).1
    have hsl : (curve r s n).toAffine.slope x₀ x₀ y₀ y₀ =
        (3 * x₀ ^ 2 + 2 * (curve r s n).a₂ * x₀ + (curve r s n).a₄) / (2 * y₀) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
      simp only [WeierstrassCurve.Affine.negY, curve_a₁, curve_a₃]; congr 1 <;> ring
    rw [WeierstrassCurve.Affine.addX, curve_a₁, zero_mul, add_zero, hsl] at hx_eq
    have h2y_ne : 2 * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy₀
    have hdiv_sq : (3 * x₀ ^ 2 + 2 * (curve r s n).a₂ * x₀ + (curve r s n).a₄) ^ 2 =
        (3 * x₀ + (curve r s n).a₂) * (2 * y₀) ^ 2 := by
      have h1 : ((3 * x₀ ^ 2 + 2 * (curve r s n).a₂ * x₀ + (curve r s n).a₄) / (2 * y₀)) ^ 2 =
          3 * x₀ + (curve r s n).a₂ := by linear_combination hx_eq
      rwa [div_pow, div_eq_iff (pow_ne_zero 2 h2y_ne)] at h1
    have heq : y₀ ^ 2 = x₀ ^ 3 + (curve r s n).a₂ * x₀ ^ 2 + (curve r s n).a₄ * x₀ := by
      have h := (equation_curve_iff r s n x₀ y₀).mp hns.1
      simp only [curve_a₂, curve_a₄]; linear_combination h
    have hpsi3 : 3 * x₀ ^ 4 + 4 * (curve r s n).a₂ * x₀ ^ 3 +
        6 * (curve r s n).a₄ * x₀ ^ 2 - (curve r s n).a₄ ^ 2 = 0 := by
      linear_combination -hdiv_sq - 4 * (3 * x₀ + (curve r s n).a₂) * heq
    set D_Z : ℤ := (r : ℤ) ^ 2 - s ^ 2
    set D : ℚ := (D_Z : ℚ)
    have hD_pos : 0 < D := by dsimp [D, D_Z]; push_cast; exact hrs.r_sq_sub_s_sq_rat_pos
    have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    set u : ℚ := x₀ / n
    have hx₀_eq : x₀ = n * u := by dsimp [u]; field_simp [hnq.ne']
    have ha₂_eq : (curve r s n).a₂ = 2 * s * n := curve_a₂ r s n
    have ha₄_eq : (curve r s n).a₄ = -D * (n : ℚ) ^ 2 := by
      rw [curve_a₄]; dsimp [D, D_Z]; push_cast; ring
    have hu_quartic : 3 * u ^ 4 + 8 * s * u ^ 3 - 6 * D * u ^ 2 - D ^ 2 = 0 := by
      apply mul_left_cancel₀ (by positivity : (n : ℚ) ^ 4 ≠ 0)
      rw [mul_zero]; rw [hx₀_eq, ha₂_eq, ha₄_eq] at hpsi3; linear_combination hpsi3
    have hy₀_u : y₀ ^ 2 = (n : ℚ) ^ 3 * u * (u ^ 2 + 2 * s * u - D) := by
      rw [hx₀_eq, ha₂_eq, ha₄_eq] at heq; linear_combination heq
    have hsq_id : 4 * (n : ℚ) * u * y₀ ^ 2 = ((n : ℚ) ^ 2 * (D + u ^ 2)) ^ 2 := by
      calc 4 * (n : ℚ) * u * y₀ ^ 2
          = (n : ℚ) ^ 4 * (4 * u ^ 2 * (u ^ 2 + 2 * s * u - D)) := by rw [hy₀_u]; ring
        _ = (n : ℚ) ^ 4 * ((3 * u ^ 4 + 8 * s * u ^ 3 - 6 * D * u ^ 2 - D ^ 2) +
              (D + u ^ 2) ^ 2) := by ring
        _ = ((n : ℚ) ^ 2 * (D + u ^ 2)) ^ 2 := by rw [hu_quartic]; ring
    set q₀ : ℚ := (n : ℚ) ^ 2 * (D + u ^ 2) / (2 * y₀)
    have hq₀_ne : q₀ ≠ 0 := div_ne_zero (by positivity) h2y_ne
    have hnu_sq : (n : ℚ) * u = q₀ ^ 2 := by
      dsimp [q₀]; rw [div_pow, eq_div_iff (pow_ne_zero 2 h2y_ne)]; linear_combination hsq_id
    have hu_pos : 0 < u := pos_of_mul_pos_right (by rw [hnu_sq]; positivity) hnq.le
    have hu_num_pos : 0 < u.num := Rat.num_pos.mpr hu_pos
    set a : ℕ := u.num.natAbs
    set b : ℕ := u.den
    have ha_pos : 0 < a := Int.natAbs_pos.mpr hu_num_pos.ne'
    have hb_pos : 0 < b := u.den_pos
    have hu_ab : u = (a : ℚ) / b := rat_eq_natAbs_div_den hu_num_pos
    refine ⟨a, b, q₀, ha_pos, hb_pos, u.reduced, hq₀_ne, ?_, ?_⟩
    · have hcrossQ : ((n : ℚ) * a / b) = (q₀.num : ℚ) ^ 2 / (q₀.den : ℚ) ^ 2 := by
        rw [show (n : ℚ) * a / b = n * ((a : ℚ) / b) from by ring, ← hu_ab, hnu_sq]
        conv_lhs => rw [← Rat.num_div_den q₀]
        rw [div_pow]
      rw [div_eq_div_iff (by positivity : (b : ℚ) ≠ 0)
        (by positivity : (q₀.den : ℚ) ^ 2 ≠ 0)] at hcrossQ
      have hcrossQ' : ((n : ℚ) * a) * (q₀.den : ℚ) ^ 2 = (b : ℚ) * (q₀.num : ℚ) ^ 2 := by
        linear_combination hcrossQ
      have hcrossZ : (n : ℤ) * a * (q₀.den : ℤ) ^ 2 = (b : ℤ) * q₀.num ^ 2 := by
        exact_mod_cast hcrossQ'
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
        congrArg Int.natAbs hcrossZ
    · have hb4 : (b : ℚ) ^ 4 ≠ 0 := by positivity
      have hQ : (3 * (a : ℤ) ^ 4 + 8 * s * (a : ℤ) ^ 3 * b -
          6 * D_Z * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - D_Z ^ 2 * (b : ℤ) ^ 4 : ℚ) = 0 := by
        rw [hu_ab] at hu_quartic
        have hmul := congrArg (· * (b : ℚ) ^ 4) hu_quartic
        dsimp [D] at hmul; field_simp [hb4] at hmul; linear_combination hmul
      exact_mod_cast hQ

/-- For rational cosine parameters $(r, s)$ and any squarefree positive integer
$n \notin \{1, 2, 3, 6\}$, the elliptic curve $E_{n,\theta}(\mathbb{Q})$ has no rational point of
additive order $3$. -/
theorem not_exists_addOrderOf_eq_three_of_ne {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (hsq : Squarefree n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne3 : n ≠ 3) (hne6 : n ≠ 6) :
    ¬ ∃ P : (curve r s n).toAffine.Point, addOrderOf P = 3 := by
  rintro ⟨P, hP3⟩
  obtain ⟨a, b, q₀, ha_pos, hb_pos, hab_cop, hq₀_ne, hcross_nat, hpolyZ⟩ :=
    exists_coprime_quartic_of_addOrderOf_eq_three hrs hn hP3
  set D_Z : ℤ := (r : ℤ) ^ 2 - s ^ 2
  have hpolyD : 3 * (a : ℤ) ^ 4 + 8 * s * (a : ℤ) ^ 3 * b -
      6 * D_Z * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - D_Z ^ 2 * (b : ℤ) ^ 4 = 0 := hpolyZ
  have hDZ_pos : 0 < D_Z := hrs.r_sq_sub_s_sq_pos
  obtain ⟨p, hp, hp5, hpn⟩ := exists_prime_ge_five_dvd_of_squarefree hn hsq hne1 hne2 hne3 hne6
  have : Fact p.Prime := ⟨hp⟩
  have hp_not_b : ¬ p ∣ b := fun hpb ↦ by
    obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr hpb
    have hpoly_b := hpolyD; rw [hk] at hpoly_b
    have h3a4Z : (p : ℤ) ∣ 3 * (a : ℤ) ^ 4 :=
      ⟨-8 * s * (a : ℤ) ^ 3 * k + 6 * D_Z * (a : ℤ) ^ 2 * (p * k) * k +
        D_Z ^ 2 * (p * k) ^ 3 * k, by linear_combination hpoly_b⟩
    have h3a4 : p ∣ 3 * a ^ 4 := Int.natCast_dvd_natCast.mp (by simpa using h3a4Z)
    have hp_not_3 : ¬ p ∣ 3 := fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hpa : p ∣ a := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h3a4).resolve_left hp_not_3)
    exact hp.not_dvd_one (hab_cop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  have hvb : padicValNat p b = 0 := padicValNat_eq_zero_of_not_dvd' hp_not_b
  have hq₀_num_ne : q₀.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq₀_ne)
  have hval_eq : padicValNat p n + padicValNat p a + 2 * padicValNat p q₀.den =
      padicValNat p b + 2 * padicValNat p q₀.num.natAbs := by
    have hEq := congrArg (padicValNat p) hcross_nat
    rw [padicValNat_mul_of_ne_zero (mul_ne_zero hn.ne' ha_pos.ne') (pow_ne_zero 2 q₀.den_nz),
      padicValNat_mul_of_ne_zero hn.ne' ha_pos.ne', padicValNat_pow_eq q₀.den 2,
      padicValNat_mul_of_ne_zero hb_pos.ne' (pow_ne_zero 2 hq₀_num_ne),
      padicValNat_pow_eq q₀.num.natAbs 2] at hEq; omega
  have hvn : padicValNat p n = 1 := padicValNat_eq_one_of_squarefree_dvd hsq hpn
  set e : ℕ := padicValNat p a
  have he_odd : e % 2 = 1 := by omega
  have he_pos : 1 ≤ e := by omega
  have hpa : p ∣ a := by
    by_contra hndvd; have : e = 0 := padicValNat_eq_zero_of_not_dvd' hndvd; omega
  set D_N : ℕ := D_Z.natAbs
  have hDN_eq : (D_N : ℤ) = D_Z := Int.natAbs_of_nonneg hDZ_pos.le
  have hDN_pos : 0 < D_N := Int.natAbs_pos.mpr hDZ_pos.ne'
  have hp_DN : p ∣ D_N := by
    obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr hpa
    have hpoly_a := hpolyD; rw [hk] at hpoly_a
    have hdvdZ : (p : ℤ) ∣ (D_N : ℤ) ^ 2 * (b : ℤ) ^ 4 := by
      rw [hDN_eq]
      exact ⟨3 * (p * k) ^ 3 * k + 8 * s * (p * k) ^ 2 * b * k -
        6 * D_Z * (p * k) * k * (b : ℤ) ^ 2, by linear_combination -hpoly_a⟩
    have hdvdN : p ∣ D_N ^ 2 * b ^ 4 := Int.natCast_dvd_natCast.mp (by simpa using hdvdZ)
    exact (hp.dvd_mul.mp hdvdN).elim hp.dvd_of_dvd_pow fun h ↦
      absurd (hp.dvd_of_dvd_pow h) hp_not_b
  set d : ℕ := padicValNat p D_N
  have hd_pos : 1 ≤ d := le_padicValNat_of_pow_dvd hDN_pos.ne' (by rwa [pow_one])
  have hp_not_s : ¬ (p : ℤ) ∣ s := fun hps ↦ by
    have hpDZ : (p : ℤ) ∣ D_Z := by rw [← hDN_eq]; exact Int.natCast_dvd_natCast.mpr hp_DN
    obtain ⟨k, hk⟩ := hps
    have hpr2Z : (p : ℤ) ∣ (r : ℤ) ^ 2 := by
      convert dvd_add hpDZ ⟨p * k ^ 2, rfl⟩ using 1; dsimp [D_Z]; rw [hk]; ring
    have hpr : p ∣ r := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using hpr2Z))
    have hgcd : p ∣ Int.gcd r s :=
      Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (Int.natCast_dvd_natCast.mpr hpr) ⟨k, hk⟩)
    rw [((isRationalCosine_iff r s).mp hrs).2.2] at hgcd; exact hp.not_dvd_one hgcd
  have hs_ne : s ≠ 0 := fun h0 ↦ hp_not_s (h0 ▸ dvd_zero _)
  have hp_not_sN : ¬ p ∣ s.natAbs := fun h ↦ hp_not_s (Int.natCast_dvd.mpr h)
  have hp_not_8 : ¬ p ∣ 8 := fun h ↦ by
    have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h)); omega
  have hpe_a : (p : ℤ) ^ e ∣ (a : ℤ) := by exact_mod_cast (pow_padicValNat_dvd' p a : p ^ e ∣ a)
  have hpd_D : (p : ℤ) ^ d ∣ D_Z := by
    rw [← hDN_eq]; exact_mod_cast (pow_padicValNat_dvd' p D_N : p ^ d ∣ D_N)
  have hd2e : (p : ℤ) ^ (d + 2 * e) ∣ D_Z * (a : ℤ) ^ 2 := by
    rw [pow_add]
    exact mul_dvd_mul hpd_D (by simpa [← pow_mul, mul_comm 2 e] using pow_dvd_pow_of_dvd hpe_a 2)
  have h4e : (p : ℤ) ^ (4 * e) ∣ (a : ℤ) ^ 4 := by
    simpa [← pow_mul, mul_comm 4 e] using pow_dvd_pow_of_dvd hpe_a 4
  rcases lt_or_gt_of_ne (by omega : 2 * d ≠ 3 * e) with hlt | hgt
  · have h3e : (p : ℤ) ^ (3 * e) ∣ (a : ℤ) ^ 3 := by
      simpa [← pow_mul, mul_comm 3 e] using pow_dvd_pow_of_dvd hpe_a 3
    have h1 : (p : ℤ) ^ (2 * d + 1) ∣ 8 * s * (a : ℤ) ^ 3 * b :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow _ (by omega : 2 * d + 1 ≤ 3 * e)) h3e) _) _
    obtain ⟨k, hk⟩ := dvd_trans (pow_dvd_pow _ (by omega : 2 * d + 1 ≤ d + 2 * e)) hd2e
    have h2 : (p : ℤ) ^ (2 * d + 1) ∣ 6 * D_Z * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 :=
      ⟨6 * (b : ℤ) ^ 2 * k, by linear_combination 6 * (b : ℤ) ^ 2 * hk⟩
    have h3 : (p : ℤ) ^ (2 * d + 1) ∣ 3 * (a : ℤ) ^ 4 :=
      dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : 2 * d + 1 ≤ 4 * e)) h4e) _
    have hdvd_lhs : (p : ℤ) ^ (2 * d + 1) ∣ D_Z ^ 2 * (b : ℤ) ^ 4 := by
      rw [show D_Z ^ 2 * (b : ℤ) ^ 4 =
        8 * s * (a : ℤ) ^ 3 * b - 6 * D_Z * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 4 from by
          linear_combination -hpolyD]
      exact dvd_add (dvd_sub h1 h2) h3
    rw [← hDN_eq] at hdvd_lhs
    have hdvdN : p ^ (2 * d + 1) ∣ D_N ^ 2 * b ^ 4 :=
      Int.natCast_dvd_natCast.mp (by simpa using hdvd_lhs)
    have hle := le_padicValNat_of_pow_dvd
      (mul_ne_zero (pow_ne_zero 2 hDN_pos.ne') (pow_ne_zero 4 hb_pos.ne')) hdvdN
    rw [padicValNat_mul_of_ne_zero (pow_ne_zero 2 hDN_pos.ne') (pow_ne_zero 4 hb_pos.ne'),
      padicValNat_pow_eq D_N 2, padicValNat_pow_eq b 4, hvb] at hle
    dsimp [d] at hle; omega
  · have h2d : (p : ℤ) ^ (2 * d) ∣ D_Z ^ 2 := by
      simpa [← pow_mul, mul_comm 2 d] using pow_dvd_pow_of_dvd hpd_D 2
    have h1 : (p : ℤ) ^ (3 * e + 1) ∣ D_Z ^ 2 * (b : ℤ) ^ 4 :=
      dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (by omega : 3 * e + 1 ≤ 2 * d)) h2d) _
    obtain ⟨k, hk⟩ := dvd_trans (pow_dvd_pow _ (by omega : 3 * e + 1 ≤ d + 2 * e)) hd2e
    have h2 : (p : ℤ) ^ (3 * e + 1) ∣ 6 * D_Z * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 :=
      ⟨6 * (b : ℤ) ^ 2 * k, by linear_combination 6 * (b : ℤ) ^ 2 * hk⟩
    have h3 : (p : ℤ) ^ (3 * e + 1) ∣ 3 * (a : ℤ) ^ 4 :=
      dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : 3 * e + 1 ≤ 4 * e)) h4e) _
    have hdvd_rhs : (p : ℤ) ^ (3 * e + 1) ∣ 8 * s * (a : ℤ) ^ 3 * b := by
      rw [show 8 * s * (a : ℤ) ^ 3 * b =
        D_Z ^ 2 * (b : ℤ) ^ 4 + 6 * D_Z * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 3 * (a : ℤ) ^ 4 from by
          linear_combination hpolyD]
      exact dvd_sub (dvd_add h1 h2) h3
    have hdvdN : p ^ (3 * e + 1) ∣ 8 * s.natAbs * a ^ 3 * b := by
      simpa only [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul,
        show (8 : ℤ).natAbs = 8 from rfl] using Int.natCast_dvd.mp hdvd_rhs
    have hrhs_ne : 8 * s.natAbs * a ^ 3 * b ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hs_ne))
        (pow_ne_zero 3 ha_pos.ne')) hb_pos.ne'
    have hle := le_padicValNat_of_pow_dvd hrhs_ne hdvdN
    rw [padicValNat_mul_of_ne_zero (mul_ne_zero (mul_ne_zero (by omega)
        (Int.natAbs_ne_zero.mpr hs_ne)) (pow_ne_zero 3 ha_pos.ne')) hb_pos.ne',
      padicValNat_mul_of_ne_zero (mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hs_ne))
        (pow_ne_zero 3 ha_pos.ne'),
      padicValNat_mul_of_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hs_ne),
      padicValNat_eq_zero_of_not_dvd' hp_not_8, padicValNat_eq_zero_of_not_dvd' hp_not_sN,
      padicValNat_pow_eq a 3, hvb] at hle
    dsimp [e] at hle; omega

private lemma curve_slope_self {r : ℕ} {s : ℤ} {n : ℕ} {x y : ℚ}
    (hy_neg : y ≠ (curve r s n).toAffine.negY x y) :
    (curve r s n).toAffine.slope x x y y =
      (3 * x ^ 2 + 4 * s * n * x - ((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2) / (2 * y) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
  simp only [WeierstrassCurve.Affine.negY, curve_a₁, curve_a₂, curve_a₃, curve_a₄]; congr 1 <;> ring

private lemma witness_addOrderOf_eq_four {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x y : ℚ} (hy : y ≠ 0)
    (heq : y ^ 2 = x ^ 3 + 2 * s * n * x ^ 2 - ((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2 * x)
    (hx2 : ((3 * x ^ 2 + 4 * s * n * x - ((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2) / (2 * y)) ^ 2 -
        2 * s * n - 2 * x = ((r : ℚ) - s) * n)
    (hy2 : -(((3 * x ^ 2 + 4 * s * n * x - ((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2) / (2 * y)) *
        (((r : ℚ) - s) * n - x) + y) = 0) :
    ∃ P : (curve r s n).toAffine.Point,
      addOrderOf P = 4 ∧ IsOfFinAddOrder P ∧ (2 : ℕ) • P ≠ 0 ∧ IsThetaCongruent r s n := by
  let P : (curve r s n).toAffine.Point := .some x y (nonsingular_curve_of_equation hrs hn heq)
  have hy_neg : y ≠ (curve r s n).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY, curve_a₁, curve_a₃]; exact fun h ↦ hy (by linarith)
  have h2P : (2 : ℕ) • P = torsionPos hrs hn := by
    rw [two_nsmul]; dsimp [P]; rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg]
    have hsl := curve_slope_self hy_neg
    have haddX : (curve r s n).toAffine.addX x x ((curve r s n).toAffine.slope x x y y) =
        ((r : ℚ) - s) * n := by
      rw [WeierstrassCurve.Affine.addX, hsl, curve_a₁, curve_a₂]; linear_combination hx2
    have haddY : (curve r s n).toAffine.addY x x y ((curve r s n).toAffine.slope x x y y) = 0 := by
      rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, haddX, hsl, curve_a₁, curve_a₃]; linear_combination hy2
    change _ = WeierstrassCurve.Affine.Point.some (((r : ℚ) - s) * n) 0
      (nonsingular_curve_of_equation hrs hn (by ring))
    exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨haddX, haddY⟩
  have h2P_ne : (2 : ℕ) • P ≠ 0 := by rw [h2P]; exact torsionPos_ne_zero hrs hn
  have h4P : (4 : ℕ) • P = 0 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul, h2P, two_nsmul_torsionPos hrs hn]
  have hord : addOrderOf P = 4 := by
    rw [addOrderOf_eq_iff (by omega)]; refine ⟨h4P, fun m hm1 hm0 ↦ ?_⟩; interval_cases m
    · simp [P]
    · exact h2P_ne
    · intro h3P
      have hP0 : P = 0 := by
        rw [show P = (4 : ℕ) • P - (3 : ℕ) • P from by
          rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul, add_sub_cancel_left],
          h4P, h3P, sub_zero]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP0
  exact ⟨P, hord, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by omega, h4P⟩, h2P_ne,
    (isThetaCongruent_iff_exists_two_nsmul_ne_zero hrs hn).mpr ⟨P, h2P_ne⟩⟩

private lemma witness_addOrderOf_eq_three {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x y : ℚ} (hy : y ≠ 0)
    (heq : y ^ 2 = x ^ 3 + 2 * s * n * x ^ 2 - ((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2 * x)
    (hx2 : ((3 * x ^ 2 + 4 * s * n * x - ((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2) / (2 * y)) ^ 2 -
        2 * s * n - 2 * x = x) :
    ∃ P : (curve r s n).toAffine.Point,
      addOrderOf P = 3 ∧ IsOfFinAddOrder P ∧ (2 : ℕ) • P ≠ 0 ∧ IsThetaCongruent r s n := by
  have hns : (curve r s n).toAffine.Nonsingular x y := nonsingular_curve_of_equation hrs hn heq
  let P : (curve r s n).toAffine.Point := .some x y hns
  have hy_neg : y ≠ (curve r s n).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY, curve_a₁, curve_a₃]; exact fun h ↦ hy (by linarith)
  have h2P : (2 : ℕ) • P = -P := by
    rw [two_nsmul]
    change WeierstrassCurve.Affine.Point.some x y hns +
      WeierstrassCurve.Affine.Point.some x y hns =
      -WeierstrassCurve.Affine.Point.some x y hns
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg,
      WeierstrassCurve.Affine.Point.neg_some]
    have haddX : (curve r s n).toAffine.addX x x ((curve r s n).toAffine.slope x x y y) = x := by
      rw [WeierstrassCurve.Affine.addX, curve_slope_self hy_neg, curve_a₁, curve_a₂]
      linear_combination hx2
    refine (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨haddX, ?_⟩
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, haddX, curve_a₁, curve_a₃]; ring
  have h2P_ne : (2 : ℕ) • P ≠ 0 := by
    rw [h2P, neg_ne_zero]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have h3P : (3 : ℕ) • P = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, h2P, neg_add_cancel]
  have hord : addOrderOf P = 3 := by
    rw [addOrderOf_eq_iff (by omega)]; refine ⟨h3P, fun m hm1 hm0 ↦ ?_⟩; interval_cases m
    exacts [by simp [P], h2P_ne]
  exact ⟨P, hord, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by omega, h3P⟩, h2P_ne,
    (isThetaCongruent_iff_exists_two_nsmul_ne_zero hrs hn).mpr ⟨P, h2P_ne⟩⟩

/-- Sharpness at $n = 1$: for $(r, s) = (2, 1)$ ($\theta = \pi / 3$), the rational point $(3, 6)$
on `curve 2 1 1` has additive order $4$ (so $2 P \neq 0$ and $1$ is $\pi/3$-congruent). -/
theorem exists_addOrderOf_eq_four_one :
    IsRationalCosine 2 1 ∧ ∃ P : (curve 2 1 1).toAffine.Point,
      addOrderOf P = 4 ∧ IsOfFinAddOrder P ∧ (2 : ℕ) • P ≠ 0 ∧ IsThetaCongruent 2 1 1 :=
  ⟨isRationalCosine_piDivThree, witness_addOrderOf_eq_four isRationalCosine_piDivThree (by omega)
    (x := 3) (y := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Sharpness at $n = 2$: for $(r, s) = (9, 7)$, the rational point $(16, 96)$ on `curve 9 7 2`
has additive order $4$ (so $2 P \neq 0$ and $2$ is $\theta$-congruent). -/
theorem exists_addOrderOf_eq_four_two :
    IsRationalCosine 9 7 ∧ ∃ P : (curve 9 7 2).toAffine.Point,
      addOrderOf P = 4 ∧ IsOfFinAddOrder P ∧ (2 : ℕ) • P ≠ 0 ∧ IsThetaCongruent 9 7 2 :=
  ⟨by decide, witness_addOrderOf_eq_four (by decide) (by omega)
    (x := 16) (y := 96) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Sharpness at $n = 3$: for $(r, s) = (64, 61)$, the rational point $(25, 400)$ on `curve 64 61 3`
has additive order $3$ (so $2 P \neq 0$ and $3$ is $\theta$-congruent). -/
theorem exists_addOrderOf_eq_three_three :
    IsRationalCosine 64 61 ∧ ∃ P : (curve 64 61 3).toAffine.Point,
      addOrderOf P = 3 ∧ IsOfFinAddOrder P ∧ (2 : ℕ) • P ≠ 0 ∧ IsThetaCongruent 64 61 3 :=
  ⟨by decide, witness_addOrderOf_eq_three (by decide) (by omega)
    (x := 25) (y := 400) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Sharpness at $n = 6$: for $(r, s) = (375, 311)$, the rational point $(784, 39200)$ on
`curve 375 311 6` has additive order $3$ (so $2 P \neq 0$ and $6$ is $\theta$-congruent). -/
theorem exists_addOrderOf_eq_three_six :
    IsRationalCosine 375 311 ∧ ∃ P : (curve 375 311 6).toAffine.Point,
      addOrderOf P = 3 ∧ IsOfFinAddOrder P ∧ (2 : ℕ) • P ≠ 0 ∧ IsThetaCongruent 375 311 6 :=
  ⟨by decide, witness_addOrderOf_eq_three (by decide) (by omega)
    (x := 784) (y := 39200) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Combined sharpness of $\{1, 2, 3, 6\}$: each $n \in \{1, 2, 3, 6\}$ admits rational cosine
parameters $(r, s)$ such that $n$ is $\theta$-congruent via a non-$2$-torsion rational torsion
point on $E_{n,\theta}(\mathbb{Q})$. -/
theorem exists_non_two_torsion_of_mem_exceptions {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6) :
    ∃ (r : ℕ) (s : ℤ), IsRationalCosine r s ∧ IsThetaCongruent r s n ∧
      ∃ P : (curve r s n).toAffine.Point, IsOfFinAddOrder P ∧ (2 : ℕ) • P ≠ 0 := by
  rcases hn with rfl | rfl | rfl | rfl
  · obtain ⟨hrs, P, _, hfin, h2P, hc⟩ := exists_addOrderOf_eq_four_one
    exact ⟨2, 1, hrs, hc, P, hfin, h2P⟩
  · obtain ⟨hrs, P, _, hfin, h2P, hc⟩ := exists_addOrderOf_eq_four_two
    exact ⟨9, 7, hrs, hc, P, hfin, h2P⟩
  · obtain ⟨hrs, P, _, hfin, h2P, hc⟩ := exists_addOrderOf_eq_three_three
    exact ⟨64, 61, hrs, hc, P, hfin, h2P⟩
  · obtain ⟨hrs, P, _, hfin, h2P, hc⟩ := exists_addOrderOf_eq_three_six
    exact ⟨375, 311, hrs, hc, P, hfin, h2P⟩
end TorsionExclusionsAndSharpness

/-! ### Fujiwara's criterion part (ii) and combined statement -/

section FujiwaraPartTwo

private lemma not_injective_fin4_two_torsion_zmod {k : ℕ}
    (hk : k ∈ PaperLib.AlgebraicGeometry.AbelianVariety.mazurCyclicOrders)
    (f : Fin 4 → ZMod k) (hf : ∀ i, (2 : ℕ) • f i = 0) : ¬ Function.Injective f := by
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.mem_mazurCyclicOrders] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro hinj
    have hcard : (Finset.univ.image f).card ≤
        (Finset.univ.filter fun z : ZMod _ ↦ (2 : ℕ) • z = 0).card :=
      Finset.card_le_card fun z hz ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf i⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
    exact absurd hcard (by decide)

private lemma addOrderOf_symm_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {y : H} {d : ℕ} (hd : 0 < d)
    (hdy : d • y = 0) (hmin : ∀ m < d, 0 < m → m • y ≠ 0) :
    addOrderOf (e.symm y) = d := by
  rw [addOrderOf_eq_iff hd]
  refine ⟨by rw [← map_nsmul, hdy, map_zero], fun m hm1 hm0 h0 ↦ hmin m hm1 hm0 ?_⟩
  calc m • y = e (m • e.symm y) := by rw [map_nsmul, e.apply_symm_apply]
    _ = 0 := by rw [h0, map_zero]

/-- Standard-axiom reduction for rational torsion on $E_{n,\theta}$: for rational cosine parameters
$(r, s)$ and any squarefree positive integer $n \notin \{1, 2, 3, 6\}$, assuming
`PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup` for the rational torsion subgroup
of $E_{n,\theta}$, every rational torsion point $P \in E_{n,\theta}(\mathbb{Q})$ satisfies
$2 P = 0$. -/
theorem torsion_eq_two_torsion_of_ne_of_isMazurTorsionGroup {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (hsq : Squarefree n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne3 : n ≠ 3) (hne6 : n ≠ 6)
    (hmazur :
      have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
      PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup
        (AddCommGroup.torsion (curve r s n).toAffine.Point))
    {P : (curve r s n).toAffine.Point} (hP : IsOfFinAddOrder P) :
    (2 : ℕ) • P = 0 := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.isMazurTorsionGroup_iff] at hmazur
  rcases hmazur with ⟨k, hk, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · exfalso
    let pt : Fin 4 → (curve r s n).toAffine.Point
      | 0 => 0
      | 1 => torsionOrigin hrs hn
      | 2 => torsionPos hrs hn
      | 3 => torsionNeg hrs hn
    have h2pt : ∀ i : Fin 4, (2 : ℕ) • pt i = 0 := fun i ↦ by
      fin_cases i
      exacts [by simp [pt], two_nsmul_torsionOrigin hrs hn,
        two_nsmul_torsionPos hrs hn, two_nsmul_torsionNeg hrs hn]
    let f : Fin 4 → ZMod k := fun i ↦
      e ⟨pt i, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, h2pt i⟩⟩
    have hf2 : ∀ i : Fin 4, (2 : ℕ) • f i = 0 := fun i ↦ by
      have hsub0 : (2 : ℕ) • (⟨pt i, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, h2pt i⟩⟩ :
          AddCommGroup.torsion (curve r s n).toAffine.Point) = 0 := Subtype.ext (h2pt i)
      dsimp [f]; rw [← map_nsmul, hsub0, map_zero]
    refine not_injective_fin4_two_torsion_zmod hk f hf2 fun i j hij ↦ ?_
    have hpt : pt i = pt j := congrArg Subtype.val (e.injective hij)
    fin_cases i <;> fin_cases j <;> dsimp [pt] at hpt
    exacts [rfl, absurd hpt.symm (torsionOrigin_ne_zero hrs hn),
      absurd hpt.symm (torsionPos_ne_zero hrs hn), absurd hpt.symm (torsionNeg_ne_zero hrs hn),
      absurd hpt (torsionOrigin_ne_zero hrs hn), rfl,
      absurd hpt (torsionOrigin_ne_torsionPos hrs hn),
      absurd hpt (torsionOrigin_ne_torsionNeg hrs hn),
      absurd hpt (torsionPos_ne_zero hrs hn),
      absurd hpt.symm (torsionOrigin_ne_torsionPos hrs hn), rfl,
      absurd hpt (torsionPos_ne_torsionNeg hrs hn),
      absurd hpt (torsionNeg_ne_zero hrs hn),
      absurd hpt.symm (torsionOrigin_ne_torsionNeg hrs hn),
      absurd hpt.symm (torsionPos_ne_torsionNeg hrs hn), rfl]
  · rw [PaperLib.AlgebraicGeometry.AbelianVariety.mem_mazurBicyclicHalves] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · set t : AddCommGroup.torsion (curve r s n).toAffine.Point := ⟨P, hP⟩
      have h2e : (2 : ℕ) • e t = 0 :=
        (by decide : ∀ x : ZMod 2 × ZMod (2 * 1), (2 : ℕ) • x = 0) (e t)
      have ht0 : (2 : ℕ) • t = 0 := e.injective (by rw [map_nsmul, h2e, map_zero])
      exact congrArg Subtype.val ht0
    · have hordT : addOrderOf (e.symm ((0, 1) : ZMod 2 × ZMod (2 * 2))) = 4 :=
        addOrderOf_symm_eq e (by omega) (by decide) fun m hm1 hm0 ↦ by interval_cases m <;> decide
      rw [← AddSubgroup.addOrderOf_coe _] at hordT
      exact (not_exists_addOrderOf_eq_four_of_ne hrs hn hsq hne1 hne2 ⟨_, hordT⟩).elim
    · have hordT : addOrderOf (e.symm ((0, 2) : ZMod 2 × ZMod (2 * 3))) = 3 :=
        addOrderOf_symm_eq e (by omega) (by decide) fun m hm1 hm0 ↦ by interval_cases m <;> decide
      rw [← AddSubgroup.addOrderOf_coe _] at hordT
      exact (not_exists_addOrderOf_eq_three_of_ne hrs hn hsq hne1 hne2 hne3 hne6 ⟨_, hordT⟩).elim
    · have hordT : addOrderOf (e.symm ((0, 2) : ZMod 2 × ZMod (2 * 4))) = 4 :=
        addOrderOf_symm_eq e (by omega) (by decide) fun m hm1 hm0 ↦ by interval_cases m <;> decide
      rw [← AddSubgroup.addOrderOf_coe _] at hordT
      exact (not_exists_addOrderOf_eq_four_of_ne hrs hn hsq hne1 hne2 ⟨_, hordT⟩).elim

/-- For rational cosine parameters $(r, s)$ and any squarefree positive integer
$n \notin \{1, 2, 3, 6\}$, every rational torsion point $P \in E_{n,\theta}(\mathbb{Q})$ satisfies
$2 P = 0$ (derived from `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` together with
the exclusions of $3$-torsion and $4$-torsion). -/
theorem torsion_eq_two_torsion_of_ne {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (hsq : Squarefree n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne3 : n ≠ 3) (hne6 : n ≠ 6)
    {P : (curve r s n).toAffine.Point} (hP : IsOfFinAddOrder P) :
    (2 : ℕ) • P = 0 := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  exact torsion_eq_two_torsion_of_ne_of_isMazurTorsionGroup hrs hn hsq hne1 hne2 hne3 hne6
    (PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion (curve r s n)) hP

/-- Fujiwara's criterion part (ii) (Theorem 2.1(ii)): for rational cosine parameters $(r, s)$ and
any squarefree positive integer $n \notin \{1, 2, 3, 6\}$, $n$ is $\theta$-congruent if and only
if the Mordell–Weil rank $r_\theta(n)$ of $E_{n,\theta}(\mathbb{Q})$ is strictly positive. -/
theorem isThetaCongruent_iff_mordellWeilRank_pos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (hsq : Squarefree n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne3 : n ≠ 3) (hne6 : n ≠ 6) :
    IsThetaCongruent r s n ↔ 0 < mordellWeilRank r s n := by
  rw [isThetaCongruent_iff_exists_two_nsmul_ne_zero hrs hn,
    mordellWeilRank_pos_iff_exists_infinite_order hrs hn]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun hfin ↦
      hP (torsion_eq_two_torsion_of_ne hrs hn hsq hne1 hne2 hne3 hne6 hfin)⟩,
    fun ⟨P, hinf⟩ ↦ ⟨P, fun h2 ↦ hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, h2⟩)⟩⟩

/-- Fujiwara's criterion (Theorem 2.1) for squarefree positive integers $n$:
(i) $n$ is $\theta$-congruent if and only if $E_{n,\theta}(\mathbb{Q})$ contains a non-$2$-torsion
point; and (ii) if $n \notin \{1, 2, 3, 6\}$, then $n$ is $\theta$-congruent if and only if
$r_\theta(n) > 0$. -/
theorem fujiwara_criterion {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (hsq : Squarefree n) :
    (IsThetaCongruent r s n ↔ ∃ P : (curve r s n).toAffine.Point, (2 : ℕ) • P ≠ 0) ∧
      (n ≠ 1 → n ≠ 2 → n ≠ 3 → n ≠ 6 → (IsThetaCongruent r s n ↔ 0 < mordellWeilRank r s n)) :=
  ⟨isThetaCongruent_iff_exists_two_nsmul_ne_zero hrs hn,
    fun h1 h2 h3 h6 ↦
      isThetaCongruent_iff_mordellWeilRank_pos hrs hn hsq h1 h2 h3 h6⟩

end FujiwaraPartTwo

/-! ### Kan's quartic parametrization of $\theta$-congruent numbers -/

section KanParametrization

/-- Kan's quartic homogeneous polynomial $p q (p + q) (2 r q + p (r - s))$ parametrizing
$\theta$-congruent numbers for $\cos\theta = s / r$. -/
@[expose]
def kanPoly (r : ℕ) (s : ℤ) (p q : ℕ) : ℤ :=
  (p : ℤ) * q * (p + q) * (2 * (r : ℤ) * q + p * ((r : ℤ) - s))

/-- Unfolded formula for `Papers.arxiv_1102_4291.kanPoly`. -/
theorem kanPoly_def (r : ℕ) (s : ℤ) (p q : ℕ) :
    kanPoly r s p q = (p : ℤ) * q * (p + q) * (2 * (r : ℤ) * q + p * ((r : ℤ) - s)) := rfl

@[simp, grind =]
theorem kanPoly_zero_left (r : ℕ) (s : ℤ) (q : ℕ) : kanPoly r s 0 q = 0 := by simp [kanPoly]

@[simp, grind =]
theorem kanPoly_zero_right (r : ℕ) (s : ℤ) (p : ℕ) : kanPoly r s p 0 = 0 := by simp [kanPoly]

/-- For rational cosine parameters $(r, s)$ and positive integers $p, q$, `kanPoly r s p q` is
strictly positive. -/
theorem kanPoly_pos {r : ℕ} {s : ℤ} {p q : ℕ}
    (hrs : IsRationalCosine r s) (hp : 0 < p) (hq : 0 < q) : 0 < kanPoly r s p q := by
  rw [kanPoly_def]
  have := Nat.cast_pos (α := ℤ).mpr hrs.r_pos; have := hrs.r_sub_s_pos
  have := Nat.cast_pos (α := ℤ).mpr hp; have := Nat.cast_pos (α := ℤ).mpr hq
  positivity

/-- The positive squarefree part of a natural number $k$, defined via `Rat.squarefreePart`. -/
@[expose]
noncomputable def sqfreePartNat (k : ℕ) : ℕ :=
  ((k : ℚ).squarefreePart).toNat

/-- For every positive natural number $k$, `sqfreePartNat k` is positive and squarefree, and
$k = \mathrm{sqfreePartNat}(k) \cdot t^2$ for some positive integer $t$. -/
private lemma exists_sq_mul_sqfreePartNat {k : ℕ} (hk : 0 < k) :
    0 < sqfreePartNat k ∧ Squarefree (sqfreePartNat k) ∧
      ∃ t : ℕ, 0 < t ∧ (sqfreePartNat k : ℤ) * (t : ℤ) ^ 2 = (k : ℤ) := by
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hsfZ : Squarefree (k : ℚ).squarefreePart := Rat.squarefree_squarefreePart hkq.ne'
  have hposZ : 0 < (k : ℚ).squarefreePart := Rat.squarefreePart_pos_iff.mpr hkq
  set d : ℕ := sqfreePartNat k
  have hdZ : (d : ℤ) = (k : ℚ).squarefreePart := Int.toNat_of_nonneg hposZ.le
  have hd_pos : 0 < d := by omega
  have hd_sqf : Squarefree d := by
    rw [← Int.squarefree_natCast, hdZ]; exact hsfZ
  obtain ⟨c, hc, hkc⟩ := Rat.exists_eq_squarefreePart_mul_sq hkq.ne'
  have hcd_eq : (k : ℚ) = (d : ℚ) * c ^ 2 := by
    have : ((k : ℚ).squarefreePart : ℚ) = (d : ℚ) := by exact_mod_cast hdZ.symm
    rwa [this] at hkc
  have hden_one : c.den = 1 := by
    have hmul : (k : ℤ) * (c.den : ℤ) ^ 2 = (d : ℤ) * c.num ^ 2 := by
      have h1 : (k : ℚ) * (c.den : ℚ) ^ 2 = (d : ℚ) * (c.num : ℚ) ^ 2 := by
        rw [hcd_eq, mul_assoc, ← mul_pow, Rat.mul_den_eq_num]
      exact_mod_cast h1
    have hcop : IsCoprime (c.den : ℤ) c.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
      exact c.reduced.gcd_eq_one
    have hden_sq_dvd : (c.den : ℤ) ^ 2 ∣ (d : ℤ) := by
      have h1 : (c.den : ℤ) ^ 2 ∣ (d : ℤ) * c.num ^ 2 := ⟨k, by linear_combination -hmul⟩
      exact (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right h1
    have hunit : IsUnit (c.den : ℤ) := hsfZ (c.den : ℤ) (by simpa [sq, hdZ] using hden_sq_dvd)
    have hden_abs : (c.den : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    simpa using hden_abs
  set t : ℕ := c.num.natAbs
  have ht_pos : 0 < t := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc)
  have hc_sq : c ^ 2 = ((t : ℤ) ^ 2 : ℚ) := by
    have h1 : c = (c.num : ℚ) := by rw [← Rat.num_div_den c, hden_one]; simp
    rw [h1]
    have h2 : (c.num : ℤ) ^ 2 = (t : ℤ) ^ 2 := by simp [t]
    exact_mod_cast h2
  refine ⟨hd_pos, hd_sqf, t, ht_pos, ?_⟩
  rw [hc_sq] at hcd_eq
  exact_mod_cast hcd_eq.symm

private lemma isThetaCongruent_of_kanPoly_eq {r : ℕ} {s : ℤ} {n p q t : ℕ}
    (hrs : IsRationalCosine r s) (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (heq : (n : ℤ) * (t : ℤ) ^ 2 = kanPoly r s p q) : IsThetaCongruent r s n := by
  have hk_pos : 0 < kanPoly r s p q := kanPoly_pos hrs hp hq
  have hn_pos : 0 < n := by
    by_contra h0; obtain rfl : n = 0 := by omega
    simp at heq; omega
  have hr_pos : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
  have hrs_sub : (0 : ℚ) < (r : ℚ) - s := by exact_mod_cast hrs.r_sub_s_pos
  have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have htQ : (0 : ℚ) < t := Nat.cast_pos.mpr ht
  set a : ℚ := (p : ℚ) * (2 * r * q + p * ((r : ℚ) - s)) / t
  set b : ℚ := 2 * (r : ℚ) * q * (p + q) / t
  set c : ℚ := (2 * (r : ℚ) * q ^ 2 + 2 * ((r : ℚ) - s) * p * q + ((r : ℚ) - s) * p ^ 2) / t
  have heqQ : (n : ℚ) * (t : ℚ) ^ 2 =
      (p : ℚ) * q * (p + q) * (2 * r * q + p * ((r : ℚ) - s)) := by
    rw [kanPoly_def] at heq; exact_mod_cast heq
  refine (isThetaCongruent_iff r s n).mpr ⟨hn_pos, a, b, c, by positivity, by positivity,
    by positivity, ?_, ?_⟩
  · dsimp [a, b, c]; field_simp [hr_pos.ne', htQ.ne']; ring
  · dsimp [a, b]; rw [div_mul_div_comm, ← sq, div_eq_iff (pow_ne_zero 2 htQ.ne')]
    linear_combination -2 * (r : ℚ) * heqQ

/-- For rational cosine parameters $(r, s)$ and any positive integers $p, q$, the squarefree part
`sqfreePartNat (kanPoly r s p q).toNat` is a positive squarefree $\theta$-congruent integer. -/
theorem isThetaCongruent_sqfreeCore_kanPoly {r : ℕ} {s : ℤ} {p q : ℕ}
    (hrs : IsRationalCosine r s) (hp : 0 < p) (hq : 0 < q) :
    0 < sqfreePartNat (kanPoly r s p q).toNat ∧
      Squarefree (sqfreePartNat (kanPoly r s p q).toNat) ∧
      IsThetaCongruent r s (sqfreePartNat (kanPoly r s p q).toNat) := by
  have hk_pos : 0 < kanPoly r s p q := kanPoly_pos hrs hp hq
  have hK_eq : ((kanPoly r s p q).toNat : ℤ) = kanPoly r s p q := Int.toNat_of_nonneg hk_pos.le
  obtain ⟨hd_pos, hd_sqf, t, ht_pos, heq⟩ :=
    exists_sq_mul_sqfreePartNat (by omega : 0 < (kanPoly r s p q).toNat)
  exact ⟨hd_pos, hd_sqf, isThetaCongruent_of_kanPoly_eq hrs hp hq ht_pos (heq.trans hK_eq)⟩

/-- Kan's parametrization of squarefree $\theta$-congruent numbers (Lemma 2.2, Eq. (2.1)):
a squarefree positive integer $n$ is $\theta$-congruent if and only if $n$ equals the squarefree
part of `kanPoly r s p q` for some coprime positive integers $p, q$. -/
theorem isThetaCongruent_iff_exists_sqfreeCore {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (hsq : Squarefree n) :
    IsThetaCongruent r s n ↔
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧
        n = sqfreePartNat (kanPoly r s p q).toNat := by
  constructor
  · intro hcong
    obtain ⟨_, a, b, c, ha, hb, hc, hcos, hab⟩ := (isThetaCongruent_iff r s n).mp hcong
    have hr_pos : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
    have hrs_sub : (0 : ℚ) < (r : ℚ) - s := by exact_mod_cast hrs.r_sub_s_pos
    have hdiff_prod : (c + b - a) * (c - b + a) = 2 * (((r : ℚ) - s) / r) * a * b := by
      calc (c + b - a) * (c - b + a) = c ^ 2 - (a - b) ^ 2 := by ring
        _ = (a ^ 2 + b ^ 2 - 2 * ((s : ℚ) / r) * a * b) - (a - b) ^ 2 := by rw [hcos]
        _ = 2 * (((r : ℚ) - s) / r) * a * b := by field_simp [hr_pos.ne']; ring
    have hcba_pos : 0 < c + b - a := by
      have hpos : 0 < (c + b - a) * (c - b + a) := by rw [hdiff_prod]; positivity
      nlinarith
    set z : ℚ := (c + b - a) / (2 * a)
    have hz_num_pos : 0 < z.num := Rat.num_pos.mpr (div_pos hcba_pos (by positivity))
    set p : ℕ := z.den; set q : ℕ := z.num.natAbs
    have hp_pos : 0 < p := z.den_pos; have hq_pos : 0 < q := Int.natAbs_pos.mpr hz_num_pos.ne'
    have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp_pos
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq_pos
    have hcba_eq : (p : ℚ) * (c + b - a) = 2 * q * a := by
      have h1 : (c + b - a) / (2 * a) = (q : ℚ) / p := rat_eq_natAbs_div_den hz_num_pos
      rw [div_eq_div_iff (by positivity : 2 * a ≠ 0) hpQ.ne'] at h1; linear_combination h1
    have hcab_eq : (r : ℚ) * q * (c - b + a) = p * ((r : ℚ) - s) * b := by
      have h1 : (p : ℚ) * (r : ℚ) * ((c + b - a) * (c - b + a)) =
          2 * ((r : ℚ) - s) * p * a * b := by rw [hdiff_prod]; field_simp [hr_pos.ne']
      have h2 : 2 * a * ((r : ℚ) * q * (c - b + a) - p * ((r : ℚ) - s) * b) = 0 := by
        calc 2 * a * ((r : ℚ) * q * (c - b + a) - p * ((r : ℚ) - s) * b)
            = (r : ℚ) * (2 * q * a) * (c - b + a) - 2 * ((r : ℚ) - s) * p * a * b := by ring
          _ = (r : ℚ) * ((p : ℚ) * (c + b - a)) * (c - b + a) -
                2 * ((r : ℚ) - s) * p * a * b := by rw [hcba_eq]
          _ = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by positivity))
    have hab_ratio : 2 * (r : ℚ) * q * (p + q) * a =
        p * (2 * r * q + p * ((r : ℚ) - s)) * b := by
      linear_combination -(r : ℚ) * q * hcba_eq + (p : ℚ) * hcab_eq
    set K : ℕ := (kanPoly r s p q).toNat
    have hk_pos : 0 < kanPoly r s p q := kanPoly_pos hrs hp_pos hq_pos
    have hK_eqZ : (K : ℤ) = kanPoly r s p q := Int.toNat_of_nonneg hk_pos.le
    have hK_eqQ : (K : ℚ) = (p : ℚ) * q * (p + q) * (2 * r * q + p * ((r : ℚ) - s)) := by
      have h := congrArg ((↑) : ℤ → ℚ) hK_eqZ; rw [kanPoly_def] at h; simpa using h
    set w₀ : ℚ := b / (2 * (r : ℚ) * q * (p + q))
    have hw₀_ne : w₀ ≠ 0 := by positivity
    have hn_sq : (n : ℚ) = (K : ℚ) * w₀ ^ 2 := by
      dsimp [w₀]; rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 (by positivity))]
      have hmul : (2 * (r : ℚ) * q * (p + q)) ^ 2 * (a * b) = 2 * r * (K : ℚ) * b ^ 2 := by
        calc (2 * (r : ℚ) * q * (p + q)) ^ 2 * (a * b)
            = 2 * (r : ℚ) * q * (p + q) * b * (2 * (r : ℚ) * q * (p + q) * a) := by ring
          _ = 2 * (r : ℚ) * q * (p + q) * b *
                (p * (2 * r * q + p * ((r : ℚ) - s)) * b) := by rw [hab_ratio]
          _ = 2 * r * ((p : ℚ) * q * (p + q) * (2 * r * q + p * ((r : ℚ) - s))) * b ^ 2 := by ring
          _ = 2 * r * (K : ℚ) * b ^ 2 := by rw [hK_eqQ]
      rw [hab] at hmul
      have hcancel :
          2 * (r : ℚ) * ((n : ℚ) * (2 * r * q * (p + q)) ^ 2 - (K : ℚ) * b ^ 2) = 0 := by
        linear_combination hmul
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (by positivity))
    have hsqZ : Squarefree (n : ℤ) := Int.squarefree_natCast.mpr hsq
    have hsf_eq : ((K : ℚ).squarefreePart) = (n : ℤ) := by
      have h1 : (n : ℚ).squarefreePart = (n : ℤ) := by
        simpa using Rat.squarefreePart_intCast_of_squarefree hsqZ
      rw [← h1, hn_sq, Rat.squarefreePart_mul_sq _ hw₀_ne]
    exact ⟨p, q, hp_pos, hq_pos, z.reduced.symm, by
      change n = ((K : ℚ).squarefreePart).toNat
      rw [hsf_eq]
      simp⟩
  · rintro ⟨p, q, hp, hq, _, rfl⟩
    exact (isThetaCongruent_sqfreeCore_kanPoly hrs hp hq).2.2

/-- Integer square-multiple formulation of Kan's parametrization: a squarefree positive integer $n$
is $\theta$-congruent if and only if $(n : \mathbb{Z}) t^2 = \mathrm{kanPoly}(r, s, p, q)$ for
some positive integers $p, q, t$ with $\gcd(p, q) = 1$. -/
theorem isThetaCongruent_iff_exists_coprime_sq_mul {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (hsq : Squarefree n) :
    IsThetaCongruent r s n ↔
      ∃ p q t : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ 0 < t ∧
        (n : ℤ) * (t : ℤ) ^ 2 = kanPoly r s p q := by
  rw [isThetaCongruent_iff_exists_sqfreeCore hrs hn hsq]
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    have hk_pos : 0 < kanPoly r s p q := kanPoly_pos hrs hp hq
    have hK_eq : ((kanPoly r s p q).toNat : ℤ) = kanPoly r s p q := Int.toNat_of_nonneg hk_pos.le
    obtain ⟨_, _, t, ht, heq⟩ :=
      exists_sq_mul_sqfreePartNat (by omega : 0 < (kanPoly r s p q).toNat)
    exact ⟨p, q, t, hp, hq, hpq, ht, heq.trans hK_eq⟩
  · rintro ⟨p, q, t, hp, hq, hpq, ht, heq⟩
    have hK_eqQ : ((kanPoly r s p q).toNat : ℚ) = (n : ℚ) * (t : ℚ) ^ 2 := by
      have hk_pos : 0 < kanPoly r s p q := kanPoly_pos hrs hp hq
      have h1 : ((kanPoly r s p q).toNat : ℤ) = (n : ℤ) * (t : ℤ) ^ 2 := by
        rw [Int.toNat_of_nonneg hk_pos.le, heq]
      exact_mod_cast h1
    have hsqZ : Squarefree (n : ℤ) := Int.squarefree_natCast.mpr hsq
    have hsf : (((kanPoly r s p q).toNat : ℚ).squarefreePart) = (n : ℤ) :=
      (Rat.squarefreePart_eq_iff hsqZ).mpr ⟨(t : ℚ), Nat.cast_ne_zero.mpr ht.ne', by
        simpa using hK_eqQ⟩
    exact ⟨p, q, hp, hq, hpq, by simp [sqfreePartNat, hsf]⟩

end KanParametrization

end Papers.arxiv_1102_4291

end
